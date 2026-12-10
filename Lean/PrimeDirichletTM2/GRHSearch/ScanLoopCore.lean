import PrimeDirichletTM2.GRHSearch.MillerBachMachine

/-!
# Paper Algorithm 1 (`LeastPrimeScanMachine`) and Theorem 1 (`thm:grh-ap`)

Implements Paper Algorithm 1 on genuine `Turing.FinTM2` machines with `Model.TM2IODiscipline`:

1. **`tmDecodeAPInput`**: linear-time, linear-space `StackProg` decoding `Model.encodeAPInput x`
   (`List (Bool × Bool)` of exact length `x.M`) into `nat2Enc (x.k, x.N)`.
2. **`tmAlg1Accepts mulSpec`**: Paper Algorithm 1's candidate primality predicate (accepting
   `{2, 3}`, rejecting `≤ 1` and multiples of `2, 3`, otherwise calling `tmMillerBach mulSpec`).
3. **`tmScanLoop mulSpec`** and **`tmLeastPrimeScan mulSpec oracle`**: sequential scan along
   `k, k + N, k + 2N, ...` computing `leastPrimeOfInput x = p(N, k)` under Oracle 1.
4. **All four Theorem 1 exports** (wrapped via `tm2SpecToStrictIOComputable` for `TM2IODiscipline`):
   - `theorem1_linearSpace (κ : ℝ) : Model.Theorem1_LinearSpace κ`
   - `theorem1_ofSubNLogNMul : Model.Theorem1_OfSubNLogNMul`
   - `theorem1_linearSpace_of_nearSquareRoot`: direct instantiation from `NearSquareRootBridge`
   - `theorem1_platypii_unconditional`: direct instantiation from `subNLogNMul_bridge` (`platypii`).
-/

open scoped Classical
open Turing Computability StateTransition
open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory PrimeDirichletTM2.TM2
open PrimeDirichletTM2.TM2.StackProg PrimeDirichletTM2.TM2.TapeSubroutines
open PrimeDirichletTM2.TM2.ArithSubroutines

namespace PrimeDirichletTM2.TM2.GRHSearch

/-! ## Section 1: Linear-Time Exact-Width `APInput` Decoder (`tmDecodeAPInput`) -/

private lemma fixedWidthBits_succ (w a : ℕ) :
    fixedWidthBits (w + 1) a = a.testBit 0 :: fixedWidthBits w (a / 2) := by
  unfold fixedWidthBits
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  simpa [Function.comp_apply] using Nat.testBit_succ a j

private lemma fixedWidthBits_eq_natEnc_append_false {w a : ℕ} (ha : a < 2 ^ w) :
    fixedWidthBits w a = natEnc a ++ List.replicate (w - (natEnc a).length) false := by
  induction w generalizing a with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; simp [fixedWidthBits, natEnc_zero]
  | succ w ih =>
    rw [fixedWidthBits_succ]
    by_cases ha0 : a = 0
    · subst ha0
      have h0 : Nat.testBit 0 0 = false := by decide
      have hrec := ih (a := 0) (by positivity)
      simp only [Nat.zero_div, natEnc_zero, List.nil_append, List.length_nil, Nat.sub_zero] at hrec ⊢
      rw [h0, hrec, List.replicate_succ]
    · have hbit : a.testBit 0 = decide (a % 2 = 1) := by rw [Nat.testBit_zero]
      have hdiv : a / 2 < 2 ^ w := by rw [pow_succ] at ha; omega
      have hcons := natEnc_cons_div_mod ha0
      have hrec := ih hdiv
      rw [hbit, hrec, hcons, List.cons_append, List.length_cons, Nat.add_sub_add_right]

private lemma doubleBits_append (l₁ l₂ : List Bool) :
    doubleBits (l₁ ++ l₂) = doubleBits l₁ ++ doubleBits l₂ := by
  induction l₁ with
  | nil => rfl
  | cons b bs ih => simp [doubleBits, ih]

private lemma natEnc_reverse_head_ne_false {a : ℕ} (ha : a ≠ 0) :
    (natEnc a).reverse.head? ≠ some false := by
  have hne : natEnc a ≠ [] := fun h => ha (natEnc_eq_nil_iff.mp h)
  have hlast : (natEnc a).getLast hne = true := natEnc_getLast hne
  have hhead : (natEnc a).reverse.head? = some ((natEnc a).getLast hne) := by
    rw [List.head?_reverse, List.getLast?_eq_some_getLast hne]
  rw [hhead, hlast]; simp

private inductive DecK | kIn | kNRev | kKRev | kOut deriving DecidableEq
private instance : Fintype DecK where
  elems := {.kIn, .kNRev, .kKRev, .kOut}
  complete x := by cases x <;> simp

@[reducible] private def decΓ : DecK → Type
  | .kIn => Bool × Bool
  | .kNRev => Bool
  | .kKRev => Bool
  | .kOut => Bool

private abbrev Decσ := Bool × Bool × Bool

private def decSetFlag : Action decΓ Decσ := .load (fun _ => (true, false, false)) .done

private def decUnzipAct : Action decΓ Decσ :=
  .pop .kIn (fun _ o => match o with | none => (false, false, false) | some (bN, bK) => (true, bN, bK))
    (.branch (fun v => v.1)
      (.push .kNRev (fun v => v.2.1) (.push .kKRev (fun v => v.2.2) .done))
      .done)

private def decStripNAct : Action decΓ Decσ :=
  .peek .kNRev (fun _ o => match o with | some false => (true, false, false) | _ => (false, false, false))
    (.branch (fun v => v.1) (.pop .kNRev (fun v _ => v) .done) .done)

private def decStripKAct : Action decΓ Decσ :=
  .peek .kKRev (fun _ o => match o with | some false => (true, false, false) | _ => (false, false, false))
    (.branch (fun v => v.1) (.pop .kKRev (fun v _ => v) .done) .done)

private def decEmitNAct : Action decΓ Decσ :=
  .pop .kNRev (fun _ o => match o with | none => (false, false, false) | some b => (true, b, false))
    (.branch (fun v => v.1) (.push .kOut (fun v => v.2.1) .done) .done)

private def decPushSepAct : Action decΓ Decσ :=
  .push .kOut (fun _ => false) (.push .kOut (fun _ => true) .done)

private def decEmitKAct : Action decΓ Decσ :=
  .pop .kKRev (fun _ o => match o with | none => (false, false, false) | some b => (true, b, false))
    (.branch (fun v => v.1) (.push .kOut (fun v => v.2.1) (.push .kOut (fun _ => false) .done)) .done)

private def decProg : Prog Unit decΓ Decσ :=
  .seq (.act decSetFlag)
  (.seq (.loop (fun v => v.1) (.act decUnzipAct))
  (.seq (.act decSetFlag)
  (.seq (.loop (fun v => v.1) (.act decStripNAct))
  (.seq (.act decSetFlag)
  (.seq (.loop (fun v => v.1) (.act decStripKAct))
  (.seq (.act decSetFlag)
  (.seq (.loop (fun v => v.1) (.act decEmitNAct))
  (.seq (.act decPushSepAct)
  (.seq (.act decSetFlag)
        (.loop (fun v => v.1) (.act decEmitKAct)))))))))))

private lemma dec_ws (s : Store decΓ Decσ) :
    storeWorkSpace DecK.kIn DecK.kOut s = (s.stk .kNRev).length + (s.stk .kKRev).length := by
  unfold storeWorkSpace
  have hf : Finset.univ.filter (fun k : DecK => k ≠ DecK.kIn ∧ k ≠ DecK.kOut) = {.kNRev, .kKRev} := by
    ext k; cases k <;> simp
  rw [hf, Finset.sum_insert (by decide), Finset.sum_singleton]

private lemma decAct {a : Action decΓ Decσ} {s t : Store decΓ Decσ} {S : ℕ}
    (hr : a.run s = t) (hs : storeWorkSpace DecK.kIn DecK.kOut s ≤ S)
    (ht : storeWorkSpace DecK.kIn DecK.kOut t ≤ S) :
    RunsWithin DecK.kIn DecK.kOut (fun _ => decProg) (.act a) s 1 0 S t := by
  rw [← hr]; exact RunsWithin.act_le a s hs (by rw [hr]; exact ht)

private lemma decUnzip_spec (xs : List (Bool × Bool)) (b1 b2 : Bool) (nAcc kAcc : List Bool) (S : ℕ)
    (hS : nAcc.length + kAcc.length + 2 * xs.length ≤ S) :
    RunsWithin DecK.kIn DecK.kOut (fun _ => decProg) (.loop (fun v => v.1) (.act decUnzipAct))
      ⟨(true, b1, b2), fun k => match k with | .kIn => xs | .kNRev => nAcc | .kKRev => kAcc | .kOut => []⟩
      (2 * xs.length + 3) 0 S
      ⟨(false, false, false), fun k => match k with
        | .kIn => []
        | .kNRev => (xs.map Prod.fst).reverse ++ nAcc
        | .kKRev => (xs.map Prod.snd).reverse ++ kAcc
        | .kOut => []⟩ := by
  induction xs generalizing b1 b2 nAcc kAcc with
  | nil =>
    let s0 : Store decΓ Decσ := ⟨(true, b1, b2), fun k => match k with | .kIn => [] | .kNRev => nAcc | .kKRev => kAcc | .kOut => []⟩
    let s1 : Store decΓ Decσ := ⟨(false, false, false), fun k => match k with | .kIn => [] | .kNRev => nAcc | .kKRev => kAcc | .kOut => []⟩
    have r1 : RunsWithin DecK.kIn DecK.kOut (fun _ => decProg) (.act decUnzipAct) s0 1 0 S s1 :=
      decAct ((Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> rfl⟩)
        (by rw [dec_ws]; simp [s0] at hS ⊢; omega) (by rw [dec_ws]; simp [s1] at hS ⊢; omega)
    have r2 : RunsWithin DecK.kIn DecK.kOut (fun _ => decProg) (.loop (fun v => v.1) (.act decUnzipAct)) s1 1 0 S s1 :=
      (RunsWithin.loop_false (s := s1) (by rfl)).mono le_rfl le_rfl (by rw [dec_ws]; simp [s1] at hS ⊢; omega)
    exact (RunsWithin.loop_true (by rfl) r1 r2).mono (by omega) le_rfl (max_le le_rfl le_rfl)
  | cons p xs ih =>
    rcases p with ⟨bN, bK⟩
    let s0 : Store decΓ Decσ := ⟨(true, b1, b2), fun k => match k with | .kIn => (bN, bK) :: xs | .kNRev => nAcc | .kKRev => kAcc | .kOut => []⟩
    let s1 : Store decΓ Decσ := ⟨(true, bN, bK), fun k => match k with | .kIn => xs | .kNRev => bN :: nAcc | .kKRev => bK :: kAcc | .kOut => []⟩
    have r1 : RunsWithin DecK.kIn DecK.kOut (fun _ => decProg) (.act decUnzipAct) s0 1 0 S s1 :=
      decAct ((Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [s0]⟩)
        (by rw [dec_ws]; simp [s0] at hS ⊢; omega) (by rw [dec_ws]; simp [s1] at hS ⊢; omega)
    have hrec := ih bN bK (bN :: nAcc) (bK :: kAcc) (by simp at hS ⊢; omega)
    refine runsWithin_congr_end ((RunsWithin.loop_true (by rfl) r1 hrec).mono (by simp; omega) le_rfl (max_le le_rfl le_rfl)) ?_
    refine (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp⟩

private lemma decStripN_spec (m : ℕ) (rest kStk : List Bool) (hrest : rest.head? ≠ some false) (S : ℕ)
    (hS : m + rest.length + kStk.length ≤ S) :
    RunsWithin DecK.kIn DecK.kOut (fun _ => decProg) (.loop (fun v => v.1) (.act decStripNAct))
      ⟨(true, false, false), fun k => match k with | .kIn => [] | .kNRev => List.replicate m false ++ rest | .kKRev => kStk | .kOut => []⟩
      (2 * m + 3) 0 S
      ⟨(false, false, false), fun k => match k with | .kIn => [] | .kNRev => rest | .kKRev => kStk | .kOut => []⟩ := by
  induction m with
  | zero =>
    let s0 : Store decΓ Decσ := ⟨(true, false, false), fun k => match k with | .kIn => [] | .kNRev => rest | .kKRev => kStk | .kOut => []⟩
    let s1 : Store decΓ Decσ := ⟨(false, false, false), fun k => match k with | .kIn => [] | .kNRev => rest | .kKRev => kStk | .kOut => []⟩
    have hact : decStripNAct.run s0 = s1 := by
      cases rest with
      | nil => exact (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> rfl⟩
      | cons b bs =>
        cases b
        · simp at hrest
        · exact (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> rfl⟩
    have r1 : RunsWithin DecK.kIn DecK.kOut (fun _ => decProg) (.act decStripNAct) s0 1 0 S s1 :=
      decAct hact (by rw [dec_ws]; simp [s0] at hS ⊢; omega) (by rw [dec_ws]; simp [s1] at hS ⊢; omega)
    have r2 : RunsWithin DecK.kIn DecK.kOut (fun _ => decProg) (.loop (fun v => v.1) (.act decStripNAct)) s1 1 0 S s1 :=
      (RunsWithin.loop_false (s := s1) (by rfl)).mono le_rfl le_rfl (by rw [dec_ws]; simp [s1] at hS ⊢; omega)
    simpa [s0, s1] using (RunsWithin.loop_true (by rfl) r1 r2).mono (by omega) le_rfl (max_le le_rfl le_rfl)
  | succ m ih =>
    let s0 : Store decΓ Decσ := ⟨(true, false, false), fun k => match k with | .kIn => [] | .kNRev => List.replicate (m + 1) false ++ rest | .kKRev => kStk | .kOut => []⟩
    let s1 : Store decΓ Decσ := ⟨(true, false, false), fun k => match k with | .kIn => [] | .kNRev => List.replicate m false ++ rest | .kKRev => kStk | .kOut => []⟩
    have r1 : RunsWithin DecK.kIn DecK.kOut (fun _ => decProg) (.act decStripNAct) s0 1 0 S s1 :=
      decAct ((Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [s0, List.replicate_succ]⟩)
        (by rw [dec_ws]; simp [s0] at hS ⊢; omega) (by rw [dec_ws]; simp [s1] at hS ⊢; omega)
    exact (RunsWithin.loop_true (by rfl) r1 (ih (by omega))).mono (by omega) le_rfl (max_le le_rfl le_rfl)

private lemma decStripK_spec (m : ℕ) (nStk rest : List Bool) (hrest : rest.head? ≠ some false) (S : ℕ)
    (hS : nStk.length + (m + rest.length) ≤ S) :
    RunsWithin DecK.kIn DecK.kOut (fun _ => decProg) (.loop (fun v => v.1) (.act decStripKAct))
      ⟨(true, false, false), fun k => match k with | .kIn => [] | .kNRev => nStk | .kKRev => List.replicate m false ++ rest | .kOut => []⟩
      (2 * m + 3) 0 S
      ⟨(false, false, false), fun k => match k with | .kIn => [] | .kNRev => nStk | .kKRev => rest | .kOut => []⟩ := by
  induction m with
  | zero =>
    let s0 : Store decΓ Decσ := ⟨(true, false, false), fun k => match k with | .kIn => [] | .kNRev => nStk | .kKRev => rest | .kOut => []⟩
    let s1 : Store decΓ Decσ := ⟨(false, false, false), fun k => match k with | .kIn => [] | .kNRev => nStk | .kKRev => rest | .kOut => []⟩
    have hact : decStripKAct.run s0 = s1 := by
      cases rest with
      | nil => exact (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> rfl⟩
      | cons b bs =>
        cases b
        · simp at hrest
        · exact (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> rfl⟩
    have r1 : RunsWithin DecK.kIn DecK.kOut (fun _ => decProg) (.act decStripKAct) s0 1 0 S s1 :=
      decAct hact (by rw [dec_ws]; simp [s0] at hS ⊢; omega) (by rw [dec_ws]; simp [s1] at hS ⊢; omega)
    have r2 : RunsWithin DecK.kIn DecK.kOut (fun _ => decProg) (.loop (fun v => v.1) (.act decStripKAct)) s1 1 0 S s1 :=
      (RunsWithin.loop_false (s := s1) (by rfl)).mono le_rfl le_rfl (by rw [dec_ws]; simp [s1] at hS ⊢; omega)
    simpa [s0, s1] using (RunsWithin.loop_true (by rfl) r1 r2).mono (by omega) le_rfl (max_le le_rfl le_rfl)
  | succ m ih =>
    let s0 : Store decΓ Decσ := ⟨(true, false, false), fun k => match k with | .kIn => [] | .kNRev => nStk | .kKRev => List.replicate (m + 1) false ++ rest | .kOut => []⟩
    let s1 : Store decΓ Decσ := ⟨(true, false, false), fun k => match k with | .kIn => [] | .kNRev => nStk | .kKRev => List.replicate m false ++ rest | .kOut => []⟩
    have r1 : RunsWithin DecK.kIn DecK.kOut (fun _ => decProg) (.act decStripKAct) s0 1 0 S s1 :=
      decAct ((Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [s0, List.replicate_succ]⟩)
        (by rw [dec_ws]; simp [s0] at hS ⊢; omega) (by rw [dec_ws]; simp [s1] at hS ⊢; omega)
    exact (RunsWithin.loop_true (by rfl) r1 (ih (by omega))).mono (by omega) le_rfl (max_le le_rfl le_rfl)

private lemma decEmitN_spec (nStk : List Bool) (b1 b2 : Bool) (kStk outStk : List Bool) (S : ℕ)
    (hS : nStk.length + kStk.length ≤ S) :
    RunsWithin DecK.kIn DecK.kOut (fun _ => decProg) (.loop (fun v => v.1) (.act decEmitNAct))
      ⟨(true, b1, b2), fun k => match k with | .kIn => [] | .kNRev => nStk | .kKRev => kStk | .kOut => outStk⟩
      (2 * nStk.length + 3) 0 S
      ⟨(false, false, false), fun k => match k with | .kIn => [] | .kNRev => [] | .kKRev => kStk | .kOut => nStk.reverse ++ outStk⟩ := by
  induction nStk generalizing b1 b2 outStk with
  | nil =>
    let s0 : Store decΓ Decσ := ⟨(true, b1, b2), fun k => match k with | .kIn => [] | .kNRev => [] | .kKRev => kStk | .kOut => outStk⟩
    let s1 : Store decΓ Decσ := ⟨(false, false, false), fun k => match k with | .kIn => [] | .kNRev => [] | .kKRev => kStk | .kOut => outStk⟩
    have r1 : RunsWithin DecK.kIn DecK.kOut (fun _ => decProg) (.act decEmitNAct) s0 1 0 S s1 :=
      decAct ((Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> rfl⟩)
        (by rw [dec_ws]; simp [s0] at hS ⊢; omega) (by rw [dec_ws]; simp [s1] at hS ⊢; omega)
    have r2 : RunsWithin DecK.kIn DecK.kOut (fun _ => decProg) (.loop (fun v => v.1) (.act decEmitNAct)) s1 1 0 S s1 :=
      (RunsWithin.loop_false (s := s1) (by rfl)).mono le_rfl le_rfl (by rw [dec_ws]; simp [s1] at hS ⊢; omega)
    exact (RunsWithin.loop_true (by rfl) r1 r2).mono (by omega) le_rfl (max_le le_rfl le_rfl)
  | cons b bs ih =>
    let s0 : Store decΓ Decσ := ⟨(true, b1, b2), fun k => match k with | .kIn => [] | .kNRev => b :: bs | .kKRev => kStk | .kOut => outStk⟩
    let s1 : Store decΓ Decσ := ⟨(true, b, false), fun k => match k with | .kIn => [] | .kNRev => bs | .kKRev => kStk | .kOut => b :: outStk⟩
    have r1 : RunsWithin DecK.kIn DecK.kOut (fun _ => decProg) (.act decEmitNAct) s0 1 0 S s1 :=
      decAct ((Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [s0]⟩)
        (by rw [dec_ws]; simp [s0] at hS ⊢; omega) (by rw [dec_ws]; simp [s1] at hS ⊢; omega)
    have hrec := ih b false (b :: outStk) (by simp at hS ⊢; omega)
    refine runsWithin_congr_end ((RunsWithin.loop_true (by rfl) r1 hrec).mono (by simp; omega) le_rfl (max_le le_rfl le_rfl)) ?_
    refine (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp⟩

private lemma decEmitK_spec (kStk : List Bool) (b1 b2 : Bool) (outStk : List Bool) (S : ℕ)
    (hS : kStk.length ≤ S) :
    RunsWithin DecK.kIn DecK.kOut (fun _ => decProg) (.loop (fun v => v.1) (.act decEmitKAct))
      ⟨(true, b1, b2), fun k => match k with | .kIn => [] | .kNRev => [] | .kKRev => kStk | .kOut => outStk⟩
      (2 * kStk.length + 3) 0 S
      ⟨(false, false, false), fun k => match k with | .kIn => [] | .kNRev => [] | .kKRev => [] | .kOut => doubleBits kStk.reverse ++ outStk⟩ := by
  induction kStk generalizing b1 b2 outStk with
  | nil =>
    let s0 : Store decΓ Decσ := ⟨(true, b1, b2), fun k => match k with | .kIn => [] | .kNRev => [] | .kKRev => [] | .kOut => outStk⟩
    let s1 : Store decΓ Decσ := ⟨(false, false, false), fun k => match k with | .kIn => [] | .kNRev => [] | .kKRev => [] | .kOut => outStk⟩
    have r1 : RunsWithin DecK.kIn DecK.kOut (fun _ => decProg) (.act decEmitKAct) s0 1 0 S s1 :=
      decAct ((Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> rfl⟩)
        (by rw [dec_ws]; simp [s0]) (by rw [dec_ws]; simp [s1])
    have r2 : RunsWithin DecK.kIn DecK.kOut (fun _ => decProg) (.loop (fun v => v.1) (.act decEmitKAct)) s1 1 0 S s1 :=
      (RunsWithin.loop_false (s := s1) (by rfl)).mono le_rfl le_rfl (by rw [dec_ws]; simp [s1])
    exact (RunsWithin.loop_true (by rfl) r1 r2).mono (by omega) le_rfl (max_le le_rfl le_rfl)
  | cons b bs ih =>
    let s0 : Store decΓ Decσ := ⟨(true, b1, b2), fun k => match k with | .kIn => [] | .kNRev => [] | .kKRev => b :: bs | .kOut => outStk⟩
    let s1 : Store decΓ Decσ := ⟨(true, b, false), fun k => match k with | .kIn => [] | .kNRev => [] | .kKRev => bs | .kOut => false :: b :: outStk⟩
    have r1 : RunsWithin DecK.kIn DecK.kOut (fun _ => decProg) (.act decEmitKAct) s0 1 0 S s1 :=
      decAct ((Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [s0]⟩)
        (by rw [dec_ws]; simp [s0] at hS ⊢; omega) (by rw [dec_ws]; simp [s1] at hS ⊢; omega)
    have hrec := ih b false (false :: b :: outStk) (by simp at hS ⊢; omega)
    refine runsWithin_congr_end ((RunsWithin.loop_true (by rfl) r1 hrec).mono (by simp; omega) le_rfl (max_le le_rfl le_rfl)) ?_
    refine (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by
      cases k <;> simp [doubleBits_append, doubleBits]⟩

/-- Compiled exact-width `APInput` decoder mapping `encodeAPInput x ↦ nat2Enc (x.k, x.N)` in
linear `O(x.M)` time and `O(x.M)` space. -/
noncomputable def tmDecodeAPInput :
    TM2Spec encodeAPInput nat2Enc (fun x : APInput => (x.k, x.N)) :=
  TM2Spec.of_stackProg
    (K := DecK) (Γ := decΓ) (σ := Decσ) (P := Unit)
    encodeAPInput nat2Enc (fun x : APInput => (x.k, x.N))
    .kIn .kOut (false, false, false)
    (Equiv.refl (Bool × Bool)) (Equiv.refl Bool)
    (fun _ => decProg) ()
    (fun _ => by simp [decProg, Prog.noPush, Action.noPush, decSetFlag, decUnzipAct, decStripNAct, decStripKAct, decEmitNAct, decPushSepAct, decEmitKAct])
    (fun _ => by simp [decProg, Prog.noPop, Action.noPop, decSetFlag, decUnzipAct, decStripNAct, decStripKAct, decEmitNAct, decPushSepAct, decEmitKAct])
    (fun x => 10 * x.M + 25) 0 (fun x => 2 * x.M)
    (fun x => by
      have hNlt : x.N < 2 ^ x.M := lt_two_pow_bitLen x.N
      have hklt : x.k < 2 ^ x.M := lt_trans x.hkN hNlt
      have hNne : x.N ≠ 0 := by have := x.hN; omega
      have hkne : x.k ≠ 0 := by have := x.hk1; omega
      have hNlen : (natEnc x.N).length ≤ x.M := natEnc_length_le_log2_add_one x.N
      have hklen : (natEnc x.k).length ≤ x.M := le_trans (natEnc_length_mono (le_of_lt x.hkN)) hNlen
      have hNfw : fixedWidthBits x.M x.N = natEnc x.N ++ List.replicate (x.M - (natEnc x.N).length) false :=
        fixedWidthBits_eq_natEnc_append_false hNlt
      have hkfw : fixedWidthBits x.M x.k = natEnc x.k ++ List.replicate (x.M - (natEnc x.k).length) false :=
        fixedWidthBits_eq_natEnc_append_false hklt
      have hmap1 : (encodeAPInput x).map Prod.fst = fixedWidthBits x.M x.N := by
        simp [encodeAPInput, fixedWidthBits, Function.comp_def]
      have hmap2 : (encodeAPInput x).map Prod.snd = fixedWidthBits x.M x.k := by
        simp [encodeAPInput, fixedWidthBits, Function.comp_def]
      have hlenIn : (encodeAPInput x).length = x.M := encodeAPInput_length x
      set mN := x.M - (natEnc x.N).length
      set mK := x.M - (natEnc x.k).length
      have hNrev : ((encodeAPInput x).map Prod.fst).reverse = List.replicate mN false ++ (natEnc x.N).reverse := by
        rw [hmap1, hNfw, List.reverse_append, List.reverse_replicate]
      have hkrev : ((encodeAPInput x).map Prod.snd).reverse = List.replicate mK false ++ (natEnc x.k).reverse := by
        rw [hmap2, hkfw, List.reverse_append, List.reverse_replicate]
      set S := 2 * x.M
      let u0 : Store decΓ Decσ := initStore DecK.kIn (false, false, false) ((encodeAPInput x).map (Equiv.refl (Bool × Bool)))
      let u1 : Store decΓ Decσ := ⟨(true, false, false), fun k => match k with | .kIn => encodeAPInput x | .kNRev => [] | .kKRev => [] | .kOut => []⟩
      let u2 : Store decΓ Decσ := ⟨(false, false, false), fun k => match k with
        | .kIn => [] | .kNRev => List.replicate mN false ++ (natEnc x.N).reverse
        | .kKRev => List.replicate mK false ++ (natEnc x.k).reverse | .kOut => []⟩
      let u3 : Store decΓ Decσ := ⟨(true, false, false), fun k => match k with
        | .kIn => [] | .kNRev => List.replicate mN false ++ (natEnc x.N).reverse
        | .kKRev => List.replicate mK false ++ (natEnc x.k).reverse | .kOut => []⟩
      let u4 : Store decΓ Decσ := ⟨(false, false, false), fun k => match k with
        | .kIn => [] | .kNRev => (natEnc x.N).reverse
        | .kKRev => List.replicate mK false ++ (natEnc x.k).reverse | .kOut => []⟩
      let u5 : Store decΓ Decσ := ⟨(true, false, false), fun k => match k with
        | .kIn => [] | .kNRev => (natEnc x.N).reverse
        | .kKRev => List.replicate mK false ++ (natEnc x.k).reverse | .kOut => []⟩
      let u6 : Store decΓ Decσ := ⟨(false, false, false), fun k => match k with
        | .kIn => [] | .kNRev => (natEnc x.N).reverse | .kKRev => (natEnc x.k).reverse | .kOut => []⟩
      let u7 : Store decΓ Decσ := ⟨(true, false, false), fun k => match k with
        | .kIn => [] | .kNRev => (natEnc x.N).reverse | .kKRev => (natEnc x.k).reverse | .kOut => []⟩
      let u8 : Store decΓ Decσ := ⟨(false, false, false), fun k => match k with
        | .kIn => [] | .kNRev => [] | .kKRev => (natEnc x.k).reverse | .kOut => natEnc x.N⟩
      let u9 : Store decΓ Decσ := ⟨(false, false, false), fun k => match k with
        | .kIn => [] | .kNRev => [] | .kKRev => (natEnc x.k).reverse | .kOut => [true, false] ++ natEnc x.N⟩
      let u10 : Store decΓ Decσ := ⟨(true, false, false), fun k => match k with
        | .kIn => [] | .kNRev => [] | .kKRev => (natEnc x.k).reverse | .kOut => [true, false] ++ natEnc x.N⟩
      let u11 : Store decΓ Decσ := haltStore DecK.kOut (false, false, false) ((nat2Enc (x.k, x.N)).map (Equiv.refl Bool))
      have r01 : RunsWithin DecK.kIn DecK.kOut (fun _ => decProg) (.act decSetFlag) u0 1 0 S u1 :=
        decAct ((Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [u0, initStore]⟩)
          (by rw [dec_ws]; simp [u0, initStore]) (by rw [dec_ws]; simp [u1])
      have r12 : RunsWithin DecK.kIn DecK.kOut (fun _ => decProg) (.loop (fun v => v.1) (.act decUnzipAct))
          u1 (2 * x.M + 3) 0 S u2 := by
        have h := decUnzip_spec (encodeAPInput x) false false [] [] S (by simp [hlenIn, S])
        rw [hlenIn] at h
        refine runsWithin_congr_end h ((Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by
          cases k <;> simp [hNrev, hkrev]⟩)
      have r23 : RunsWithin DecK.kIn DecK.kOut (fun _ => decProg) (.act decSetFlag) u2 1 0 S u3 :=
        decAct rfl (by rw [dec_ws]; simp [u2, S, mN, mK]; omega) (by rw [dec_ws]; simp [u3, S, mN, mK]; omega)
      have r34 : RunsWithin DecK.kIn DecK.kOut (fun _ => decProg) (.loop (fun v => v.1) (.act decStripNAct))
          u3 (2 * mN + 3) 0 S u4 :=
        decStripN_spec mN (natEnc x.N).reverse (List.replicate mK false ++ (natEnc x.k).reverse)
          (natEnc_reverse_head_ne_false hNne) S (by simp [S, mN, mK]; omega)
      have r45 : RunsWithin DecK.kIn DecK.kOut (fun _ => decProg) (.act decSetFlag) u4 1 0 S u5 :=
        decAct rfl (by rw [dec_ws]; simp [u4, S, mK]; omega) (by rw [dec_ws]; simp [u5, S, mK]; omega)
      have r56 : RunsWithin DecK.kIn DecK.kOut (fun _ => decProg) (.loop (fun v => v.1) (.act decStripKAct))
          u5 (2 * mK + 3) 0 S u6 :=
        decStripK_spec mK (natEnc x.N).reverse (natEnc x.k).reverse
          (natEnc_reverse_head_ne_false hkne) S (by simp [S, mK]; omega)
      have r67 : RunsWithin DecK.kIn DecK.kOut (fun _ => decProg) (.act decSetFlag) u6 1 0 S u7 :=
        decAct rfl (by rw [dec_ws]; simp [u6, S]; omega) (by rw [dec_ws]; simp [u7, S]; omega)
      have r78 : RunsWithin DecK.kIn DecK.kOut (fun _ => decProg) (.loop (fun v => v.1) (.act decEmitNAct))
          u7 (2 * (natEnc x.N).length + 3) 0 S u8 := by
        have h := decEmitN_spec (natEnc x.N).reverse false false (natEnc x.k).reverse [] S (by simp [S]; omega)
        simp only [List.length_reverse] at h
        refine runsWithin_congr_end h ((Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp⟩)
      have r89 : RunsWithin DecK.kIn DecK.kOut (fun _ => decProg) (.act decPushSepAct) u8 1 0 S u9 :=
        decAct ((Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [u8]⟩)
          (by rw [dec_ws]; simp [u8, S]; omega) (by rw [dec_ws]; simp [u9, S]; omega)
      have r910 : RunsWithin DecK.kIn DecK.kOut (fun _ => decProg) (.act decSetFlag) u9 1 0 S u10 :=
        decAct rfl (by rw [dec_ws]; simp [u9, S]; omega) (by rw [dec_ws]; simp [u10, S]; omega)
      have r1011 : RunsWithin DecK.kIn DecK.kOut (fun _ => decProg) (.loop (fun v => v.1) (.act decEmitKAct))
          u10 (2 * (natEnc x.k).length + 3) 0 S u11 := by
        have h := decEmitK_spec (natEnc x.k).reverse false false ([true, false] ++ natEnc x.N) S (by simp [S]; omega)
        simp only [List.length_reverse] at h
        refine runsWithin_congr_end h ((Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by
          cases k <;> simp [nat2Enc, pairBitEnc]⟩)
      exact (r01.seq (r12.seq (r23.seq (r34.seq (r45.seq (r56.seq (r67.seq (r78.seq (r89.seq (r910.seq r1011)))))))))).mono
        (by dsimp only [mN, mK]; omega) (by simp) (by simp))

lemma tmDecodeAPInput_cost (x : APInput) :
    tmDecodeAPInput.timeOf x ≤ 10 * x.M + 30 ∧
    tmDecodeAPInput.spaceOf x ≤ 6 * x.M + 5 := by
  have hNlen : (natEnc x.N).length ≤ x.M := natEnc_length_le_log2_add_one x.N
  have hklen : (natEnc x.k).length ≤ x.M := le_trans (natEnc_length_mono (le_of_lt x.hkN)) hNlen
  have hlenIn : (encodeAPInput x).length = x.M := encodeAPInput_length x
  have hlenOut : (nat2Enc (x.k, x.N)).length ≤ 3 * x.M + 2 := by
    rw [mb_nat2_len]; dsimp only; omega
  dsimp only [tmDecodeAPInput, TM2Spec.of_stackProg]
  rw [hlenIn]; omega

attribute [irreducible] tmDecodeAPInput

/-! ## Section 2: Paper Algorithm 1 Candidate Predicate (`tmAlg1Accepts`) -/

/-- Pure computable Boolean candidate predicate of Paper Algorithm 1:
accepts `2, 3`; rejects `≤ 1` and multiples of `2` or `3`; otherwise runs `millerBachAcceptsFn`. -/
def alg1AcceptsFn (n : ℕ) : Bool :=
  if decide (n = 2) || decide (n = 3) then true
  else if decide (n ≤ 3) || decide (n % 2 = 0) || decide (n % 3 = 0) then false
  else millerBachAcceptsFn n

theorem alg1AcceptsFn_iff (n : ℕ) :
    alg1AcceptsFn n = true ↔ alg1Accepts alg2H n := by
  unfold alg1AcceptsFn alg1Accepts
  by_cases h2 : n = 2
  · subst h2; simp
  by_cases h3 : n = 3
  · subst h3; simp
  by_cases hle : n ≤ 3
  · simp [h2, h3, hle]
  have hgt : 3 < n := by omega
  by_cases hm2 : n % 2 = 0
  · simp [h2, h3, hle, hm2, Nat.dvd_iff_mod_eq_zero]
  by_cases hm3 : n % 3 = 0
  · simp [h2, h3, hle, hm2, hm3, Nat.dvd_iff_mod_eq_zero]
  simp only [h2, h3, hle, hm2, hm3, decide_false, Bool.false_or,
    false_or, hgt, true_and, Nat.dvd_iff_mod_eq_zero, not_false_eq_true]
  exact millerBachAcceptsFn_iff hgt

theorem alg1AcceptsFn_iff_prime (oracle : DirichletGRHConsequences) (n : ℕ) :
    alg1AcceptsFn n = true ↔ n.Prime :=
  (alg1AcceptsFn_iff n).trans (alg1Accepts_iff_prime oracle alg2H_validHorizon n)

private noncomputable def a1Eq2 : TM2Spec natEnc boolBitEnc (fun n => decide (n = 2)) :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 2)) tmNatEq

private noncomputable def a1Eq3 : TM2Spec natEnc boolBitEnc (fun n => decide (n = 3)) :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 3)) tmNatEq

private noncomputable def a1Eq23 : TM2Spec natEnc boolBitEnc (fun n => decide (n = 2) || decide (n = 3)) :=
  (TM2Spec.cond a1Eq2 (TM2Spec.const natEnc boolBitEnc true) a1Eq3).weaken
    (fun n => by cases decide (n = 2) <;> rfl)
    (TM2Spec.cond a1Eq2 (TM2Spec.const natEnc boolBitEnc true) a1Eq3).timeOf
    (TM2Spec.cond a1Eq2 (TM2Spec.const natEnc boolBitEnc true) a1Eq3).spaceOf
    (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def a1Mod3Zero : TM2Spec natEnc boolBitEnc (fun n => decide (n % 3 = 0)) :=
  TM2Spec.comp (TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 3)) tmNatMod) mbIsZero

private noncomputable def a1RejSmall :
    TM2Spec natEnc boolBitEnc (fun n => decide (n ≤ 3) || decide (n % 2 = 0) || decide (n % 3 = 0)) :=
  let mLe3 := TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 3)) tmNatLe
  let mRaw := TM2Spec.cond mLe3 (TM2Spec.const natEnc boolBitEnc true)
    (TM2Spec.cond tmNatMod2 a1Mod3Zero (TM2Spec.const natEnc boolBitEnc true))
  mRaw.weaken (fun n => by
    change (if decide (n ≤ 3) then true else if decide (n % 2 = 1) then decide (n % 3 = 0) else true) = _
    by_cases h1 : n ≤ 3
    · simp [h1]
    · by_cases h2 : n % 2 = 0
      · simp [h1, h2]
      · have h2' : n % 2 = 1 := by omega
        simp [h1, h2'])
    mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

/-- Compiled Paper Algorithm 1 candidate primality predicate `tmAlg1Accepts mulSpec`. -/
noncomputable def tmAlg1Accepts
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec natEnc boolBitEnc alg1AcceptsFn :=
  let mRaw := TM2Spec.cond a1Eq23 (TM2Spec.const natEnc boolBitEnc true)
    (TM2Spec.cond a1RejSmall (TM2Spec.const natEnc boolBitEnc false) (tmMillerBach mulSpec))
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

theorem tmAlg1Accepts_uniform_nat_cost
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    {n Bmax : ℕ} (hB : Model.bitLen n ≤ Bmax) (hB1 : 1 ≤ Bmax) :
    (tmAlg1Accepts mulSpec).timeOf n ≤
      10 ^ 19 * (primeCount (2 * Bmax ^ 2) + 1) * (Bmax * mulSpecTimeMax mulSpec (Bmax + 2) + Bmax ^ 2) +
        2 * 10 ^ 26 * Bmax * ((primeCount (2 * Bmax) + 1) * (Bmax + 1) + Bmax) ∧
    (tmAlg1Accepts mulSpec).spaceOf n ≤
      10 ^ 3 * mulSpecSpaceMax mulSpec (Bmax + 2) + 2 * 10 ^ 10 * Bmax := by
  have hnL : (natEnc n).length ≤ Bmax := le_trans (natEnc_length_le_log2_add_one n) hB
  have h2l : (natEnc 2).length = 2 := by decide
  have h3l : (natEnc 3).length = 2 := by decide
  have hBsq : Bmax ≤ Bmax ^ 2 := by nlinarith only [hB1]
  have hEq2 : a1Eq2.timeOf n ≤ 1000 * Bmax ∧ a1Eq2.spaceOf n ≤ 300 * Bmax := by
    have hp := mb_pair_ts (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 2) n ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
    have hc := mb_comp_ts _ tmNatEq n hp ⟨tmNatEq_timeOf_le _, tmNatEq_spaceOf_le _⟩
    simp only [tm2Spec_id_timeOf, tm2Spec_id_spaceOf, tm2Spec_const_timeOf, tm2Spec_const_spaceOf,
      mb_nat2_len, h2l, boolBitEnc, List.length_singleton] at hp hc
    exact ⟨le_trans hc.1 (by omega), le_trans hc.2 (by omega)⟩
  have hEq3 : a1Eq3.timeOf n ≤ 1000 * Bmax ∧ a1Eq3.spaceOf n ≤ 300 * Bmax := by
    have hp := mb_pair_ts (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 3) n ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
    have hc := mb_comp_ts _ tmNatEq n hp ⟨tmNatEq_timeOf_le _, tmNatEq_spaceOf_le _⟩
    simp only [tm2Spec_id_timeOf, tm2Spec_id_spaceOf, tm2Spec_const_timeOf, tm2Spec_const_spaceOf,
      mb_nat2_len, h3l, boolBitEnc, List.length_singleton] at hp hc
    exact ⟨le_trans hc.1 (by omega), le_trans hc.2 (by omega)⟩
  have hEq23 : a1Eq23.timeOf n ≤ 5000 * Bmax ∧ a1Eq23.spaceOf n ≤ 1000 * Bmax := by
    have hbr : (if decide (n = 2) then (TM2Spec.const natEnc boolBitEnc true).timeOf n else a1Eq3.timeOf n) ≤ 1000 * Bmax ∧
        (if decide (n = 2) then (TM2Spec.const natEnc boolBitEnc true).spaceOf n else a1Eq3.spaceOf n) ≤ 300 * Bmax := by
      constructor <;> split_ifs
      · simp only [tm2Spec_const_timeOf]; omega
      · exact hEq3.1
      · simp only [tm2Spec_const_spaceOf, boolBitEnc, List.length_singleton]; omega
      · exact hEq3.2
    have hc := mb_cond_ts a1Eq2 (TM2Spec.const natEnc boolBitEnc true) a1Eq3 n hEq2 hbr
    simp only [boolBitEnc, List.length_singleton] at hc
    dsimp only [a1Eq23, TM2Spec.weaken]
    exact ⟨le_trans hc.1 (by omega), le_trans hc.2 (by omega)⟩
  have hMod3 : a1Mod3Zero.timeOf n ≤ 3 * 10 ^ 10 * Bmax ^ 2 ∧ a1Mod3Zero.spaceOf n ≤ 5 * 10 ^ 5 * Bmax := by
    have hp := mb_pair_ts (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 3) n ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
    have hmL : (natEnc (n % 3)).length ≤ Bmax := le_trans (natEnc_length_mono (Nat.mod_le n 3)) hnL
    have hm0 : tmNatMod.timeOf (n, 3) ≤ 6 * 10 ^ 9 * Bmax ^ 2 ∧ tmNatMod.spaceOf (n, 3) ≤ 2 * 10 ^ 5 * Bmax := by
      have ht := tmNatMod_timeOf_le (n, 3); have hs := tmNatMod_spaceOf_le (n, 3)
      dsimp only at ht hs; rw [h3l] at ht hs
      have hsq : ((natEnc n).length + 2 + 1) ^ 2 ≤ 16 * Bmax ^ 2 := by nlinarith only [hnL, hB1]
      exact ⟨le_trans ht (by nlinarith only [hsq, hBsq, hB1]), le_trans hs (by omega)⟩
    have hmd := mb_comp_ts _ tmNatMod n hp hm0
    have hiz := mb_comp_ts _ mbIsZero n hmd (mbIsZero_cost (n % 3))
    simp only [tm2Spec_id_timeOf, tm2Spec_id_spaceOf, tm2Spec_const_timeOf, tm2Spec_const_spaceOf,
      mb_nat2_len, h3l, boolBitEnc, List.length_singleton] at hp hmd hiz
    exact ⟨le_trans hiz.1 (by linarith only [hnL, hmL, hB1, hBsq]), le_trans hiz.2 (by omega)⟩
  have hRej : a1RejSmall.timeOf n ≤ 2 * 10 ^ 11 * Bmax ^ 2 ∧ a1RejSmall.spaceOf n ≤ 10 ^ 6 * Bmax := by
    have hLe3 : (TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 3)) tmNatLe).timeOf n ≤ 1000 * Bmax ∧
        (TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 3)) tmNatLe).spaceOf n ≤ 300 * Bmax := by
      have hp := mb_pair_ts (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 3) n ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
      have hc := mb_comp_ts _ tmNatLe n hp ⟨tmNatLe_timeOf_le _, tmNatLe_spaceOf_le _⟩
      simp only [tm2Spec_id_timeOf, tm2Spec_id_spaceOf, tm2Spec_const_timeOf, tm2Spec_const_spaceOf,
        mb_nat2_len, h3l, boolBitEnc, List.length_singleton] at hp hc
      exact ⟨le_trans hc.1 (by omega), le_trans hc.2 (by omega)⟩
    have hm2 : tmNatMod2.timeOf n ≤ 50 * Bmax ∧ tmNatMod2.spaceOf n ≤ 50 * Bmax :=
      ⟨le_trans (tmNatMod2_timeOf_le n) (by omega), le_trans (tmNatMod2_spaceOf_le n) (by omega)⟩
    have hInner := mb_cond_ts tmNatMod2 a1Mod3Zero (TM2Spec.const natEnc boolBitEnc true) n hm2
      (tB := 3 * 10 ^ 10 * Bmax ^ 2) (sB := 5 * 10 ^ 5 * Bmax)
      ⟨by split_ifs; exact hMod3.1; simp only [tm2Spec_const_timeOf]; linarith only [hnL, hB1, hBsq],
       by split_ifs; exact hMod3.2; simp only [tm2Spec_const_spaceOf, boolBitEnc, List.length_singleton]; omega⟩
    simp only [boolBitEnc, List.length_singleton] at hInner
    have hOuter := mb_cond_ts _ (TM2Spec.const natEnc boolBitEnc true) _ n hLe3
      (tB := 7 * 10 ^ 10 * Bmax ^ 2) (sB := 6 * 10 ^ 5 * Bmax)
      ⟨by split_ifs; simp only [tm2Spec_const_timeOf]; linarith only [hnL, hB1, hBsq]; linarith only [hInner.1, hnL, hB1, hBsq],
       by split_ifs; simp only [tm2Spec_const_spaceOf, boolBitEnc, List.length_singleton]; omega; omega⟩
    simp only [boolBitEnc, List.length_singleton] at hOuter
    dsimp only [a1RejSmall, TM2Spec.weaken]
    exact ⟨le_trans hOuter.1 (by linarith only [hnL, hB1, hBsq]), le_trans hOuter.2 (by omega)⟩
  have hMB := tmMillerBach_uniform_nat_cost mulSpec hB hB1
  set A1 := (primeCount (2 * Bmax ^ 2) + 1) * (Bmax * mulSpecTimeMax mulSpec (Bmax + 2) + Bmax ^ 2)
  set A2 := Bmax * ((primeCount (2 * Bmax) + 1) * (Bmax + 1) + Bmax)
  have hB2_A1 : Bmax ^ 2 ≤ A1 := le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hB_A2 : Bmax ≤ A2 := le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ hB1)
  have hInner := mb_cond_ts a1RejSmall (TM2Spec.const natEnc boolBitEnc false) (tmMillerBach mulSpec) n hRej
    (tB := 2 * 10 ^ 18 * A1 + 3 * 10 ^ 25 * A2)
    (sB := 10 ^ 3 * mulSpecSpaceMax mulSpec (Bmax + 2) + 10 ^ 10 * Bmax)
    ⟨by split_ifs
        · simp only [tm2Spec_const_timeOf]; linarith only [hnL, hB1, hBsq, hB2_A1]
        · have hr1 : 2 * 10 ^ 18 * (primeCount (2 * Bmax ^ 2) + 1) * (Bmax * mulSpecTimeMax mulSpec (Bmax + 2) + Bmax ^ 2) =
              2 * 10 ^ 18 * A1 := by dsimp only [A1]; ring
          have hr2 : 3 * 10 ^ 25 * Bmax * ((primeCount (2 * Bmax) + 1) * (Bmax + 1) + Bmax) =
              3 * 10 ^ 25 * A2 := by dsimp only [A2]; ring
          linarith only [hMB.1, hr1, hr2],
     by split_ifs
        · simp only [tm2Spec_const_spaceOf, boolBitEnc, List.length_singleton]
          have hnnS := Nat.zero_le (mulSpecSpaceMax mulSpec (Bmax + 2)); linarith only [hnL, hB1, hnnS]
        · exact hMB.2⟩
  simp only [boolBitEnc, List.length_singleton] at hInner
  have hOuter := mb_cond_ts a1Eq23 (TM2Spec.const natEnc boolBitEnc true) _ n hEq23
    (tB := 5 * 10 ^ 18 * A1 + 7 * 10 ^ 25 * A2)
    (sB := 10 ^ 3 * mulSpecSpaceMax mulSpec (Bmax + 2) + 11 * 10 ^ 9 * Bmax)
    ⟨by split_ifs
        · simp only [tm2Spec_const_timeOf]; linarith only [hnL, hB1, hBsq, hB2_A1]
        · linarith only [hInner.1, hnL, hB1, hBsq, hB2_A1, hB_A2],
     by split_ifs
        · simp only [tm2Spec_const_spaceOf, boolBitEnc, List.length_singleton]
          have hnnS := Nat.zero_le (mulSpecSpaceMax mulSpec (Bmax + 2)); linarith only [hnL, hB1, hnnS]
        · have hnnS := Nat.zero_le (mulSpecSpaceMax mulSpec (Bmax + 2)); linarith only [hInner.2, hnL, hB1, hnnS]⟩
  simp only [boolBitEnc, List.length_singleton] at hOuter
  dsimp only [tmAlg1Accepts, TM2Spec.weaken]
  have hr1 : 10 ^ 19 * (primeCount (2 * Bmax ^ 2) + 1) * (Bmax * mulSpecTimeMax mulSpec (Bmax + 2) + Bmax ^ 2) =
      10 ^ 19 * A1 := by dsimp only [A1]; ring
  have hr2 : 2 * 10 ^ 26 * Bmax * ((primeCount (2 * Bmax) + 1) * (Bmax + 1) + Bmax) =
      2 * 10 ^ 26 * A2 := by dsimp only [A2]; ring
  have hnnS := Nat.zero_le (mulSpecSpaceMax mulSpec (Bmax + 2))
  exact ⟨by linarith only [hOuter.1, hnL, hB1, hBsq, hB2_A1, hB_A2, hr1, hr2],
         by linarith only [hOuter.2, hnL, hB1, hnnS]⟩

attribute [irreducible] tmAlg1Accepts

/-! ## Section 3: Unconditional Sequential Scan Loop (`tmScanLoop`) -/

/-- Scan state `(n, N)` carrying a witness that the progression `n + t * N` eventually hits an
accepting candidate. The compiled machine does not depend on this proof witness. -/
abbrev ValidScanState : Type :=
  {p : ℕ × ℕ // ∃ t : ℕ, alg1AcceptsFn (p.1 + t * p.2) = true}

/-- Encoding of `ValidScanState` as `nat2Enc (n, N)`. -/
def validScanEnc (p : ValidScanState) : List Bool := nat2Enc p.1

/-- First accepting candidate along `p.1.1 + t * p.1.2`. -/
noncomputable def scanFinal (p : ValidScanState) : ℕ :=
  p.1.1 + Nat.find p.2 * p.1.2

/-- Raw scan step on `(n, N)`: accept `n` if `alg1AcceptsFn n`, else advance to `(n + N, N)`. -/
def scanStepRawFn (p : ℕ × ℕ) : (ℕ × ℕ) ⊕ ℕ :=
  if alg1AcceptsFn p.1 then .inr p.1 else .inl (p.1 + p.2, p.2)

/-- Lifted scan step on `ValidScanState`. -/
def scanStepValidFn (p : ValidScanState) : ValidScanState ⊕ ℕ :=
  if h : alg1AcceptsFn p.1.1 = true then .inr p.1.1
  else .inl ⟨(p.1.1 + p.1.2, p.1.2), by
    rcases p.2 with ⟨t, ht⟩
    cases t with
    | zero => simp only [zero_mul, add_zero] at ht; exact absurd ht h
    | succ t' =>
      refine ⟨t', ?_⟩
      have heq : p.1.1 + p.1.2 + t' * p.1.2 = p.1.1 + (t' + 1) * p.1.2 := by ring
      rwa [heq]⟩

/-- Uniform per-iteration time bound for Paper Algorithm 1's scan loop at bit-width `Bmax`. -/
noncomputable def scanPerStepT (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) (Bmax : ℕ) : ℕ :=
  10 ^ 20 * (primeCount (2 * Bmax ^ 2) + 1) * (Bmax * mulSpecTimeMax mulSpec (Bmax + 2) + Bmax ^ 2) +
    3 * 10 ^ 27 * Bmax * ((primeCount (2 * Bmax) + 1) * (Bmax + 1) + Bmax)

/-- Uniform per-iteration space bound for Paper Algorithm 1's scan loop at bit-width `Bmax`. -/
noncomputable def scanPerStepS (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) (Bmax : ℕ) : ℕ :=
  10 ^ 3 * mulSpecSpaceMax mulSpec (Bmax + 2) + 4 * 10 ^ 10 * Bmax

lemma scanPerStepT_mono
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) {a b : ℕ} (h : a ≤ b) :
    scanPerStepT mulSpec a ≤ scanPerStepT mulSpec b := by
  unfold scanPerStepT
  have hpc1 : primeCount (2 * a ^ 2) ≤ primeCount (2 * b ^ 2) :=
    Finset.card_le_card fun q hq => by
      simp only [Finset.mem_filter, Finset.mem_Icc] at hq ⊢
      exact ⟨⟨hq.1.1, le_trans hq.1.2 (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h 2))⟩, hq.2⟩
  have hpc2 : primeCount (2 * a) ≤ primeCount (2 * b) :=
    Finset.card_le_card fun q hq => by
      simp only [Finset.mem_filter, Finset.mem_Icc] at hq ⊢
      exact ⟨⟨hq.1.1, le_trans hq.1.2 (by omega)⟩, hq.2⟩
  have hm := mulSpecTimeMax_mono mulSpec (show a + 2 ≤ b + 2 by omega)
  have ht1 : 10 ^ 20 * (primeCount (2 * a ^ 2) + 1) * (a * mulSpecTimeMax mulSpec (a + 2) + a ^ 2) ≤
      10 ^ 20 * (primeCount (2 * b ^ 2) + 1) * (b * mulSpecTimeMax mulSpec (b + 2) + b ^ 2) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.add_le_add_right hpc1 1))
      (Nat.add_le_add (Nat.mul_le_mul h hm) (Nat.pow_le_pow_left h 2))
  have ht2 : 3 * 10 ^ 27 * a * ((primeCount (2 * a) + 1) * (a + 1) + a) ≤
      3 * 10 ^ 27 * b * ((primeCount (2 * b) + 1) * (b + 1) + b) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ h)
      (Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add_right hpc2 1) (by omega)) h)
  exact Nat.add_le_add ht1 ht2

lemma scanPerStepS_mono
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) {a b : ℕ} (h : a ≤ b) :
    scanPerStepS mulSpec a ≤ scanPerStepS mulSpec b := by
  unfold scanPerStepS
  have hm := mulSpecSpaceMax_mono mulSpec (show a + 2 ≤ b + 2 by omega)
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hm) (Nat.mul_le_mul_left _ h)

private noncomputable def tmScanStepRaw
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec nat2Enc (sumBitEnc nat2Enc natEnc) scanStepRawFn :=
  let mTest := TM2Spec.comp (TM2Spec.fst natEnc natEnc) (tmAlg1Accepts mulSpec)
  let mDone := TM2Spec.comp (TM2Spec.fst natEnc natEnc) (tmInr nat2Enc natEnc)
  let mNext := TM2Spec.comp (TM2Spec.pair tmNatAdd (TM2Spec.snd natEnc natEnc)) (tmInl nat2Enc natEnc)
  let mRaw := TM2Spec.cond mTest mDone mNext
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmScanStepRaw_cost
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    {p : ℕ × ℕ} {Bmax : ℕ} (h1 : Model.bitLen p.1 ≤ Bmax) (h2 : Model.bitLen p.2 ≤ Bmax) (hB1 : 1 ≤ Bmax) :
    (tmScanStepRaw mulSpec).timeOf p ≤
      45 * 10 ^ 18 * (primeCount (2 * Bmax ^ 2) + 1) * (Bmax * mulSpecTimeMax mulSpec (Bmax + 2) + Bmax ^ 2) +
        10 ^ 27 * Bmax * ((primeCount (2 * Bmax) + 1) * (Bmax + 1) + Bmax) ∧
    (tmScanStepRaw mulSpec).spaceOf p ≤
      10 ^ 3 * mulSpecSpaceMax mulSpec (Bmax + 2) + 3 * 10 ^ 10 * Bmax := by
  have hp1L : (natEnc p.1).length ≤ Bmax := le_trans (natEnc_length_le_log2_add_one p.1) h1
  have hp2L : (natEnc p.2).length ≤ Bmax := le_trans (natEnc_length_le_log2_add_one p.2) h2
  have haddL : (natEnc (p.1 + p.2)).length ≤ Bmax + 1 :=
    le_trans (natEnc_length_add_le p.1 p.2) (by omega)
  have hTest := mb_comp_ts (TM2Spec.fst natEnc natEnc) (tmAlg1Accepts mulSpec) p ⟨le_rfl, le_rfl⟩
    (tmAlg1Accepts_uniform_nat_cost mulSpec h1 hB1)
  have hDone := mb_comp_ts (TM2Spec.fst natEnc natEnc) (tmInr nat2Enc natEnc) p ⟨le_rfl, le_rfl⟩
    ⟨tmInr_timeOf_le _ _ _, tmInr_spaceOf_le _ _ _⟩
  have hNext := mb_comp_ts (TM2Spec.pair tmNatAdd (TM2Spec.snd natEnc natEnc)) (tmInl nat2Enc natEnc) p
    (mb_pair_ts tmNatAdd (TM2Spec.snd natEnc natEnc) p ⟨tmNatAdd_timeOf_le _, tmNatAdd_spaceOf_le _⟩ ⟨le_rfl, le_rfl⟩)
    ⟨tmInl_timeOf_le _ _ _, tmInl_spaceOf_le _ _ _⟩
  simp only [tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf, tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf,
    pairBitEnc_length, boolBitEnc, sumBitEnc, List.length_cons, List.length_nil] at hTest hDone hNext
  set A1 := (primeCount (2 * Bmax ^ 2) + 1) * (Bmax * mulSpecTimeMax mulSpec (Bmax + 2) + Bmax ^ 2)
  set A2 := Bmax * ((primeCount (2 * Bmax) + 1) * (Bmax + 1) + Bmax)
  have hBsq : Bmax ≤ Bmax ^ 2 := by nlinarith only [hB1]
  have hB2_A1 : Bmax ^ 2 ≤ A1 := le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hB_A2 : Bmax ≤ A2 := le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ hB1)
  have hTest' : (TM2Spec.comp (TM2Spec.fst natEnc natEnc) (tmAlg1Accepts mulSpec)).timeOf p ≤
      21 * 10 ^ 18 * A1 + 45 * 10 ^ 25 * A2 ∧
      (TM2Spec.comp (TM2Spec.fst natEnc natEnc) (tmAlg1Accepts mulSpec)).spaceOf p ≤
      10 ^ 3 * mulSpecSpaceMax mulSpec (Bmax + 2) + 21 * 10 ^ 9 * Bmax := by
    have hr1 : 10 ^ 19 * (primeCount (2 * Bmax ^ 2) + 1) * (Bmax * mulSpecTimeMax mulSpec (Bmax + 2) + Bmax ^ 2) =
        10 ^ 19 * A1 := by dsimp only [A1]; ring
    have hr2 : 2 * 10 ^ 26 * Bmax * ((primeCount (2 * Bmax) + 1) * (Bmax + 1) + Bmax) =
        2 * 10 ^ 26 * A2 := by dsimp only [A2]; ring
    have hnnS := Nat.zero_le (mulSpecSpaceMax mulSpec (Bmax + 2))
    exact ⟨by linarith only [hTest.1, hp1L, hp2L, hB1, hBsq, hB2_A1, hB_A2, hr1, hr2],
           by linarith only [hTest.2, hp1L, hp2L, hB1, hnnS]⟩
  have hBr : (if alg1AcceptsFn p.1 then (TM2Spec.comp (TM2Spec.fst natEnc natEnc) (tmInr nat2Enc natEnc)).timeOf p
      else (TM2Spec.comp (TM2Spec.pair tmNatAdd (TM2Spec.snd natEnc natEnc)) (tmInl nat2Enc natEnc)).timeOf p) ≤ 2000 * Bmax ∧
      (if alg1AcceptsFn p.1 then (TM2Spec.comp (TM2Spec.fst natEnc natEnc) (tmInr nat2Enc natEnc)).spaceOf p
      else (TM2Spec.comp (TM2Spec.pair tmNatAdd (TM2Spec.snd natEnc natEnc)) (tmInl nat2Enc natEnc)).spaceOf p) ≤ 500 * Bmax := by
    constructor <;> split_ifs
    · exact le_trans hDone.1 (by omega)
    · exact le_trans hNext.1 (by omega)
    · exact le_trans hDone.2 (by omega)
    · exact le_trans hNext.2 (by omega)
  have hCond := mb_cond_ts (TM2Spec.comp (TM2Spec.fst natEnc natEnc) (tmAlg1Accepts mulSpec))
    (TM2Spec.comp (TM2Spec.fst natEnc natEnc) (tmInr nat2Enc natEnc))
    (TM2Spec.comp (TM2Spec.pair tmNatAdd (TM2Spec.snd natEnc natEnc)) (tmInl nat2Enc natEnc))
    p hTest' hBr
  have hOutL : (sumBitEnc nat2Enc natEnc (if alg1AcceptsFn p.1 then .inr p.1 else .inl (p.1 + p.2, p.2))).length ≤ 10 * Bmax := by
    split_ifs <;> simp only [sumBitEnc, List.length_cons, mb_nat2_len] <;> omega
  dsimp only [tmScanStepRaw, TM2Spec.weaken]
  have hr1 : 45 * 10 ^ 18 * (primeCount (2 * Bmax ^ 2) + 1) * (Bmax * mulSpecTimeMax mulSpec (Bmax + 2) + Bmax ^ 2) =
      45 * 10 ^ 18 * A1 := by dsimp only [A1]; ring
  have hr2 : 10 ^ 27 * Bmax * ((primeCount (2 * Bmax) + 1) * (Bmax + 1) + Bmax) =
      10 ^ 27 * A2 := by dsimp only [A2]; ring
  have hnnS := Nat.zero_le (mulSpecSpaceMax mulSpec (Bmax + 2))
  have h2L : (nat2Enc p).length ≤ 6 * Bmax := by rw [mb_nat2_len]; omega
  exact ⟨by linarith only [hCond.1, h2L, hOutL, hB1, hBsq, hB2_A1, hB_A2, hr1, hr2],
         by linarith only [hCond.2, h2L, hOutL, hB1, hnnS]⟩

attribute [irreducible] tmScanStepRaw

private noncomputable def tmScanStepValid
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec validScanEnc (sumBitEnc validScanEnc natEnc) scanStepValidFn where
  tm := (tmScanStepRaw mulSpec).tm
  inputAlphabet := (tmScanStepRaw mulSpec).inputAlphabet
  outputAlphabet := (tmScanStepRaw mulSpec).outputAlphabet
  timeOf p := (tmScanStepRaw mulSpec).timeOf p.1
  spaceOf p := (tmScanStepRaw mulSpec).spaceOf p.1
  runs p := by
    have hr := (tmScanStepRaw mulSpec).runs p.1
    have heq : sumBitEnc validScanEnc natEnc (scanStepValidFn p) =
        sumBitEnc nat2Enc natEnc (scanStepRawFn p.1) := by
      unfold scanStepValidFn scanStepRawFn
      by_cases h : alg1AcceptsFn p.1.1 = true
      · simp [h, sumBitEnc]
      · simp [h, sumBitEnc, validScanEnc]
    rwa [heq]

/-- Unconditional compiled sequential scan loop `tmScanLoop mulSpec : ValidScanState ↦ scanFinal`. -/
noncomputable def tmScanLoop
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec validScanEnc natEnc scanFinal :=
  tmLoopBounded scanFinal (tmScanStepValid mulSpec)
    (fun a => (Nat.find a.2 + 1) * scanPerStepT mulSpec (max (Model.bitLen (scanFinal a)) (Model.bitLen a.1.2)))
    (fun a => scanPerStepS mulSpec (max (Model.bitLen (scanFinal a)) (Model.bitLen a.1.2)))
    (fun a => by
      set Bmax := max (Model.bitLen (scanFinal a)) (Model.bitLen a.1.2)
      have hB1 : 1 ≤ Bmax := le_trans (bitLen_pos (scanFinal a)) (le_max_left _ _)
      refine loopTrace_of_measure
        (I := fun y => y.1.2 = a.1.2 ∧ y.1.1 ≤ scanFinal a ∧ scanFinal y = scanFinal a)
        (Φ := fun y => Nat.find y.2)
        scanFinal (scanPerStepT mulSpec Bmax) (scanPerStepS mulSpec Bmax) ?_ a
        ⟨rfl, Nat.le_add_right _ _, rfl⟩
      intro y ⟨hyN, hyLe, hyFin⟩
      have hB1y : Model.bitLen y.1.1 ≤ Bmax := le_trans (bitLen_mono hyLe) (le_max_left _ _)
      have hB2y : Model.bitLen y.1.2 ≤ Bmax := by rw [hyN]; exact le_max_right _ _
      have hraw := tmScanStepRaw_cost mulSpec hB1y hB2y hB1
      have hy1L : (natEnc y.1.1).length ≤ Bmax := le_trans (natEnc_length_le_log2_add_one _) hB1y
      have hy2L : (natEnc y.1.2).length ≤ Bmax := le_trans (natEnc_length_le_log2_add_one _) hB2y
      have hyL : (validScanEnc y).length ≤ 6 * Bmax := by unfold validScanEnc; rw [mb_nat2_len]; omega
      set A1 := (primeCount (2 * Bmax ^ 2) + 1) * (Bmax * mulSpecTimeMax mulSpec (Bmax + 2) + Bmax ^ 2)
      set A2 := Bmax * ((primeCount (2 * Bmax) + 1) * (Bmax + 1) + Bmax)
      have hBsq : Bmax ≤ Bmax ^ 2 := by nlinarith only [hB1]
      have hB2_A1 : Bmax ^ 2 ≤ A1 := le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      have hB_A2 : Bmax ≤ A2 := le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ hB1)
      have hOutBound : Sum.elim (fun y' => (validScanEnc y').length) (fun o => (natEnc o).length) (scanStepValidFn y) ≤ 10 * Bmax := by
        unfold scanStepValidFn
        split_ifs
        · simp only [Sum.elim_inr]; omega
        · simp only [Sum.elim_inl]; unfold validScanEnc; rw [mb_nat2_len]; dsimp only
          have haddL : (natEnc (y.1.1 + y.1.2)).length ≤ Bmax + 1 :=
            le_trans (natEnc_length_add_le _ _) (by omega)
          omega
      refine ⟨?_, ?_, ?_⟩
      · have hTraw : (tmScanStepValid mulSpec).timeOf y = (tmScanStepRaw mulSpec).timeOf y.1 := rfl
        rw [hTraw]; unfold scanPerStepT
        have hr1 : 45 * 10 ^ 18 * (primeCount (2 * Bmax ^ 2) + 1) * (Bmax * mulSpecTimeMax mulSpec (Bmax + 2) + Bmax ^ 2) =
            45 * 10 ^ 18 * A1 := by dsimp only [A1]; ring
        have hr2 : 10 ^ 27 * Bmax * ((primeCount (2 * Bmax) + 1) * (Bmax + 1) + Bmax) =
            10 ^ 27 * A2 := by dsimp only [A2]; ring
        have hr3 : 10 ^ 20 * (primeCount (2 * Bmax ^ 2) + 1) * (Bmax * mulSpecTimeMax mulSpec (Bmax + 2) + Bmax ^ 2) =
            10 ^ 20 * A1 := by dsimp only [A1]; ring
        have hr4 : 3 * 10 ^ 27 * Bmax * ((primeCount (2 * Bmax) + 1) * (Bmax + 1) + Bmax) =
            3 * 10 ^ 27 * A2 := by dsimp only [A2]; ring
        cases hs : scanStepValidFn y <;>
          (rw [hs] at hOutBound; dsimp only [Sum.elim] at hOutBound;
           linarith only [hraw.1, hyL, hOutBound, hB1, hBsq, hB2_A1, hB_A2, hr1, hr2, hr3, hr4])
      · have hSraw : (tmScanStepValid mulSpec).spaceOf y = (tmScanStepRaw mulSpec).spaceOf y.1 := rfl
        rw [hSraw]; unfold scanPerStepS
        have hnnS := Nat.zero_le (mulSpecSpaceMax mulSpec (Bmax + 2))
        cases hs : scanStepValidFn y <;>
          (rw [hs] at hOutBound; dsimp only [Sum.elim] at hOutBound;
           exact max_le (by linarith only [hraw.2, hB1, hnnS])
             (max_le (by linarith only [hyL, hB1, hnnS]) (by linarith only [hOutBound, hB1, hnnS])))
      · unfold scanStepValidFn
        split_ifs with hacc
        · have hf0 : Nat.find y.2 = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' y.2 (by simpa using hacc))
          unfold scanFinal; rw [hf0, zero_mul, add_zero]
        · set y' : ValidScanState := ⟨(y.1.1 + y.1.2, y.1.2), by
            rcases y.2 with ⟨t, ht⟩
            cases t with
            | zero => simp only [zero_mul, add_zero] at ht; exact absurd ht hacc
            | succ t' =>
              refine ⟨t', ?_⟩
              have heq : y.1.1 + y.1.2 + t' * y.1.2 = y.1.1 + (t' + 1) * y.1.2 := by ring
              rwa [heq]⟩
          have hf_pos : 0 < Nat.find y.2 := by
            by_contra h0
            have hspec := Nat.find_spec y.2
            have hz : Nat.find y.2 = 0 := by omega
            rw [hz, zero_mul, add_zero] at hspec
            exact hacc hspec
          have hf_eq : Nat.find y'.2 + 1 = Nat.find y.2 := by
            apply le_antisymm
            · have h1 : Nat.find y'.2 ≤ Nat.find y.2 - 1 := by
                apply Nat.find_min'
                have hspec := Nat.find_spec y.2
                have heq : y.1.1 + y.1.2 + (Nat.find y.2 - 1) * y.1.2 = y.1.1 + Nat.find y.2 * y.1.2 := by
                  cases h : Nat.find y.2 with
                  | zero => omega
                  | succ k => simp only [Nat.add_sub_cancel]; ring
                simpa [y', heq] using hspec
              omega
            · have h2 : Nat.find y.2 ≤ Nat.find y'.2 + 1 := by
                apply Nat.find_min'
                have hspec := Nat.find_spec y'.2
                have heq : y.1.1 + (Nat.find y'.2 + 1) * y.1.2 = y.1.1 + y.1.2 + Nat.find y'.2 * y.1.2 := by ring
                simpa [y', heq] using hspec
              exact h2
          have hfin_eq : scanFinal y' = scanFinal y := by
            unfold scanFinal
            have heq : y'.1.1 + Nat.find y'.2 * y'.1.2 = y.1.1 + (Nat.find y'.2 + 1) * y.1.2 := by
              dsimp only [y']; ring
            rw [heq, hf_eq]
          refine ⟨⟨hyN, ?_, hfin_eq.trans hyFin⟩, hfin_eq, by omega⟩
          calc y'.1.1 ≤ scanFinal y' := Nat.le_add_right _ _
            _ = scanFinal a := hfin_eq.trans hyFin)

lemma tmScanLoop_cost
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) (p : ValidScanState) :
    let Bmax := max (Model.bitLen (scanFinal p)) (Model.bitLen p.1.2)
    (tmScanLoop mulSpec).timeOf p ≤ (Nat.find p.2 + 1) * scanPerStepT mulSpec Bmax + 50 * Bmax ∧
    (tmScanLoop mulSpec).spaceOf p ≤ scanPerStepS mulSpec Bmax + 10 * Bmax := by
  intro Bmax
  have hB1 : 1 ≤ Bmax := le_trans (bitLen_pos (scanFinal p)) (le_max_left _ _)
  have hp1L : (natEnc p.1.1).length ≤ Bmax :=
    le_trans (natEnc_length_le_log2_add_one _) (le_trans (bitLen_mono (Nat.le_add_right _ _)) (le_max_left _ _))
  have hp2L : (natEnc p.1.2).length ≤ Bmax :=
    le_trans (natEnc_length_le_log2_add_one _) (le_max_right _ _)
  have hfinL : (natEnc (scanFinal p)).length ≤ Bmax :=
    le_trans (natEnc_length_le_log2_add_one _) (le_max_left _ _)
  have hpL : (validScanEnc p).length ≤ 6 * Bmax := by unfold validScanEnc; rw [mb_nat2_len]; omega
  dsimp only [tmScanLoop]
  rw [tmLoopBounded_timeOf, tmLoopBounded_spaceOf]
  have hnnS : 0 ≤ mulSpecSpaceMax mulSpec (Bmax + 2) := Nat.zero_le _
  have hmax : max (scanPerStepS mulSpec Bmax) (max (validScanEnc p).length (natEnc (scanFinal p)).length) ≤
      scanPerStepS mulSpec Bmax := by
    refine max_le le_rfl (max_le ?_ ?_) <;> (unfold scanPerStepS; linarith only [hpL, hfinL, hB1, hnnS])
  exact ⟨by dsimp only [Bmax] at hpL hfinL hB1 ⊢; omega,
         by dsimp only [Bmax] at hpL hfinL hB1 hmax ⊢; linarith only [hmax, hpL, hfinL, hB1]⟩

attribute [irreducible] tmScanLoop


end PrimeDirichletTM2.TM2.GRHSearch
