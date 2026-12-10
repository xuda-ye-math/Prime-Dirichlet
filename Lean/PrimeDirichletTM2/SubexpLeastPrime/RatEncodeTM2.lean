import PrimeDirichletTM2.SubexpLeastPrime.SigmaBoxBridge
import PrimeDirichletTM2.ArithSubroutines.GcdAndModInv

/-!
# Canonical `ratEnc` Encoder, Rational Reduction, Small `{2,3}` Count, and Full `S_1` (`RatEncodeTM2`)

Builds four reusable, irreducible `TM2Spec`/`PTM2` components for Stage B1 (`PiJEvalMachine`):

1. `tmEncodeRatEnc : TM2Spec rawRatEnc optRatEnc _root_.id`: 1-pass linear-time/space `StackProg`
   converting `pairBitEnc intBitEnc natEnc (num, den)` into `(intBitEnc num).map some ++ [none] ++ (natEnc den).map some`,
   which equals `Model.ratEnc q` when `(num, den) = (q.num, q.den)`.
2. `reduceRawRat` & `ptmReduceRawRat`: canonical GCD reduction `(z, d) ↦ (q.num, q.den)` for `d > 0`
   via `tmEuclidGcd`, with exactness theorem `reduceRawRat_eq_rat_num_den`.
3. `ptmIntRoot` & `ptmSmall23Count : PTM2 piJInEnc natEnc small23Count`.
4. `s1AllMachine_exists`: handles **all** `q : PiJInput` (both `q.N = 1` via direct `intRoot` branch
   and `q.N ≥ 2` via `s1EvalMachine_exists`).
-/

open Turing Computability StateTransition
open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory
open PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.StackProg PrimeDirichletTM2.TM2.TapeSubroutines
open PrimeDirichletTM2.TM2.BTNEngine PrimeDirichletTM2.TM2.ArithSubroutines

namespace PrimeDirichletTM2.TM2.SubexpLeastPrime

set_option Elab.async false

/-! ## Section 1: 1-Pass Linear-Time `StackProg` Encoder `tmEncodeRatEnc` -/

/-- `Option Bool` wire format of a raw `(num, den) : ℤ × ℕ` pair, matching `Model.ratEnc q`
when `p = (q.num, q.den)`. -/
def optRatEnc (p : RawRat) : List (Option Bool) :=
  (intBitEnc p.1).map some ++ [none] ++ (natEnc p.2).map some

lemma optRatEnc_eq_ratEnc (q : ℚ) : optRatEnc (q.num, q.den) = Model.ratEnc q := rfl

lemma optRatEnc_length_le_rawRatEnc (p : RawRat) :
    (optRatEnc p).length ≤ (rawRatEnc p).length := by
  simp only [optRatEnc, rawRatEnc, pairBitEnc_length, List.length_append, List.length_map,
    List.length_singleton]
  omega

private inductive RatEncK | kIn | kTmp | kOut deriving DecidableEq
private instance : Fintype RatEncK where
  elems := {.kIn, .kTmp, .kOut}
  complete x := by cases x <;> simp

@[reducible] private def ratEncΓ : RatEncK → Type
  | .kIn => Bool
  | .kTmp => Option Bool
  | .kOut => Option Bool

private abbrev RatEncσ := Bool × Bool × Option Bool × Option (Option Bool)

private def ratEncSlTmp : Slot RatEncσ (Option Bool) where
  get s := s.2.2.2
  set s o := (s.1, s.2.1, s.2.2.1, o)
  get_set _ _ := rfl
  set_set _ _ _ := rfl

private lemma ratEnc_ws (s : Store ratEncΓ RatEncσ) :
    storeWorkSpace RatEncK.kIn RatEncK.kOut s = (s.stk .kTmp).length := by
  unfold storeWorkSpace
  have hf : Finset.univ.filter (fun k : RatEncK => k ≠ RatEncK.kIn ∧ k ≠ RatEncK.kOut) = {.kTmp} := by
    ext k; cases k <;> simp
  rw [hf, Finset.sum_singleton]

private def ratEncEmit : Bool → List Bool → List (Option Bool)
  | _, [] => []
  | false, [_] => []
  | false, b1 :: b2 :: rs =>
      if b1 then none :: ratEncEmit true rs else some b2 :: ratEncEmit false rs
  | true, b :: rs => some b :: ratEncEmit true rs

private lemma ratEncEmit_false_doubleBits (u rest : List Bool) :
    ratEncEmit false (doubleBits u ++ rest) = u.map some ++ ratEncEmit false rest := by
  induction u with
  | nil => rfl
  | cons b bs ih => simp [doubleBits, ratEncEmit, ih]

private lemma ratEncEmit_true (v : List Bool) :
    ratEncEmit true v = v.map some := by
  induction v with
  | nil => rfl
  | cons b bs ih => simp [ratEncEmit, ih]

private lemma ratEncEmit_rawRatEnc (p : RawRat) :
    ratEncEmit false (rawRatEnc p) = optRatEnc p := by
  unfold rawRatEnc pairBitEnc optRatEnc
  rw [List.append_assoc, ratEncEmit_false_doubleBits]
  simp only [List.cons_append, List.nil_append, ratEncEmit, ↓reduceIte, ratEncEmit_true,
    List.append_assoc]

private def ratEncStepAct : Action ratEncΓ RatEncσ :=
  .branch (fun v => v.2.1)
    (.pop .kIn (fun _ o => match o with
        | none => (false, false, none, none)
        | some b => (true, true, some b, none))
      (.branch (fun v => v.1)
        (.push .kTmp (fun v => some (v.2.2.1.getD false))
          (.load (fun _ => (true, true, none, none)) .done))
        .done))
    (.pop .kIn (fun _ o => match o with
        | none => (false, false, none, none)
        | some b1 => (true, false, some b1, none))
      (.branch (fun v => v.1)
        (.pop .kIn (fun s o => match o with
            | none => (false, false, none, none)
            | some b2 => (true, s.2.2.1.getD false, some b2, none))
          (.branch (fun v => v.1)
            (.branch (fun v => v.2.1)
              (.push .kTmp (fun _ => none)
                (.load (fun _ => (true, true, none, none)) .done))
              (.push .kTmp (fun v => some (v.2.2.1.getD false))
                (.load (fun _ => (true, false, none, none)) .done)))
            .done))
        .done))

private def ratEncProg : Prog Unit ratEncΓ RatEncσ :=
  .seq (.act (.load (fun _ => (true, false, none, none)) .done))
    (.seq (.loop (fun v => v.1) (.act ratEncStepAct))
          (transferMapStackProg .kTmp .kOut _root_.id ratEncSlTmp))

/-- 1-pass linear-time/space encoder `rawRatEnc p ↦ optRatEnc p` (equals `Model.ratEnc q` when
`p = (q.num, q.den)`). -/
noncomputable def tmEncodeRatEnc : TM2Spec rawRatEnc optRatEnc _root_.id :=
  TM2Spec.of_stackProg (K := RatEncK) (Γ := ratEncΓ) (σ := RatEncσ) (P := Unit)
    rawRatEnc optRatEnc _root_.id .kIn .kOut (false, false, none, none)
    (Equiv.refl Bool) (Equiv.refl (Option Bool)) (fun _ => ratEncProg) ()
    (fun _ => ⟨trivial, ⟨⟨⟨⟨by decide, trivial⟩, trivial⟩,
      ⟨⟨⟨⟨by decide, trivial⟩, ⟨by decide, trivial⟩⟩, trivial⟩, trivial⟩⟩,
      transferMapStackProg_noPush _ _ _ (by decide) _ _⟩⟩)
    (fun _ => ⟨trivial, ⟨⟨⟨by decide, ⟨trivial, trivial⟩⟩,
      ⟨by decide, ⟨⟨by decide, ⟨⟨trivial, trivial⟩, trivial⟩⟩, trivial⟩⟩⟩,
      transferMapStackProg_noPop _ _ _ (by decide) _ _⟩⟩)
    (fun p => 6 * (rawRatEnc p).length + 12) 0 (fun p => (rawRatEnc p).length) (fun p => by
      have hloop : ∀ (n : ℕ) (l : List Bool) (ph : Bool) (acc : List (Option Bool)),
          l.length = n →
          RunsWithin RatEncK.kIn RatEncK.kOut (fun _ => ratEncProg) (.loop (fun v => v.1) (.act ratEncStepAct))
            ⟨(true, ph, none, none), fun k => match k with | .kIn => l | .kTmp => acc | .kOut => []⟩
            (2 * l.length + 3) 0 (acc.length + l.length)
            ⟨(false, false, none, none), fun k => match k with
              | .kIn => [] | .kTmp => (ratEncEmit ph l).reverse ++ acc | .kOut => []⟩ := by
        intro n
        induction n using Nat.strong_induction_on with
        | h n ih =>
          intro l ph acc hlen
          cases ph with
          | true =>
            cases l with
            | nil =>
              let s0 : Store ratEncΓ RatEncσ := ⟨(true, true, none, none), fun k => match k with | .kIn => [] | .kTmp => acc | .kOut => []⟩
              let s1 : Store ratEncΓ RatEncσ := ⟨(false, false, none, none), fun k => match k with | .kIn => [] | .kTmp => acc | .kOut => []⟩
              have hact : ratEncStepAct.run s0 = s1 :=
                (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> rfl⟩
              have r1 : RunsWithin RatEncK.kIn RatEncK.kOut (fun _ => ratEncProg) (.act ratEncStepAct) s0 1 0 (acc.length + 0) s1 := by
                rw [← hact]; exact RunsWithin.act_le _ s0 (by rw [ratEnc_ws]; simp [s0]) (by rw [hact, ratEnc_ws]; simp [s1])
              have r2 : RunsWithin RatEncK.kIn RatEncK.kOut (fun _ => ratEncProg) (.loop (fun v => v.1) (.act ratEncStepAct)) s1 1 0 (acc.length + 0) s1 :=
                (RunsWithin.loop_false (s := s1) rfl).mono le_rfl le_rfl (by rw [ratEnc_ws]; simp [s1])
              simpa [s0, s1, ratEncEmit] using (RunsWithin.loop_true (f := fun v => v.1) rfl r1 r2).mono (by omega) le_rfl (max_le le_rfl le_rfl)
            | cons b rs =>
              let s0 : Store ratEncΓ RatEncσ := ⟨(true, true, none, none), fun k => match k with | .kIn => b :: rs | .kTmp => acc | .kOut => []⟩
              let s1 : Store ratEncΓ RatEncσ := ⟨(true, true, none, none), fun k => match k with | .kIn => rs | .kTmp => some b :: acc | .kOut => []⟩
              have hact : ratEncStepAct.run s0 = s1 :=
                (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [s0, Function.update]⟩
              have r1 : RunsWithin RatEncK.kIn RatEncK.kOut (fun _ => ratEncProg) (.act ratEncStepAct) s0 1 0 (acc.length + (rs.length + 1)) s1 := by
                rw [← hact]; exact RunsWithin.act_le _ s0 (by rw [ratEnc_ws]; simp [s0]) (by rw [hact, ratEnc_ws]; simp [s1])
              have r2 := (ih rs.length (by subst hlen; simp) rs true (some b :: acc) rfl).mono
                (S' := acc.length + (rs.length + 1)) le_rfl le_rfl (by simp; omega)
              refine runsWithin_congr_end ((RunsWithin.loop_true (f := fun v => v.1) rfl r1 r2).mono (by simp; omega) le_rfl (max_le le_rfl le_rfl)) ?_
              refine (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [ratEncEmit, List.reverse_cons, List.append_assoc]⟩
          | false =>
            cases l with
            | nil =>
              let s0 : Store ratEncΓ RatEncσ := ⟨(true, false, none, none), fun k => match k with | .kIn => [] | .kTmp => acc | .kOut => []⟩
              let s1 : Store ratEncΓ RatEncσ := ⟨(false, false, none, none), fun k => match k with | .kIn => [] | .kTmp => acc | .kOut => []⟩
              have hact : ratEncStepAct.run s0 = s1 :=
                (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> rfl⟩
              have r1 : RunsWithin RatEncK.kIn RatEncK.kOut (fun _ => ratEncProg) (.act ratEncStepAct) s0 1 0 (acc.length + 0) s1 := by
                rw [← hact]; exact RunsWithin.act_le _ s0 (by rw [ratEnc_ws]; simp [s0]) (by rw [hact, ratEnc_ws]; simp [s1])
              have r2 : RunsWithin RatEncK.kIn RatEncK.kOut (fun _ => ratEncProg) (.loop (fun v => v.1) (.act ratEncStepAct)) s1 1 0 (acc.length + 0) s1 :=
                (RunsWithin.loop_false (s := s1) rfl).mono le_rfl le_rfl (by rw [ratEnc_ws]; simp [s1])
              simpa [s0, s1, ratEncEmit] using (RunsWithin.loop_true (f := fun v => v.1) rfl r1 r2).mono (by omega) le_rfl (max_le le_rfl le_rfl)
            | cons b1 rest =>
              cases rest with
              | nil =>
                let s0 : Store ratEncΓ RatEncσ := ⟨(true, false, none, none), fun k => match k with | .kIn => [b1] | .kTmp => acc | .kOut => []⟩
                let s1 : Store ratEncΓ RatEncσ := ⟨(false, false, none, none), fun k => match k with | .kIn => [] | .kTmp => acc | .kOut => []⟩
                have hact : ratEncStepAct.run s0 = s1 :=
                  (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [s0, Function.update]⟩
                have r1 : RunsWithin RatEncK.kIn RatEncK.kOut (fun _ => ratEncProg) (.act ratEncStepAct) s0 1 0 (acc.length + 1) s1 := by
                  rw [← hact]; exact RunsWithin.act_le _ s0 (by rw [ratEnc_ws]; simp [s0]) (by rw [hact, ratEnc_ws]; simp [s1])
                have r2 : RunsWithin RatEncK.kIn RatEncK.kOut (fun _ => ratEncProg) (.loop (fun v => v.1) (.act ratEncStepAct)) s1 1 0 (acc.length + 1) s1 :=
                  (RunsWithin.loop_false (s := s1) rfl).mono le_rfl le_rfl (by rw [ratEnc_ws]; simp [s1])
                simpa [s0, s1, ratEncEmit] using (RunsWithin.loop_true (f := fun v => v.1) rfl r1 r2).mono (by simp) le_rfl (max_le le_rfl le_rfl)
              | cons b2 rs =>
                let s0 : Store ratEncΓ RatEncσ := ⟨(true, false, none, none), fun k => match k with | .kIn => b1 :: b2 :: rs | .kTmp => acc | .kOut => []⟩
                cases b1 with
                | true =>
                  let s1 : Store ratEncΓ RatEncσ := ⟨(true, true, none, none), fun k => match k with | .kIn => rs | .kTmp => none :: acc | .kOut => []⟩
                  have hact : ratEncStepAct.run s0 = s1 :=
                    (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [s0, Function.update]⟩
                  have r1 : RunsWithin RatEncK.kIn RatEncK.kOut (fun _ => ratEncProg) (.act ratEncStepAct) s0 1 0 (acc.length + (rs.length + 2)) s1 := by
                    rw [← hact]; exact RunsWithin.act_le _ s0 (by rw [ratEnc_ws]; simp [s0]) (by rw [hact, ratEnc_ws]; simp [s1])
                  have r2 := (ih rs.length (by subst hlen; simp) rs true (none :: acc) rfl).mono
                    (S' := acc.length + (rs.length + 2)) le_rfl le_rfl (by simp; omega)
                  refine runsWithin_congr_end ((RunsWithin.loop_true (f := fun v => v.1) rfl r1 r2).mono (by simp; omega) le_rfl (max_le le_rfl le_rfl)) ?_
                  refine (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [ratEncEmit, List.reverse_cons, List.append_assoc]⟩
                | false =>
                  let s1 : Store ratEncΓ RatEncσ := ⟨(true, false, none, none), fun k => match k with | .kIn => rs | .kTmp => some b2 :: acc | .kOut => []⟩
                  have hact : ratEncStepAct.run s0 = s1 :=
                    (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [s0, Function.update]⟩
                  have r1 : RunsWithin RatEncK.kIn RatEncK.kOut (fun _ => ratEncProg) (.act ratEncStepAct) s0 1 0 (acc.length + (rs.length + 2)) s1 := by
                    rw [← hact]; exact RunsWithin.act_le _ s0 (by rw [ratEnc_ws]; simp [s0]) (by rw [hact, ratEnc_ws]; simp [s1])
                  have r2 := (ih rs.length (by subst hlen; simp) rs false (some b2 :: acc) rfl).mono
                    (S' := acc.length + (rs.length + 2)) le_rfl le_rfl (by simp; omega)
                  refine runsWithin_congr_end ((RunsWithin.loop_true (f := fun v => v.1) rfl r1 r2).mono (by simp; omega) le_rfl (max_le le_rfl le_rfl)) ?_
                  refine (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [ratEncEmit, List.reverse_cons, List.append_assoc]⟩
      let s0 : Store ratEncΓ RatEncσ := initStore RatEncK.kIn ((false, false, none, none) : RatEncσ) ((rawRatEnc p).map (Equiv.refl Bool))
      let s1 : Store ratEncΓ RatEncσ := ⟨(true, false, none, none), fun k => match k with | .kIn => rawRatEnc p | .kTmp => [] | .kOut => []⟩
      let s2 : Store ratEncΓ RatEncσ := ⟨(false, false, none, none), fun k => match k with | .kIn => [] | .kTmp => (optRatEnc p).reverse | .kOut => []⟩
      have r0 : RunsWithin RatEncK.kIn RatEncK.kOut (fun _ => ratEncProg) (.act (.load (fun _ => (true, false, none, none)) .done)) s0 1 0 (rawRatEnc p).length s1 := by
        have ha : (Action.load (Γ := ratEncΓ) (fun _ : RatEncσ => (true, false, none, none)) .done).run s0 = s1 :=
          (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [s0, initStore]⟩
        rw [← ha]; exact RunsWithin.act_le _ s0 (by rw [ratEnc_ws]; simp [s0, initStore]) (by rw [ha, ratEnc_ws]; simp [s1])
      have r1 : RunsWithin RatEncK.kIn RatEncK.kOut (fun _ => ratEncProg) (.loop (fun v => v.1) (.act ratEncStepAct))
          s1 (2 * (rawRatEnc p).length + 3) 0 (rawRatEnc p).length s2 := by
        simpa [s1, s2, ratEncEmit_rawRatEnc] using hloop (rawRatEnc p).length (rawRatEnc p) false [] rfl
      have hlen_le := optRatEnc_length_le_rawRatEnc p
      have r2 : RunsWithin RatEncK.kIn RatEncK.kOut (fun _ => ratEncProg) (transferMapStackProg .kTmp .kOut _root_.id ratEncSlTmp)
          s2 (2 * (rawRatEnc p).length + 2) 0 (rawRatEnc p).length
          (haltStore RatEncK.kOut (false, false, none, none) ((optRatEnc p).map (Equiv.refl (Option Bool)))) := by
        have hr := transferMapStackProg_spec (k₀ := RatEncK.kIn) (k₁ := RatEncK.kOut) (body := fun _ => ratEncProg)
          RatEncK.kTmp RatEncK.kOut (by decide) _root_.id ratEncSlTmp s2
        simp only [or_true, ↓reduceIte, add_zero, ratEnc_ws, s2, List.length_reverse] at hr
        refine runsWithin_congr_end (hr.mono (by omega) le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [Function.update]
      exact (r0.seq (r1.seq r2)).mono (by omega) (by simp) (by simp))

lemma tmEncodeRatEnc_cost (p : RawRat) :
    tmEncodeRatEnc.timeOf p ≤ 8 * ((rawRatEnc p).length + 1) + 12 ∧
    tmEncodeRatEnc.spaceOf p ≤ 4 * ((rawRatEnc p).length + 1) := by
  have h := optRatEnc_length_le_rawRatEnc p
  change 6 * (rawRatEnc p).length + 12 + 2 ≤ _ ∧
    (rawRatEnc p).length + 0 + 1 + (rawRatEnc p).length + (optRatEnc p).length ≤ _
  omega

attribute [irreducible] tmEncodeRatEnc

/-! ## Section 2: Canonical GCD Reduction `(z, d) ↦ (q.num, q.den)` -/

/-- Reduce `(z, d) : ℤ × ℕ` by `g = Nat.gcd z.natAbs d` to canonical coprime `(num, den)`. -/
def reduceRawRat (z : ℤ) (d : ℕ) : RawRat :=
  let g := Nat.gcd z.natAbs d
  let a := z.natAbs / g
  let b := d / g
  (if z < 0 then -(a : ℤ) else (a : ℤ), b)

/-- Exactness: for `0 < d`, `reduceRawRat z d` produces the exact reduced numerator and denominator
of `(z : ℚ) / (d : ℚ)`. -/
theorem reduceRawRat_eq_rat_num_den {z : ℤ} {d : ℕ} (hd : 0 < d) :
    reduceRawRat z d = (((z : ℚ) / (d : ℚ)).num, ((z : ℚ) / (d : ℚ)).den) := by
  set q : ℚ := (z : ℚ) / (d : ℚ)
  set g := Nat.gcd z.natAbs d
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right z.natAbs hd
  have hg_dvd_z : g ∣ z.natAbs := Nat.gcd_dvd_left z.natAbs d
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_right z.natAbs d
  set a := z.natAbs / g
  set b := d / g
  have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg_pos
  have hb_pos : 0 < b := Nat.div_pos (Nat.le_of_dvd hd hg_dvd_d) hg_pos
  set num : ℤ := if z < 0 then -(a : ℤ) else (a : ℤ)
  have hnum_abs : num.natAbs = a := by
    dsimp only [num]; split_ifs <;> simp
  have hnum_mul_g : num * (g : ℤ) = z := by
    have hmul : a * g = z.natAbs := Nat.div_mul_cancel hg_dvd_z
    dsimp only [num]
    split_ifs with hneg
    · have : (z.natAbs : ℤ) = -z := Int.ofNat_natAbs_of_nonpos (le_of_lt hneg)
      have hm : (a : ℤ) * (g : ℤ) = -z := by exact_mod_cast (by rw [hmul]; exact_mod_cast this : ((a * g : ℕ) : ℤ) = -z)
      linarith
    · have : (z.natAbs : ℤ) = z := Int.ofNat_natAbs_of_nonneg (not_lt.mp hneg)
      have hm : (a : ℤ) * (g : ℤ) = z := by exact_mod_cast (by rw [hmul]; exact_mod_cast this : ((a * g : ℕ) : ℤ) = z)
      exact hm
  have hb_mul_g : b * g = d := Nat.div_mul_cancel hg_dvd_d
  have hq_eq : q = Rat.divInt num b := by
    rw [Rat.divInt_eq_div]
    push_cast
    have hgq : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hbq : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [q]
    rw [div_eq_div_iff hdq hbq]
    have h1 : (z : ℚ) = (num : ℚ) * (g : ℚ) := by exact_mod_cast hnum_mul_g.symm
    have h2 : (d : ℚ) = (b : ℚ) * (g : ℚ) := by exact_mod_cast hb_mul_g.symm
    rw [h1, h2]; ring
  have hmk : Rat.divInt num b = ⟨num, b, by omega, by rwa [hnum_abs]⟩ := by
    rw [Rat.divInt_eq_div]; push_cast
    have hmk_val : ((⟨num, b, by omega, by rwa [hnum_abs]⟩ : ℚ)) = (num : ℚ) / (b : ℚ) := by
      have := (⟨num, b, by omega, by rwa [hnum_abs]⟩ : ℚ).num_div_den
      exact this.symm
    exact hmk_val.symm
  rw [hq_eq, hmk]
  rfl

lemma polyTM2_euclidGcd : PolyTM2 tmEuclidGcd :=
  ⟨3 * 10 ^ 11, 3, fun p => by
    have ht := tmEuclidGcd_timeOf_le p
    have hs := tmEuclidGcd_spaceOf_le p
    set L := (nat2Enc p).length + 1
    have hL1 : 1 ≤ L := Nat.succ_pos _
    have hle : (natEnc p.1).length + (natEnc p.2).length + 1 ≤ L := by
      simp only [L, BTNEngine.nat2Enc_len]; omega
    have hL3 : L ≤ L ^ 3 := by
      simpa only [pow_one] using Nat.pow_le_pow_right hL1 (by decide : 1 ≤ 3)
    have h13 : 1 ≤ L ^ 3 := one_le_pow₀ hL1
    have hpow := Nat.pow_le_pow_left hle 3
    exact ⟨by nlinarith only [ht, hpow, h13], by nlinarith only [hs, hle, hL3, h13]⟩⟩

noncomputable def PTM2.euclidGcd : PTM2 nat2Enc natEnc (fun p => Nat.gcd p.1 p.2) :=
  ⟨tmEuclidGcd, polyTM2_euclidGcd⟩

private noncomputable def ptmReduceRawRatAux :
    PTM2 rawRatEnc rawRatEnc (fun p => reduceRawRat p.1 p.2) :=
  let mZ := PTM2.fst intBitEnc natEnc
  let mD := PTM2.snd intBitEnc natEnc
  let mAbs := mZ.comp PTM2.intNatAbs
  let mNeg := mZ.comp PTM2.intIsNeg
  let mG := (mAbs.pair mD).comp PTM2.euclidGcd
  let mA := (mAbs.pair mG).comp PTM2.natDiv
  let mB := (mD.pair mG).comp PTM2.natDiv
  let mNum := mNeg.cond (mA.comp PTM2.negNatToInt) (mA.comp PTM2.natToInt)
  (mNum.pair mB).weaken (fun p => by
    simp only [reduceRawRat]; by_cases h : p.1 < 0 <;> simp [h])

/-- Polynomial-time/space canonical GCD rational reducer `(z, d) ↦ reduceRawRat z d`. -/
noncomputable def ptmReduceRawRat :
    PTM2 rawRatEnc rawRatEnc (fun p => reduceRawRat p.1 p.2) := ptmReduceRawRatAux

attribute [irreducible] ptmReduceRawRat

/-! ## Section 3: `ptmIntRoot` and `ptmSmall23Count` -/

/-- Polynomial-time/space integer root `(T, j) ↦ intRoot T j`. -/
noncomputable def ptmIntRoot : PTM2 nat2Enc natEnc (fun p => intRoot p.1 p.2) where
  spec := tmIntRoot
  poly := ⟨10 ^ 23, 4, fun p => by
    have hc := tmIntRoot_cost p
    have hL : (nat2Enc p).length = 2 * (natEnc p.1).length + 2 + (natEnc p.2).length :=
      BTNEngine.nat2Enc_len p
    have h1 : (natEnc p.1).length + 1 ≤ (nat2Enc p).length + 1 := by omega
    have h2 : (natEnc p.2).length + 1 ≤ (nat2Enc p).length + 1 := by omega
    have h1p : ((natEnc p.1).length + 1) ^ 4 ≤ ((nat2Enc p).length + 1) ^ 4 := Nat.pow_le_pow_left h1 4
    have h2p : (natEnc p.2).length + 1 ≤ ((nat2Enc p).length + 1) ^ 4 :=
      le_trans h2 (by simpa [pow_one] using Nat.pow_le_pow_right (show 1 ≤ (nat2Enc p).length + 1 by omega) (by decide : 1 ≤ 4))
    have h1p1 : (natEnc p.1).length + 1 ≤ ((nat2Enc p).length + 1) ^ 4 :=
      le_trans h1 (by simpa [pow_one] using Nat.pow_le_pow_right (show 1 ≤ (nat2Enc p).length + 1 by omega) (by decide : 1 ≤ 4))
    have h14 : 1 ≤ ((nat2Enc p).length + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
    exact ⟨hc.1.trans (by omega), hc.2.trans (by omega)⟩⟩

attribute [irreducible] ptmIntRoot

private def lookupDiv30 (c1 c2 c3 c5 c6 c10 c15 c30 j : ℕ) : ℕ :=
  if j = 1 then c1
  else if j = 2 then c2
  else if j = 3 then c3
  else if j = 5 then c5
  else if j = 6 then c6
  else if j = 10 then c10
  else if j = 15 then c15
  else c30

private lemma lookupDiv30_pow {b j : ℕ} (hj : j ∣ 30) :
    lookupDiv30 (b ^ 1) (b ^ 2) (b ^ 3) (b ^ 5) (b ^ 6) (b ^ 10) (b ^ 15) (b ^ 30) j = b ^ j := by
  have hj1 : 1 ≤ j := Nat.pos_of_dvd_of_pos hj (by decide)
  have hj30 : j ≤ 30 := Nat.le_of_dvd (by decide) hj
  interval_cases j <;> simp_all [lookupDiv30]

private noncomputable def ptmLookupDiv30 (c1 c2 c3 c5 c6 c10 c15 c30 : ℕ) :
    PTM2 natEnc natEnc (lookupDiv30 c1 c2 c3 c5 c6 c10 c15 c30) :=
  let eqC (k : ℕ) : PTM2 natEnc boolBitEnc (fun j => decide (j = k)) :=
    ((PTM2.id natEnc).pair (PTM2.const natEnc natEnc k)).comp PTM2.natEq
  let kC (v : ℕ) : PTM2 natEnc natEnc (fun _ => v) := PTM2.const natEnc natEnc v
  ((eqC 1).cond (kC c1)
    ((eqC 2).cond (kC c2)
      ((eqC 3).cond (kC c3)
        ((eqC 5).cond (kC c5)
          ((eqC 6).cond (kC c6)
            ((eqC 10).cond (kC c10)
              ((eqC 15).cond (kC c15) (kC c30))))))))
    |>.weaken (fun j => by simp only [lookupDiv30]; split_ifs <;> simp_all)

private noncomputable def ptmSmall23CountAux : PTM2 piJInEnc natEnc small23Count :=
  let mJT : PTM2 piJInEnc nat2Enc (fun q => (q.j, q.T)) :=
    PTM2.pullback (PTM2.fst nat2Enc nat2Enc) (fun q : PiJInput => ((q.j, q.T), (q.N, q.k))) _ (fun _ => rfl)
  let mNK : PTM2 piJInEnc nat2Enc (fun q => (q.N, q.k)) :=
    PTM2.pullback (PTM2.snd nat2Enc nat2Enc) (fun q : PiJInput => ((q.j, q.T), (q.N, q.k))) _ (fun _ => rfl)
  let mJ := mJT.comp (PTM2.fst natEnc natEnc)
  let mT := mJT.comp (PTM2.snd natEnc natEnc)
  let mN := mNK.comp (PTM2.fst natEnc natEnc)
  let mK := mNK.comp (PTM2.snd natEnc natEnc)
  let mU := (mT.pair mJ).comp ptmIntRoot
  let mKmodN := (mK.pair mN).comp PTM2.natMod
  let mPow2 := mJ.comp (ptmLookupDiv30 (2 ^ 1) (2 ^ 2) (2 ^ 3) (2 ^ 5) (2 ^ 6) (2 ^ 10) (2 ^ 15) (2 ^ 30))
  let mPow3 := mJ.comp (ptmLookupDiv30 (3 ^ 1) (3 ^ 2) (3 ^ 3) (3 ^ 5) (3 ^ 6) (3 ^ 10) (3 ^ 15) (3 ^ 30))
  let mOk2 := ((((PTM2.const piJInEnc natEnc 2).pair mU).comp PTM2.natLe).pair
    (((mPow2.pair mN).comp PTM2.natMod |>.pair mKmodN).comp PTM2.natEq)).comp PTM2.boolAnd
  let mOk3 := ((((PTM2.const piJInEnc natEnc 3).pair mU).comp PTM2.natLe).pair
    (((mPow3.pair mN).comp PTM2.natMod |>.pair mKmodN).comp PTM2.natEq)).comp PTM2.boolAnd
  let mC2 := mOk2.comp PTM2.boolToNat
  let mC3 := mOk3.comp PTM2.boolToNat
  (mC2.pair mC3).comp PTM2.natAdd |>.weaken (fun q => by
    have h2 := lookupDiv30_pow (b := 2) q.hj
    have h3 := lookupDiv30_pow (b := 3) q.hj
    dsimp only
    rw [h2, h3]
    unfold small23Count
    by_cases h2a : 2 ≤ intRoot q.T q.j <;> by_cases h2b : 2 ^ q.j % q.N = q.k % q.N <;>
    by_cases h3a : 3 ≤ intRoot q.T q.j <;> by_cases h3b : 3 ^ q.j % q.N = q.k % q.N <;>
    simp [h2a, h2b, h3a, h3b])

/-- Polynomial-time/space evaluator for the `{2, 3}` small-base count `small23Count`. -/
noncomputable def ptmSmall23Count : PTM2 piJInEnc natEnc small23Count := ptmSmall23CountAux

attribute [irreducible] ptmSmall23Count

/-! ## Section 4: Full `S_1` Evaluator for All `q : PiJInput` (Including `q.N = 1`) -/

private def dummyS1Query : S1Query :=
  ⟨1, 1, 2, 0, by decide, by decide, by decide, by decide⟩

private def piJToS1Query (q : PiJInput) : S1Query :=
  if h : 2 ≤ q.N then
    ⟨q.j, q.T, q.N, q.k, Nat.pos_of_dvd_of_pos q.hj (by decide),
      Nat.le_of_dvd (by decide) q.hj, h, q.hk⟩
  else dummyS1Query

private lemma eS1Query_piJToS1Query_of_ge2 {q : PiJInput} (h : 2 ≤ q.N) :
    eS1Query (piJToS1Query q) = piJInEnc q := by
  simp only [piJToS1Query, h, ↓reduceDIte, eS1Query, piJInEnc]

private noncomputable def ptmPiJIsN1 : PTM2 piJInEnc boolBitEnc (fun q => decide (q.N = 1)) :=
  let mNK : PTM2 piJInEnc nat2Enc (fun q => (q.N, q.k)) :=
    PTM2.pullback (PTM2.snd nat2Enc nat2Enc) (fun q : PiJInput => ((q.j, q.T), (q.N, q.k))) _ (fun _ => rfl)
  let mN := mNK.comp (PTM2.fst natEnc natEnc)
  (mN.pair (PTM2.const piJInEnc natEnc 1)).comp PTM2.natEq

attribute [irreducible] ptmPiJIsN1

private noncomputable def ptmPiJToS1Query : PTM2 piJInEnc eS1Query piJToS1Query :=
  let e4 := pairBitEnc nat2Enc nat2Enc
  let mIdRaw : PTM2 piJInEnc e4 (fun q => ((q.j, q.T), (q.N, q.k))) :=
    PTM2.pullback (PTM2.id e4) (fun q : PiJInput => ((q.j, q.T), (q.N, q.k))) _ (fun _ => rfl)
  let mRaw : PTM2 piJInEnc e4 (fun q =>
      if decide (q.N = 1) then ((1, 1), (2, 0)) else ((q.j, q.T), (q.N, q.k))) :=
    ptmPiJIsN1.cond (PTM2.const piJInEnc e4 ((1, 1), (2, 0))) mIdRaw
  ⟨{ tm := mRaw.spec.tm
     inputAlphabet := mRaw.spec.inputAlphabet
     outputAlphabet := mRaw.spec.outputAlphabet
     timeOf := mRaw.spec.timeOf
     spaceOf := mRaw.spec.spaceOf
     runs := fun q => by
       have hr := mRaw.spec.runs q
       have henc : e4 (if decide (q.N = 1) then ((1, 1), (2, 0)) else ((q.j, q.T), (q.N, q.k))) =
           eS1Query (piJToS1Query q) := by
         by_cases h2 : 2 ≤ q.N
         · have h1 : q.N ≠ 1 := by omega
           simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, piJToS1Query, h2, ↓reduceDIte, eS1Query]; rfl
         · have h1 : q.N = 1 := by have := q.hN; omega
           simp only [h1, decide_true, ↓reduceIte, piJToS1Query, dummyS1Query, eS1Query]; simp; rfl
       rwa [henc] at hr },
   mRaw.poly⟩

attribute [irreducible] ptmPiJToS1Query

private noncomputable def ptmS1BranchN1 :
    PTM2 piJInEnc natEnc (fun q => if 4 ≤ intRoot q.T q.j then intRoot q.T q.j - 3 else 0) :=
  let mJT : PTM2 piJInEnc nat2Enc (fun q => (q.j, q.T)) :=
    PTM2.pullback (PTM2.fst nat2Enc nat2Enc) (fun q : PiJInput => ((q.j, q.T), (q.N, q.k))) _ (fun _ => rfl)
  let mJ := mJT.comp (PTM2.fst natEnc natEnc)
  let mT := mJT.comp (PTM2.snd natEnc natEnc)
  let mU := (mT.pair mJ).comp ptmIntRoot
  ((((PTM2.const piJInEnc natEnc 4).pair mU).comp PTM2.natLe).cond
    (mU.comp (PTM2.subConst 3)) (PTM2.const piJInEnc natEnc 0))
    |>.weaken (fun q => by by_cases h : 4 ≤ intRoot q.T q.j <;> simp [h])

attribute [irreducible] ptmS1BranchN1

lemma piJInEnc_length_le (q : PiJInput) : (piJInEnc q).length ≤ 20 * q.M_T := by
  have hNL : (natEnc q.N).length ≤ q.M_T := by unfold PiJInput.M_T; omega
  have hTL : (natEnc q.T).length ≤ q.M_T := by unfold PiJInput.M_T; omega
  have hkL : (natEnc q.k).length ≤ q.M_T := le_trans (natEnc_length_mono (le_of_lt q.hk)) hNL
  have hjL : (natEnc q.j).length ≤ 5 := by
    have hlt : q.j < 2 ^ 5 := by have := Nat.le_of_dvd (by decide) q.hj; omega
    have hpos : q.j ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.pos_of_dvd_of_pos q.hj (by decide))
    have hlog := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hpos).mpr hlt
    have h1 := natEnc_length_le_log2_add_one q.j; omega
  have hMT2 : 2 ≤ q.M_T := by unfold PiJInput.M_T; omega
  unfold piJInEnc; simp only [nat2Enc, pairBitEnc_length]; omega

/-- Full `S_1` evaluator for **all** `q : PiJInput` (both `q.N = 1` and `q.N ≥ 2`), running in
subexponential bit time `2^(C_t * M_T / √(log M_T))` and polynomial space `C_s * M_T ^ d_s`. -/
theorem s1AllMachine_exists (hBTN : Model.BTNOracleTM2) (hL : Model.UnconditionalLinnik5) :
    ∃ (M : TM2Spec piJInEnc natEnc s1ValOfPiJ) (C_t : ℝ) (C_s d_s : ℕ),
      0 < C_t ∧
      ∀ q : PiJInput,
        (M.timeOf q : ℝ) ≤ (2 : ℝ) ^ (C_t * (q.M_T : ℝ) / Real.sqrt (Real.log (q.M_T : ℝ))) ∧
        M.spaceOf q ≤ C_s * q.M_T ^ d_s := by
  obtain ⟨M_s1, C_t1, C_s1, d_s1, hCt1_pos, _, hS1⟩ := s1EvalMachine_exists hBTN hL
  obtain ⟨C1, d1, hP1⟩ := ptmPiJIsN1.poly
  obtain ⟨C2, d2, hP2⟩ := ptmS1BranchN1.poly
  obtain ⟨C3, d3, hP3⟩ := ptmPiJToS1Query.poly
  let M_ge2 : TM2Spec piJInEnc natEnc (fun q => s1Count (piJToS1Query q)) :=
    TM2Spec.comp ptmPiJToS1Query.spec M_s1
  let M_cond := TM2Spec.cond ptmPiJIsN1.spec ptmS1BranchN1.spec M_ge2
  have hfg : ∀ q : PiJInput,
      (if decide (q.N = 1) then (if 4 ≤ intRoot q.T q.j then intRoot q.T q.j - 3 else 0)
        else s1Count (piJToS1Query q)) = s1ValOfPiJ q := by
    intro q
    by_cases h1 : q.N = 1
    · simp only [h1, decide_true, ↓reduceIte]; exact (s1ValOfPiJ_eq_of_N_eq_one q h1).symm
    · have h2 : 2 ≤ q.N := by have := q.hN; omega
      simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, piJToS1Query, h2, ↓reduceDIte, s1Count, s1ValOfPiJ]
  let M : TM2Spec piJInEnc natEnc s1ValOfPiJ :=
    M_cond.weaken hfg M_cond.timeOf M_cond.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)
  set D := max 2 (max d_s1 (max d1 (max d2 d3)))
  set A_poly := 100 * (C1 + C2 + C3 + 10) * 21 ^ D + 1000
  set A_time := 4 * A_poly + 100
  obtain ⟨C_t, hCt_pos, hAbs⟩ := subexp_time_absorb A_time D C_t1 hCt1_pos 1 0
  set C_s := A_poly + C_s1 + 200
  refine ⟨M, C_t, C_s, D, hCt_pos, fun q => ?_⟩
  have hMT2 : 2 ≤ q.M_T := by unfold PiJInput.M_T; omega
  have hMT1 : 1 ≤ q.M_T := by omega
  have hInL : (piJInEnc q).length ≤ 20 * q.M_T := piJInEnc_length_le q
  have hIn1 : (piJInEnc q).length + 1 ≤ 21 * q.M_T := by omega
  have hMT_D : q.M_T ≤ q.M_T ^ D := by
    simpa only [pow_one] using Nat.pow_le_pow_right hMT1 (show 1 ≤ D by omega)
  have h1D : 1 ≤ q.M_T ^ D := one_le_pow₀ hMT1
  have hPowL : ∀ d ≤ D, ((piJInEnc q).length + 1) ^ d ≤ 21 ^ D * q.M_T ^ D := fun d hd => by
    calc ((piJInEnc q).length + 1) ^ d ≤ (21 * q.M_T) ^ d := Nat.pow_le_pow_left hIn1 d
      _ = 21 ^ d * q.M_T ^ d := Nat.mul_pow 21 q.M_T d
      _ ≤ 21 ^ D * q.M_T ^ D := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hd) (Nat.pow_le_pow_right hMT1 hd)
  have h1t : ptmPiJIsN1.spec.timeOf q ≤ C1 * 21 ^ D * q.M_T ^ D := by
    simpa only [mul_assoc] using le_trans (hP1 q).1 (Nat.mul_le_mul_left C1 (hPowL d1 (by omega)))
  have h1s : ptmPiJIsN1.spec.spaceOf q ≤ C1 * 21 ^ D * q.M_T ^ D := by
    simpa only [mul_assoc] using le_trans (hP1 q).2 (Nat.mul_le_mul_left C1 (hPowL d1 (by omega)))
  have h2t : ptmS1BranchN1.spec.timeOf q ≤ C2 * 21 ^ D * q.M_T ^ D := by
    simpa only [mul_assoc] using le_trans (hP2 q).1 (Nat.mul_le_mul_left C2 (hPowL d2 (by omega)))
  have h2s : ptmS1BranchN1.spec.spaceOf q ≤ C2 * 21 ^ D * q.M_T ^ D := by
    simpa only [mul_assoc] using le_trans (hP2 q).2 (Nat.mul_le_mul_left C2 (hPowL d2 (by omega)))
  have h3t : ptmPiJToS1Query.spec.timeOf q ≤ C3 * 21 ^ D * q.M_T ^ D := by
    simpa only [mul_assoc] using le_trans (hP3 q).1 (Nat.mul_le_mul_left C3 (hPowL d3 (by omega)))
  have h3s : ptmPiJToS1Query.spec.spaceOf q ≤ C3 * 21 ^ D * q.M_T ^ D := by
    simpa only [mul_assoc] using le_trans (hP3 q).2 (Nat.mul_le_mul_left C3 (hPowL d3 (by omega)))
  have hOutL : (natEnc (s1ValOfPiJ q)).length ≤ q.M_T := by
    have hcard : s1ValOfPiJ q ≤ q.T + 1 := by
      unfold s1ValOfPiJ
      have h1 := Finset.card_filter_le (Finset.Icc 4 (intRoot q.T q.j)) (fun n => n ^ q.j ≡ q.k [MOD q.N])
      have h2 : (Finset.Icc 4 (intRoot q.T q.j)).card ≤ intRoot q.T q.j + 1 := by simp [Nat.card_Icc]; omega
      have h3 := intRoot_le_self q.T q.j; omega
    have h1 := natEnc_length_mono hcard
    have h2 := BTNEngine.natEnc_length_succ_le q.T
    unfold PiJInput.M_T; omega
  have hOutEq : (natEnc (if decide (q.N = 1) then (if 4 ≤ intRoot q.T q.j then intRoot q.T q.j - 3 else 0)
      else s1Count (piJToS1Query q))).length = (natEnc (s1ValOfPiJ q)).length := by
    rw [hfg q]
  have hApoly_exp : A_poly * q.M_T ^ D =
      100 * (C1 * 21 ^ D * q.M_T ^ D) + 100 * (C2 * 21 ^ D * q.M_T ^ D) +
      100 * (C3 * 21 ^ D * q.M_T ^ D) + 1000 * (21 ^ D * q.M_T ^ D) + 1000 * q.M_T ^ D := by
    dsimp only [A_poly]; ring
  have h21D : 1 ≤ 21 ^ D := Nat.one_le_pow _ _ (by decide)
  have hExpGe1 : (1 : ℝ) ≤ (2 : ℝ) ^ (C_t1 * (q.M_T : ℝ) / Real.sqrt (Real.log (q.M_T : ℝ))) := by
    apply Real.one_le_rpow (by norm_num)
    have : 0 < Real.log (q.M_T : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < q.M_T by omega))
    positivity
  have hCondT := tm2Spec_cond_timeOf ptmPiJIsN1.spec ptmS1BranchN1.spec M_ge2 q
  have hCondS := tm2Spec_cond_spaceOf_le ptmPiJIsN1.spec ptmS1BranchN1.spec M_ge2 q
  change M_cond.timeOf q = _ at hCondT
  change M_cond.spaceOf q ≤ _ at hCondS
  rw [hOutEq] at hCondT hCondS
  have hAtime_exp : A_time * q.M_T ^ D = 4 * (A_poly * q.M_T ^ D) + 100 * q.M_T ^ D := by
    dsimp only [A_time]; ring
  have hCsExp : C_s * q.M_T ^ D = A_poly * q.M_T ^ D + C_s1 * q.M_T ^ D + 200 * q.M_T ^ D := by
    dsimp only [C_s]; ring
  by_cases hN1 : q.N = 1
  · simp only [hN1, decide_true, ↓reduceIte] at hCondT hCondS
    have hTimeNat : M.timeOf q ≤ A_time * q.M_T ^ D := by
      change M_cond.timeOf q ≤ _; rw [hCondT]; omega
    have hTimeR : (M.timeOf q : ℝ) ≤ (A_time : ℝ) * (q.M_T : ℝ) ^ D *
        (2 : ℝ) ^ (C_t1 * (q.M_T : ℝ) / Real.sqrt (Real.log (q.M_T : ℝ))) := by
      have hcast : (M.timeOf q : ℝ) ≤ (A_time : ℝ) * (q.M_T : ℝ) ^ D := by exact_mod_cast hTimeNat
      have hnn : (0 : ℝ) ≤ (A_time : ℝ) * (q.M_T : ℝ) ^ D := by positivity
      nlinarith only [hcast, hExpGe1, hnn]
    exact ⟨le_trans hTimeR (hAbs q.M_T q.M_T hMT2 hMT2 (by omega)),
      by change M_cond.spaceOf q ≤ _; omega⟩
  · have hN2 : 2 ≤ q.N := by have := q.hN; omega
    simp only [hN1, decide_false, Bool.false_eq_true, ↓reduceIte] at hCondT hCondS
    set s := piJToS1Query q
    have hsMT : s.M_T = q.M_T := by simp [s, piJToS1Query, hN2, S1Query.M_T, PiJInput.M_T]
    have hsEnc : (eS1Query s).length = (piJInEnc q).length := by rw [eS1Query_piJToS1Query_of_ge2 hN2]
    have hsOut : (natEnc (s1Count s)).length = (natEnc (s1ValOfPiJ q)).length := by
      have := hfg q; simp only [hN1, decide_false, Bool.false_eq_true, ↓reduceIte] at this; rw [this]
    have hS1_q := hS1 s
    rw [hsMT] at hS1_q
    have hGe2T : M_ge2.timeOf q = 2 * ptmPiJToS1Query.spec.timeOf q + 2 * M_s1.timeOf s +
        4 * (piJInEnc q).length + 4 * (eS1Query s).length + 4 * (natEnc (s1Count s)).length + 18 :=
      tm2Spec_comp_timeOf ptmPiJToS1Query.spec M_s1 q
    have hGe2S : M_ge2.spaceOf q ≤ ptmPiJToS1Query.spec.spaceOf q + M_s1.spaceOf s +
        2 * (piJInEnc q).length + (eS1Query s).length + 2 * (natEnc (s1Count s)).length + 1 :=
      tm2Spec_comp_spaceOf_le ptmPiJToS1Query.spec M_s1 q
    rw [hsEnc, hsOut] at hGe2T hGe2S
    have hTimeSplit : M.timeOf q ≤ A_poly * q.M_T ^ D + 4 * M_s1.timeOf s := by
      change M_cond.timeOf q ≤ _; rw [hCondT, hGe2T]; omega
    have hTimeR : (M.timeOf q : ℝ) ≤ (A_time : ℝ) * (q.M_T : ℝ) ^ D *
        (2 : ℝ) ^ (C_t1 * (q.M_T : ℝ) / Real.sqrt (Real.log (q.M_T : ℝ))) := by
      have h1 : (M.timeOf q : ℝ) ≤ (A_poly : ℝ) * (q.M_T : ℝ) ^ D + 4 * (M_s1.timeOf s : ℝ) := by
        exact_mod_cast hTimeSplit
      have h1_r : (1 : ℝ) ≤ (q.M_T : ℝ) ^ D := by exact_mod_cast h1D
      have hnn : (0 : ℝ) ≤ (A_poly : ℝ) * (q.M_T : ℝ) ^ D := by positivity
      have hExp_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (C_t1 * (q.M_T : ℝ) / Real.sqrt (Real.log (q.M_T : ℝ))) := by positivity
      have hMs1_le : (M_s1.timeOf s : ℝ) ≤ (q.M_T : ℝ) ^ D *
          (2 : ℝ) ^ (C_t1 * (q.M_T : ℝ) / Real.sqrt (Real.log (q.M_T : ℝ))) := by
        nlinarith only [hS1_q.1, h1_r, hExp_nn]
      have hA_le : (A_poly : ℝ) + 4 ≤ (A_time : ℝ) := by dsimp only [A_time]; push_cast; linarith
      have hfac_nn : (0 : ℝ) ≤ (q.M_T : ℝ) ^ D * (2 : ℝ) ^ (C_t1 * (q.M_T : ℝ) / Real.sqrt (Real.log (q.M_T : ℝ))) := by
        positivity
      nlinarith only [h1, hMs1_le, hExpGe1, hnn, hA_le, hfac_nn]
    have hSpS1 : M_s1.spaceOf s ≤ C_s1 * q.M_T ^ D :=
      le_trans hS1_q.2 (Nat.mul_le_mul_left C_s1 (Nat.pow_le_pow_right hMT1 (by omega)))
    have hCsExp : C_s * q.M_T ^ D = A_poly * q.M_T ^ D + C_s1 * q.M_T ^ D + 200 * q.M_T ^ D := by
      dsimp only [C_s]; ring
    exact ⟨le_trans hTimeR (hAbs q.M_T q.M_T hMT2 hMT2 (by omega)),
      by change M_cond.spaceOf q ≤ _; omega⟩

end PrimeDirichletTM2.TM2.SubexpLeastPrime
