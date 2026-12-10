import PrimeDirichletTM2.PrimalityTesting.AKSCorrectness
import PrimeDirichletTM2.TapeSubroutines.BinaryArithmetic

/-!
# Polynomial-Time Deterministic `FinTM2` AKS Primality Machine

Compiles the Agrawal–Kayal–Saxena (2004) deterministic primality test onto a genuine
deterministic `FinTM2` machine
`tmAksIsPrime : TM2Spec natEnc boolBitEnc (fun n => decide n.Prime)`
with explicit polylogarithmic time and space bounds in `L := (natEnc n).length + 1`:
- `tmAksIsPrime_timeOf_le`:
  `(tmAksIsPrime M).timeOf n ≤ C * L ^ K * (mulTimeBound M (2 * L) + 1)`
- `tmAksIsPrime_spaceOf_le`:
  `(tmAksIsPrime M).spaceOf n ≤ C * L ^ K + C * mulTimeBound M (2 * L) * maxPushCount M.tm`
-/

open Turing Computability StateTransition PrimeDirichletTM2.Model PrimeDirichletTM2.TM2
open PrimeDirichletTM2.TM2.StackProg PrimeDirichletTM2.TM2.TapeSubroutines

namespace PrimeDirichletTM2.TM2.PrimalityTesting

/-! ## Section 1: Cost Combinators, Basic Arithmetic, `tmFindFirst`, and `tmBuildList` -/

section CoreCombinators

private abbrev MulSpec :=
  TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)

private abbrev mulSpace (M : MulSpec) (k : ℕ) : ℕ :=
  mulTimeBound M k * maxPushCount M.tm

private abbrev polyEnc : List ℕ → List Bool := listBitEnc natEnc

private lemma mulSpace_mono (M : MulSpec) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    mulSpace M k₁ ≤ mulSpace M k₂ :=
  Nat.mul_le_mul_right _ (mulTimeBound_mono M h)

private lemma le_mulSpace (M : MulSpec) {n k : ℕ} (h : n ≤ k) :
    M.time n * maxPushCount M.tm ≤ mulSpace M k :=
  Nat.mul_le_mul_right _ (le_mulTimeBound M h)

private lemma nat2Enc_length (p : ℕ × ℕ) :
    (nat2Enc p).length = 2 * (natEnc p.1).length + 2 + (natEnc p.2).length :=
  pairBitEnc_length natEnc natEnc p

private lemma nat3Enc_length (p : ℕ × (ℕ × ℕ)) :
    (nat3Enc p).length =
      2 * (natEnc p.1).length + 2 * (natEnc p.2.1).length + (natEnc p.2.2).length + 4 := by
  simp only [nat3Enc, nat2Enc, pairBitEnc_length]; omega

private lemma nat4Enc_length (p : (ℕ × ℕ) × (ℕ × ℕ)) :
    (nat4Enc p).length =
      4 * (natEnc p.1.1).length + 2 * (natEnc p.1.2).length +
        2 * (natEnc p.2.1).length + (natEnc p.2.2).length + 8 := by
  simp only [nat4Enc, nat2Enc, pairBitEnc_length]; omega

private lemma natEnc_length_succ_le (n : ℕ) :
    (natEnc (n + 1)).length ≤ (natEnc n).length + 1 := by
  by_cases hn : n = 0
  · subst hn; simp [natEnc_length_zero, natEnc_length_one]
  · have hpos : 0 < (natEnc n).length := natEnc_length_pos_iff.mpr hn
    have hadd := natEnc_length_add_le n 1
    rw [natEnc_length_one] at hadd; omega

private lemma natLog2_eq_log_two (n : ℕ) : Nat.log2 n = Nat.log 2 n := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [Nat.log2_eq_log_two]

private lemma polyEnc_cons_length (x : ℕ) (xs : List ℕ) :
    (polyEnc (x :: xs)).length = 2 * (natEnc x).length + 2 + (polyEnc xs).length := by
  simp only [polyEnc, listBitEnc_length, List.map_cons, List.sum_cons]

private lemma polyEnc_length_le {xs : List ℕ} {W : ℕ}
    (hW : ∀ c ∈ xs, (natEnc c).length ≤ W) :
    (polyEnc xs).length ≤ xs.length * (2 * W + 2) := by
  induction xs with
  | nil => simp [polyEnc, listBitEnc]
  | cons x xs ih =>
    rw [polyEnc_cons_length, List.length_cons, Nat.add_mul, Nat.one_mul]
    have hx := hW x (List.mem_cons_self ..)
    have hxs := ih (fun c hc => hW c (List.mem_cons_of_mem x hc))
    omega

private lemma polyEnc_tail_le (xs : List ℕ) : (polyEnc xs.tail).length ≤ (polyEnc xs).length := by
  cases xs with
  | nil => simp
  | cons x xs => rw [List.tail_cons, polyEnc_cons_length]; omega

private lemma polyEnc_headD_le (xs : List ℕ) : 2 * (natEnc (xs.headD 0)).length ≤ (polyEnc xs).length := by
  cases xs with
  | nil => simp [natEnc_length_zero]
  | cons x xs => rw [List.headD_cons, polyEnc_cons_length]; omega

/-! ### Clean Unified Time & Space Bound Lemmas for Combinators -/

private lemma comp_t {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec eb ec g) (a : α)
    {t₁ t₂ l : ℕ} (h₁ : M₁.timeOf a ≤ t₁) (h₂ : M₂.timeOf (f a) ≤ t₂)
    (hl : (ea a).length + (eb (f a)).length + (ec (g (f a))).length + 1 ≤ l) :
    (TM2Spec.comp M₁ M₂).timeOf a ≤ 2 * t₁ + 2 * t₂ + 18 * l := by
  rw [tm2Spec_comp_timeOf]; omega

private lemma comp_s {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec eb ec g) (a : α)
    {s₁ s₂ l : ℕ} (h₁ : M₁.spaceOf a ≤ s₁) (h₂ : M₂.spaceOf (f a) ≤ s₂)
    (hl : (ea a).length + (eb (f a)).length + (ec (g (f a))).length + 1 ≤ l) :
    (TM2Spec.comp M₁ M₂).spaceOf a ≤ s₁ + s₂ + 2 * l := by
  have := tm2Spec_comp_spaceOf_le M₁ M₂ a; omega

private lemma pair_t {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ} (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec ea ec g) (a : α)
    {t₁ t₂ l : ℕ} (h₁ : M₁.timeOf a ≤ t₁) (h₂ : M₂.timeOf a ≤ t₂)
    (hl : (ea a).length + (eb (f a)).length + (ec (g a)).length + 1 ≤ l) :
    (TM2Spec.pair M₁ M₂).timeOf a ≤ 2 * t₁ + 2 * t₂ + 22 * l := by
  rw [tm2Spec_pair_timeOf]; omega

private lemma pair_s {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ} (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec ea ec g) (a : α)
    {s₁ s₂ l : ℕ} (h₁ : M₁.spaceOf a ≤ s₁) (h₂ : M₂.spaceOf a ≤ s₂)
    (hl : (ea a).length + (eb (f a)).length + (ec (g a)).length + 1 ≤ l) :
    (TM2Spec.pair M₁ M₂).spaceOf a ≤ s₁ + s₂ + 3 * l := by
  have := tm2Spec_pair_spaceOf_le M₁ M₂ a; omega

private lemma cond_t {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {p : α → Bool} {f g : α → β}
    (M_test : TM2Spec ea boolBitEnc p) (M_t : TM2Spec ea eb f) (M_f : TM2Spec ea eb g) (a : α)
    {t0 t1 l : ℕ} (h0 : M_test.timeOf a ≤ t0)
    (h1 : (if p a then M_t.timeOf a else M_f.timeOf a) ≤ t1)
    (hl : (ea a).length + (eb (if p a then f a else g a)).length + 1 ≤ l) :
    (TM2Spec.cond M_test M_t M_f).timeOf a ≤ 2 * t0 + 2 * t1 + 20 * l := by
  rw [tm2Spec_cond_timeOf]; omega

private lemma cond_s {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {p : α → Bool} {f g : α → β}
    (M_test : TM2Spec ea boolBitEnc p) (M_t : TM2Spec ea eb f) (M_f : TM2Spec ea eb g) (a : α)
    {s0 s1 l : ℕ} (h0 : M_test.spaceOf a ≤ s0)
    (h1 : (if p a then M_t.spaceOf a else M_f.spaceOf a) ≤ s1)
    (hl : (ea a).length + (eb (if p a then f a else g a)).length + 1 ≤ l) :
    (TM2Spec.cond M_test M_t M_f).spaceOf a ≤ s0 + s1 + 3 * l := by
  have := tm2Spec_cond_spaceOf_le M_test M_t M_f a; omega

/-! ### Generic Projections & Basic Arithmetic Primitives -/

private noncomputable def tmProj3_1 : TM2Spec nat3Enc natEnc (fun p => p.1) :=
  TM2Spec.fst natEnc nat2Enc
private noncomputable def tmProj3_2 : TM2Spec nat3Enc natEnc (fun p => p.2.1) :=
  TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc)
private noncomputable def tmProj3_3 : TM2Spec nat3Enc natEnc (fun p => p.2.2) :=
  TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc)

private lemma tmProj3_cost (p : ℕ × (ℕ × ℕ)) :
    let L := (natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1
    tmProj3_1.timeOf p ≤ 25 * L ∧ tmProj3_1.spaceOf p ≤ 15 * L ∧
    tmProj3_2.timeOf p ≤ 260 * L ∧ tmProj3_2.spaceOf p ≤ 50 * L ∧
    tmProj3_3.timeOf p ≤ 260 * L ∧ tmProj3_3.spaceOf p ≤ 50 * L := by
  intro L
  have h1t : tmProj3_1.timeOf p ≤ 25 * L := by simp only [tmProj3_1, tm2Spec_fst_timeOf, nat2Enc_length, L]; omega
  have h1s : tmProj3_1.spaceOf p ≤ 15 * L := by simp only [tmProj3_1, tm2Spec_fst_spaceOf, nat2Enc_length, L]; omega
  have h2t : tmProj3_2.timeOf p ≤ 260 * L := by
    dsimp only [tmProj3_2]
    refine le_trans (comp_t (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc) p le_rfl le_rfl (l := 10 * L)
      (by simp only [nat3Enc_length, nat2Enc_length, L]; omega)) ?_
    simp only [tm2Spec_snd_timeOf, tm2Spec_fst_timeOf, nat2Enc_length, L]; omega
  have h2s : tmProj3_2.spaceOf p ≤ 50 * L := by
    dsimp only [tmProj3_2]
    refine le_trans (comp_s (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc) p le_rfl le_rfl (l := 10 * L)
      (by simp only [nat3Enc_length, nat2Enc_length, L]; omega)) ?_
    simp only [tm2Spec_snd_spaceOf, tm2Spec_fst_spaceOf, nat2Enc_length, L]; omega
  have h3t : tmProj3_3.timeOf p ≤ 260 * L := by
    dsimp only [tmProj3_3]
    refine le_trans (comp_t (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc) p le_rfl le_rfl (l := 10 * L)
      (by simp only [nat3Enc_length, nat2Enc_length, L]; omega)) ?_
    simp only [tm2Spec_snd_timeOf, nat2Enc_length, L]; omega
  have h3s : tmProj3_3.spaceOf p ≤ 50 * L := by
    dsimp only [tmProj3_3]
    refine le_trans (comp_s (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc) p le_rfl le_rfl (l := 10 * L)
      (by simp only [nat3Enc_length, nat2Enc_length, L]; omega)) ?_
    simp only [tm2Spec_snd_spaceOf, nat2Enc_length, L]; omega
  exact ⟨h1t, h1s, h2t, h2s, h3t, h3s⟩

private noncomputable def tmProj4_1 : TM2Spec nat4Enc natEnc (fun p => p.1.1) :=
  TM2Spec.comp (TM2Spec.fst nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc)
private noncomputable def tmProj4_2 : TM2Spec nat4Enc natEnc (fun p => p.1.2) :=
  TM2Spec.comp (TM2Spec.fst nat2Enc nat2Enc) (TM2Spec.snd natEnc natEnc)
private noncomputable def tmProj4_3 : TM2Spec nat4Enc natEnc (fun p => p.2.1) :=
  TM2Spec.comp (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc)
private noncomputable def tmProj4_4 : TM2Spec nat4Enc natEnc (fun p => p.2.2) :=
  TM2Spec.comp (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.snd natEnc natEnc)

private lemma tmProj4_cost (p : (ℕ × ℕ) × (ℕ × ℕ)) :
    let L := (natEnc p.1.1).length + (natEnc p.1.2).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1
    tmProj4_1.timeOf p ≤ 400 * L ∧ tmProj4_1.spaceOf p ≤ 80 * L ∧
    tmProj4_2.timeOf p ≤ 400 * L ∧ tmProj4_2.spaceOf p ≤ 80 * L ∧
    tmProj4_3.timeOf p ≤ 400 * L ∧ tmProj4_3.spaceOf p ≤ 80 * L ∧
    tmProj4_4.timeOf p ≤ 400 * L ∧ tmProj4_4.spaceOf p ≤ 80 * L := by
  intro L
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [tmProj4_1]
    refine le_trans (comp_t (TM2Spec.fst nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc) p le_rfl le_rfl (l := 16 * L)
      (by simp only [nat4Enc_length, nat2Enc_length, L]; omega)) ?_
    simp only [tm2Spec_fst_timeOf, nat2Enc_length, L]; omega
  · dsimp only [tmProj4_1]
    refine le_trans (comp_s (TM2Spec.fst nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc) p le_rfl le_rfl (l := 16 * L)
      (by simp only [nat4Enc_length, nat2Enc_length, L]; omega)) ?_
    simp only [tm2Spec_fst_spaceOf, nat2Enc_length, L]; omega
  · dsimp only [tmProj4_2]
    refine le_trans (comp_t (TM2Spec.fst nat2Enc nat2Enc) (TM2Spec.snd natEnc natEnc) p le_rfl le_rfl (l := 16 * L)
      (by simp only [nat4Enc_length, nat2Enc_length, L]; omega)) ?_
    simp only [tm2Spec_fst_timeOf, tm2Spec_snd_timeOf, nat2Enc_length, L]; omega
  · dsimp only [tmProj4_2]
    refine le_trans (comp_s (TM2Spec.fst nat2Enc nat2Enc) (TM2Spec.snd natEnc natEnc) p le_rfl le_rfl (l := 16 * L)
      (by simp only [nat4Enc_length, nat2Enc_length, L]; omega)) ?_
    simp only [tm2Spec_fst_spaceOf, tm2Spec_snd_spaceOf, nat2Enc_length, L]; omega
  · dsimp only [tmProj4_3]
    refine le_trans (comp_t (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc) p le_rfl le_rfl (l := 16 * L)
      (by simp only [nat4Enc_length, nat2Enc_length, L]; omega)) ?_
    simp only [tm2Spec_snd_timeOf, tm2Spec_fst_timeOf, nat2Enc_length, L]; omega
  · dsimp only [tmProj4_3]
    refine le_trans (comp_s (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc) p le_rfl le_rfl (l := 16 * L)
      (by simp only [nat4Enc_length, nat2Enc_length, L]; omega)) ?_
    simp only [tm2Spec_snd_spaceOf, tm2Spec_fst_spaceOf, nat2Enc_length, L]; omega
  · dsimp only [tmProj4_4]
    refine le_trans (comp_t (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.snd natEnc natEnc) p le_rfl le_rfl (l := 16 * L)
      (by simp only [nat4Enc_length, nat2Enc_length, L]; omega)) ?_
    simp only [tm2Spec_snd_timeOf, nat2Enc_length, L]; omega
  · dsimp only [tmProj4_4]
    refine le_trans (comp_s (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.snd natEnc natEnc) p le_rfl le_rfl (l := 16 * L)
      (by simp only [nat4Enc_length, nat2Enc_length, L]; omega)) ?_
    simp only [tm2Spec_snd_spaceOf, nat2Enc_length, L]; omega

private noncomputable def tmNatIsZero : TM2Spec natEnc boolBitEnc (fun n => decide (n = 0)) :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 0)) tmNatEq

private lemma tmNatIsZero_cost (n : ℕ) :
    tmNatIsZero.timeOf n ≤ 500 * ((natEnc n).length + 1) ∧
    tmNatIsZero.spaceOf n ≤ 60 * ((natEnc n).length + 1) := by
  set L := (natEnc n).length + 1
  dsimp only [tmNatIsZero]
  constructor
  · have hp := pair_t (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 0) n le_rfl le_rfl (l := 3 * L)
      (by simp only [natEnc_length_zero, L]; omega)
    refine le_trans (comp_t _ tmNatEq n hp (tmNatEq_timeOf_le (n, 0)) (l := 6 * L)
      (by simp only [pairBitEnc_length, natEnc_length_zero, boolBitEnc, List.length_singleton, L]; omega)) ?_
    simp only [tm2Spec_id_timeOf, tm2Spec_const_timeOf, natEnc_length_zero, L]; omega
  · have hp := pair_s (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 0) n le_rfl le_rfl (l := 3 * L)
      (by simp only [natEnc_length_zero, L]; omega)
    refine le_trans (comp_s _ tmNatEq n hp (tmNatEq_spaceOf_le (n, 0)) (l := 6 * L)
      (by simp only [pairBitEnc_length, natEnc_length_zero, boolBitEnc, List.length_singleton, L]; omega)) ?_
    simp only [tm2Spec_id_spaceOf, tm2Spec_const_spaceOf, natEnc_length_zero, L]; omega

private noncomputable def tmNatEqConst (c : ℕ) :
    TM2Spec natEnc boolBitEnc (fun n => decide (n = c)) :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc c)) tmNatEq

private lemma tmNatEqConst_cost (c n : ℕ) :
    (tmNatEqConst c).timeOf n ≤ 550 * ((natEnc n).length + (natEnc c).length + 1) ∧
    (tmNatEqConst c).spaceOf n ≤ 60 * ((natEnc n).length + (natEnc c).length + 1) := by
  set L := (natEnc n).length + (natEnc c).length + 1
  dsimp only [tmNatEqConst]
  constructor
  · have hp := pair_t (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc c) n le_rfl le_rfl (l := 3 * L)
      (by dsimp only [L]; omega)
    refine le_trans (comp_t _ tmNatEq n hp (tmNatEq_timeOf_le (n, c)) (l := 6 * L)
      (by simp only [pairBitEnc_length, boolBitEnc, List.length_singleton, L]; omega)) ?_
    simp only [tm2Spec_id_timeOf, tm2Spec_const_timeOf, L]; omega
  · have hp := pair_s (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc c) n le_rfl le_rfl (l := 3 * L)
      (by dsimp only [L]; omega)
    refine le_trans (comp_s _ tmNatEq n hp (tmNatEq_spaceOf_le (n, c)) (l := 6 * L)
      (by simp only [pairBitEnc_length, boolBitEnc, List.length_singleton, L]; omega)) ?_
    simp only [tm2Spec_id_spaceOf, tm2Spec_const_spaceOf, L]; omega

private noncomputable def tmNatSucc : TM2Spec natEnc natEnc (fun n => n + 1) :=
  let m := TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1)) tmNatAdd
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmNatSucc_cost (n : ℕ) :
    tmNatSucc.timeOf n ≤ 650 * ((natEnc n).length + 1) ∧
    tmNatSucc.spaceOf n ≤ 80 * ((natEnc n).length + 1) := by
  set L := (natEnc n).length + 1
  have hS := natEnc_length_succ_le n
  dsimp only [tmNatSucc, TM2Spec.weaken]
  constructor
  · have hp := pair_t (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1) n le_rfl le_rfl (l := 4 * L)
      (by simp only [natEnc_length_one, L]; omega)
    refine le_trans (comp_t _ tmNatAdd n hp (tmNatAdd_timeOf_le (n, 1)) (l := 8 * L)
      (by simp only [pairBitEnc_length, natEnc_length_one, L] at hS ⊢; omega)) ?_
    simp only [tm2Spec_id_timeOf, tm2Spec_const_timeOf, natEnc_length_one, L]; omega
  · have hp := pair_s (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1) n le_rfl le_rfl (l := 4 * L)
      (by simp only [natEnc_length_one, L]; omega)
    refine le_trans (comp_s _ tmNatAdd n hp (tmNatAdd_spaceOf_le (n, 1)) (l := 8 * L)
      (by simp only [pairBitEnc_length, natEnc_length_one, L] at hS ⊢; omega)) ?_
    simp only [tm2Spec_id_spaceOf, tm2Spec_const_spaceOf, natEnc_length_one, L]; omega

private noncomputable def tmNatPred : TM2Spec natEnc natEnc (fun n => n - 1) :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1)) tmNatSub

private lemma tmNatPred_cost (n : ℕ) :
    tmNatPred.timeOf n ≤ 650 * ((natEnc n).length + 1) ∧
    tmNatPred.spaceOf n ≤ 80 * ((natEnc n).length + 1) := by
  set L := (natEnc n).length + 1
  have hP := natEnc_length_sub_le n 1
  dsimp only [tmNatPred]
  constructor
  · have hp := pair_t (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1) n le_rfl le_rfl (l := 4 * L)
      (by simp only [natEnc_length_one, L]; omega)
    refine le_trans (comp_t _ tmNatSub n hp (tmNatSub_timeOf_le (n, 1)) (l := 8 * L)
      (by simp only [pairBitEnc_length, natEnc_length_one, L] at hP ⊢; omega)) ?_
    simp only [tm2Spec_id_timeOf, tm2Spec_const_timeOf, natEnc_length_one, L]; omega
  · have hp := pair_s (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1) n le_rfl le_rfl (l := 4 * L)
      (by simp only [natEnc_length_one, L]; omega)
    refine le_trans (comp_s _ tmNatSub n hp (tmNatSub_spaceOf_le (n, 1)) (l := 8 * L)
      (by simp only [pairBitEnc_length, natEnc_length_one, L] at hP ⊢; omega)) ?_
    simp only [tm2Spec_id_spaceOf, tm2Spec_const_spaceOf, natEnc_length_one, L]; omega

private noncomputable def tmNatMin : TM2Spec nat2Enc natEnc (fun p => min p.1 p.2) :=
  let m := TM2Spec.cond tmNatLe (TM2Spec.fst natEnc natEnc) (TM2Spec.snd natEnc natEnc)
  m.weaken (fun p => by
    by_cases h : p.1 ≤ p.2
    · simp [h]
    · simp [h, Nat.min_eq_right (le_of_not_ge h)])
    m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmNatMin_cost (p : ℕ × ℕ) :
    tmNatMin.timeOf p ≤ 180 * ((natEnc p.1).length + (natEnc p.2).length + 1) ∧
    tmNatMin.spaceOf p ≤ 50 * ((natEnc p.1).length + (natEnc p.2).length + 1) := by
  set L := (natEnc p.1).length + (natEnc p.2).length + 1
  dsimp only [tmNatMin, TM2Spec.weaken]
  have hl : (nat2Enc p).length + (natEnc (if decide (p.1 ≤ p.2) then p.1 else p.2)).length + 1 ≤ 5 * L := by
    simp only [nat2Enc_length]; split_ifs <;> dsimp only [L] <;> omega
  constructor
  · refine le_trans (cond_t tmNatLe (TM2Spec.fst natEnc natEnc) (TM2Spec.snd natEnc natEnc) p
      (tmNatLe_timeOf_le p) (t1 := 14 * L)
      (by split_ifs <;> simp only [tm2Spec_fst_timeOf, tm2Spec_snd_timeOf, L] <;> omega) hl) ?_
    dsimp only [L]; omega
  · refine le_trans (cond_s tmNatLe (TM2Spec.fst natEnc natEnc) (TM2Spec.snd natEnc natEnc) p
      (tmNatLe_spaceOf_le p) (s1 := 8 * L)
      (by split_ifs <;> simp only [tm2Spec_fst_spaceOf, tm2Spec_snd_spaceOf, L] <;> omega) hl) ?_
    dsimp only [L]; omega

private noncomputable def tmNatMax : TM2Spec nat2Enc natEnc (fun p => max p.1 p.2) :=
  let m := TM2Spec.cond tmNatLe (TM2Spec.snd natEnc natEnc) (TM2Spec.fst natEnc natEnc)
  m.weaken (fun p => by
    by_cases h : p.1 ≤ p.2
    · simp [h]
    · simp [h, Nat.max_eq_left (le_of_not_ge h)])
    m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmNatMax_cost (p : ℕ × ℕ) :
    tmNatMax.timeOf p ≤ 180 * ((natEnc p.1).length + (natEnc p.2).length + 1) ∧
    tmNatMax.spaceOf p ≤ 50 * ((natEnc p.1).length + (natEnc p.2).length + 1) := by
  set L := (natEnc p.1).length + (natEnc p.2).length + 1
  dsimp only [tmNatMax, TM2Spec.weaken]
  have hl : (nat2Enc p).length + (natEnc (if decide (p.1 ≤ p.2) then p.2 else p.1)).length + 1 ≤ 5 * L := by
    simp only [nat2Enc_length]; split_ifs <;> dsimp only [L] <;> omega
  constructor
  · refine le_trans (cond_t tmNatLe (TM2Spec.snd natEnc natEnc) (TM2Spec.fst natEnc natEnc) p
      (tmNatLe_timeOf_le p) (t1 := 14 * L)
      (by split_ifs <;> simp only [tm2Spec_fst_timeOf, tm2Spec_snd_timeOf, L] <;> omega) hl) ?_
    dsimp only [L]; omega
  · refine le_trans (cond_s tmNatLe (TM2Spec.snd natEnc natEnc) (TM2Spec.fst natEnc natEnc) p
      (tmNatLe_spaceOf_le p) (s1 := 8 * L)
      (by split_ifs <;> simp only [tm2Spec_fst_spaceOf, tm2Spec_snd_spaceOf, L] <;> omega) hl) ?_
    dsimp only [L]; omega

private noncomputable def tmNatAddMod :
    TM2Spec nat3Enc natEnc (fun x => (x.1 + x.2.1) % x.2.2) :=
  TM2Spec.comp
    (TM2Spec.pair
      (TM2Spec.comp (TM2Spec.pair tmProj3_1 tmProj3_2) tmNatAdd)
      tmProj3_3)
    tmNatMod

private lemma tmNatAddMod_cost (x : ℕ × (ℕ × ℕ)) :
    tmNatAddMod.timeOf x ≤
      4000000000 * ((natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1) ^ 2 ∧
    tmNatAddMod.spaceOf x ≤
      70000 * ((natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1) := by
  set L := (natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hLsq : L ≤ L ^ 2 := by nlinarith only [hL1]
  have haddL : (natEnc (x.1 + x.2.1)).length ≤ L := by
    have := natEnc_length_add_le x.1 x.2.1; dsimp only [L]; omega
  have hmodL : (natEnc ((x.1 + x.2.1) % x.2.2)).length ≤ L :=
    le_trans (natEnc_length_mod_le _ _) haddL
  have hp3 := tmProj3_cost x
  dsimp only at hp3
  change tmProj3_1.timeOf x ≤ 25 * L ∧ tmProj3_1.spaceOf x ≤ 15 * L ∧
    tmProj3_2.timeOf x ≤ 260 * L ∧ tmProj3_2.spaceOf x ≤ 50 * L ∧
    tmProj3_3.timeOf x ≤ 260 * L ∧ tmProj3_3.spaceOf x ≤ 50 * L at hp3
  dsimp only [tmNatAddMod]
  constructor
  · have hp12 := pair_t tmProj3_1 tmProj3_2 x hp3.1 hp3.2.2.1 (l := 12 * L)
      (by simp only [nat3Enc_length, L]; omega)
    have hadd_t : tmNatAdd.timeOf (x.1, x.2.1) ≤ 34 * L := by
      have h := tmNatAdd_timeOf_le (x.1, x.2.1); dsimp only [L] at h ⊢; omega
    have ha := comp_t _ tmNatAdd x hp12 hadd_t (l := 16 * L)
      (by simp only [pairBitEnc_length, L] at haddL ⊢; omega)
    have hpAll := pair_t _ tmProj3_3 x ha hp3.2.2.2.2.1 (l := 14 * L)
      (by simp only [nat3Enc_length, L] at haddL ⊢; omega)
    have hm : tmNatMod.timeOf (x.1 + x.2.1, x.2.2) ≤ 1500000000 * L ^ 2 := by
      have h1 := tmNatMod_timeOf_le (x.1 + x.2.1, x.2.2)
      dsimp only at h1
      have hle : (natEnc (x.1 + x.2.1)).length + (natEnc x.2.2).length + 1 ≤ 2 * L := by
        dsimp only [L] at haddL ⊢; omega
      have hsq : ((natEnc (x.1 + x.2.1)).length + (natEnc x.2.2).length + 1) ^ 2 ≤ 4 * L ^ 2 := by
        nlinarith only [hle]
      have h2 := Nat.mul_le_mul_left 300000000 hsq
      have h3 : 300000000 ≤ 300000000 * L ^ 2 := by nlinarith only [hL1, hLsq]
      linarith only [h1, h2, h3]
    refine le_trans (comp_t _ tmNatMod x hpAll hm (l := 16 * L)
      (by simp only [pairBitEnc_length, L] at haddL hmodL ⊢; omega)) ?_
    linarith only [hL1, hLsq]
  · have hp12 := pair_s tmProj3_1 tmProj3_2 x hp3.2.1 hp3.2.2.2.1 (l := 12 * L)
      (by simp only [nat3Enc_length, L]; omega)
    have hadd_s : tmNatAdd.spaceOf (x.1, x.2.1) ≤ 10 * L := by
      have h := tmNatAdd_spaceOf_le (x.1, x.2.1); dsimp only [L] at h ⊢; omega
    have ha := comp_s _ tmNatAdd x hp12 hadd_s (l := 16 * L)
      (by simp only [pairBitEnc_length, L] at haddL ⊢; omega)
    have hpAll := pair_s _ tmProj3_3 x ha hp3.2.2.2.2.2 (l := 14 * L)
      (by simp only [nat3Enc_length, L] at haddL ⊢; omega)
    have hm : tmNatMod.spaceOf (x.1 + x.2.1, x.2.2) ≤ 66000 * L := by
      have h1 := tmNatMod_spaceOf_le (x.1 + x.2.1, x.2.2)
      dsimp only at h1
      dsimp only [L] at haddL hL1 ⊢; omega
    refine le_trans (comp_s _ tmNatMod x hpAll hm (l := 16 * L)
      (by simp only [pairBitEnc_length, L] at haddL hmodL ⊢; omega)) ?_
    omega

/-! ### Generic Bounded Linear Search Combinator (`tmFindFirst`) -/

/-- Pure specification: smallest `j ∈ [i, hi]` with `P (j, ctx) = true`, or `0` if none exists. -/
private def findFirstFn {γ : Type} (P : ℕ × γ → Bool) (i hi : ℕ) (ctx : γ) : ℕ :=
  if hi < i then 0
  else if P (i, ctx) then i
  else findFirstFn P (i + 1) hi ctx
termination_by hi + 1 - i
decreasing_by omega

private lemma findFirstFn_eq_zero_iff {γ : Type} {P : ℕ × γ → Bool} {i hi : ℕ} {ctx : γ}
    (hi1 : 1 ≤ i) :
    findFirstFn P i hi ctx = 0 ↔ ∀ j, i ≤ j → j ≤ hi → P (j, ctx) = false := by
  induction hd : hi + 1 - i using Nat.strong_induction_on generalizing i with
  | h d ih =>
    rw [findFirstFn]
    by_cases hgt : hi < i
    · simp only [hgt, ↓reduceIte, true_iff]; intro j h1 h2; omega
    · simp only [hgt, ↓reduceIte]
      cases hp : P (i, ctx) with
      | true =>
        simp only [↓reduceIte, show i ≠ 0 by omega, false_iff]
        intro hall; have := hall i le_rfl (by omega); rw [hp] at this; cases this
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ih (hi + 1 - (i + 1)) (by omega) (by omega) rfl]
        constructor
        · intro hall j h1 h2
          by_cases hji : j = i
          · subst hji; exact hp
          · exact hall j (by omega) h2
        · intro hall j h1 h2; exact hall j (by omega) h2

private lemma findFirstFn_ne_zero_spec {γ : Type} {P : ℕ × γ → Bool} {i hi : ℕ} {ctx : γ}
    (hi1 : 1 ≤ i) (hne : findFirstFn P i hi ctx ≠ 0) :
    let r := findFirstFn P i hi ctx
    i ≤ r ∧ r ≤ hi ∧ P (r, ctx) = true ∧ ∀ j, i ≤ j → j < r → P (j, ctx) = false := by
  induction hd : hi + 1 - i using Nat.strong_induction_on generalizing i with
  | h d ih =>
    rw [findFirstFn] at hne ⊢
    by_cases hgt : hi < i
    · simp [hgt] at hne
    · simp only [hgt, ↓reduceIte] at hne ⊢
      cases hp : P (i, ctx) with
      | true =>
        simp only [↓reduceIte]
        exact ⟨le_rfl, by omega, hp, fun j h1 h2 => by omega⟩
      | false =>
        rw [hp] at hne
        simp only [Bool.false_eq_true, ↓reduceIte] at hne ⊢
        rcases ih (hi + 1 - (i + 1)) (by omega) (by omega) hne rfl with ⟨h1, h2, h3, h4⟩
        refine ⟨by omega, h2, h3, fun j hj1 hj2 => ?_⟩
        by_cases hji : j = i
        · subst hji; exact hp
        · exact h4 j (by omega) hj2

private lemma findFirstFn_le {γ : Type} (P : ℕ × γ → Bool) (i hi : ℕ) (ctx : γ) :
    findFirstFn P i hi ctx ≤ hi := by
  induction hd : hi + 1 - i using Nat.strong_induction_on generalizing i with
  | h d ih =>
    rw [findFirstFn]
    split_ifs with hgt hp
    · exact Nat.zero_le hi
    · omega
    · exact ih (hi + 1 - (i + 1)) (by omega) (i + 1) rfl

private def findFirstStepFn {γ : Type} (P : ℕ × γ → Bool) (x : (ℕ × ℕ) × γ) :
    ((ℕ × ℕ) × γ) ⊕ ℕ :=
  if decide (x.1.2 < x.1.1) then .inr 0
  else if P (x.1.1, x.2) then .inr x.1.1
  else .inl ((x.1.1 + 1, x.1.2), x.2)

private noncomputable def tmFindFirstStep {γ : Type} {ec : γ → List Bool} {P : ℕ × γ → Bool}
    (M_P : TM2Spec (pairBitEnc natEnc ec) boolBitEnc P) :
    TM2Spec (pairBitEnc nat2Enc ec) (sumBitEnc (pairBitEnc nat2Enc ec) natEnc)
      (findFirstStepFn P) :=
  let ea := pairBitEnc nat2Enc ec
  let pI := TM2Spec.comp (TM2Spec.fst nat2Enc ec) (TM2Spec.fst natEnc natEnc)
  let pHi := TM2Spec.comp (TM2Spec.fst nat2Enc ec) (TM2Spec.snd natEnc natEnc)
  let pCtx := TM2Spec.snd nat2Enc ec
  let mTestLt := TM2Spec.comp (TM2Spec.pair pHi pI) tmNatLt
  let mTestP := TM2Spec.comp (TM2Spec.pair pI pCtx) M_P
  let mZero := TM2Spec.comp (TM2Spec.const ea natEnc 0) (tmInr ea natEnc)
  let mHit := TM2Spec.comp pI (tmInr ea natEnc)
  let mNext := TM2Spec.comp
    (TM2Spec.pair (TM2Spec.pair (TM2Spec.comp pI tmNatSucc) pHi) pCtx)
    (tmInl ea natEnc)
  let mRaw := TM2Spec.cond mTestLt mZero (TM2Spec.cond mTestP mHit mNext)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmFindFirstStep_cost {γ : Type} {ec : γ → List Bool} {P : ℕ × γ → Bool}
    (M_P : TM2Spec (pairBitEnc natEnc ec) boolBitEnc P)
    (x : (ℕ × ℕ) × γ) {tP sP : ℕ}
    (htP : x.1.1 ≤ x.1.2 → M_P.timeOf (x.1.1, x.2) ≤ tP)
    (hsP : x.1.1 ≤ x.1.2 → M_P.spaceOf (x.1.1, x.2) ≤ sP) :
    let L := (natEnc x.1.1).length + (natEnc x.1.2).length + (ec x.2).length + 1
    (tmFindFirstStep M_P).timeOf x ≤ 8 * tP + 170000 * L ∧
    (tmFindFirstStep M_P).spaceOf x ≤ sP + 1500 * L := by
  intro L
  let ea := pairBitEnc nat2Enc ec
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hIn : (pairBitEnc nat2Enc ec x).length ≤ 10 * L := by
    simp only [pairBitEnc_length, L]; omega
  have hS := natEnc_length_succ_le x.1.1
  have hNextL : (pairBitEnc nat2Enc ec ((x.1.1 + 1, x.1.2), x.2)).length ≤ 14 * L := by
    simp only [pairBitEnc_length, L] at hS ⊢; omega
  have hOutL : ∀ r : ((ℕ × ℕ) × γ) ⊕ ℕ,
      (match r with | .inl y => (pairBitEnc nat2Enc ec y).length ≤ 14 * L | .inr b => (natEnc b).length ≤ L) →
      (sumBitEnc (pairBitEnc nat2Enc ec) natEnc r).length ≤ 15 * L := by
    intro r hr; cases r with
    | inl y => simp only [sumBitEnc, List.length_cons]; omega
    | inr b => simp only [sumBitEnc, List.length_cons]; omega
  have hpI_t : (TM2Spec.comp (TM2Spec.fst nat2Enc ec) (TM2Spec.fst natEnc natEnc)).timeOf x ≤ 450 * L := by
    refine le_trans (comp_t (TM2Spec.fst nat2Enc ec) (TM2Spec.fst natEnc natEnc) x le_rfl le_rfl (l := 18 * L)
      (by simp only [pairBitEnc_length, L]; omega)) ?_
    simp only [tm2Spec_fst_timeOf, nat2Enc_length, L]; omega
  have hpI_s : (TM2Spec.comp (TM2Spec.fst nat2Enc ec) (TM2Spec.fst natEnc natEnc)).spaceOf x ≤ 80 * L := by
    refine le_trans (comp_s (TM2Spec.fst nat2Enc ec) (TM2Spec.fst natEnc natEnc) x le_rfl le_rfl (l := 18 * L)
      (by simp only [pairBitEnc_length, L]; omega)) ?_
    simp only [tm2Spec_fst_spaceOf, nat2Enc_length, L]; omega
  have hpHi_t : (TM2Spec.comp (TM2Spec.fst nat2Enc ec) (TM2Spec.snd natEnc natEnc)).timeOf x ≤ 450 * L := by
    refine le_trans (comp_t (TM2Spec.fst nat2Enc ec) (TM2Spec.snd natEnc natEnc) x le_rfl le_rfl (l := 18 * L)
      (by simp only [pairBitEnc_length, L]; omega)) ?_
    simp only [tm2Spec_fst_timeOf, tm2Spec_snd_timeOf, nat2Enc_length, L]; omega
  have hpHi_s : (TM2Spec.comp (TM2Spec.fst nat2Enc ec) (TM2Spec.snd natEnc natEnc)).spaceOf x ≤ 80 * L := by
    refine le_trans (comp_s (TM2Spec.fst nat2Enc ec) (TM2Spec.snd natEnc natEnc) x le_rfl le_rfl (l := 18 * L)
      (by simp only [pairBitEnc_length, L]; omega)) ?_
    simp only [tm2Spec_fst_spaceOf, tm2Spec_snd_spaceOf, nat2Enc_length, L]; omega
  have hpCtx_t : (TM2Spec.snd nat2Enc ec).timeOf x ≤ 30 * L := by
    simp only [tm2Spec_snd_timeOf, nat2Enc_length, L]; omega
  have hpCtx_s : (TM2Spec.snd nat2Enc ec).spaceOf x ≤ 20 * L := by
    simp only [tm2Spec_snd_spaceOf, nat2Enc_length, L]; omega
  have hLt_t : (TM2Spec.comp (TM2Spec.pair
      (TM2Spec.comp (TM2Spec.fst nat2Enc ec) (TM2Spec.snd natEnc natEnc))
      (TM2Spec.comp (TM2Spec.fst nat2Enc ec) (TM2Spec.fst natEnc natEnc))) tmNatLt).timeOf x ≤ 5500 * L := by
    have hp := pair_t _ _ x hpHi_t hpI_t (l := 16 * L) (by simp only [pairBitEnc_length, L]; omega)
    refine le_trans (comp_t _ tmNatLt x hp (tmNatLt_timeOf_le (x.1.2, x.1.1)) (l := 20 * L)
      (by simp only [pairBitEnc_length, boolBitEnc, List.length_singleton, L]; omega)) ?_
    dsimp only [L]; omega
  have hLt_s : (TM2Spec.comp (TM2Spec.pair
      (TM2Spec.comp (TM2Spec.fst nat2Enc ec) (TM2Spec.snd natEnc natEnc))
      (TM2Spec.comp (TM2Spec.fst nat2Enc ec) (TM2Spec.fst natEnc natEnc))) tmNatLt).spaceOf x ≤ 300 * L := by
    have hp := pair_s _ _ x hpHi_s hpI_s (l := 16 * L) (by simp only [pairBitEnc_length, L]; omega)
    refine le_trans (comp_s _ tmNatLt x hp (tmNatLt_spaceOf_le (x.1.2, x.1.1)) (l := 20 * L)
      (by simp only [pairBitEnc_length, boolBitEnc, List.length_singleton, L]; omega)) ?_
    dsimp only [L]; omega
  have hZero_t : (TM2Spec.comp (TM2Spec.const ea natEnc 0) (tmInr ea natEnc)).timeOf x ≤ 400 * L := by
    refine le_trans (comp_t (TM2Spec.const ea natEnc 0) (tmInr ea natEnc) x le_rfl (tmInr_timeOf_le ea natEnc 0)
      (l := 14 * L) (by dsimp only [ea]; simp only [sumBitEnc, List.length_cons, natEnc_length_zero]; omega)) ?_
    dsimp only [ea]; simp only [tm2Spec_const_timeOf, natEnc_length_zero]; omega
  have hZero_s : (TM2Spec.comp (TM2Spec.const ea natEnc 0) (tmInr ea natEnc)).spaceOf x ≤ 60 * L := by
    refine le_trans (comp_s (TM2Spec.const ea natEnc 0) (tmInr ea natEnc) x le_rfl (tmInr_spaceOf_le ea natEnc 0)
      (l := 14 * L) (by dsimp only [ea]; simp only [sumBitEnc, List.length_cons, natEnc_length_zero]; omega)) ?_
    dsimp only [ea]; simp only [tm2Spec_const_spaceOf, natEnc_length_zero]; omega
  have hHit_t : (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst nat2Enc ec) (TM2Spec.fst natEnc natEnc))
      (tmInr ea natEnc)).timeOf x ≤ 1300 * L := by
    refine le_trans (comp_t _ (tmInr ea natEnc) x hpI_t (tmInr_timeOf_le ea natEnc x.1.1) (l := 16 * L)
      (by dsimp only [ea]; simp only [sumBitEnc, List.length_cons]; dsimp only [L] at hIn ⊢; omega)) ?_
    dsimp only [L]; omega
  have hHit_s : (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst nat2Enc ec) (TM2Spec.fst natEnc natEnc))
      (tmInr ea natEnc)).spaceOf x ≤ 140 * L := by
    refine le_trans (comp_s _ (tmInr ea natEnc) x hpI_s (tmInr_spaceOf_le ea natEnc x.1.1) (l := 16 * L)
      (by dsimp only [ea]; simp only [sumBitEnc, List.length_cons]; dsimp only [L] at hIn ⊢; omega)) ?_
    dsimp only [L]; omega
  have hNext_t : (TM2Spec.comp
      (TM2Spec.pair (TM2Spec.pair
        (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst nat2Enc ec) (TM2Spec.fst natEnc natEnc)) tmNatSucc)
        (TM2Spec.comp (TM2Spec.fst nat2Enc ec) (TM2Spec.snd natEnc natEnc)))
        (TM2Spec.snd nat2Enc ec))
      (tmInl ea natEnc)).timeOf x ≤ 32000 * L := by
    have hs := comp_t _ tmNatSucc x hpI_t (tmNatSucc_cost x.1.1).1 (l := 16 * L)
      (by dsimp only [L] at hIn hS ⊢; omega)
    have hpL := pair_t _ _ x hs hpHi_t (l := 18 * L) (by dsimp only [L] at hIn hS ⊢; omega)
    have hpAll := pair_t _ _ x hpL hpCtx_t (l := 22 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L] at hIn hS ⊢; omega)
    refine le_trans (comp_t _ (tmInl ea natEnc) x hpAll (tmInl_timeOf_le ea natEnc _) (l := 40 * L)
      (by dsimp only [ea]; simp only [sumBitEnc, List.length_cons]; omega)) ?_
    dsimp only [ea, L] at hNextL ⊢; omega
  have hNext_s : (TM2Spec.comp
      (TM2Spec.pair (TM2Spec.pair
        (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst nat2Enc ec) (TM2Spec.fst natEnc natEnc)) tmNatSucc)
        (TM2Spec.comp (TM2Spec.fst nat2Enc ec) (TM2Spec.snd natEnc natEnc)))
        (TM2Spec.snd nat2Enc ec))
      (tmInl ea natEnc)).spaceOf x ≤ 600 * L := by
    have hs := comp_s _ tmNatSucc x hpI_s (tmNatSucc_cost x.1.1).2 (l := 16 * L)
      (by dsimp only [L] at hIn hS ⊢; omega)
    have hpL := pair_s _ _ x hs hpHi_s (l := 18 * L) (by dsimp only [L] at hIn hS ⊢; omega)
    have hpAll := pair_s _ _ x hpL hpCtx_s (l := 22 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L] at hIn hS ⊢; omega)
    refine le_trans (comp_s _ (tmInl ea natEnc) x hpAll (tmInl_spaceOf_le ea natEnc _) (l := 40 * L)
      (by dsimp only [ea]; simp only [sumBitEnc, List.length_cons]; omega)) ?_
    dsimp only [ea, L] at hNextL ⊢; omega
  dsimp only [tmFindFirstStep, TM2Spec.weaken]
  have hOutL_all : (sumBitEnc (pairBitEnc nat2Enc ec) natEnc (if decide (x.1.2 < x.1.1) then .inr 0
      else if P (x.1.1, x.2) then .inr x.1.1 else .inl ((x.1.1 + 1, x.1.2), x.2))).length ≤ 15 * L :=
    hOutL _ (by split_ifs; simp [natEnc_length_zero]; dsimp only [L]; omega; exact hNextL)
  have hOutL_in : (sumBitEnc (pairBitEnc nat2Enc ec) natEnc (if P (x.1.1, x.2) then .inr x.1.1
      else .inl ((x.1.1 + 1, x.1.2), x.2))).length ≤ 15 * L :=
    hOutL _ (by split_ifs; dsimp only [L]; omega; exact hNextL)
  have hOutL_in' : (sumBitEnc ea natEnc (if P (x.1.1, x.2) then .inr x.1.1
      else .inl ((x.1.1 + 1, x.1.2), x.2))).length ≤ 15 * L := hOutL_in
  have hcondL : (pairBitEnc nat2Enc ec x).length +
      (sumBitEnc ea natEnc (if P (x.1.1, x.2) then .inr x.1.1
        else .inl ((x.1.1 + 1, x.1.2), x.2))).length + 1 ≤ 30 * L := by
    linarith only [hIn, hOutL_in', hL1]
  have hcondL_all : (pairBitEnc nat2Enc ec x).length +
      (sumBitEnc ea natEnc (if decide (x.1.2 < x.1.1) then .inr 0
        else if P (x.1.1, x.2) then .inr x.1.1 else .inl ((x.1.1 + 1, x.1.2), x.2))).length + 1 ≤ 30 * L := by
    linarith only [hIn, hOutL_all, hL1]
  constructor
  · have hBranch : (if decide (x.1.2 < x.1.1) then
        (TM2Spec.comp (TM2Spec.const ea natEnc 0) (tmInr ea natEnc)).timeOf x
      else (TM2Spec.cond
        (TM2Spec.comp (TM2Spec.pair
          (TM2Spec.comp (TM2Spec.fst nat2Enc ec) (TM2Spec.fst natEnc natEnc))
          (TM2Spec.snd nat2Enc ec)) M_P)
        (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst nat2Enc ec) (TM2Spec.fst natEnc natEnc)) (tmInr ea natEnc))
        (TM2Spec.comp (TM2Spec.pair (TM2Spec.pair
          (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst nat2Enc ec) (TM2Spec.fst natEnc natEnc)) tmNatSucc)
          (TM2Spec.comp (TM2Spec.fst nat2Enc ec) (TM2Spec.snd natEnc natEnc)))
          (TM2Spec.snd nat2Enc ec)) (tmInl ea natEnc))).timeOf x) ≤ 4 * tP + 75000 * L := by
      by_cases hlt : x.1.2 < x.1.1
      · simp only [hlt, decide_true, ↓reduceIte]; exact le_trans hZero_t (by omega)
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hle : x.1.1 ≤ x.1.2 := by omega
        have hpP := pair_t _ _ x hpI_t hpCtx_t (l := 16 * L) (by dsimp only [L] at hIn ⊢; omega)
        have hTestP := comp_t _ M_P x hpP (htP hle) (l := 20 * L)
          (by simp only [pairBitEnc_length, boolBitEnc, List.length_singleton]; dsimp only [L] at hIn ⊢; omega)
        refine le_trans (cond_t _ _ _ x hTestP (t1 := 32000 * L)
          (by split_ifs; exact le_trans hHit_t (by omega); exact hNext_t)
          (l := 30 * L) hcondL) ?_
        omega
    refine le_trans (cond_t _ _ _ x hLt_t hBranch (l := 30 * L) hcondL_all) ?_
    omega
  · have hBranch : (if decide (x.1.2 < x.1.1) then
        (TM2Spec.comp (TM2Spec.const ea natEnc 0) (tmInr ea natEnc)).spaceOf x
      else (TM2Spec.cond
        (TM2Spec.comp (TM2Spec.pair
          (TM2Spec.comp (TM2Spec.fst nat2Enc ec) (TM2Spec.fst natEnc natEnc))
          (TM2Spec.snd nat2Enc ec)) M_P)
        (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst nat2Enc ec) (TM2Spec.fst natEnc natEnc)) (tmInr ea natEnc))
        (TM2Spec.comp (TM2Spec.pair (TM2Spec.pair
          (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst nat2Enc ec) (TM2Spec.fst natEnc natEnc)) tmNatSucc)
          (TM2Spec.comp (TM2Spec.fst nat2Enc ec) (TM2Spec.snd natEnc natEnc)))
          (TM2Spec.snd nat2Enc ec)) (tmInl ea natEnc))).spaceOf x) ≤ sP + 1000 * L := by
      by_cases hlt : x.1.2 < x.1.1
      · simp only [hlt, decide_true, ↓reduceIte]; exact le_trans hZero_s (by omega)
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hle : x.1.1 ≤ x.1.2 := by omega
        have hpP := pair_s _ _ x hpI_s hpCtx_s (l := 16 * L) (by dsimp only [L] at hIn ⊢; omega)
        have hTestP := comp_s _ M_P x hpP (hsP hle) (l := 20 * L)
          (by simp only [pairBitEnc_length, boolBitEnc, List.length_singleton]; dsimp only [L] at hIn ⊢; omega)
        refine le_trans (cond_s _ _ _ x hTestP (s1 := 600 * L)
          (by split_ifs; exact le_trans hHit_s (by omega); exact hNext_s)
          (l := 30 * L) hcondL) ?_
        omega
    refine le_trans (cond_s _ _ _ x hLt_s hBranch (l := 30 * L) hcondL_all) ?_
    omega

/-- Generic bounded linear-search machine `((i, hi), ctx) ↦ findFirstFn P i hi ctx`. -/
private noncomputable def tmFindFirst {γ : Type} {ec : γ → List Bool} {P : ℕ × γ → Bool}
    (M_P : TM2Spec (pairBitEnc natEnc ec) boolBitEnc P)
    (T_P S_P : ℕ × γ → ℕ)
    (hT : ∀ j hi ctx, j ≤ hi → M_P.timeOf (j, ctx) ≤ T_P (hi, ctx))
    (hS : ∀ j hi ctx, j ≤ hi → M_P.spaceOf (j, ctx) ≤ S_P (hi, ctx)) :
    TM2Spec (pairBitEnc nat2Enc ec) natEnc (fun x => findFirstFn P x.1.1 x.1.2 x.2) :=
  let B : (ℕ × ℕ) × γ → ℕ := fun x => max (natEnc x.1.1).length ((natEnc x.1.2).length + 1)
  let W : (ℕ × ℕ) × γ → ℕ := fun x => B x + (natEnc x.1.2).length + (ec x.2).length + 1
  tmLoopBounded (fun x => findFirstFn P x.1.1 x.1.2 x.2) (tmFindFirstStep M_P)
    (fun x => (x.1.2 + 1 - x.1.1 + 1) * (16 * T_P (x.1.2, x.2) + 350000 * W x))
    (fun x => S_P (x.1.2, x.2) + 1600 * W x)
    (fun x0 => by
      set B0 := B x0
      set W0 := W x0
      let I : (ℕ × ℕ) × γ → Prop := fun y =>
        y.1.2 = x0.1.2 ∧ y.2 = x0.2 ∧ (natEnc y.1.1).length ≤ B0
      let Φ : (ℕ × ℕ) × γ → ℕ := fun y => y.1.2 + 1 - y.1.1
      refine loopTrace_of_measure I Φ (fun y => findFirstFn P y.1.1 y.1.2 y.2)
        (16 * T_P (x0.1.2, x0.2) + 350000 * W0)
        (S_P (x0.1.2, x0.2) + 1600 * W0)
        (fun y hy => by
          rcases hy with ⟨hyhi, hyctx, hyiL⟩
          have hyL : (natEnc y.1.1).length + (natEnc y.1.2).length + (ec y.2).length + 1 ≤ W0 := by
            rw [hyhi, hyctx]; dsimp only [W0, W]; omega
          have hW1 : 1 ≤ W0 := by dsimp only [W0, W]; omega
          have hst := tmFindFirstStep_cost M_P y (tP := T_P (x0.1.2, x0.2)) (sP := S_P (x0.1.2, x0.2))
            (fun hle => by rw [hyhi] at hle; rw [hyctx]; exact hT y.1.1 x0.1.2 x0.2 hle)
            (fun hle => by rw [hyhi] at hle; rw [hyctx]; exact hS y.1.1 x0.1.2 x0.2 hle)
          dsimp only at hst
          have hInL : (pairBitEnc nat2Enc ec y).length ≤ 10 * W0 := by
            simp only [pairBitEnc_length]; rw [hyhi, hyctx]; dsimp only [W0, W]; omega
          have hS := natEnc_length_succ_le y.1.1
          have hOutL : (match findFirstStepFn P y with
              | .inl y' => (pairBitEnc nat2Enc ec y').length | .inr b => (natEnc b).length) ≤ 14 * W0 := by
            dsimp only [findFirstStepFn]
            split_ifs
            · simp only [natEnc_length_zero]; omega
            · dsimp only [W0, W]; omega
            · simp only [pairBitEnc_length]; rw [hyhi, hyctx]; dsimp only [W0, W]; omega
          refine ⟨?_, ?_, ?_⟩
          · have h1 := Nat.mul_le_mul_left 340000 hyL
            have hst1 := hst.1
            have h2 : 2 * (tmFindFirstStep M_P).timeOf y ≤ 16 * T_P (x0.1.2, x0.2) + 340000 * W0 := by
              linarith only [hst1, h1]
            cases hstf : findFirstStepFn P y <;> rw [hstf] at hOutL <;> linarith only [h2, hInL, hOutL, hW1]
          · have h1 := Nat.mul_le_mul_left 1500 hyL
            have hst2 := hst.2
            have hs_step : (tmFindFirstStep M_P).spaceOf y ≤ S_P (x0.1.2, x0.2) + 1600 * W0 := by
              linarith only [hst2, h1]
            have hs_in : (pairBitEnc nat2Enc ec y).length ≤ S_P (x0.1.2, x0.2) + 1600 * W0 :=
              le_trans hInL (by omega)
            cases hstf : findFirstStepFn P y <;> rw [hstf] at hOutL <;>
              exact max_le hs_step (max_le hs_in (le_trans hOutL (by omega)))
          · dsimp only [findFirstStepFn]
            by_cases hgt : y.1.2 < y.1.1
            · simp only [hgt, decide_true, ↓reduceIte]
              rw [findFirstFn]; simp [hgt]
            · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
              cases hp : P (y.1.1, y.2) with
              | true =>
                simp only [↓reduceIte]
                rw [findFirstFn]; simp [hgt, hp]
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hyi_succ : (natEnc (y.1.1 + 1)).length ≤ B0 := by
                  have hle : y.1.1 + 1 ≤ x0.1.2 + 1 := by omega
                  exact le_trans (natEnc_length_mono hle)
                    (le_trans (natEnc_length_succ_le x0.1.2) (le_max_right _ _))
                refine ⟨⟨hyhi, hyctx, hyi_succ⟩, ?_, by dsimp only [Φ]; omega⟩
                conv_rhs => rw [findFirstFn]; simp [hgt, hp])
        x0 ⟨rfl, rfl, le_max_left _ _⟩)

private lemma tmFindFirst_cost {γ : Type} {ec : γ → List Bool} {P : ℕ × γ → Bool}
    (M_P : TM2Spec (pairBitEnc natEnc ec) boolBitEnc P)
    (T_P S_P : ℕ × γ → ℕ)
    (hT : ∀ j hi ctx, j ≤ hi → M_P.timeOf (j, ctx) ≤ T_P (hi, ctx))
    (hS : ∀ j hi ctx, j ≤ hi → M_P.spaceOf (j, ctx) ≤ S_P (hi, ctx))
    (x : (ℕ × ℕ) × γ) :
    let L := (natEnc x.1.1).length + (natEnc x.1.2).length + (ec x.2).length + 1
    (tmFindFirst M_P T_P S_P hT hS).timeOf x ≤
      (x.1.2 + 1 - x.1.1 + 1) * (16 * T_P (x.1.2, x.2) + 1100000 * L) ∧
    (tmFindFirst M_P T_P S_P hT hS).spaceOf x ≤ S_P (x.1.2, x.2) + 5000 * L := by
  intro L
  have hresL : (natEnc (findFirstFn P x.1.1 x.1.2 x.2)).length ≤ (natEnc x.1.2).length :=
    natEnc_length_mono (findFirstFn_le P x.1.1 x.1.2 x.2)
  have hW : max (natEnc x.1.1).length ((natEnc x.1.2).length + 1) +
      (natEnc x.1.2).length + (ec x.2).length + 1 ≤ 3 * L := by dsimp only [L]; omega
  have hIn : (pairBitEnc nat2Enc ec x).length ≤ 10 * L := by
    simp only [pairBitEnc_length, L]; omega
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  dsimp only [tmFindFirst]
  constructor
  · rw [tmLoopBounded_timeOf]
    have h1 : 16 * T_P (x.1.2, x.2) +
        350000 * (max (natEnc x.1.1).length ((natEnc x.1.2).length + 1) +
          (natEnc x.1.2).length + (ec x.2).length + 1) ≤
        16 * T_P (x.1.2, x.2) + 1050000 * L := by omega
    have h2 := Nat.mul_le_mul_left (x.1.2 + 1 - x.1.1 + 1) h1
    have h3 : 4 * (pairBitEnc nat2Enc ec x).length + 4 * (natEnc (findFirstFn P x.1.1 x.1.2 x.2)).length + 14 ≤
        100 * L := by dsimp only [L] at hIn hresL hL1 ⊢; omega
    have h4 : 100 * L ≤ (x.1.2 + 1 - x.1.1 + 1) * (50000 * L) := by
      have : 1 ≤ x.1.2 + 1 - x.1.1 + 1 := by omega
      have h5 := Nat.mul_le_mul_right (50000 * L) this; omega
    have hdist : (x.1.2 + 1 - x.1.1 + 1) * (16 * T_P (x.1.2, x.2) + 1100000 * L) =
        (x.1.2 + 1 - x.1.1 + 1) * (16 * T_P (x.1.2, x.2) + 1050000 * L) +
        (x.1.2 + 1 - x.1.1 + 1) * (50000 * L) := by ring
    linarith only [h2, h3, h4, hdist]
  · rw [tmLoopBounded_spaceOf]
    omega

/-! ### Generic Length-`r` List Builder Combinator (`tmBuildList`) -/

/-- Pure specification: build `[f (0, ctx), ..., f (r - 1, ctx)]` backwards from `k` down to `0`. -/
private def buildListAux {γ : Type} (f : ℕ × γ → ℕ) (ctx : γ) : ℕ → List ℕ → List ℕ
  | 0, acc => acc
  | k + 1, acc => buildListAux f ctx k (f (k, ctx) :: acc)

private lemma buildListAux_eq {γ : Type} (f : ℕ × γ → ℕ) (ctx : γ) :
    ∀ k acc, buildListAux f ctx k acc = (List.range k).map (fun j => f (j, ctx)) ++ acc
  | 0, acc => by simp [buildListAux]
  | k + 1, acc => by
    rw [buildListAux, buildListAux_eq f ctx k, List.range_succ, List.map_append,
      List.map_singleton, List.append_assoc, List.singleton_append]

private def buildListStepFn {γ : Type} (f : ℕ × γ → ℕ) (x : (ℕ × List ℕ) × γ) :
    ((ℕ × List ℕ) × γ) ⊕ List ℕ :=
  if decide (x.1.1 = 0) then .inr x.1.2
  else .inl ((x.1.1 - 1, f (x.1.1 - 1, x.2) :: x.1.2), x.2)

private noncomputable def tmBuildListStep {γ : Type} {ec : γ → List Bool} {f : ℕ × γ → ℕ}
    (M_f : TM2Spec (pairBitEnc natEnc ec) natEnc f) :
    TM2Spec (pairBitEnc (pairBitEnc natEnc polyEnc) ec)
      (sumBitEnc (pairBitEnc (pairBitEnc natEnc polyEnc) ec) polyEnc)
      (buildListStepFn f) :=
  let ea := pairBitEnc (pairBitEnc natEnc polyEnc) ec
  let pK := TM2Spec.comp (TM2Spec.fst (pairBitEnc natEnc polyEnc) ec) (TM2Spec.fst natEnc polyEnc)
  let pAcc := TM2Spec.comp (TM2Spec.fst (pairBitEnc natEnc polyEnc) ec) (TM2Spec.snd natEnc polyEnc)
  let pCtx := TM2Spec.snd (pairBitEnc natEnc polyEnc) ec
  let pKm1 := TM2Spec.comp pK tmNatPred
  let mVal := TM2Spec.comp (TM2Spec.pair pKm1 pCtx) M_f
  let mCons := TM2Spec.comp (TM2Spec.pair mVal pAcc) (tmListCons natEnc)
  let mNext := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair pKm1 mCons) pCtx) (tmInl ea polyEnc)
  let mRaw := TM2Spec.cond
    (TM2Spec.comp pK tmNatIsZero)
    (TM2Spec.comp pAcc (tmInr ea polyEnc))
    mNext
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmBuildListStep_cost {γ : Type} {ec : γ → List Bool} {f : ℕ × γ → ℕ}
    (M_f : TM2Spec (pairBitEnc natEnc ec) natEnc f)
    (x : (ℕ × List ℕ) × γ) {tf sf wf : ℕ}
    (htf : x.1.1 ≠ 0 → M_f.timeOf (x.1.1 - 1, x.2) ≤ tf)
    (hsf : x.1.1 ≠ 0 → M_f.spaceOf (x.1.1 - 1, x.2) ≤ sf)
    (hwf : x.1.1 ≠ 0 → (natEnc (f (x.1.1 - 1, x.2))).length ≤ wf) :
    let L := (natEnc x.1.1).length + (polyEnc x.1.2).length + (ec x.2).length + wf + 1
    (tmBuildListStep M_f).timeOf x ≤ 128 * tf + 860000 * L ∧
    (tmBuildListStep M_f).spaceOf x ≤ sf + 2500 * L := by
  intro L
  let ea := pairBitEnc (pairBitEnc natEnc polyEnc) ec
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hIn : (pairBitEnc (pairBitEnc natEnc polyEnc) ec x).length ≤ 10 * L := by
    simp only [pairBitEnc_length, L]; omega
  have hP := natEnc_length_sub_le x.1.1 1
  have hpK_t : (TM2Spec.comp (TM2Spec.fst (pairBitEnc natEnc polyEnc) ec) (TM2Spec.fst natEnc polyEnc)).timeOf x ≤ 450 * L := by
    refine le_trans (comp_t (TM2Spec.fst (pairBitEnc natEnc polyEnc) ec) (TM2Spec.fst natEnc polyEnc) x le_rfl le_rfl
      (l := 18 * L) (by simp only [pairBitEnc_length, L]; omega)) ?_
    simp only [tm2Spec_fst_timeOf, pairBitEnc_length, L]; omega
  have hpK_s : (TM2Spec.comp (TM2Spec.fst (pairBitEnc natEnc polyEnc) ec) (TM2Spec.fst natEnc polyEnc)).spaceOf x ≤ 80 * L := by
    refine le_trans (comp_s (TM2Spec.fst (pairBitEnc natEnc polyEnc) ec) (TM2Spec.fst natEnc polyEnc) x le_rfl le_rfl
      (l := 18 * L) (by simp only [pairBitEnc_length, L]; omega)) ?_
    simp only [tm2Spec_fst_spaceOf, pairBitEnc_length, L]; omega
  have hpAcc_t : (TM2Spec.comp (TM2Spec.fst (pairBitEnc natEnc polyEnc) ec) (TM2Spec.snd natEnc polyEnc)).timeOf x ≤ 450 * L := by
    refine le_trans (comp_t (TM2Spec.fst (pairBitEnc natEnc polyEnc) ec) (TM2Spec.snd natEnc polyEnc) x le_rfl le_rfl
      (l := 18 * L) (by simp only [pairBitEnc_length, L]; omega)) ?_
    simp only [tm2Spec_fst_timeOf, tm2Spec_snd_timeOf, pairBitEnc_length, L]; omega
  have hpAcc_s : (TM2Spec.comp (TM2Spec.fst (pairBitEnc natEnc polyEnc) ec) (TM2Spec.snd natEnc polyEnc)).spaceOf x ≤ 80 * L := by
    refine le_trans (comp_s (TM2Spec.fst (pairBitEnc natEnc polyEnc) ec) (TM2Spec.snd natEnc polyEnc) x le_rfl le_rfl
      (l := 18 * L) (by simp only [pairBitEnc_length, L]; omega)) ?_
    simp only [tm2Spec_fst_spaceOf, tm2Spec_snd_spaceOf, pairBitEnc_length, L]; omega
  have hpCtx_t : (TM2Spec.snd (pairBitEnc natEnc polyEnc) ec).timeOf x ≤ 30 * L := by
    simp only [tm2Spec_snd_timeOf, pairBitEnc_length, L]; omega
  have hpCtx_s : (TM2Spec.snd (pairBitEnc natEnc polyEnc) ec).spaceOf x ≤ 20 * L := by
    simp only [tm2Spec_snd_spaceOf, pairBitEnc_length, L]; omega
  have hIsZ_t : (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst (pairBitEnc natEnc polyEnc) ec)
      (TM2Spec.fst natEnc polyEnc)) tmNatIsZero).timeOf x ≤ 2400 * L := by
    refine le_trans (comp_t _ tmNatIsZero x hpK_t (tmNatIsZero_cost x.1.1).1 (l := 16 * L)
      (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L] at hIn ⊢; omega)) ?_
    dsimp only [L]; omega
  have hIsZ_s : (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst (pairBitEnc natEnc polyEnc) ec)
      (TM2Spec.fst natEnc polyEnc)) tmNatIsZero).spaceOf x ≤ 200 * L := by
    refine le_trans (comp_s _ tmNatIsZero x hpK_s (tmNatIsZero_cost x.1.1).2 (l := 16 * L)
      (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L] at hIn ⊢; omega)) ?_
    dsimp only [L]; omega
  have hDone_t : (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst (pairBitEnc natEnc polyEnc) ec)
      (TM2Spec.snd natEnc polyEnc)) (tmInr ea polyEnc)).timeOf x ≤ 1400 * L := by
    refine le_trans (comp_t _ (tmInr ea polyEnc) x hpAcc_t (tmInr_timeOf_le ea polyEnc x.1.2) (l := 16 * L)
      (by dsimp only [ea]; simp only [sumBitEnc, List.length_cons]; dsimp only [L] at hIn ⊢; omega)) ?_
    dsimp only [L]; omega
  have hDone_s : (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst (pairBitEnc natEnc polyEnc) ec)
      (TM2Spec.snd natEnc polyEnc)) (tmInr ea polyEnc)).spaceOf x ≤ 160 * L := by
    refine le_trans (comp_s _ (tmInr ea polyEnc) x hpAcc_s (tmInr_spaceOf_le ea polyEnc x.1.2) (l := 16 * L)
      (by dsimp only [ea]; simp only [sumBitEnc, List.length_cons]; dsimp only [L] at hIn ⊢; omega)) ?_
    dsimp only [L]; omega
  have hOutAll : (sumBitEnc (pairBitEnc (pairBitEnc natEnc polyEnc) ec) polyEnc (if decide (x.1.1 = 0) then .inr x.1.2
      else .inl ((x.1.1 - 1, f (x.1.1 - 1, x.2) :: x.1.2), x.2))).length ≤ 25 * L := by
    by_cases hz : x.1.1 = 0
    · simp only [hz, decide_true, ↓reduceIte, sumBitEnc, List.length_cons]; dsimp only [L]; omega
    · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte, sumBitEnc, List.length_cons,
        pairBitEnc_length, polyEnc_cons_length]
      have hw := hwf hz; dsimp only [L] at hP hw ⊢; omega
  dsimp only [tmBuildListStep, TM2Spec.weaken]
  constructor
  · have hBr : (if decide (x.1.1 = 0) then
        (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst (pairBitEnc natEnc polyEnc) ec)
          (TM2Spec.snd natEnc polyEnc)) (tmInr ea polyEnc)).timeOf x
      else (TM2Spec.comp
        (TM2Spec.pair
          (TM2Spec.pair
            (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst (pairBitEnc natEnc polyEnc) ec) (TM2Spec.fst natEnc polyEnc)) tmNatPred)
            (TM2Spec.comp
              (TM2Spec.pair
                (TM2Spec.comp (TM2Spec.pair
                  (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst (pairBitEnc natEnc polyEnc) ec) (TM2Spec.fst natEnc polyEnc)) tmNatPred)
                  (TM2Spec.snd (pairBitEnc natEnc polyEnc) ec)) M_f)
                (TM2Spec.comp (TM2Spec.fst (pairBitEnc natEnc polyEnc) ec) (TM2Spec.snd natEnc polyEnc)))
              (tmListCons natEnc)))
          (TM2Spec.snd (pairBitEnc natEnc polyEnc) ec))
        (tmInl ea polyEnc)).timeOf x) ≤ 64 * tf + 420000 * L := by
      by_cases hz : x.1.1 = 0
      · simp only [hz, decide_true, ↓reduceIte]; exact le_trans hDone_t (by omega)
      · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hw := hwf hz
        have hpKm1 := comp_t _ tmNatPred x hpK_t (tmNatPred_cost x.1.1).1 (l := 16 * L)
          (by dsimp only [L] at hIn hP ⊢; omega)
        have hpValIn := pair_t _ _ x hpKm1 hpCtx_t (l := 16 * L)
          (by dsimp only [L] at hIn hP ⊢; omega)
        have hVal := comp_t _ M_f x hpValIn (htf hz) (l := 20 * L)
          (by simp only [pairBitEnc_length]; dsimp only [L] at hIn hP hw ⊢; omega)
        have hpCons := pair_t _ _ x hVal hpAcc_t (l := 20 * L)
          (by dsimp only [L] at hIn hw ⊢; omega)
        have hCons_t : (tmListCons natEnc).timeOf (f (x.1.1 - 1, x.2), x.1.2) ≤ 14 * L := by
          have h := tmListCons_timeOf_le natEnc (f (x.1.1 - 1, x.2), x.1.2)
          change _ ≤ 8 * (natEnc (f (x.1.1 - 1, x.2))).length + 4 * (polyEnc x.1.2).length + 14 at h
          dsimp only [L] at hw hL1 h ⊢; omega
        have hCons := comp_t _ (tmListCons natEnc) x hpCons hCons_t (l := 30 * L)
          (by change (pairBitEnc (pairBitEnc natEnc polyEnc) ec x).length +
                (pairBitEnc natEnc polyEnc (f (x.1.1 - 1, x.2), x.1.2)).length +
                (polyEnc (f (x.1.1 - 1, x.2) :: x.1.2)).length + 1 ≤ 30 * L
              simp only [pairBitEnc_length, polyEnc_cons_length]; dsimp only [L] at hIn hw ⊢; omega)
        have hpL := pair_t _ _ x hpKm1 hCons (l := 30 * L)
          (by change (pairBitEnc (pairBitEnc natEnc polyEnc) ec x).length +
                (natEnc (x.1.1 - 1)).length + (polyEnc (f (x.1.1 - 1, x.2) :: x.1.2)).length + 1 ≤ 30 * L
              simp only [polyEnc_cons_length]; dsimp only [L] at hIn hP hw ⊢; omega)
        have hpAll := pair_t _ _ x hpL hpCtx_t (l := 35 * L)
          (by change (pairBitEnc (pairBitEnc natEnc polyEnc) ec x).length +
                (pairBitEnc natEnc polyEnc (x.1.1 - 1, f (x.1.1 - 1, x.2) :: x.1.2)).length + (ec x.2).length + 1 ≤ 35 * L
              simp only [pairBitEnc_length, polyEnc_cons_length]; dsimp only [L] at hIn hP hw ⊢; omega)
        have hInl_t : (tmInl ea polyEnc).timeOf ((x.1.1 - 1, f (x.1.1 - 1, x.2) :: x.1.2), x.2) ≤ 110 * L := by
          have h := tmInl_timeOf_le ea polyEnc ((x.1.1 - 1, f (x.1.1 - 1, x.2) :: x.1.2), x.2)
          have hIn' : (ea ((x.1.1 - 1, f (x.1.1 - 1, x.2) :: x.1.2), x.2)).length ≤ 24 * L := by
            simp only [ea, pairBitEnc_length, polyEnc_cons_length]; dsimp only [L] at hP hw ⊢; omega
          omega
        refine le_trans (comp_t _ (tmInl ea polyEnc) x hpAll hInl_t (l := 65 * L)
          (by dsimp only [ea]; simp only [sumBitEnc, List.length_cons, pairBitEnc_length, polyEnc_cons_length]
              dsimp only [L] at hIn hP hw ⊢; omega)) ?_
        dsimp only [L] at hP hw ⊢; omega
    refine le_trans (cond_t _ _ _ x hIsZ_t hBr (l := 40 * L) (by omega)) ?_
    omega
  · have hBr : (if decide (x.1.1 = 0) then
        (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst (pairBitEnc natEnc polyEnc) ec)
          (TM2Spec.snd natEnc polyEnc)) (tmInr ea polyEnc)).spaceOf x
      else (TM2Spec.comp
        (TM2Spec.pair
          (TM2Spec.pair
            (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst (pairBitEnc natEnc polyEnc) ec) (TM2Spec.fst natEnc polyEnc)) tmNatPred)
            (TM2Spec.comp
              (TM2Spec.pair
                (TM2Spec.comp (TM2Spec.pair
                  (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst (pairBitEnc natEnc polyEnc) ec) (TM2Spec.fst natEnc polyEnc)) tmNatPred)
                  (TM2Spec.snd (pairBitEnc natEnc polyEnc) ec)) M_f)
                (TM2Spec.comp (TM2Spec.fst (pairBitEnc natEnc polyEnc) ec) (TM2Spec.snd natEnc polyEnc)))
              (tmListCons natEnc)))
          (TM2Spec.snd (pairBitEnc natEnc polyEnc) ec))
        (tmInl ea polyEnc)).spaceOf x) ≤ sf + 2100 * L := by
      by_cases hz : x.1.1 = 0
      · simp only [hz, decide_true, ↓reduceIte]; exact le_trans hDone_s (by omega)
      · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hw := hwf hz
        have hpKm1 := comp_s _ tmNatPred x hpK_s (tmNatPred_cost x.1.1).2 (l := 16 * L)
          (by dsimp only [L] at hIn hP ⊢; omega)
        have hpValIn := pair_s _ _ x hpKm1 hpCtx_s (l := 16 * L)
          (by dsimp only [L] at hIn hP ⊢; omega)
        have hVal := comp_s _ M_f x hpValIn (hsf hz) (l := 20 * L)
          (by simp only [pairBitEnc_length]; dsimp only [L] at hIn hP hw ⊢; omega)
        have hpCons := pair_s _ _ x hVal hpAcc_s (l := 20 * L)
          (by dsimp only [L] at hIn hw ⊢; omega)
        have hCons_s : (tmListCons natEnc).spaceOf (f (x.1.1 - 1, x.2), x.1.2) ≤ 10 * L := by
          have h := tmListCons_spaceOf_le natEnc (f (x.1.1 - 1, x.2), x.1.2)
          change _ ≤ 6 * (natEnc (f (x.1.1 - 1, x.2))).length + 3 * (polyEnc x.1.2).length + 7 at h
          dsimp only [L] at hw hL1 h ⊢; omega
        have hCons := comp_s _ (tmListCons natEnc) x hpCons hCons_s (l := 30 * L)
          (by change (pairBitEnc (pairBitEnc natEnc polyEnc) ec x).length +
                (pairBitEnc natEnc polyEnc (f (x.1.1 - 1, x.2), x.1.2)).length +
                (polyEnc (f (x.1.1 - 1, x.2) :: x.1.2)).length + 1 ≤ 30 * L
              simp only [pairBitEnc_length, polyEnc_cons_length]; dsimp only [L] at hIn hw ⊢; omega)
        have hpL := pair_s _ _ x hpKm1 hCons (l := 30 * L)
          (by change (pairBitEnc (pairBitEnc natEnc polyEnc) ec x).length +
                (natEnc (x.1.1 - 1)).length + (polyEnc (f (x.1.1 - 1, x.2) :: x.1.2)).length + 1 ≤ 30 * L
              simp only [polyEnc_cons_length]; dsimp only [L] at hIn hP hw ⊢; omega)
        have hpAll := pair_s _ _ x hpL hpCtx_s (l := 35 * L)
          (by change (pairBitEnc (pairBitEnc natEnc polyEnc) ec x).length +
                (pairBitEnc natEnc polyEnc (x.1.1 - 1, f (x.1.1 - 1, x.2) :: x.1.2)).length + (ec x.2).length + 1 ≤ 35 * L
              simp only [pairBitEnc_length, polyEnc_cons_length]; dsimp only [L] at hIn hP hw ⊢; omega)
        have hInl_s : (tmInl ea polyEnc).spaceOf ((x.1.1 - 1, f (x.1.1 - 1, x.2) :: x.1.2), x.2) ≤ 80 * L := by
          have h := tmInl_spaceOf_le ea polyEnc ((x.1.1 - 1, f (x.1.1 - 1, x.2) :: x.1.2), x.2)
          have hIn' : (ea ((x.1.1 - 1, f (x.1.1 - 1, x.2) :: x.1.2), x.2)).length ≤ 24 * L := by
            simp only [ea, pairBitEnc_length, polyEnc_cons_length]; dsimp only [L] at hP hw ⊢; omega
          omega
        refine le_trans (comp_s _ (tmInl ea polyEnc) x hpAll hInl_s (l := 65 * L)
          (by dsimp only [ea]; simp only [sumBitEnc, List.length_cons, pairBitEnc_length, polyEnc_cons_length]
              dsimp only [L] at hIn hP hw ⊢; omega)) ?_
        dsimp only [L] at hP hw ⊢; omega
    refine le_trans (cond_s _ _ _ x hIsZ_s hBr (l := 40 * L) (by omega)) ?_
    omega

private noncomputable def tmBuildListLoop {γ : Type} {ec : γ → List Bool} {f : ℕ × γ → ℕ}
    (M_f : TM2Spec (pairBitEnc natEnc ec) natEnc f)
    (T_f S_f W_f : ℕ × γ → ℕ)
    (hT : ∀ j r ctx, j < r → M_f.timeOf (j, ctx) ≤ T_f (r, ctx))
    (hS : ∀ j r ctx, j < r → M_f.spaceOf (j, ctx) ≤ S_f (r, ctx))
    (hW : ∀ j r ctx, j < r → (natEnc (f (j, ctx))).length ≤ W_f (r, ctx)) :
    TM2Spec (pairBitEnc (pairBitEnc natEnc polyEnc) ec) polyEnc
      (fun x => buildListAux f x.2 x.1.1 x.1.2) :=
  let ea := pairBitEnc (pairBitEnc natEnc polyEnc) ec
  let Lmax : (ℕ × List ℕ) × γ → ℕ := fun x =>
    (natEnc x.1.1).length + (polyEnc x.1.2).length + x.1.1 * (2 * W_f (x.1.1, x.2) + 2) +
      (ec x.2).length + W_f (x.1.1, x.2) + 1
  tmLoopBounded (fun x => buildListAux f x.2 x.1.1 x.1.2) (tmBuildListStep M_f)
    (fun x => (x.1.1 + 1) * (256 * T_f (x.1.1, x.2) + 1750000 * Lmax x))
    (fun x => S_f (x.1.1, x.2) + 2700 * Lmax x)
    (fun x0 => by
      set r0 := x0.1.1
      set c0 := x0.2
      set W0 := W_f (r0, c0)
      set Lm := Lmax x0
      let I : (ℕ × List ℕ) × γ → Prop := fun y =>
        y.2 = c0 ∧ y.1.1 ≤ r0 ∧
        (polyEnc y.1.2).length + y.1.1 * (2 * W0 + 2) ≤ (polyEnc x0.1.2).length + r0 * (2 * W0 + 2)
      let Φ : (ℕ × List ℕ) × γ → ℕ := fun y => y.1.1
      refine loopTrace_of_measure I Φ (fun y => buildListAux f y.2 y.1.1 y.1.2)
        (256 * T_f (r0, c0) + 1750000 * Lm)
        (S_f (r0, c0) + 2700 * Lm)
        (fun y hy => by
          rcases hy with ⟨hyc, hyk, hypoly⟩
          have hykL : (natEnc y.1.1).length ≤ (natEnc r0).length := natEnc_length_mono hyk
          have hpoly_le : (polyEnc y.1.2).length ≤ (polyEnc x0.1.2).length + r0 * (2 * W0 + 2) := by omega
          have hyL : (natEnc y.1.1).length + (polyEnc y.1.2).length + (ec y.2).length + W0 + 1 ≤ Lm := by
            have hLm_eq : Lm = (natEnc r0).length + (polyEnc x0.1.2).length + r0 * (2 * W0 + 2) +
                (ec c0).length + W0 + 1 := rfl
            rw [hyc, hLm_eq]; omega
          have hLm1 : 1 ≤ Lm := by dsimp only [Lm, Lmax]; omega
          have hst := tmBuildListStep_cost M_f y (tf := T_f (r0, c0)) (sf := S_f (r0, c0)) (wf := W0)
            (fun hz => by rw [hyc]; exact hT (y.1.1 - 1) r0 c0 (by omega))
            (fun hz => by rw [hyc]; exact hS (y.1.1 - 1) r0 c0 (by omega))
            (fun hz => by rw [hyc]; exact hW (y.1.1 - 1) r0 c0 (by omega))
          dsimp only at hst
          have hInL : (pairBitEnc (pairBitEnc natEnc polyEnc) ec y).length ≤ 10 * Lm := by
            simp only [pairBitEnc_length]; omega
          have hOutL : (match buildListStepFn f y with
              | .inl y' => (pairBitEnc (pairBitEnc natEnc polyEnc) ec y').length | .inr b => (polyEnc b).length) ≤ 25 * Lm := by
            dsimp only [buildListStepFn]
            by_cases hz : y.1.1 = 0
            · simp only [hz, decide_true, ↓reduceIte]; omega
            · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte,
                pairBitEnc_length, polyEnc_cons_length]
              have hp := natEnc_length_sub_le y.1.1 1
              have hw : (natEnc (f (y.1.1 - 1, c0))).length ≤ W0 := hW (y.1.1 - 1) r0 c0 (by omega)
              have hLm_eq : Lm = (natEnc r0).length + (polyEnc x0.1.2).length + r0 * (2 * W0 + 2) +
                  (ec c0).length + W0 + 1 := rfl
              rw [hyc, hLm_eq]; linarith only [hp, hw, hykL, hpoly_le]
          refine ⟨?_, ?_, ?_⟩
          · have h1 := Nat.mul_le_mul_left 1720000 hyL
            have hst1 := hst.1
            have h2 : 2 * (tmBuildListStep M_f).timeOf y ≤ 256 * T_f (r0, c0) + 1720000 * Lm := by
              linarith only [hst1, h1]
            cases hstf : buildListStepFn f y <;> rw [hstf] at hOutL <;> linarith only [h2, hInL, hOutL, hLm1]
          · have h1 := Nat.mul_le_mul_left 2500 hyL
            have hst2 := hst.2
            have hs_step : (tmBuildListStep M_f).spaceOf y ≤ S_f (r0, c0) + 2700 * Lm := by
              linarith only [hst2, h1]
            have hs_in : (pairBitEnc (pairBitEnc natEnc polyEnc) ec y).length ≤ S_f (r0, c0) + 2700 * Lm :=
              le_trans hInL (by omega)
            cases hstf : buildListStepFn f y <;> rw [hstf] at hOutL <;>
              exact max_le hs_step (max_le hs_in (le_trans hOutL (by omega)))
          · dsimp only [buildListStepFn]
            by_cases hz : y.1.1 = 0
            · simp only [hz, decide_true, ↓reduceIte, buildListAux]
            · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte]
              have hkm1 : y.1.1 - 1 + 1 = y.1.1 := by omega
              have hwk : (natEnc (f (y.1.1 - 1, y.2))).length ≤ W0 := by
                rw [hyc]; exact hW (y.1.1 - 1) r0 c0 (by omega)
              have hstep_poly : (polyEnc (f (y.1.1 - 1, y.2) :: y.1.2)).length + (y.1.1 - 1) * (2 * W0 + 2) ≤
                  (polyEnc y.1.2).length + y.1.1 * (2 * W0 + 2) := by
                rw [polyEnc_cons_length]
                have heq : y.1.1 * (2 * W0 + 2) = (y.1.1 - 1) * (2 * W0 + 2) + (2 * W0 + 2) := by
                  conv_lhs => rw [← hkm1, Nat.add_mul, Nat.one_mul]
                omega
              refine ⟨⟨hyc, le_trans (Nat.sub_le _ 1) hyk, le_trans hstep_poly hypoly⟩, ?_, by dsimp only [Φ]; omega⟩
              conv_rhs => rw [← hkm1, buildListAux])
        x0 ⟨rfl, le_rfl, le_rfl⟩)

/-- Generic length-`r` list builder `(r, ctx) ↦ (List.range r).map (fun j => f (j, ctx))`. -/
private noncomputable def tmBuildList {γ : Type} {ec : γ → List Bool} {f : ℕ × γ → ℕ}
    (M_f : TM2Spec (pairBitEnc natEnc ec) natEnc f)
    (T_f S_f W_f : ℕ × γ → ℕ)
    (hT : ∀ j r ctx, j < r → M_f.timeOf (j, ctx) ≤ T_f (r, ctx))
    (hS : ∀ j r ctx, j < r → M_f.spaceOf (j, ctx) ≤ S_f (r, ctx))
    (hW : ∀ j r ctx, j < r → (natEnc (f (j, ctx))).length ≤ W_f (r, ctx)) :
    TM2Spec (pairBitEnc natEnc ec) polyEnc (fun x => (List.range x.1).map (fun j => f (j, x.2))) :=
  let mInit := TM2Spec.pair
    (TM2Spec.pair (TM2Spec.fst natEnc ec) (tmListNil (pairBitEnc natEnc ec) natEnc))
    (TM2Spec.snd natEnc ec)
  let mFull := TM2Spec.comp mInit (tmBuildListLoop M_f T_f S_f W_f hT hS hW)
  mFull.weaken (fun x => by dsimp only; rw [buildListAux_eq, List.append_nil])
    mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmBuildList_cost {γ : Type} {ec : γ → List Bool} {f : ℕ × γ → ℕ}
    (M_f : TM2Spec (pairBitEnc natEnc ec) natEnc f)
    (T_f S_f W_f : ℕ × γ → ℕ)
    (hT : ∀ j r ctx, j < r → M_f.timeOf (j, ctx) ≤ T_f (r, ctx))
    (hS : ∀ j r ctx, j < r → M_f.spaceOf (j, ctx) ≤ S_f (r, ctx))
    (hW : ∀ j r ctx, j < r → (natEnc (f (j, ctx))).length ≤ W_f (r, ctx))
    (x : ℕ × γ) :
    let Lm := (natEnc x.1).length + x.1 * (2 * W_f x + 2) + (ec x.2).length + W_f x + 1
    (tmBuildList M_f T_f S_f W_f hT hS hW).timeOf x ≤
      (x.1 + 1) * (512 * T_f x + 3700000 * Lm) ∧
    (tmBuildList M_f T_f S_f W_f hT hS hW).spaceOf x ≤ S_f x + 3200 * Lm := by
  intro Lm
  have hLm1 : 1 ≤ Lm := by dsimp only [Lm]; omega
  have hIn : (pairBitEnc natEnc ec x).length ≤ 4 * Lm := by
    simp only [pairBitEnc_length, Lm]; omega
  have hOut : (polyEnc ((List.range x.1).map (fun j => f (j, x.2)))).length ≤ x.1 * (2 * W_f x + 2) := by
    have hmem : ∀ c ∈ (List.range x.1).map (fun j => f (j, x.2)), (natEnc c).length ≤ W_f x := by
      intro c hc
      rcases List.mem_map.mp hc with ⟨j, hj, rfl⟩
      exact hW j x.1 x.2 (List.mem_range.mp hj)
    have h1 := polyEnc_length_le hmem
    simp only [List.length_map, List.length_range] at h1
    exact h1
  have hMid : (pairBitEnc (pairBitEnc natEnc polyEnc) ec ((x.1, []), x.2)).length ≤ 10 * Lm := by
    simp only [pairBitEnc_length, polyEnc, listBitEnc, List.length_nil, Lm]; omega
  have hInit_t : (TM2Spec.pair
      (TM2Spec.pair (TM2Spec.fst natEnc ec) (tmListNil (pairBitEnc natEnc ec) natEnc))
      (TM2Spec.snd natEnc ec)).timeOf x ≤ 1000 * Lm := by
    have hpL := pair_t (TM2Spec.fst natEnc ec) (tmListNil (pairBitEnc natEnc ec) natEnc) x
      le_rfl (tmListNil_timeOf_le _ _ x) (l := 10 * Lm)
      (by simp only [pairBitEnc_length, listBitEnc, List.length_nil, Lm]; omega)
    refine le_trans (pair_t _ (TM2Spec.snd natEnc ec) x hpL le_rfl (l := 16 * Lm)
      (by simp only [pairBitEnc_length, listBitEnc, List.length_nil, Lm]; omega)) ?_
    simp only [tm2Spec_fst_timeOf, tm2Spec_snd_timeOf, pairBitEnc_length, Lm]; omega
  have hInit_s : (TM2Spec.pair
      (TM2Spec.pair (TM2Spec.fst natEnc ec) (tmListNil (pairBitEnc natEnc ec) natEnc))
      (TM2Spec.snd natEnc ec)).spaceOf x ≤ 200 * Lm := by
    have hpL := pair_s (TM2Spec.fst natEnc ec) (tmListNil (pairBitEnc natEnc ec) natEnc) x
      le_rfl (tmListNil_spaceOf_le _ _ x) (l := 10 * Lm)
      (by simp only [pairBitEnc_length, listBitEnc, List.length_nil, Lm]; omega)
    refine le_trans (pair_s _ (TM2Spec.snd natEnc ec) x hpL le_rfl (l := 16 * Lm)
      (by simp only [pairBitEnc_length, listBitEnc, List.length_nil, Lm]; omega)) ?_
    simp only [tm2Spec_fst_spaceOf, tm2Spec_snd_spaceOf, pairBitEnc_length, Lm]; omega
  dsimp only [tmBuildList, TM2Spec.weaken]
  have hAuxEq : buildListAux f x.2 x.1 [] = (List.range x.1).map (fun j => f (j, x.2)) := by
    rw [buildListAux_eq, List.append_nil]
  have hEta : (x.1, x.2) = x := rfl
  constructor
  · have hLoop_t : (tmBuildListLoop M_f T_f S_f W_f hT hS hW).timeOf ((x.1, []), x.2) ≤
        (x.1 + 1) * (256 * T_f x + 1750000 * Lm) + 60 * Lm := by
      dsimp only [tmBuildListLoop]
      rw [tmLoopBounded_timeOf, hAuxEq]
      have hzero : (polyEnc ([] : List ℕ)).length = 0 := rfl
      simp only [hzero, add_zero]
      have hLm_eq : (natEnc x.1).length + x.1 * (2 * W_f (x.1, x.2) + 2) + (ec x.2).length + W_f (x.1, x.2) + 1 = Lm := rfl
      have hTf_eq : T_f (x.1, x.2) = T_f x := rfl
      rw [hLm_eq, hTf_eq]
      have h1 : 4 * (pairBitEnc (pairBitEnc natEnc polyEnc) ec ((x.1, []), x.2)).length +
          4 * (polyEnc ((List.range x.1).map fun j => f (j, x.2))).length + 14 ≤ 60 * Lm := by
        dsimp only [Lm] at hMid hOut hLm1 ⊢; omega
      linarith only [h1]
    refine le_trans (comp_t _ _ x hInit_t hLoop_t (l := 18 * Lm)
      (by change (pairBitEnc natEnc ec x).length +
            (pairBitEnc (pairBitEnc natEnc polyEnc) ec ((x.1, []), x.2)).length +
            (polyEnc (buildListAux f x.2 x.1 [])).length + 1 ≤ 18 * Lm
          rw [hAuxEq]; dsimp only [Lm] at hIn hMid hOut hLm1 ⊢; omega)) ?_
    have h1 : 3000 * Lm ≤ (x.1 + 1) * (200000 * Lm) := by
      have hpos : 1 ≤ x.1 + 1 := Nat.succ_pos _
      have h2 := Nat.mul_le_mul_right (200000 * Lm) hpos
      have h3 : 1 * (200000 * Lm) = 200000 * Lm := Nat.one_mul _
      linarith only [h2, h3]
    have hdist : (x.1 + 1) * (512 * T_f x + 3700000 * Lm) =
        2 * ((x.1 + 1) * (256 * T_f x + 1750000 * Lm)) + (x.1 + 1) * (200000 * Lm) := by ring
    linarith only [h1, hdist]
  · have hLoop_s : (tmBuildListLoop M_f T_f S_f W_f hT hS hW).spaceOf ((x.1, []), x.2) ≤ S_f x + 2800 * Lm := by
      dsimp only [tmBuildListLoop]
      rw [tmLoopBounded_spaceOf, hAuxEq]
      have hzero : (polyEnc ([] : List ℕ)).length = 0 := rfl
      simp only [hzero, add_zero]
      have hLm_eq : (natEnc x.1).length + x.1 * (2 * W_f (x.1, x.2) + 2) + (ec x.2).length + W_f (x.1, x.2) + 1 = Lm := rfl
      have hSf_eq : S_f (x.1, x.2) = S_f x := rfl
      rw [hLm_eq, hSf_eq]
      have h1 : max (pairBitEnc (pairBitEnc natEnc polyEnc) ec ((x.1, []), x.2)).length
          (polyEnc ((List.range x.1).map fun j => f (j, x.2))).length ≤ 10 * Lm := by
        dsimp only [Lm] at hMid hOut hLm1 ⊢; omega
      have h2 : (pairBitEnc (pairBitEnc natEnc polyEnc) ec ((x.1, []), x.2)).length +
          (polyEnc ((List.range x.1).map fun j => f (j, x.2))).length + 1 ≤ 12 * Lm := by
        dsimp only [Lm] at hMid hOut hLm1 ⊢; omega
      have h3 : max (S_f x + 2700 * Lm)
          (max (pairBitEnc (pairBitEnc natEnc polyEnc) ec ((x.1, []), x.2)).length
            (polyEnc ((List.range x.1).map fun j => f (j, x.2))).length) ≤ S_f x + 2700 * Lm :=
        max_le le_rfl (by omega)
      linarith only [h2, h3]
    refine le_trans (comp_s _ _ x hInit_s hLoop_s (l := 18 * Lm)
      (by change (pairBitEnc natEnc ec x).length +
            (pairBitEnc (pairBitEnc natEnc polyEnc) ec ((x.1, []), x.2)).length +
            (polyEnc (buildListAux f x.2 x.1 [])).length + 1 ≤ 18 * Lm
          rw [hAuxEq]; dsimp only [Lm] at hIn hMid hOut hLm1 ⊢; omega)) ?_
    omega

private lemma natEnc_length_div2_lt {n : ℕ} (hn : n ≠ 0) :
    (natEnc (n / 2)).length < (natEnc n).length := by
  by_cases h1 : n = 1
  · subst h1; decide
  · have hge2 : 2 ≤ n := by omega
    have hdiv_ne : n / 2 ≠ 0 := by omega
    rw [natEnc_length_eq_log2_add_one hdiv_ne, natEnc_length_eq_log2_add_one hn]
    have hlog : Nat.log 2 n = Nat.log 2 (n / 2) + 1 := Nat.log_of_one_lt_of_le (by norm_num) hge2
    omega

private lemma comp_s_flat {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec eb ec g) (a : α)
    {s1 s2 l s : ℕ} (h1 : M₁.spaceOf a ≤ s1) (h2 : M₂.spaceOf (f a) ≤ s2)
    (hl : (ea a).length + (eb (f a)).length + (ec (g (f a))).length + 1 ≤ l)
    (hs1 : s1 + 2 * l ≤ s) (hs2 : s2 + 2 * l ≤ s) :
    (TM2Spec.comp M₁ M₂).spaceOf a ≤ s := by
  rw [tm2Spec_comp_spaceOf]
  have hlen : max (ea a).length (max (eb (f a)).length (ec (g (f a))).length) ≤ l :=
    max_le (by omega) (max_le (by omega) (by omega))
  have hm : max (M₁.spaceOf a) (max (M₂.spaceOf (f a)) (max (ea a).length (max (eb (f a)).length (ec (g (f a))).length))) ≤
      max s1 (max s2 l) := max_le_max h1 (max_le_max h2 hlen)
  have htail : 1 + (ea a).length + (ec (g (f a))).length ≤ l := by omega
  have hmax : max s1 (max s2 l) + l ≤ s := by
    refine le_trans (Nat.add_le_add_right (max_le (by omega) (max_le (by omega) (by omega : l ≤ max s1 (max s2 l)))) l) ?_
    rcases le_total s2 l with h2l | hl2
    · rw [max_eq_right h2l]
      rcases le_total s1 l with h1l | hl1
      · rw [max_eq_right h1l]; omega
      · rw [max_eq_left hl1]; omega
    · rw [max_eq_left hl2]
      rcases le_total s1 s2 with h12 | h21
      · rw [max_eq_right h12]; omega
      · rw [max_eq_left h21]; omega
  omega

private lemma pair_s_flat {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ} (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec ea ec g) (a : α)
    {s1 s2 l s : ℕ} (h1 : M₁.spaceOf a ≤ s1) (h2 : M₂.spaceOf a ≤ s2)
    (hl : (ea a).length + (eb (f a)).length + (ec (g a)).length + 1 ≤ l)
    (hs1 : s1 + 5 * l ≤ s) (hs2 : s2 + 5 * l ≤ s) :
    (TM2Spec.pair M₁ M₂).spaceOf a ≤ s := by
  rw [tm2Spec_pair_spaceOf]
  have hlen : max (2 * (ea a).length) (max (eb (f a)).length (ec (g a)).length + (ea a).length) ≤ 2 * l :=
    max_le (by omega) (by
      have : max (eb (f a)).length (ec (g a)).length ≤ (eb (f a)).length + (ec (g a)).length :=
        max_le (by omega) (by omega)
      omega)
  have hm : max (M₂.spaceOf a + (ea a).length)
      (max (M₁.spaceOf a) (max (2 * (ea a).length) (max (eb (f a)).length (ec (g a)).length + (ea a).length))) ≤
      max (s2 + l) (max s1 (2 * l)) :=
    max_le_max (by omega) (max_le_max h1 hlen)
  have htail : 1 + (ea a).length + (2 * (eb (f a)).length + 2 + (ec (g a)).length) ≤ 3 * l := by omega
  have hmax : max (s2 + l) (max s1 (2 * l)) + 3 * l ≤ s := by
    rcases le_total s1 (2 * l) with h1l | hl1
    · rw [max_eq_right h1l]
      rcases le_total (s2 + l) (2 * l) with h2l | hl2
      · rw [max_eq_right h2l]; omega
      · rw [max_eq_left hl2]; omega
    · rw [max_eq_left hl1]
      rcases le_total (s2 + l) s1 with h21 | h12
      · rw [max_eq_right h21]; omega
      · rw [max_eq_left h12]; omega
  omega

private lemma cond_s_flat {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {p : α → Bool} {f g : α → β}
    (Mp : TM2Spec ea boolBitEnc p) (Mf : TM2Spec ea eb f) (Mg : TM2Spec ea eb g) (a : α)
    {sp sb l s : ℕ} (hp : Mp.spaceOf a ≤ sp)
    (hb : (if p a then Mf.spaceOf a else Mg.spaceOf a) ≤ sb)
    (hl : (ea a).length + (eb (if p a then f a else g a)).length + 1 ≤ l)
    (hsp : sp + 3 * l ≤ s) (hsb : sb + 3 * l ≤ s) :
    (TM2Spec.cond Mp Mf Mg).spaceOf a ≤ s := by
  rw [tm2Spec_cond_spaceOf]
  have hlen : max (2 * (ea a).length) (eb (if p a then f a else g a)).length ≤ 2 * l :=
    max_le (by omega) (by omega)
  have hm : max (Mp.spaceOf a + (ea a).length)
      (max (if p a then Mf.spaceOf a else Mg.spaceOf a)
        (max (2 * (ea a).length) (eb (if p a then f a else g a)).length)) ≤
      max (sp + l) (max sb (2 * l)) :=
    max_le_max (by omega) (max_le_max hb hlen)
  have htail : 1 + (ea a).length + (eb (if p a then f a else g a)).length ≤ l := by omega
  have hmax : max (sp + l) (max sb (2 * l)) + l ≤ s := by
    rcases le_total sb (2 * l) with hbl | hlb
    · rw [max_eq_right hbl]
      rcases le_total (sp + l) (2 * l) with hpl | hlp
      · rw [max_eq_right hpl]; omega
      · rw [max_eq_left hlp]; omega
    · rw [max_eq_left hlb]
      rcases le_total (sp + l) sb with hpb | hbp
      · rw [max_eq_right hpb]; omega
      · rw [max_eq_left hbp]; omega
  omega

end CoreCombinators

/-! ## Section 2: Number-Theoretic AKS Sub-Machines -/

section NumberTheoryMachines

/-! ### Capped Multiplication `(a, (b, lim)) ↦ min (a * b) (lim + 1)` -/

private noncomputable def tmCappedMul (M : MulSpec) :
    TM2Spec nat3Enc natEnc (fun x => min (x.1 * x.2.1) (x.2.2 + 1)) :=
  TM2Spec.comp
    (TM2Spec.pair
      (TM2Spec.comp (TM2Spec.pair tmProj3_1 tmProj3_2) (tmNatMul M))
      (TM2Spec.comp tmProj3_3 tmNatSucc))
    tmNatMin

private lemma tmCappedMul_cost (M : MulSpec) (x : ℕ × (ℕ × ℕ)) :
    let L := (natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
    (tmCappedMul M).timeOf x ≤
      16 * M.time ((natEnc x.1).length + (natEnc x.2.1).length) + 30000 * L ∧
    (tmCappedMul M).spaceOf x ≤
      M.time ((natEnc x.1).length + (natEnc x.2.1).length) * maxPushCount M.tm + 1000 * L := by
  intro L
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hp3 := tmProj3_cost x
  have hmulL := natEnc_length_mul_le x.1 x.2.1
  have hsuccL := natEnc_length_succ_le x.2.2
  have hminL : (natEnc (min (x.1 * x.2.1) (x.2.2 + 1))).length ≤ (natEnc x.2.2).length + 1 :=
    le_trans (natEnc_length_mono (min_le_right _ _)) hsuccL
  let mt := M.time ((natEnc x.1).length + (natEnc x.2.1).length)
  let ms := mt * maxPushCount M.tm
  dsimp only [tmCappedMul]
  constructor
  · have hp12 := pair_t tmProj3_1 tmProj3_2 x hp3.1 hp3.2.2.1 (l := 12 * L)
      (by simp only [nat3Enc_length, L]; omega)
    have hmt : (tmNatMul M).timeOf (x.1, x.2.1) ≤ 2 * mt + 82 * L := by
      have h := tmNatMul_timeOf_le M (x.1, x.2.1); dsimp only [L, mt] at h ⊢; omega
    have hmul := comp_t _ (tmNatMul M) x hp12 hmt (l := 16 * L)
      (by simp only [pairBitEnc_length, L] at hmulL ⊢; omega)
    have hsucc := comp_t tmProj3_3 tmNatSucc x hp3.2.2.2.2.1 (tmNatSucc_cost x.2.2).1 (l := 12 * L)
      (by simp only [nat3Enc_length, L] at hsuccL ⊢; omega)
    have hpAll := pair_t _ _ x hmul hsucc (l := 16 * L)
      (by simp only [nat3Enc_length, L] at hmulL hsuccL ⊢; omega)
    have hmin_t : tmNatMin.timeOf (x.1 * x.2.1, x.2.2 + 1) ≤ 1300 * L := by
      have h := (tmNatMin_cost (x.1 * x.2.1, x.2.2 + 1)).1; dsimp only [L] at h hmulL hsuccL ⊢; omega
    refine le_trans (comp_t _ tmNatMin x hpAll hmin_t (l := 16 * L)
      (by simp only [pairBitEnc_length, L] at hmulL hsuccL hminL ⊢; omega)) ?_
    dsimp only [L, mt]; omega
  · have hp12 := pair_s_flat tmProj3_1 tmProj3_2 x hp3.2.1 hp3.2.2.2.1 (l := 12 * L) (s := 250 * L)
      (by simp only [nat3Enc_length, L]; omega) (by omega) (by omega)
    have hms : (tmNatMul M).spaceOf (x.1, x.2.1) ≤ ms + 26 * L := by
      have h := tmNatMul_spaceOf_le M (x.1, x.2.1); dsimp only [L, ms, mt] at h ⊢; omega
    have hmul := comp_s_flat _ (tmNatMul M) x hp12 hms (l := 16 * L) (s := ms + 450 * L)
      (by simp only [pairBitEnc_length, L] at hmulL ⊢; omega) (by omega) (by omega)
    have hsucc := comp_s_flat tmProj3_3 tmNatSucc x hp3.2.2.2.2.2 (tmNatSucc_cost x.2.2).2 (l := 12 * L) (s := 200 * L)
      (by simp only [nat3Enc_length, L] at hsuccL ⊢; omega) (by omega) (by dsimp only [L]; omega)
    have hpAll := pair_s_flat _ _ x hmul hsucc (l := 16 * L) (s := ms + 750 * L)
      (by simp only [nat3Enc_length, L] at hmulL hsuccL ⊢; omega) (by omega) (by omega)
    have hmin_s : tmNatMin.spaceOf (x.1 * x.2.1, x.2.2 + 1) ≤ 180 * L := by
      have h := (tmNatMin_cost (x.1 * x.2.1, x.2.2 + 1)).2; dsimp only [L] at h hmulL hsuccL ⊢; omega
    exact comp_s_flat _ tmNatMin x hpAll hmin_s (l := 16 * L) (s := ms + 1000 * L)
      (by simp only [pairBitEnc_length, L] at hmulL hsuccL hminL ⊢; omega) (by linarith only []) (by linarith only [])

attribute [irreducible] tmCappedMul

/-! ### Capped Binary Exponentiation `(a, (e, lim)) ↦ min (a ^ e) (lim + 1)` -/

private lemma min_mul_min (a b m : ℕ) : min (min a m * min b m) m = min (a * b) m := by
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  by_cases hm : m = 0
  · subst hm; simp
  by_cases ham : a ≤ m
  · by_cases hbm : b ≤ m
    · rw [min_eq_left ham, min_eq_left hbm]
    · have h1 : m ≤ a * b := le_trans (by omega : m ≤ 1 * m) (Nat.mul_le_mul (by omega) (by omega))
      have h2 : m ≤ min a m * min b m := by
        rw [min_eq_left ham, min_eq_right (by omega : m ≤ b)]
        exact le_trans (by omega : m ≤ 1 * m) (Nat.mul_le_mul (by omega) le_rfl)
      rw [min_eq_right h1, min_eq_right h2]
  · have h1 : m ≤ a * b := le_trans (by omega : m ≤ m * 1) (Nat.mul_le_mul (by omega) (by omega))
    have h2 : m ≤ min a m * min b m := by
      rw [min_eq_right (by omega : m ≤ a)]
      have hbm : 1 ≤ min b m := le_min (by omega) (by omega)
      exact le_trans (by omega : m ≤ m * 1) (Nat.mul_le_mul le_rfl hbm)
    rw [min_eq_right h1, min_eq_right h2]

private lemma min_pow_min (a e m : ℕ) : min (min a m ^ e) m = min (a ^ e) m := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, pow_succ, ← min_mul_min (min a m ^ e) (min a m) m, ih, min_eq_left (min_le_right _ _),
      min_mul_min]

private def cappedPowAux (lim acc base : ℕ) : ℕ → ℕ
  | 0 => acc
  | e + 1 =>
    let e' := e + 1
    let acc' := if e' % 2 = 1 then min (acc * base) (lim + 1) else acc
    let base' := min (base * base) (lim + 1)
    cappedPowAux lim acc' base' (e' / 2)
termination_by e => e
decreasing_by exact Nat.div_lt_self (Nat.succ_pos e) (by norm_num)

private lemma cappedPowAux_eq (lim acc base e : ℕ) (hacc : acc ≤ lim + 1) :
    cappedPowAux lim acc base e = min (acc * base ^ e) (lim + 1) := by
  induction e using Nat.strong_induction_on generalizing acc base with
  | h e ih =>
    cases e with
    | zero =>
      simp only [cappedPowAux, pow_zero, mul_one, min_eq_left hacc]
    | succ e =>
      unfold cappedPowAux
      dsimp only
      have hlt : (e + 1) / 2 < e + 1 := Nat.div_lt_self (Nat.succ_pos e) (by norm_num)
      have hacc' : (if (e + 1) % 2 = 1 then min (acc * base) (lim + 1) else acc) ≤ lim + 1 := by
        split_ifs
        · exact min_le_right _ _
        · exact hacc
      rw [ih _ hlt _ _ hacc']
      have hmod : e + 1 = 2 * ((e + 1) / 2) + (e + 1) % 2 := (Nat.div_add_mod (e + 1) 2).symm
      by_cases hodd : (e + 1) % 2 = 1
      · simp only [hodd, ↓reduceIte]
        have heq : min (min (acc * base) (lim + 1) * min (base * base) (lim + 1) ^ ((e + 1) / 2)) (lim + 1) =
            min ((acc * base) * (base * base) ^ ((e + 1) / 2)) (lim + 1) := by
          rw [← min_mul_min (min (acc * base) (lim + 1)) (min (base * base) (lim + 1) ^ ((e + 1) / 2)) (lim + 1),
            min_eq_left (min_le_right _ _), min_pow_min, min_mul_min]
        rw [heq]
        congr 1
        have hpow : base ^ (e + 1) = base * (base * base) ^ ((e + 1) / 2) := by
          conv_lhs => rw [hmod, hodd]
          rw [pow_add, pow_one, pow_mul, sq, mul_comm]
        rw [hpow, mul_assoc]
      · simp only [hodd, ↓reduceIte]
        have hev : (e + 1) % 2 = 0 := by omega
        have heq : min (acc * min (base * base) (lim + 1) ^ ((e + 1) / 2)) (lim + 1) =
            min (acc * (base * base) ^ ((e + 1) / 2)) (lim + 1) := by
          rw [← min_mul_min acc (min (base * base) (lim + 1) ^ ((e + 1) / 2)) (lim + 1),
            min_pow_min, min_mul_min]
        rw [heq]
        congr 1
        have hpow : base ^ (e + 1) = (base * base) ^ ((e + 1) / 2) := by
          conv_lhs => rw [hmod, hev]
          rw [add_zero, pow_mul, sq]
        rw [hpow]

private def cappedPowStepFn (x : (ℕ × ℕ) × (ℕ × ℕ)) : ((ℕ × ℕ) × (ℕ × ℕ)) ⊕ ℕ :=
  if decide (x.2.1 = 0) then .inr x.1.1
  else .inl
    ((if decide (x.2.1 % 2 = 1) then min (x.1.1 * x.1.2) (x.2.2 + 1) else x.1.1,
      min (x.1.2 * x.1.2) (x.2.2 + 1)),
     (x.2.1 / 2, x.2.2))

private noncomputable def tmCappedPowStep (M : MulSpec) :
    TM2Spec nat4Enc (sumBitEnc nat4Enc natEnc) cappedPowStepFn :=
  let mAcc' := TM2Spec.cond
    (TM2Spec.comp tmProj4_3 tmNatMod2)
    (TM2Spec.comp (TM2Spec.pair tmProj4_1 (TM2Spec.pair tmProj4_2 tmProj4_4)) (tmCappedMul M))
    tmProj4_1
  let mBase' := TM2Spec.comp (TM2Spec.pair tmProj4_2 (TM2Spec.pair tmProj4_2 tmProj4_4)) (tmCappedMul M)
  let mNext := TM2Spec.comp
    (TM2Spec.pair (TM2Spec.pair mAcc' mBase')
      (TM2Spec.pair (TM2Spec.comp tmProj4_3 tmNatShiftR1) tmProj4_4))
    (tmInl nat4Enc natEnc)
  TM2Spec.cond
    (TM2Spec.comp tmProj4_3 tmNatIsZero)
    (TM2Spec.comp tmProj4_1 (tmInr nat4Enc natEnc))
    mNext

private lemma tmCappedPowStep_cost (M : MulSpec) (x : (ℕ × ℕ) × (ℕ × ℕ)) {mt : ℕ}
    (hmt1 : M.time ((natEnc x.1.1).length + (natEnc x.1.2).length) ≤ mt)
    (hmt2 : M.time ((natEnc x.1.2).length + (natEnc x.1.2).length) ≤ mt) :
    let L := (natEnc x.1.1).length + (natEnc x.1.2).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
    (tmCappedPowStep M).timeOf x ≤ 1536 * mt + 7500000 * L ∧
    (tmCappedPowStep M).spaceOf x ≤ mt * maxPushCount M.tm + 6000 * L := by
  intro L
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hp4 := tmProj4_cost x
  change tmProj4_1.timeOf x ≤ 400 * L ∧ tmProj4_1.spaceOf x ≤ 80 * L ∧
    tmProj4_2.timeOf x ≤ 400 * L ∧ tmProj4_2.spaceOf x ≤ 80 * L ∧
    tmProj4_3.timeOf x ≤ 400 * L ∧ tmProj4_3.spaceOf x ≤ 80 * L ∧
    tmProj4_4.timeOf x ≤ 400 * L ∧ tmProj4_4.spaceOf x ≤ 80 * L at hp4
  let ms := mt * maxPushCount M.tm
  have hIn : (nat4Enc x).length ≤ 14 * L := by simp only [nat4Enc_length, L]; omega
  have hacc1L : (natEnc (min (x.1.1 * x.1.2) (x.2.2 + 1))).length ≤ (natEnc x.2.2).length + 1 :=
    le_trans (natEnc_length_mono (min_le_right _ _)) (natEnc_length_succ_le x.2.2)
  have hbase1L : (natEnc (min (x.1.2 * x.1.2) (x.2.2 + 1))).length ≤ (natEnc x.2.2).length + 1 :=
    le_trans (natEnc_length_mono (min_le_right _ _)) (natEnc_length_succ_le x.2.2)
  have haccL : (natEnc (if decide (x.2.1 % 2 = 1) then min (x.1.1 * x.1.2) (x.2.2 + 1) else x.1.1)).length ≤ L := by
    split_ifs <;> dsimp only [L] at hacc1L ⊢ <;> omega
  have heL := natEnc_length_div_le x.2.1 2
  have hOutL : (sumBitEnc nat4Enc natEnc (cappedPowStepFn x)).length ≤ 20 * L := by
    dsimp only [cappedPowStepFn]
    by_cases hz : x.2.1 = 0
    · simp only [hz, decide_true, ↓reduceIte, sumBitEnc, List.length_cons]; dsimp only [L]; omega
    · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte, sumBitEnc, List.length_cons, nat4Enc_length]
      dsimp only [L] at haccL hbase1L heL ⊢; omega
  dsimp only [tmCappedPowStep]
  let mAcc' := TM2Spec.cond
    (TM2Spec.comp tmProj4_3 tmNatMod2)
    (TM2Spec.comp (TM2Spec.pair tmProj4_1 (TM2Spec.pair tmProj4_2 tmProj4_4)) (tmCappedMul M))
    tmProj4_1
  let mBase' := TM2Spec.comp (TM2Spec.pair tmProj4_2 (TM2Spec.pair tmProj4_2 tmProj4_4)) (tmCappedMul M)
  let mNext := TM2Spec.comp
    (TM2Spec.pair (TM2Spec.pair mAcc' mBase')
      (TM2Spec.pair (TM2Spec.comp tmProj4_3 tmNatShiftR1) tmProj4_4))
    (tmInl nat4Enc natEnc)
  constructor
  · have hIsZ := comp_t tmProj4_3 tmNatIsZero x hp4.2.2.2.2.1 (tmNatIsZero_cost x.2.1).1 (l := 16 * L)
      (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L] at hIn ⊢; omega)
    have hDone := comp_t tmProj4_1 (tmInr nat4Enc natEnc) x hp4.1 (tmInr_timeOf_le nat4Enc natEnc x.1.1) (l := 18 * L)
      (by simp only [sumBitEnc, List.length_cons]; dsimp only [L] at hIn ⊢; omega)
    have hMod2 := comp_t tmProj4_3 tmNatMod2 x hp4.2.2.2.2.1 (tmNatMod2_timeOf_le x.2.1) (l := 16 * L)
      (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L] at hIn ⊢; omega)
    have h24 := pair_t tmProj4_2 tmProj4_4 x hp4.2.2.1 hp4.2.2.2.2.2.2.1 (l := 16 * L)
      (by dsimp only [L] at hIn ⊢; omega)
    have h124 := pair_t tmProj4_1 _ x hp4.1 h24 (l := 20 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L] at hIn ⊢; omega)
    have h224 := pair_t tmProj4_2 _ x hp4.2.2.1 h24 (l := 20 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L] at hIn ⊢; omega)
    have hcm1 : (tmCappedMul M).timeOf (x.1.1, (x.1.2, x.2.2)) ≤ 16 * mt + 30000 * L := by
      have h := (tmCappedMul_cost M (x.1.1, (x.1.2, x.2.2))).1
      have hLle : (natEnc x.1.1).length + (natEnc x.1.2).length + (natEnc x.2.2).length + 1 ≤ L := by
        dsimp only [L]; omega
      linarith only [h, hmt1, hLle]
    have hcm2 : (tmCappedMul M).timeOf (x.1.2, (x.1.2, x.2.2)) ≤ 16 * mt + 60000 * L := by
      have h := (tmCappedMul_cost M (x.1.2, (x.1.2, x.2.2))).1
      have hLle : (natEnc x.1.2).length + (natEnc x.1.2).length + (natEnc x.2.2).length + 1 ≤ 2 * L := by
        dsimp only [L]; omega
      linarith only [h, hmt2, hLle]
    have hMulAcc := comp_t _ (tmCappedMul M) x h124 hcm1 (l := 28 * L)
      (by simp only [nat3Enc_length]; dsimp only [L] at hIn hacc1L ⊢; omega)
    have hBase' := comp_t _ (tmCappedMul M) x h224 hcm2 (l := 28 * L)
      (by simp only [nat3Enc_length]; dsimp only [L] at hIn hbase1L ⊢; omega)
    have hAccBr : (if decide (x.2.1 % 2 = 1) then
        (TM2Spec.comp (TM2Spec.pair tmProj4_1 (TM2Spec.pair tmProj4_2 tmProj4_4)) (tmCappedMul M)).timeOf x
        else tmProj4_1.timeOf x) ≤ 32 * mt + 75000 * L := by
      split_ifs
      · exact le_trans hMulAcc (by linarith only [hL1])
      · exact le_trans hp4.1 (by linarith only [hL1])
    have hAcc' := cond_t _ _ tmProj4_1 x hMod2 hAccBr (l := 16 * L)
      (by dsimp only [L] at hIn haccL ⊢; omega)
    have hP1 := pair_t _ _ x hAcc' hBase' (l := 18 * L) (by dsimp only [L] at hIn haccL hbase1L ⊢; omega)
    have hDiv2 := comp_t tmProj4_3 tmNatShiftR1 x hp4.2.2.2.2.1 (tmNatShiftR1_timeOf_le x.2.1) (l := 16 * L)
      (by dsimp only [L] at hIn heL ⊢; omega)
    have hP2 := pair_t _ tmProj4_4 x hDiv2 hp4.2.2.2.2.2.2.1 (l := 18 * L)
      (by dsimp only [L] at hIn heL ⊢; omega)
    have hPAll := pair_t _ _ x hP1 hP2 (l := 28 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L] at hIn haccL hbase1L heL ⊢; omega)
    have hInl_t : (tmInl nat4Enc natEnc).timeOf (((if decide (x.2.1 % 2 = 1) then min (x.1.1 * x.1.2) (x.2.2 + 1) else x.1.1,
        min (x.1.2 * x.1.2) (x.2.2 + 1)), (x.2.1 / 2, x.2.2))) ≤ 100 * L := by
      have h := tmInl_timeOf_le nat4Enc natEnc ((if decide (x.2.1 % 2 = 1) then min (x.1.1 * x.1.2) (x.2.2 + 1) else x.1.1,
        min (x.1.2 * x.1.2) (x.2.2 + 1)), (x.2.1 / 2, x.2.2))
      simp only [nat4Enc_length] at h; dsimp only [L] at h haccL hbase1L heL ⊢; omega
    have hNext := comp_t _ (tmInl nat4Enc natEnc) x hPAll hInl_t (l := 56 * L)
      (by simp only [sumBitEnc, List.length_cons, nat4Enc_length]
          dsimp only [L] at hIn haccL hbase1L heL ⊢; omega)
    have hBr : (if decide (x.2.1 = 0) then (TM2Spec.comp tmProj4_1 (tmInr nat4Enc natEnc)).timeOf x
        else mNext.timeOf x) ≤ 768 * mt + 3700000 * L := by
      split_ifs
      · exact le_trans hDone (by omega)
      · exact le_trans hNext (by dsimp only [L]; omega)
    refine le_trans (cond_t _ _ mNext x hIsZ hBr (l := 36 * L)
      (by change (nat4Enc x).length + (sumBitEnc nat4Enc natEnc (cappedPowStepFn x)).length + 1 ≤ 36 * L; omega)) ?_
    dsimp only [L]; omega
  · have hms0 : 0 ≤ ms := Nat.zero_le _
    have hIsZ := comp_s_flat tmProj4_3 tmNatIsZero x hp4.2.2.2.2.2.1 (tmNatIsZero_cost x.2.1).2 (l := 16 * L) (s := 270 * L)
      (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L] at hIn ⊢; omega)
      (by omega) (by dsimp only [L]; omega)
    have hDone := comp_s_flat tmProj4_1 (tmInr nat4Enc natEnc) x hp4.2.1 (tmInr_spaceOf_le nat4Enc natEnc x.1.1) (l := 18 * L) (s := 300 * L)
      (by simp only [sumBitEnc, List.length_cons]; dsimp only [L] at hIn ⊢; omega)
      (by omega) (by dsimp only [L]; omega)
    have hMod2 := comp_s_flat tmProj4_3 tmNatMod2 x hp4.2.2.2.2.2.1 (tmNatMod2_spaceOf_le x.2.1) (l := 16 * L) (s := 270 * L)
      (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L] at hIn ⊢; omega)
      (by omega) (by dsimp only [L]; omega)
    have h24 := pair_s_flat tmProj4_2 tmProj4_4 x hp4.2.2.2.1 hp4.2.2.2.2.2.2.2 (l := 16 * L) (s := 340 * L)
      (by dsimp only [L] at hIn ⊢; omega) (by omega) (by omega)
    have h124 := pair_s_flat tmProj4_1 _ x hp4.2.1 h24 (l := 20 * L) (s := 700 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L] at hIn ⊢; omega) (by omega) (by omega)
    have h224 := pair_s_flat tmProj4_2 _ x hp4.2.2.2.1 h24 (l := 20 * L) (s := 700 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L] at hIn ⊢; omega) (by omega) (by omega)
    have hcm1 : (tmCappedMul M).spaceOf (x.1.1, (x.1.2, x.2.2)) ≤ ms + 1000 * L := by
      have h := (tmCappedMul_cost M (x.1.1, (x.1.2, x.2.2))).2
      have hmp := Nat.mul_le_mul_right (maxPushCount M.tm) hmt1
      have hLle : (natEnc x.1.1).length + (natEnc x.1.2).length + (natEnc x.2.2).length + 1 ≤ L := by
        dsimp only [L]; omega
      dsimp only [ms]; linarith only [h, hmp, hLle]
    have hcm2 : (tmCappedMul M).spaceOf (x.1.2, (x.1.2, x.2.2)) ≤ ms + 2000 * L := by
      have h := (tmCappedMul_cost M (x.1.2, (x.1.2, x.2.2))).2
      have hmp := Nat.mul_le_mul_right (maxPushCount M.tm) hmt2
      have hLle : (natEnc x.1.2).length + (natEnc x.1.2).length + (natEnc x.2.2).length + 1 ≤ 2 * L := by
        dsimp only [L]; omega
      dsimp only [ms]; linarith only [h, hmp, hLle]
    have hMulAcc := comp_s_flat _ (tmCappedMul M) x h124 hcm1 (l := 28 * L) (s := ms + 1400 * L)
      (by simp only [nat3Enc_length]; dsimp only [L] at hIn hacc1L ⊢; omega) (by linarith only [hms0]) (by linarith only [hms0])
    have hBase' := comp_s_flat _ (tmCappedMul M) x h224 hcm2 (l := 28 * L) (s := ms + 2400 * L)
      (by simp only [nat3Enc_length]; dsimp only [L] at hIn hbase1L ⊢; omega) (by linarith only [hms0]) (by linarith only [hms0])
    have hAccBr : (if decide (x.2.1 % 2 = 1) then
        (TM2Spec.comp (TM2Spec.pair tmProj4_1 (TM2Spec.pair tmProj4_2 tmProj4_4)) (tmCappedMul M)).spaceOf x
        else tmProj4_1.spaceOf x) ≤ ms + 1400 * L := by
      split_ifs
      · exact hMulAcc
      · exact le_trans hp4.2.1 (by linarith only [hms0])
    have hAcc' := cond_s_flat _ _ tmProj4_1 x hMod2 hAccBr (l := 16 * L) (s := ms + 1600 * L)
      (by dsimp only [L] at hIn haccL ⊢; omega) (by linarith only [hms0]) (by linarith only [hms0])
    have hP1 := pair_s_flat _ _ x hAcc' hBase' (l := 18 * L) (s := ms + 2800 * L)
      (by dsimp only [L] at hIn haccL hbase1L ⊢; omega) (by linarith only [hms0]) (by linarith only [hms0])
    have hDiv2 := comp_s_flat tmProj4_3 tmNatShiftR1 x hp4.2.2.2.2.2.1 (tmNatShiftR1_spaceOf_le x.2.1) (l := 16 * L) (s := 270 * L)
      (by dsimp only [L] at hIn heL ⊢; omega) (by omega) (by dsimp only [L]; omega)
    have hP2 := pair_s_flat _ tmProj4_4 x hDiv2 hp4.2.2.2.2.2.2.2 (l := 18 * L) (s := 600 * L)
      (by dsimp only [L] at hIn heL ⊢; omega) (by omega) (by omega)
    have hPAll := pair_s_flat _ _ x hP1 hP2 (l := 28 * L) (s := ms + 3300 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L] at hIn haccL hbase1L heL ⊢; omega) (by linarith only [hms0]) (by linarith only [hms0])
    have hInl_s : (tmInl nat4Enc natEnc).spaceOf (((if decide (x.2.1 % 2 = 1) then min (x.1.1 * x.1.2) (x.2.2 + 1) else x.1.1,
        min (x.1.2 * x.1.2) (x.2.2 + 1)), (x.2.1 / 2, x.2.2))) ≤ 80 * L := by
      have h := tmInl_spaceOf_le nat4Enc natEnc ((if decide (x.2.1 % 2 = 1) then min (x.1.1 * x.1.2) (x.2.2 + 1) else x.1.1,
        min (x.1.2 * x.1.2) (x.2.2 + 1)), (x.2.1 / 2, x.2.2))
      simp only [nat4Enc_length] at h; dsimp only [L] at h haccL hbase1L heL ⊢; omega
    have hNext := comp_s_flat _ (tmInl nat4Enc natEnc) x hPAll hInl_s (l := 56 * L) (s := ms + 4000 * L)
      (by simp only [sumBitEnc, List.length_cons, nat4Enc_length]
          dsimp only [L] at hIn haccL hbase1L heL ⊢; omega) (by linarith only [hms0]) (by linarith only [hms0])
    have hBr : (if decide (x.2.1 = 0) then (TM2Spec.comp tmProj4_1 (tmInr nat4Enc natEnc)).spaceOf x
        else mNext.spaceOf x) ≤ ms + 4000 * L := by
      split_ifs
      · exact le_trans hDone (by linarith only [hms0])
      · exact hNext
    exact cond_s_flat _ _ mNext x hIsZ hBr (l := 36 * L) (s := ms + 6000 * L)
      (by change (nat4Enc x).length + (sumBitEnc nat4Enc natEnc (cappedPowStepFn x)).length + 1 ≤ 36 * L; omega)
      (by linarith only [hms0]) (by linarith only [hms0])

private noncomputable def tmCappedPowLoop (M : MulSpec) :
    TM2Spec nat4Enc natEnc (fun x => cappedPowAux x.2.2 x.1.1 x.1.2 x.2.1) :=
  let B : (ℕ × ℕ) × (ℕ × ℕ) → ℕ := fun x =>
    max (natEnc x.1.1).length (max (natEnc x.1.2).length ((natEnc x.2.2).length + 1))
  let W : (ℕ × ℕ) × (ℕ × ℕ) → ℕ := fun x =>
    2 * B x + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
  tmLoopBounded (fun x => cappedPowAux x.2.2 x.1.1 x.1.2 x.2.1) (tmCappedPowStep M)
    (fun x => ((natEnc x.2.1).length + 1) * (3072 * mulTimeBound M (2 * B x) + 15000200 * W x))
    (fun x => mulSpace M (2 * B x) + 6200 * W x)
    (fun x0 => by
      set B0 := B x0
      set W0 := W x0
      let I : (ℕ × ℕ) × (ℕ × ℕ) → Prop := fun y =>
        y.2.2 = x0.2.2 ∧ (natEnc y.1.1).length ≤ B0 ∧ (natEnc y.1.2).length ≤ B0 ∧
        (natEnc y.2.1).length ≤ (natEnc x0.2.1).length
      let Φ : (ℕ × ℕ) × (ℕ × ℕ) → ℕ := fun y => (natEnc y.2.1).length
      refine loopTrace_of_measure I Φ (fun y => cappedPowAux y.2.2 y.1.1 y.1.2 y.2.1)
        (3072 * mulTimeBound M (2 * B0) + 15000200 * W0)
        (mulSpace M (2 * B0) + 6200 * W0)
        (fun y hy => by
          rcases hy with ⟨hlim, haB, hbB, heB⟩
          have hyL : (natEnc y.1.1).length + (natEnc y.1.2).length + (natEnc y.2.1).length + (natEnc y.2.2).length + 1 ≤ W0 := by
            rw [hlim]; dsimp only [W0, W, B0]; omega
          have hW1 : 1 ≤ W0 := by dsimp only [W0, W]; omega
          have hmt1 : M.time ((natEnc y.1.1).length + (natEnc y.1.2).length) ≤ mulTimeBound M (2 * B0) :=
            le_mulTimeBound M (by omega)
          have hmt2 : M.time ((natEnc y.1.2).length + (natEnc y.1.2).length) ≤ mulTimeBound M (2 * B0) :=
            le_mulTimeBound M (by omega)
          have hst := tmCappedPowStep_cost M y hmt1 hmt2
          dsimp only at hst
          have hInL : (nat4Enc y).length ≤ 14 * W0 := by simp only [nat4Enc_length]; omega
          have hOutL : (match cappedPowStepFn y with | .inl y' => (nat4Enc y').length | .inr b => (natEnc b).length) ≤ 18 * W0 := by
            dsimp only [cappedPowStepFn]
            by_cases hz : y.2.1 = 0
            · simp only [hz, decide_true, ↓reduceIte]; omega
            · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte, nat4Enc_length]
              have h1 : (natEnc (min (y.1.1 * y.1.2) (y.2.2 + 1))).length ≤ (natEnc y.2.2).length + 1 :=
                le_trans (natEnc_length_mono (min_le_right _ _)) (natEnc_length_succ_le y.2.2)
              have h2 : (natEnc (min (y.1.2 * y.1.2) (y.2.2 + 1))).length ≤ (natEnc y.2.2).length + 1 :=
                le_trans (natEnc_length_mono (min_le_right _ _)) (natEnc_length_succ_le y.2.2)
              have h3 := natEnc_length_div_le y.2.1 2
              rw [hlim] at h1 h2 ⊢
              have hW0_eq : W0 = 2 * B0 + (natEnc x0.2.1).length + (natEnc x0.2.2).length + 1 := rfl
              have hB0_ge : (natEnc x0.2.2).length + 1 ≤ B0 :=
                le_trans (le_max_right _ _) (le_max_right _ _)
              rw [hW0_eq]
              split_ifs <;> linarith only [h1, h2, h3, haB, hbB, heB, hB0_ge]
          refine ⟨?_, ?_, ?_⟩
          · have h1 := Nat.mul_le_mul_left 15000000 hyL
            have hst1 := hst.1
            have h2 : 2 * (tmCappedPowStep M).timeOf y ≤ 3072 * mulTimeBound M (2 * B0) + 15000000 * W0 := by
              linarith only [hst1, h1]
            cases hstf : cappedPowStepFn y <;> rw [hstf] at hOutL <;> linarith only [h2, hInL, hOutL, hW1]
          · have h1 := Nat.mul_le_mul_left 6000 hyL
            have hst2 := hst.2
            have hs_step : (tmCappedPowStep M).spaceOf y ≤ mulSpace M (2 * B0) + 6200 * W0 := by
              dsimp only [mulSpace]; linarith only [hst2, h1]
            have hs_in : (nat4Enc y).length ≤ mulSpace M (2 * B0) + 6200 * W0 := le_trans hInL (by omega)
            cases hstf : cappedPowStepFn y <;> rw [hstf] at hOutL <;>
              exact max_le hs_step (max_le hs_in (le_trans hOutL (by omega)))
          · dsimp only [cappedPowStepFn]
            by_cases hz : y.2.1 = 0
            · simp only [hz, decide_true, ↓reduceIte, cappedPowAux]
            · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte]
              have hsuccL : (natEnc (y.2.2 + 1)).length ≤ B0 := by
                rw [hlim]; exact le_trans (natEnc_length_succ_le x0.2.2) (le_trans (le_max_right _ _) (le_max_right _ _))
              have hacc'B : (natEnc (if decide (y.2.1 % 2 = 1) then min (y.1.1 * y.1.2) (y.2.2 + 1) else y.1.1)).length ≤ B0 := by
                split_ifs
                · exact le_trans (natEnc_length_mono (min_le_right _ _)) hsuccL
                · exact haB
              have hbase'B : (natEnc (min (y.1.2 * y.1.2) (y.2.2 + 1))).length ≤ B0 :=
                le_trans (natEnc_length_mono (min_le_right _ _)) hsuccL
              have hdiv_lt : (natEnc (y.2.1 / 2)).length < (natEnc y.2.1).length := natEnc_length_div2_lt hz
              refine ⟨⟨hlim, hacc'B, hbase'B, le_trans (le_of_lt hdiv_lt) heB⟩, ?_, hdiv_lt⟩
              cases heq : y.2.1 with
              | zero => exact absurd heq hz
              | succ e' =>
                conv_rhs => unfold cappedPowAux
                simp only [decide_eq_true_eq])
        x0 ⟨rfl, le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _), le_rfl⟩)

private noncomputable def tmCappedPow (M : MulSpec) :
    TM2Spec nat3Enc natEnc (fun x => min (x.1 ^ x.2.1) (x.2.2 + 1)) :=
  let mInit := TM2Spec.pair
    (TM2Spec.pair (TM2Spec.const nat3Enc natEnc 1)
      (TM2Spec.comp (TM2Spec.pair tmProj3_1 (TM2Spec.comp tmProj3_3 tmNatSucc)) tmNatMin))
    (TM2Spec.pair tmProj3_2 tmProj3_3)
  let mFull := TM2Spec.comp mInit (tmCappedPowLoop M)
  mFull.weaken
    (fun x => by
      dsimp only
      rw [cappedPowAux_eq x.2.2 1 (min x.1 (x.2.2 + 1)) x.2.1 (Nat.le_add_left 1 x.2.2),
        one_mul, min_pow_min])
    mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmCappedPow_cost (M : MulSpec) (x : ℕ × (ℕ × ℕ)) :
    let L := (natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
    let M2 := mulTimeBound M (2 * ((natEnc x.2.2).length + 1))
    (tmCappedPow M).timeOf x ≤ ((natEnc x.2.1).length + 1) * (6144 * M2 + 125000000 * L) ∧
    (tmCappedPow M).spaceOf x ≤ mulSpace M (2 * ((natEnc x.2.2).length + 1)) + 30000 * L := by
  intro L M2
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hp3 := tmProj3_cost x
  change tmProj3_1.timeOf x ≤ 25 * L ∧ tmProj3_1.spaceOf x ≤ 15 * L ∧
    tmProj3_2.timeOf x ≤ 260 * L ∧ tmProj3_2.spaceOf x ≤ 50 * L ∧
    tmProj3_3.timeOf x ≤ 260 * L ∧ tmProj3_3.spaceOf x ≤ 50 * L at hp3
  have hsuccL := natEnc_length_succ_le x.2.2
  have hbaseL : (natEnc (min x.1 (x.2.2 + 1))).length ≤ (natEnc x.2.2).length + 1 :=
    le_trans (natEnc_length_mono (min_le_right _ _)) hsuccL
  have hB0 : max (natEnc 1).length (max (natEnc (min x.1 (x.2.2 + 1))).length ((natEnc x.2.2).length + 1)) =
      (natEnc x.2.2).length + 1 := by
    simp only [natEnc_length_one]; omega
  have hW0 : 2 * ((natEnc x.2.2).length + 1) + (natEnc x.2.1).length + (natEnc x.2.2).length + 1 ≤ 4 * L := by
    dsimp only [L]; omega
  have hIn : (nat3Enc x).length ≤ 10 * L := by simp only [nat3Enc_length, L]; omega
  have hMid : (nat4Enc ((1, min x.1 (x.2.2 + 1)), (x.2.1, x.2.2))).length ≤ 16 * L := by
    simp only [nat4Enc_length, natEnc_length_one]; dsimp only [L] at hbaseL ⊢; omega
  have hOut : (natEnc (min (x.1 ^ x.2.1) (x.2.2 + 1))).length ≤ (natEnc x.2.2).length + 1 :=
    le_trans (natEnc_length_mono (min_le_right _ _)) hsuccL
  have hAuxEq : cappedPowAux x.2.2 1 (min x.1 (x.2.2 + 1)) x.2.1 = min (x.1 ^ x.2.1) (x.2.2 + 1) := by
    rw [cappedPowAux_eq x.2.2 1 (min x.1 (x.2.2 + 1)) x.2.1 (Nat.le_add_left 1 x.2.2), one_mul, min_pow_min]
  dsimp only [tmCappedPow, TM2Spec.weaken]
  constructor
  · have hsucc_t : tmNatSucc.timeOf x.2.2 ≤ 650 * L := by
      have h := (tmNatSucc_cost x.2.2).1; dsimp only [L] at h ⊢; omega
    have hsucc := comp_t tmProj3_3 tmNatSucc x hp3.2.2.2.2.1 hsucc_t (l := 12 * L)
      (by dsimp only [L] at hIn hsuccL ⊢; omega)
    have hp1s := pair_t tmProj3_1 _ x hp3.1 hsucc (l := 14 * L)
      (by dsimp only [L] at hIn hsuccL ⊢; omega)
    have hmin_t : tmNatMin.timeOf (x.1, x.2.2 + 1) ≤ 1300 * L := by
      have h := (tmNatMin_cost (x.1, x.2.2 + 1)).1; dsimp only [L] at h hsuccL ⊢; omega
    have hmin := comp_t _ tmNatMin x hp1s hmin_t (l := 16 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L] at hIn hsuccL hbaseL ⊢; omega)
    have hconst : (TM2Spec.const nat3Enc natEnc 1).timeOf x ≤ 25 * L := by
      simp only [tm2Spec_const_timeOf]; omega
    have hpL := pair_t _ _ x hconst hmin (l := 14 * L)
      (by simp only [natEnc_length_one]; dsimp only [L] at hIn hbaseL ⊢; omega)
    have hpR := pair_t tmProj3_2 tmProj3_3 x hp3.2.2.1 hp3.2.2.2.2.1 (l := 14 * L)
      (by dsimp only [L] at hIn ⊢; omega)
    have hInit_t := pair_t _ _ x hpL hpR (l := 20 * L)
      (by simp only [pairBitEnc_length, natEnc_length_one]; dsimp only [L] at hIn hbaseL ⊢; omega)
    have hLoop_t : (tmCappedPowLoop M).timeOf ((1, min x.1 (x.2.2 + 1)), (x.2.1, x.2.2)) ≤
        ((natEnc x.2.1).length + 1) * (3072 * M2 + 60000800 * L) + 100 * L := by
      dsimp only [tmCappedPowLoop]
      rw [tmLoopBounded_timeOf, hB0, hAuxEq]
      have h1 := Nat.mul_le_mul_left 15000200 hW0
      have h2 : 3072 * M2 + 15000200 * (2 * ((natEnc x.2.2).length + 1) + (natEnc x.2.1).length + (natEnc x.2.2).length + 1) ≤
          3072 * M2 + 60000800 * L := by dsimp only [M2]; linarith only [h1]
      have h3 := Nat.mul_le_mul_left ((natEnc x.2.1).length + 1) h2
      have h4 : 4 * (nat4Enc ((1, min x.1 (x.2.2 + 1)), (x.2.1, x.2.2))).length +
          4 * (natEnc (min (x.1 ^ x.2.1) (x.2.2 + 1))).length + 14 ≤ 100 * L := by
        dsimp only [L] at hMid hOut hL1 ⊢; omega
      linarith only [h3, h4]
    refine le_trans (comp_t _ _ x hInit_t hLoop_t (l := 30 * L)
      (by change (nat3Enc x).length + (nat4Enc ((1, min x.1 (x.2.2 + 1)), (x.2.1, x.2.2))).length +
            (natEnc (cappedPowAux x.2.2 1 (min x.1 (x.2.2 + 1)) x.2.1)).length + 1 ≤ 30 * L
          rw [hAuxEq]; dsimp only [L] at hIn hMid hOut hL1 ⊢; omega)) ?_
    have hpos : 1 ≤ (natEnc x.2.1).length + 1 := Nat.succ_pos _
    have hslack := Nat.mul_le_mul_right (4998400 * L) hpos
    have h1 : 1 * (4998400 * L) = 4998400 * L := Nat.one_mul _
    have hdist : ((natEnc x.2.1).length + 1) * (6144 * M2 + 125000000 * L) =
        2 * (((natEnc x.2.1).length + 1) * (3072 * M2 + 60000800 * L)) +
        ((natEnc x.2.1).length + 1) * (4998400 * L) := by ring
    linarith only [hslack, h1, hdist]
  · have hsucc := comp_s_flat tmProj3_3 tmNatSucc x hp3.2.2.2.2.2 (tmNatSucc_cost x.2.2).2 (l := 12 * L) (s := 200 * L)
      (by dsimp only [L] at hIn hsuccL ⊢; omega) (by omega) (by dsimp only [L]; omega)
    have hp1s := pair_s_flat tmProj3_1 _ x hp3.2.1 hsucc (l := 14 * L) (s := 430 * L)
      (by dsimp only [L] at hIn hsuccL ⊢; omega) (by omega) (by omega)
    have hmin_s : tmNatMin.spaceOf (x.1, x.2.2 + 1) ≤ 180 * L := by
      have h := (tmNatMin_cost (x.1, x.2.2 + 1)).2; dsimp only [L] at h hsuccL ⊢; omega
    have hmin := comp_s_flat _ tmNatMin x hp1s hmin_s (l := 16 * L) (s := 630 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L] at hIn hsuccL hbaseL ⊢; omega) (by omega) (by omega)
    have hconst : (TM2Spec.const nat3Enc natEnc 1).spaceOf x ≤ 12 * L := by
      simp only [tm2Spec_const_spaceOf, natEnc_length_one]; omega
    have hpL := pair_s_flat _ _ x hconst hmin (l := 14 * L) (s := 860 * L)
      (by simp only [natEnc_length_one]; dsimp only [L] at hIn hbaseL ⊢; omega) (by omega) (by omega)
    have hpR := pair_s_flat tmProj3_2 tmProj3_3 x hp3.2.2.2.1 hp3.2.2.2.2.2 (l := 14 * L) (s := 300 * L)
      (by dsimp only [L] at hIn ⊢; omega) (by omega) (by omega)
    have hInit_s := pair_s_flat _ _ x hpL hpR (l := 20 * L) (s := 1200 * L)
      (by simp only [pairBitEnc_length, natEnc_length_one]; dsimp only [L] at hIn hbaseL ⊢; omega)
      (by omega) (by omega)
    have hLoop_s : (tmCappedPowLoop M).spaceOf ((1, min x.1 (x.2.2 + 1)), (x.2.1, x.2.2)) ≤
        mulSpace M (2 * ((natEnc x.2.2).length + 1)) + 25000 * L := by
      dsimp only [tmCappedPowLoop]
      rw [tmLoopBounded_spaceOf, hB0, hAuxEq]
      have h1 := Nat.mul_le_mul_left 6200 hW0
      have h2 : max (mulSpace M (2 * ((natEnc x.2.2).length + 1)) +
            6200 * (2 * ((natEnc x.2.2).length + 1) + (natEnc x.2.1).length + (natEnc x.2.2).length + 1))
          (max (nat4Enc ((1, min x.1 (x.2.2 + 1)), (x.2.1, x.2.2))).length
            (natEnc (min (x.1 ^ x.2.1) (x.2.2 + 1))).length) ≤
          mulSpace M (2 * ((natEnc x.2.2).length + 1)) + 24800 * L :=
        max_le (by linarith only [h1]) (max_le (by omega) (by dsimp only [L] at hOut ⊢; omega))
      have h3 : (nat4Enc ((1, min x.1 (x.2.2 + 1)), (x.2.1, x.2.2))).length +
          (natEnc (min (x.1 ^ x.2.1) (x.2.2 + 1))).length + 1 ≤ 20 * L := by
        dsimp only [L] at hMid hOut hL1 ⊢; omega
      linarith only [h2, h3]
    have hms0 : 0 ≤ mulSpace M (2 * ((natEnc x.2.2).length + 1)) := Nat.zero_le _
    exact comp_s_flat _ _ x hInit_s hLoop_s (l := 30 * L) (s := mulSpace M (2 * ((natEnc x.2.2).length + 1)) + 30000 * L)
      (by change (nat3Enc x).length + (nat4Enc ((1, min x.1 (x.2.2 + 1)), (x.2.1, x.2.2))).length +
            (natEnc (cappedPowAux x.2.2 1 (min x.1 (x.2.2 + 1)) x.2.1)).length + 1 ≤ 30 * L
          rw [hAuxEq]; dsimp only [L] at hIn hMid hOut hL1 ⊢; omega)
      (by linarith only [hms0]) (by linarith only [hms0])

attribute [irreducible] tmCappedPow

/-! ### Integer `b`-th Root `(n, b) ↦ intRoot n b` -/

private def intRootStepFn (x : (ℕ × ℕ) × (ℕ × ℕ)) : ((ℕ × ℕ) × (ℕ × ℕ)) ⊕ ℕ :=
  if decide (x.1.1 < x.1.2) then
    let mid := (x.1.1 + x.1.2 + 1) / 2
    if decide (min (mid ^ x.2.2) (x.2.1 + 1) ≤ x.2.1) then .inl ((mid, x.1.2), (x.2.1, x.2.2))
    else .inl ((x.1.1, mid - 1), (x.2.1, x.2.2))
  else .inr x.1.1

private noncomputable def tmIntRootMid : TM2Spec nat4Enc natEnc (fun x => (x.1.1 + x.1.2 + 1) / 2) :=
  TM2Spec.comp
    (TM2Spec.comp (TM2Spec.comp (TM2Spec.pair tmProj4_1 tmProj4_2) tmNatAdd) tmNatSucc)
    tmNatShiftR1

private lemma tmIntRootMid_cost (x : (ℕ × ℕ) × (ℕ × ℕ)) :
    let L := (natEnc x.1.1).length + (natEnc x.1.2).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
    tmIntRootMid.timeOf x ≤ 65000 * L ∧ tmIntRootMid.spaceOf x ≤ 1100 * L := by
  intro L
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hp4 := tmProj4_cost x
  change tmProj4_1.timeOf x ≤ 400 * L ∧ tmProj4_1.spaceOf x ≤ 80 * L ∧
    tmProj4_2.timeOf x ≤ 400 * L ∧ tmProj4_2.spaceOf x ≤ 80 * L ∧
    tmProj4_3.timeOf x ≤ 400 * L ∧ tmProj4_3.spaceOf x ≤ 80 * L ∧
    tmProj4_4.timeOf x ≤ 400 * L ∧ tmProj4_4.spaceOf x ≤ 80 * L at hp4
  have hIn : (nat4Enc x).length ≤ 14 * L := by simp only [nat4Enc_length, L]; omega
  have hsumL : (natEnc (x.1.1 + x.1.2)).length ≤ max (natEnc x.1.1).length (natEnc x.1.2).length + 1 :=
    natEnc_length_add_le x.1.1 x.1.2
  have hsum1L : (natEnc (x.1.1 + x.1.2 + 1)).length ≤ max (natEnc x.1.1).length (natEnc x.1.2).length + 2 :=
    le_trans (natEnc_length_succ_le _) (Nat.add_le_add_right hsumL 1)
  have hmidL : (natEnc ((x.1.1 + x.1.2 + 1) / 2)).length ≤ max (natEnc x.1.1).length (natEnc x.1.2).length + 2 :=
    le_trans (natEnc_length_div_le _ 2) hsum1L
  dsimp only [tmIntRootMid]
  constructor
  · have hp12 := pair_t tmProj4_1 tmProj4_2 x hp4.1 hp4.2.2.1 (l := 16 * L) (by dsimp only [L] at hIn ⊢; omega)
    have hadd_t : tmNatAdd.timeOf (x.1.1, x.1.2) ≤ 34 * L := by
      have h := tmNatAdd_timeOf_le (x.1.1, x.1.2); dsimp only [L] at h ⊢; omega
    have hadd := comp_t _ tmNatAdd x hp12 hadd_t (l := 20 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L] at hIn hsumL ⊢; omega)
    have hsucc_t : tmNatSucc.timeOf (x.1.1 + x.1.2) ≤ 1300 * L := by
      have h := (tmNatSucc_cost (x.1.1 + x.1.2)).1; dsimp only [L] at h hsumL ⊢; omega
    have hsucc := comp_t _ tmNatSucc x hadd hsucc_t (l := 18 * L)
      (by dsimp only [L] at hIn hsumL hsum1L ⊢; omega)
    have hsh_t : tmNatShiftR1.timeOf (x.1.1 + x.1.2 + 1) ≤ 20 * L := by
      have h := tmNatShiftR1_timeOf_le (x.1.1 + x.1.2 + 1); dsimp only [L] at h hsum1L ⊢; omega
    refine le_trans (comp_t _ tmNatShiftR1 x hsucc hsh_t (l := 20 * L)
      (by dsimp only [L] at hIn hsum1L hmidL ⊢; omega)) ?_
    omega
  · have hp12 := pair_s_flat tmProj4_1 tmProj4_2 x hp4.2.1 hp4.2.2.2.1 (l := 16 * L) (s := 340 * L)
      (by dsimp only [L] at hIn ⊢; omega) (by omega) (by omega)
    have hadd_s : tmNatAdd.spaceOf (x.1.1, x.1.2) ≤ 10 * L := by
      have h := tmNatAdd_spaceOf_le (x.1.1, x.1.2); dsimp only [L] at h ⊢; omega
    have hadd := comp_s_flat _ tmNatAdd x hp12 hadd_s (l := 20 * L) (s := 600 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L] at hIn hsumL ⊢; omega) (by omega) (by omega)
    have hsucc_s : tmNatSucc.spaceOf (x.1.1 + x.1.2) ≤ 200 * L := by
      have h := (tmNatSucc_cost (x.1.1 + x.1.2)).2; dsimp only [L] at h hsumL ⊢; omega
    have hsucc := comp_s_flat _ tmNatSucc x hadd hsucc_s (l := 18 * L) (s := 850 * L)
      (by dsimp only [L] at hIn hsumL hsum1L ⊢; omega) (by omega) (by omega)
    have hsh_s : tmNatShiftR1.spaceOf (x.1.1 + x.1.2 + 1) ≤ 15 * L := by
      have h := tmNatShiftR1_spaceOf_le (x.1.1 + x.1.2 + 1); dsimp only [L] at h hsum1L ⊢; omega
    exact comp_s_flat _ tmNatShiftR1 x hsucc hsh_s (l := 20 * L) (s := 1100 * L)
      (by dsimp only [L] at hIn hsum1L hmidL ⊢; omega) (by omega) (by omega)

attribute [irreducible] tmIntRootMid

private noncomputable def tmIntRootStep (M : MulSpec) :
    TM2Spec nat4Enc (sumBitEnc nat4Enc natEnc) intRootStepFn :=
  let mCond := TM2Spec.comp
    (TM2Spec.pair
      (TM2Spec.comp (TM2Spec.pair tmIntRootMid (TM2Spec.pair tmProj4_4 tmProj4_3)) (tmCappedPow M))
      tmProj4_3)
    tmNatLe
  let mUp := TM2Spec.comp
    (TM2Spec.pair (TM2Spec.pair tmIntRootMid tmProj4_2) (TM2Spec.pair tmProj4_3 tmProj4_4))
    (tmInl nat4Enc natEnc)
  let mDown := TM2Spec.comp
    (TM2Spec.pair (TM2Spec.pair tmProj4_1 (TM2Spec.comp tmIntRootMid tmNatPred)) (TM2Spec.pair tmProj4_3 tmProj4_4))
    (tmInl nat4Enc natEnc)
  let mBody := TM2Spec.cond mCond mUp mDown
  TM2Spec.cond
    (TM2Spec.comp (TM2Spec.pair tmProj4_1 tmProj4_2) tmNatLt)
    mBody
    (TM2Spec.comp tmProj4_1 (tmInr nat4Enc natEnc))

private lemma tmIntRootStep_timeOf_le (M : MulSpec) (x : (ℕ × ℕ) × (ℕ × ℕ)) :
    let L := (natEnc x.1.1).length + (natEnc x.1.2).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
    let M2 := mulTimeBound M (2 * ((natEnc x.2.1).length + 1))
    (tmIntRootStep M).timeOf x ≤
      ((natEnc x.2.2).length + 1) * (210000 * M2 + 13000000000 * L) := by
  intro L M2
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hp4 := tmProj4_cost x
  change tmProj4_1.timeOf x ≤ 400 * L ∧ tmProj4_1.spaceOf x ≤ 80 * L ∧
    tmProj4_2.timeOf x ≤ 400 * L ∧ tmProj4_2.spaceOf x ≤ 80 * L ∧
    tmProj4_3.timeOf x ≤ 400 * L ∧ tmProj4_3.spaceOf x ≤ 80 * L ∧
    tmProj4_4.timeOf x ≤ 400 * L ∧ tmProj4_4.spaceOf x ≤ 80 * L at hp4
  let mid := (x.1.1 + x.1.2 + 1) / 2
  have hIn : (nat4Enc x).length ≤ 14 * L := by simp only [nat4Enc_length, L]; omega
  have hsumL : (natEnc (x.1.1 + x.1.2)).length ≤ max (natEnc x.1.1).length (natEnc x.1.2).length + 1 :=
    natEnc_length_add_le x.1.1 x.1.2
  have hsum1L : (natEnc (x.1.1 + x.1.2 + 1)).length ≤ max (natEnc x.1.1).length (natEnc x.1.2).length + 2 :=
    le_trans (natEnc_length_succ_le _) (Nat.add_le_add_right hsumL 1)
  have hmidL : (natEnc mid).length ≤ max (natEnc x.1.1).length (natEnc x.1.2).length + 2 :=
    le_trans (natEnc_length_div_le _ 2) hsum1L
  have hmidP : (natEnc (mid - 1)).length ≤ max (natEnc x.1.1).length (natEnc x.1.2).length + 2 :=
    le_trans (natEnc_length_sub_le mid 1) hmidL
  have hpowL : (natEnc (min (mid ^ x.2.2) (x.2.1 + 1))).length ≤ (natEnc x.2.1).length + 1 :=
    le_trans (natEnc_length_mono (min_le_right _ _)) (natEnc_length_succ_le x.2.1)
  have hOutL : (sumBitEnc nat4Enc natEnc (intRootStepFn x)).length ≤ 28 * L := by
    dsimp only [intRootStepFn]
    by_cases hlt : x.1.1 < x.1.2
    · simp only [hlt, decide_true, ↓reduceIte]
      split_ifs <;> simp only [sumBitEnc, List.length_cons, nat4Enc_length] <;>
        dsimp only [L, mid] at hmidL hmidP ⊢ <;> omega
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, sumBitEnc, List.length_cons]
      dsimp only [L]; omega
  have hMid : tmIntRootMid.timeOf x ≤ 65000 * L := (tmIntRootMid_cost x).1
  dsimp only [tmIntRootStep]
  let mCond := TM2Spec.comp
    (TM2Spec.pair
      (TM2Spec.comp (TM2Spec.pair tmIntRootMid (TM2Spec.pair tmProj4_4 tmProj4_3)) (tmCappedPow M))
      tmProj4_3)
    tmNatLe
  let mUp := TM2Spec.comp
    (TM2Spec.pair (TM2Spec.pair tmIntRootMid tmProj4_2) (TM2Spec.pair tmProj4_3 tmProj4_4))
    (tmInl nat4Enc natEnc)
  let mDown := TM2Spec.comp
    (TM2Spec.pair (TM2Spec.pair tmProj4_1 (TM2Spec.comp tmIntRootMid tmNatPred)) (TM2Spec.pair tmProj4_3 tmProj4_4))
    (tmInl nat4Enc natEnc)
  let mBody := TM2Spec.cond mCond mUp mDown
  have hp12 := pair_t tmProj4_1 tmProj4_2 x hp4.1 hp4.2.2.1 (l := 16 * L) (by dsimp only [L] at hIn ⊢; omega)
  have hp43 := pair_t tmProj4_4 tmProj4_3 x hp4.2.2.2.2.2.2.1 hp4.2.2.2.2.1 (l := 16 * L)
    (by dsimp only [L] at hIn ⊢; omega)
  have hpPow := pair_t _ _ x hMid hp43 (l := 22 * L)
    (by simp only [pairBitEnc_length]; dsimp only [L, mid] at hIn hmidL ⊢; omega)
  have hcpL : (natEnc mid).length + (natEnc x.2.2).length + (natEnc x.2.1).length + 1 ≤ 3 * L := by
    dsimp only [L, mid] at hmidL ⊢; omega
  have hcp : (tmCappedPow M).timeOf (mid, (x.2.2, x.2.1)) ≤
      ((natEnc x.2.2).length + 1) * (6144 * M2 + 375000000 * L) := by
    have h := (tmCappedPow_cost M (mid, (x.2.2, x.2.1))).1
    have h1 := Nat.mul_le_mul_left 125000000 hcpL
    have h2 : 6144 * M2 + 125000000 * ((natEnc mid).length + (natEnc x.2.2).length + (natEnc x.2.1).length + 1) ≤
        6144 * M2 + 375000000 * L := by linarith only [h1]
    exact le_trans h (Nat.mul_le_mul_left _ h2)
  have hPow := comp_t _ (tmCappedPow M) x hpPow hcp (l := 30 * L)
    (by simp only [nat3Enc_length]; dsimp only [L, mid] at hIn hmidL hpowL ⊢; omega)
  have hpLe := pair_t _ tmProj4_3 x hPow hp4.2.2.2.2.1 (l := 18 * L)
    (by dsimp only [L, mid] at hIn hpowL ⊢; omega)
  have hle_t : tmNatLe.timeOf (min (mid ^ x.2.2) (x.2.1 + 1), x.2.1) ≤ 32 * L := by
    have h := tmNatLe_timeOf_le (min (mid ^ x.2.2) (x.2.1 + 1), x.2.1); dsimp only [L, mid] at h hpowL ⊢; omega
  have hCond := comp_t _ tmNatLe x hpLe hle_t (l := 22 * L)
    (by simp only [pairBitEnc_length, boolBitEnc, List.length_singleton]; dsimp only [L, mid] at hIn hpowL ⊢; omega)
  have hp34 := pair_t tmProj4_3 tmProj4_4 x hp4.2.2.2.2.1 hp4.2.2.2.2.2.2.1 (l := 16 * L)
    (by dsimp only [L] at hIn ⊢; omega)
  have hUpP := pair_t _ _ x (pair_t _ tmProj4_2 x hMid hp4.2.2.1 (l := 20 * L) (by dsimp only [L, mid] at hIn hmidL ⊢; omega))
    hp34 (l := 30 * L) (by simp only [pairBitEnc_length]; dsimp only [L, mid] at hIn hmidL ⊢; omega)
  have hInl1 : (tmInl nat4Enc natEnc).timeOf ((mid, x.1.2), (x.2.1, x.2.2)) ≤ 110 * L := by
    have h := tmInl_timeOf_le nat4Enc natEnc ((mid, x.1.2), (x.2.1, x.2.2))
    simp only [nat4Enc_length] at h; dsimp only [L, mid] at h hmidL ⊢; omega
  have hUp := comp_t _ (tmInl nat4Enc natEnc) x hUpP hInl1 (l := 60 * L)
    (by simp only [sumBitEnc, List.length_cons, nat4Enc_length]; dsimp only [L, mid] at hIn hmidL ⊢; omega)
  have hPred_t : tmNatPred.timeOf mid ≤ 2000 * L := by
    have h := (tmNatPred_cost mid).1; dsimp only [L, mid] at h hmidL ⊢; omega
  have hMidP := comp_t _ tmNatPred x hMid hPred_t (l := 20 * L)
    (by dsimp only [L, mid] at hIn hmidL hmidP ⊢; omega)
  have hDnP := pair_t _ _ x (pair_t tmProj4_1 _ x hp4.1 hMidP (l := 20 * L) (by dsimp only [L, mid] at hIn hmidP ⊢; omega))
    hp34 (l := 30 * L) (by simp only [pairBitEnc_length]; dsimp only [L, mid] at hIn hmidP ⊢; omega)
  have hInl2 : (tmInl nat4Enc natEnc).timeOf ((x.1.1, mid - 1), (x.2.1, x.2.2)) ≤ 110 * L := by
    have h := tmInl_timeOf_le nat4Enc natEnc ((x.1.1, mid - 1), (x.2.1, x.2.2))
    simp only [nat4Enc_length] at h; dsimp only [L, mid] at h hmidP ⊢; omega
  have hDown := comp_t _ (tmInl nat4Enc natEnc) x hDnP hInl2 (l := 60 * L)
    (by simp only [sumBitEnc, List.length_cons, nat4Enc_length]; dsimp only [L, mid] at hIn hmidP ⊢; omega)
  have hBodyBr : (if decide (min (mid ^ x.2.2) (x.2.1 + 1) ≤ x.2.1) then mUp.timeOf x else mDown.timeOf x) ≤ 2500000 * L := by
    split_ifs
    · exact le_trans hUp (by omega)
    · exact le_trans hDown (by omega)
  have hBody := cond_t mCond mUp mDown x hCond hBodyBr (l := 44 * L)
    (by split_ifs <;> simp only [sumBitEnc, List.length_cons, nat4Enc_length] <;>
          dsimp only [L, mid] at hIn hmidL hmidP ⊢ <;> omega)
  have hLt_t : tmNatLt.timeOf (x.1.1, x.1.2) ≤ 32 * L := by
    have h := tmNatLt_timeOf_le (x.1.1, x.1.2); dsimp only [L] at h ⊢; omega
  have hLt := comp_t _ tmNatLt x hp12 hLt_t (l := 20 * L)
    (by simp only [pairBitEnc_length, boolBitEnc, List.length_singleton]; dsimp only [L] at hIn ⊢; omega)
  have hDone := comp_t tmProj4_1 (tmInr nat4Enc natEnc) x hp4.1 (tmInr_timeOf_le nat4Enc natEnc x.1.1) (l := 18 * L)
    (by simp only [sumBitEnc, List.length_cons]; dsimp only [L] at hIn ⊢; omega)
  have hpos : 1 ≤ (natEnc x.2.2).length + 1 := Nat.succ_pos _
  have h1 := Nat.mul_le_mul_right (100000000 * L) hpos
  have h2 : 1 * (100000000 * L) = 100000000 * L := Nat.one_mul _
  have hBody_flat : mBody.timeOf x ≤ ((natEnc x.2.2).length + 1) * (100000 * M2 + 6200000000 * L) := by
    refine le_trans hBody ?_
    have hnn : 0 ≤ ((natEnc x.2.2).length + 1) * (1696 * M2) := Nat.zero_le _
    have hdist2 : ((natEnc x.2.2).length + 1) * (100000 * M2 + 6200000000 * L) =
        16 * (((natEnc x.2.2).length + 1) * (6144 * M2 + 375000000 * L)) +
          ((natEnc x.2.2).length + 1) * (1696 * M2) +
            2 * (((natEnc x.2.2).length + 1) * (100000000 * L)) := by ring
    linarith only [h1, h2, hdist2, hnn, hL1]
  have hBr : (if decide (x.1.1 < x.1.2) then mBody.timeOf x
      else (TM2Spec.comp tmProj4_1 (tmInr nat4Enc natEnc)).timeOf x) ≤
      ((natEnc x.2.2).length + 1) * (100000 * M2 + 6200000000 * L) := by
    split_ifs
    · exact hBody_flat
    · refine le_trans hDone ?_
      have hnn : 0 ≤ ((natEnc x.2.2).length + 1) * (100000 * M2 + 6100000000 * L) := Nat.zero_le _
      have hdist : ((natEnc x.2.2).length + 1) * (100000 * M2 + 6200000000 * L) =
          ((natEnc x.2.2).length + 1) * (100000 * M2 + 6100000000 * L) +
            ((natEnc x.2.2).length + 1) * (100000000 * L) := by ring
      have hLx : (natEnc x.1.1).length ≤ L := by dsimp only [L]; omega
      linarith only [h1, h2, hdist, hnn, hLx, hL1]
  refine le_trans (cond_t _ mBody (TM2Spec.comp tmProj4_1 (tmInr nat4Enc natEnc)) x hLt hBr (l := 44 * L)
    (by change (nat4Enc x).length + (sumBitEnc nat4Enc natEnc (intRootStepFn x)).length + 1 ≤ 44 * L; omega)) ?_
  have hnn : 0 ≤ ((natEnc x.2.2).length + 1) * (10000 * M2 + 500000000 * L) := Nat.zero_le _
  have hdist : ((natEnc x.2.2).length + 1) * (210000 * M2 + 13000000000 * L) =
      2 * (((natEnc x.2.2).length + 1) * (100000 * M2 + 6200000000 * L)) +
        ((natEnc x.2.2).length + 1) * (10000 * M2 + 500000000 * L) +
          ((natEnc x.2.2).length + 1) * (100000000 * L) := by ring
  linarith only [h1, h2, hdist, hnn, hL1]

private lemma tmIntRootStep_spaceOf_le (M : MulSpec) (x : (ℕ × ℕ) × (ℕ × ℕ)) :
    let L := (natEnc x.1.1).length + (natEnc x.1.2).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
    (tmIntRootStep M).spaceOf x ≤ mulSpace M (2 * ((natEnc x.2.1).length + 1)) + 95000 * L := by
  intro L
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hp4 := tmProj4_cost x
  change tmProj4_1.timeOf x ≤ 400 * L ∧ tmProj4_1.spaceOf x ≤ 80 * L ∧
    tmProj4_2.timeOf x ≤ 400 * L ∧ tmProj4_2.spaceOf x ≤ 80 * L ∧
    tmProj4_3.timeOf x ≤ 400 * L ∧ tmProj4_3.spaceOf x ≤ 80 * L ∧
    tmProj4_4.timeOf x ≤ 400 * L ∧ tmProj4_4.spaceOf x ≤ 80 * L at hp4
  let mid := (x.1.1 + x.1.2 + 1) / 2
  have hIn : (nat4Enc x).length ≤ 14 * L := by simp only [nat4Enc_length, L]; omega
  have hsumL : (natEnc (x.1.1 + x.1.2)).length ≤ max (natEnc x.1.1).length (natEnc x.1.2).length + 1 :=
    natEnc_length_add_le x.1.1 x.1.2
  have hsum1L : (natEnc (x.1.1 + x.1.2 + 1)).length ≤ max (natEnc x.1.1).length (natEnc x.1.2).length + 2 :=
    le_trans (natEnc_length_succ_le _) (Nat.add_le_add_right hsumL 1)
  have hmidL : (natEnc mid).length ≤ max (natEnc x.1.1).length (natEnc x.1.2).length + 2 :=
    le_trans (natEnc_length_div_le _ 2) hsum1L
  have hmidP : (natEnc (mid - 1)).length ≤ max (natEnc x.1.1).length (natEnc x.1.2).length + 2 :=
    le_trans (natEnc_length_sub_le mid 1) hmidL
  have hpowL : (natEnc (min (mid ^ x.2.2) (x.2.1 + 1))).length ≤ (natEnc x.2.1).length + 1 :=
    le_trans (natEnc_length_mono (min_le_right _ _)) (natEnc_length_succ_le x.2.1)
  have hOutL : (sumBitEnc nat4Enc natEnc (intRootStepFn x)).length ≤ 28 * L := by
    dsimp only [intRootStepFn]
    by_cases hlt : x.1.1 < x.1.2
    · simp only [hlt, decide_true, ↓reduceIte]
      split_ifs <;> simp only [sumBitEnc, List.length_cons, nat4Enc_length] <;>
        dsimp only [L, mid] at hmidL hmidP ⊢ <;> omega
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, sumBitEnc, List.length_cons]
      dsimp only [L]; omega
  have hMid : tmIntRootMid.spaceOf x ≤ 1100 * L := (tmIntRootMid_cost x).2
  dsimp only [tmIntRootStep]
  let mCond := TM2Spec.comp
    (TM2Spec.pair
      (TM2Spec.comp (TM2Spec.pair tmIntRootMid (TM2Spec.pair tmProj4_4 tmProj4_3)) (tmCappedPow M))
      tmProj4_3)
    tmNatLe
  let mUp := TM2Spec.comp
    (TM2Spec.pair (TM2Spec.pair tmIntRootMid tmProj4_2) (TM2Spec.pair tmProj4_3 tmProj4_4))
    (tmInl nat4Enc natEnc)
  let mDown := TM2Spec.comp
    (TM2Spec.pair (TM2Spec.pair tmProj4_1 (TM2Spec.comp tmIntRootMid tmNatPred)) (TM2Spec.pair tmProj4_3 tmProj4_4))
    (tmInl nat4Enc natEnc)
  let mBody := TM2Spec.cond mCond mUp mDown
  let mLt := TM2Spec.comp (TM2Spec.pair tmProj4_1 tmProj4_2) tmNatLt
  let ms := mulSpace M (2 * ((natEnc x.2.1).length + 1))
  have hms0 : 0 ≤ ms := Nat.zero_le _
  have hp12 := pair_s_flat tmProj4_1 tmProj4_2 x hp4.2.1 hp4.2.2.2.1 (l := 16 * L) (s := 340 * L)
    (by dsimp only [L] at hIn ⊢; omega) (by omega) (by omega)
  have hp43 := pair_s_flat tmProj4_4 tmProj4_3 x hp4.2.2.2.2.2.2.2 hp4.2.2.2.2.2.1 (l := 16 * L) (s := 340 * L)
    (by dsimp only [L] at hIn ⊢; omega) (by omega) (by omega)
  have hpPow := pair_s_flat _ _ x hMid hp43 (l := 22 * L) (s := 1500 * L)
    (by simp only [pairBitEnc_length]; dsimp only [L, mid] at hIn hmidL ⊢; omega) (by omega) (by omega)
  have hcpL : (natEnc mid).length + (natEnc x.2.2).length + (natEnc x.2.1).length + 1 ≤ 3 * L := by
    dsimp only [L, mid] at hmidL ⊢; omega
  have hcp : (tmCappedPow M).spaceOf (mid, (x.2.2, x.2.1)) ≤ ms + 90000 * L := by
    have h := (tmCappedPow_cost M (mid, (x.2.2, x.2.1))).2
    have h1 := Nat.mul_le_mul_left 30000 hcpL
    dsimp only [ms] at h ⊢; linarith only [h, h1]
  have hPow := comp_s_flat _ (tmCappedPow M) x hpPow hcp (l := 30 * L) (s := ms + 90400 * L)
    (by simp only [nat3Enc_length]; dsimp only [L, mid] at hIn hmidL hpowL ⊢; omega)
    (by linarith only [hms0]) (by linarith only [hms0])
  have hpLe := pair_s_flat _ tmProj4_3 x hPow hp4.2.2.2.2.2.1 (l := 18 * L) (s := ms + 90700 * L)
    (by dsimp only [L, mid] at hIn hpowL ⊢; omega) (by linarith only [hms0]) (by linarith only [hms0])
  have hle_s : tmNatLe.spaceOf (min (mid ^ x.2.2) (x.2.1 + 1), x.2.1) ≤ 20 * L := by
    have h := tmNatLe_spaceOf_le (min (mid ^ x.2.2) (x.2.1 + 1), x.2.1); dsimp only [L, mid] at h hpowL ⊢; omega
  have hCond := comp_s_flat _ tmNatLe x hpLe hle_s (l := 22 * L) (s := ms + 91000 * L)
    (by simp only [pairBitEnc_length, boolBitEnc, List.length_singleton]; dsimp only [L, mid] at hIn hpowL ⊢; omega)
    (by linarith only [hms0]) (by linarith only [hms0])
  have hp34 := pair_s_flat tmProj4_3 tmProj4_4 x hp4.2.2.2.2.2.1 hp4.2.2.2.2.2.2.2 (l := 16 * L) (s := 340 * L)
    (by dsimp only [L] at hIn ⊢; omega) (by omega) (by omega)
  have hUpL := pair_s_flat _ tmProj4_2 x hMid hp4.2.2.2.1 (l := 20 * L) (s := 1500 * L)
    (by dsimp only [L, mid] at hIn hmidL ⊢; omega) (by omega) (by omega)
  have hUpP := pair_s_flat _ _ x hUpL hp34 (l := 30 * L) (s := 2000 * L)
    (by simp only [pairBitEnc_length]; dsimp only [L, mid] at hIn hmidL ⊢; omega) (by omega) (by omega)
  have hInl1 : (tmInl nat4Enc natEnc).spaceOf ((mid, x.1.2), (x.2.1, x.2.2)) ≤ 100 * L := by
    have h := tmInl_spaceOf_le nat4Enc natEnc ((mid, x.1.2), (x.2.1, x.2.2))
    simp only [nat4Enc_length] at h; dsimp only [L, mid] at h hmidL ⊢; omega
  have hUp := comp_s_flat _ (tmInl nat4Enc natEnc) x hUpP hInl1 (l := 60 * L) (s := 2800 * L)
    (by simp only [sumBitEnc, List.length_cons, nat4Enc_length]; dsimp only [L, mid] at hIn hmidL ⊢; omega)
    (by omega) (by omega)
  have hPred_s : tmNatPred.spaceOf mid ≤ 250 * L := by
    have h := (tmNatPred_cost mid).2; dsimp only [L, mid] at h hmidL ⊢; omega
  have hMidP := comp_s_flat _ tmNatPred x hMid hPred_s (l := 20 * L) (s := 1400 * L)
    (by dsimp only [L, mid] at hIn hmidL hmidP ⊢; omega) (by omega) (by omega)
  have hDnL := pair_s_flat tmProj4_1 _ x hp4.2.1 hMidP (l := 20 * L) (s := 1800 * L)
    (by dsimp only [L, mid] at hIn hmidP ⊢; omega) (by omega) (by omega)
  have hDnP := pair_s_flat _ _ x hDnL hp34 (l := 30 * L) (s := 2300 * L)
    (by simp only [pairBitEnc_length]; dsimp only [L, mid] at hIn hmidP ⊢; omega) (by omega) (by omega)
  have hInl2 : (tmInl nat4Enc natEnc).spaceOf ((x.1.1, mid - 1), (x.2.1, x.2.2)) ≤ 100 * L := by
    have h := tmInl_spaceOf_le nat4Enc natEnc ((x.1.1, mid - 1), (x.2.1, x.2.2))
    simp only [nat4Enc_length] at h; dsimp only [L, mid] at h hmidP ⊢; omega
  have hDown := comp_s_flat _ (tmInl nat4Enc natEnc) x hDnP hInl2 (l := 60 * L) (s := 3100 * L)
    (by simp only [sumBitEnc, List.length_cons, nat4Enc_length]; dsimp only [L, mid] at hIn hmidP ⊢; omega)
    (by omega) (by omega)
  have hBodyBr : (if decide (min (mid ^ x.2.2) (x.2.1 + 1) ≤ x.2.1) then mUp.spaceOf x else mDown.spaceOf x) ≤ 3100 * L := by
    split_ifs
    · exact le_trans hUp (by omega)
    · exact hDown
  have hBody := cond_s_flat mCond mUp mDown x hCond hBodyBr (l := 44 * L) (s := ms + 91400 * L)
    (by split_ifs <;> simp only [sumBitEnc, List.length_cons, nat4Enc_length] <;>
          dsimp only [L, mid] at hIn hmidL hmidP ⊢ <;> omega)
    (by linarith only [hms0]) (by linarith only [hms0])
  have hLt_s : tmNatLt.spaceOf (x.1.1, x.1.2) ≤ 20 * L := by
    have h := tmNatLt_spaceOf_le (x.1.1, x.1.2); dsimp only [L] at h ⊢; omega
  have hLt := comp_s_flat _ tmNatLt x hp12 hLt_s (l := 20 * L) (s := 600 * L)
    (by simp only [pairBitEnc_length, boolBitEnc, List.length_singleton]; dsimp only [L] at hIn ⊢; omega)
    (by omega) (by omega)
  have hDone := comp_s_flat tmProj4_1 (tmInr nat4Enc natEnc) x hp4.2.1 (tmInr_spaceOf_le nat4Enc natEnc x.1.1) (l := 18 * L) (s := 300 * L)
    (by simp only [sumBitEnc, List.length_cons]; dsimp only [L] at hIn ⊢; omega)
    (by omega) (by dsimp only [L]; omega)
  have hBr : (if decide (x.1.1 < x.1.2) then mBody.spaceOf x
      else (TM2Spec.comp tmProj4_1 (tmInr nat4Enc natEnc)).spaceOf x) ≤ ms + 91400 * L := by
    split_ifs
    · exact hBody
    · exact le_trans hDone (by linarith only [hms0])
  exact cond_s_flat mLt mBody (TM2Spec.comp tmProj4_1 (tmInr nat4Enc natEnc)) x hLt hBr (l := 44 * L) (s := ms + 95000 * L)
    (by change (nat4Enc x).length + (sumBitEnc nat4Enc natEnc (intRootStepFn x)).length + 1 ≤ 44 * L; omega)
    (by linarith only [hms0]) (by linarith only [hms0])

private noncomputable def tmIntRootLoop (M : MulSpec) :
    TM2Spec nat4Enc natEnc (fun x => intRootAux x.2.1 x.2.2 x.1.1 x.1.2) :=
  let W : (ℕ × ℕ) × (ℕ × ℕ) → ℕ := fun x =>
    max (natEnc x.1.1).length (natEnc x.1.2).length + (natEnc x.1.2).length +
      (natEnc x.2.1).length + (natEnc x.2.2).length + 1
  tmLoopBounded (fun x => intRootAux x.2.1 x.2.2 x.1.1 x.1.2) (tmIntRootStep M)
    (fun x => ((natEnc (x.1.2 - x.1.1)).length + 1) *
      (((natEnc x.2.2).length + 1) * (420000 * mulTimeBound M (2 * ((natEnc x.2.1).length + 1)) + 26000000200 * W x)))
    (fun x => mulSpace M (2 * ((natEnc x.2.1).length + 1)) + 95200 * W x)
    (fun x0 => by
      set W0 := W x0
      let I : (ℕ × ℕ) × (ℕ × ℕ) → Prop := fun y =>
        y.2.1 = x0.2.1 ∧ y.2.2 = x0.2.2 ∧ y.1.1 ≤ max x0.1.1 x0.1.2 ∧ y.1.2 ≤ x0.1.2
      let Φ : (ℕ × ℕ) × (ℕ × ℕ) → ℕ := fun y => (natEnc (y.1.2 - y.1.1)).length
      refine loopTrace_of_measure I Φ (fun y => intRootAux y.2.1 y.2.2 y.1.1 y.1.2)
        (((natEnc x0.2.2).length + 1) * (420000 * mulTimeBound M (2 * ((natEnc x0.2.1).length + 1)) + 26000000200 * W0))
        (mulSpace M (2 * ((natEnc x0.2.1).length + 1)) + 95200 * W0)
        (fun y hy => by
          rcases hy with ⟨hn, hb, hlo, hhi⟩
          have hloL : (natEnc y.1.1).length ≤ max (natEnc x0.1.1).length (natEnc x0.1.2).length := by
            rcases le_max_iff.mp hlo with h | h
            · exact le_trans (natEnc_length_mono h) (le_max_left _ _)
            · exact le_trans (natEnc_length_mono h) (le_max_right _ _)
          have hhiL : (natEnc y.1.2).length ≤ (natEnc x0.1.2).length := natEnc_length_mono hhi
          have hyL : (natEnc y.1.1).length + (natEnc y.1.2).length + (natEnc x0.2.1).length + (natEnc x0.2.2).length + 1 ≤ W0 := by
            dsimp only [W0, W]; omega
          have hW1 : 1 ≤ W0 := by dsimp only [W0, W]; omega
          have hst1_raw := tmIntRootStep_timeOf_le M y
          have hst2 := tmIntRootStep_spaceOf_le M y
          dsimp only at hst1_raw hst2
          rw [hn, hb] at hst1_raw hst2
          have hInL : (nat4Enc y).length ≤ 14 * W0 := by simp only [nat4Enc_length]; rw [hn, hb]; omega
          have hOutL : (match intRootStepFn y with | .inl y' => (nat4Enc y').length | .inr b => (natEnc b).length) ≤ 20 * W0 := by
            dsimp only [intRootStepFn]
            by_cases hlt : y.1.1 < y.1.2
            · simp only [hlt, decide_true, ↓reduceIte]
              have hmid_le : (y.1.1 + y.1.2 + 1) / 2 ≤ y.1.2 := by omega
              have hmidL : (natEnc ((y.1.1 + y.1.2 + 1) / 2)).length ≤ (natEnc y.1.2).length :=
                natEnc_length_mono hmid_le
              have hmidP : (natEnc ((y.1.1 + y.1.2 + 1) / 2 - 1)).length ≤ (natEnc y.1.2).length :=
                le_trans (natEnc_length_sub_le _ 1) hmidL
              split_ifs <;> simp only [nat4Enc_length] <;> rw [hn, hb] <;> omega
            · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
          refine ⟨?_, ?_, ?_⟩
          · have h1 := Nat.mul_le_mul_left 13000000000 hyL
            have h2 : 210000 * mulTimeBound M (2 * ((natEnc x0.2.1).length + 1)) +
                13000000000 * ((natEnc y.1.1).length + (natEnc y.1.2).length + (natEnc x0.2.1).length + (natEnc x0.2.2).length + 1) ≤
                210000 * mulTimeBound M (2 * ((natEnc x0.2.1).length + 1)) + 13000000000 * W0 := by
              linarith only [h1]
            have h3 := Nat.mul_le_mul_left ((natEnc x0.2.2).length + 1) h2
            have hst1 : (tmIntRootStep M).timeOf y ≤
                ((natEnc x0.2.2).length + 1) * (210000 * mulTimeBound M (2 * ((natEnc x0.2.1).length + 1)) + 13000000000 * W0) :=
              le_trans hst1_raw h3
            have hpos : 1 ≤ (natEnc x0.2.2).length + 1 := Nat.succ_pos _
            have hslack := Nat.mul_le_mul_right (200 * W0) hpos
            have h200 : 1 * (200 * W0) = 200 * W0 := Nat.one_mul _
            have hdist : ((natEnc x0.2.2).length + 1) * (420000 * mulTimeBound M (2 * ((natEnc x0.2.1).length + 1)) + 26000000200 * W0) =
                2 * (((natEnc x0.2.2).length + 1) * (210000 * mulTimeBound M (2 * ((natEnc x0.2.1).length + 1)) + 13000000000 * W0)) +
                  ((natEnc x0.2.2).length + 1) * (200 * W0) := by ring
            cases hstf : intRootStepFn y <;> rw [hstf] at hOutL <;> linarith only [hst1, hInL, hOutL, hW1, hslack, h200, hdist]
          · have h1 := Nat.mul_le_mul_left 95000 hyL
            have hs_step : (tmIntRootStep M).spaceOf y ≤ mulSpace M (2 * ((natEnc x0.2.1).length + 1)) + 95200 * W0 := by
              linarith only [hst2, h1]
            have hs_in : (nat4Enc y).length ≤ mulSpace M (2 * ((natEnc x0.2.1).length + 1)) + 95200 * W0 :=
              le_trans hInL (by omega)
            cases hstf : intRootStepFn y <;> rw [hstf] at hOutL <;>
              exact max_le hs_step (max_le hs_in (le_trans hOutL (by omega)))
          · dsimp only [intRootStepFn]
            by_cases hlt : y.1.1 < y.1.2
            · simp only [hlt, decide_true, ↓reduceIte]
              let mid := (y.1.1 + y.1.2 + 1) / 2
              have hdiff_ne : y.1.2 - y.1.1 ≠ 0 := by omega
              have hdiv_lt : (natEnc ((y.1.2 - y.1.1) / 2)).length < (natEnc (y.1.2 - y.1.1)).length :=
                natEnc_length_div2_lt hdiff_ne
              have hmin_iff : min (mid ^ y.2.2) (y.2.1 + 1) ≤ y.2.1 ↔ mid ^ y.2.2 ≤ y.2.1 := by
                simp only [min_le_iff]; omega
              by_cases hle : mid ^ y.2.2 ≤ y.2.1
              · have hle' : min (mid ^ y.2.2) (y.2.1 + 1) ≤ y.2.1 := hmin_iff.mpr hle
                dsimp only [mid] at hle' hle
                simp only [hle', decide_true, ↓reduceIte]
                have hmid_le : mid ≤ x0.1.2 := by dsimp only [mid]; omega
                have hsub : y.1.2 - mid ≤ (y.1.2 - y.1.1) / 2 := by dsimp only [mid]; omega
                refine ⟨⟨hn, hb, le_trans hmid_le (le_max_right _ _), hhi⟩, ?_,
                  lt_of_le_of_lt (natEnc_length_mono hsub) hdiv_lt⟩
                conv_rhs => rw [intRootAux]; dsimp only
                simp only [hlt, ↓reduceDIte, hle, ↓reduceIte]
              · have hle' : ¬ min (mid ^ y.2.2) (y.2.1 + 1) ≤ y.2.1 := fun h => hle (hmin_iff.mp h)
                dsimp only [mid] at hle' hle
                simp only [hle', decide_false, Bool.false_eq_true, ↓reduceIte]
                have hsub : (mid - 1) - y.1.1 ≤ (y.1.2 - y.1.1) / 2 := by dsimp only [mid]; omega
                refine ⟨⟨hn, hb, hlo, by dsimp only [mid]; omega⟩, ?_,
                  lt_of_le_of_lt (natEnc_length_mono hsub) hdiv_lt⟩
                conv_rhs => rw [intRootAux]; dsimp only
                simp only [hlt, ↓reduceDIte, hle, ↓reduceIte]
            · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
              rw [intRootAux]; simp only [hlt, ↓reduceDIte])
        x0 ⟨rfl, rfl, le_max_left _ _, le_rfl⟩)

private noncomputable def tmIntRoot (M : MulSpec) :
    TM2Spec nat2Enc natEnc (fun p => intRoot p.1 p.2) :=
  let mInit := TM2Spec.pair
    (TM2Spec.pair (TM2Spec.const nat2Enc natEnc 0) (TM2Spec.fst natEnc natEnc))
    (TM2Spec.id nat2Enc)
  let mFull := TM2Spec.comp mInit (tmIntRootLoop M)
  mFull.weaken (fun _ => rfl) mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma intRootAux_le_hi (n b lo hi : ℕ) (hle : lo ≤ hi) : intRootAux n b lo hi ≤ hi := by
  induction hd : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | h d ih =>
    rw [intRootAux]
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceDIte]
      split_ifs
      · exact ih (hi - (lo + hi + 1) / 2) (by omega) _ hi (by omega) rfl
      · exact le_trans (ih (((lo + hi + 1) / 2 - 1) - lo) (by omega) lo _ (by omega) rfl) (by omega)
    · simp only [hlt, ↓reduceDIte]; exact hle

private lemma intRoot_le_self (n b : ℕ) : intRoot n b ≤ n :=
  intRootAux_le_hi n b 0 n (Nat.zero_le n)

private lemma tmIntRoot_cost (M : MulSpec) (p : ℕ × ℕ) :
    let L := (natEnc p.1).length + (natEnc p.2).length + 1
    let M2 := mulTimeBound M (2 * ((natEnc p.1).length + 1))
    (tmIntRoot M).timeOf p ≤
      ((natEnc p.1).length + 1) * (((natEnc p.2).length + 1) * (840000 * M2 + 160000000000 * L)) ∧
    (tmIntRoot M).spaceOf p ≤ mulSpace M (2 * ((natEnc p.1).length + 1)) + 300000 * L := by
  intro L M2
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hIn : (nat2Enc p).length ≤ 4 * L := by simp only [nat2Enc_length, L]; omega
  have hMid : (nat4Enc ((0, p.1), p)).length ≤ 14 * L := by
    simp only [nat4Enc_length, natEnc_length_zero, L]; omega
  have hOut : (natEnc (intRoot p.1 p.2)).length ≤ (natEnc p.1).length :=
    natEnc_length_mono (intRoot_le_self p.1 p.2)
  have hW0 : max (natEnc 0).length (natEnc p.1).length + (natEnc p.1).length +
      (natEnc p.1).length + (natEnc p.2).length + 1 ≤ 3 * L := by
    simp only [natEnc_length_zero, zero_le, max_eq_right, L]; omega
  dsimp only [tmIntRoot, TM2Spec.weaken]
  constructor
  · have hC : (TM2Spec.const nat2Enc natEnc 0).timeOf p ≤ 15 * L := by
      simp only [tm2Spec_const_timeOf]; omega
    have hF : (TM2Spec.fst natEnc natEnc).timeOf p ≤ 14 * L := by
      simp only [tm2Spec_fst_timeOf, L]; omega
    have hpL := pair_t _ _ p hC hF (l := 10 * L) (by simp only [natEnc_length_zero]; dsimp only [L] at hIn ⊢; omega)
    have hId : (TM2Spec.id nat2Enc).timeOf p ≤ 22 * L := by
      simp only [tm2Spec_id_timeOf]; omega
    have hInit := pair_t _ _ p hpL hId (l := 16 * L)
      (by simp only [pairBitEnc_length, natEnc_length_zero]; dsimp only [L] at hIn ⊢; omega)
    have hLoop : (tmIntRootLoop M).timeOf ((0, p.1), p) ≤
        ((natEnc p.1).length + 1) * (((natEnc p.2).length + 1) * (420000 * M2 + 78000000600 * L)) + 100 * L := by
      dsimp only [tmIntRootLoop]
      rw [tmLoopBounded_timeOf]
      simp only [Nat.sub_zero]
      have h1 := Nat.mul_le_mul_left 26000000200 hW0
      have h2 : 420000 * M2 + 26000000200 * (max (natEnc 0).length (natEnc p.1).length + (natEnc p.1).length +
            (natEnc p.1).length + (natEnc p.2).length + 1) ≤
          420000 * M2 + 78000000600 * L := by linarith only [h1]
      have h3 := Nat.mul_le_mul_left ((natEnc p.1).length + 1) (Nat.mul_le_mul_left ((natEnc p.2).length + 1) h2)
      have h4 : 4 * (nat4Enc ((0, p.1), p)).length + 4 * (natEnc (intRootAux p.1 p.2 0 p.1)).length + 14 ≤ 100 * L := by
        change 4 * (nat4Enc ((0, p.1), p)).length + 4 * (natEnc (intRoot p.1 p.2)).length + 14 ≤ 100 * L
        dsimp only [L] at hMid hOut hL1 ⊢; omega
      linarith only [h3, h4]
    refine le_trans (comp_t _ _ p hInit hLoop (l := 24 * L)
      (by change (nat2Enc p).length + (nat4Enc ((0, p.1), p)).length + (natEnc (intRoot p.1 p.2)).length + 1 ≤ 24 * L
          dsimp only [L] at hIn hMid hOut hL1 ⊢; omega)) ?_
    have hpos1 : 1 ≤ (natEnc p.1).length + 1 := Nat.succ_pos _
    have hpos2 : 1 ≤ (natEnc p.2).length + 1 := Nat.succ_pos _
    have hpos : 1 ≤ ((natEnc p.1).length + 1) * ((natEnc p.2).length + 1) := Nat.mul_pos hpos1 hpos2
    have hslack := Nat.mul_le_mul_right (3999998800 * L) hpos
    have h1 : 1 * (3999998800 * L) = 3999998800 * L := Nat.one_mul _
    have hdist : ((natEnc p.1).length + 1) * (((natEnc p.2).length + 1) * (840000 * M2 + 160000000000 * L)) =
        2 * (((natEnc p.1).length + 1) * (((natEnc p.2).length + 1) * (420000 * M2 + 78000000600 * L))) +
          ((natEnc p.1).length + 1) * ((natEnc p.2).length + 1) * (3999998800 * L) := by ring
    linarith only [hslack, h1, hdist]
  · have hC : (TM2Spec.const nat2Enc natEnc 0).spaceOf p ≤ 5 * L := by
      simp only [tm2Spec_const_spaceOf, natEnc_length_zero]; omega
    have hF : (TM2Spec.fst natEnc natEnc).spaceOf p ≤ 8 * L := by
      simp only [tm2Spec_fst_spaceOf, L]; omega
    have hpL := pair_s_flat _ _ p hC hF (l := 10 * L) (s := 170 * L)
      (by simp only [natEnc_length_zero]; dsimp only [L] at hIn ⊢; omega) (by omega) (by omega)
    have hId : (TM2Spec.id nat2Enc).spaceOf p ≤ 13 * L := by
      simp only [tm2Spec_id_spaceOf]; omega
    have hInit := pair_s_flat _ _ p hpL hId (l := 16 * L) (s := 450 * L)
      (by simp only [pairBitEnc_length, natEnc_length_zero]; dsimp only [L] at hIn ⊢; omega) (by omega) (by omega)
    have hLoop : (tmIntRootLoop M).spaceOf ((0, p.1), p) ≤ mulSpace M (2 * ((natEnc p.1).length + 1)) + 290000 * L := by
      dsimp only [tmIntRootLoop]
      rw [tmLoopBounded_spaceOf]
      have h1 := Nat.mul_le_mul_left 95200 hW0
      have h2 : max (mulSpace M (2 * ((natEnc p.1).length + 1)) +
            95200 * (max (natEnc 0).length (natEnc p.1).length + (natEnc p.1).length +
              (natEnc p.1).length + (natEnc p.2).length + 1))
          (max (nat4Enc ((0, p.1), p)).length (natEnc (intRootAux p.1 p.2 0 p.1)).length) ≤
          mulSpace M (2 * ((natEnc p.1).length + 1)) + 286000 * L := by
        change max _ (max _ (natEnc (intRoot p.1 p.2)).length) ≤ _
        exact max_le (by linarith only [h1]) (max_le (by omega) (by dsimp only [L] at hOut ⊢; omega))
      have h3 : (nat4Enc ((0, p.1), p)).length + (natEnc (intRootAux p.1 p.2 0 p.1)).length + 1 ≤ 20 * L := by
        change (nat4Enc ((0, p.1), p)).length + (natEnc (intRoot p.1 p.2)).length + 1 ≤ 20 * L
        dsimp only [L] at hMid hOut hL1 ⊢; omega
      linarith only [h2, h3]
    have hms0 : 0 ≤ mulSpace M (2 * ((natEnc p.1).length + 1)) := Nat.zero_le _
    exact comp_s_flat _ _ p hInit hLoop (l := 24 * L) (s := mulSpace M (2 * ((natEnc p.1).length + 1)) + 300000 * L)
      (by change (nat2Enc p).length + (nat4Enc ((0, p.1), p)).length + (natEnc (intRoot p.1 p.2)).length + 1 ≤ 24 * L
          dsimp only [L] at hIn hMid hOut hL1 ⊢; omega)
      (by linarith only [hms0]) (by linarith only [hms0])

attribute [irreducible] tmIntRoot

/-! ### Perfect-Power Test `tmIsPerfectPower M` -/

private def ppPred (p : ℕ × ℕ) : Bool :=
  let a := intRoot p.2 p.1
  if decide (2 ≤ a) then decide (min (a ^ p.1) (p.2 + 1) = p.2) else false

private noncomputable def tmPpPred (M : MulSpec) : TM2Spec nat2Enc boolBitEnc ppPred :=
  let mRoot := TM2Spec.comp (TM2Spec.pair (TM2Spec.snd natEnc natEnc) (TM2Spec.fst natEnc natEnc)) (tmIntRoot M)
  let mGe2 := TM2Spec.comp (TM2Spec.pair (TM2Spec.const nat2Enc natEnc 2) mRoot) tmNatLe
  let mPowEq := TM2Spec.comp
    (TM2Spec.pair
      (TM2Spec.comp (TM2Spec.pair mRoot (TM2Spec.pair (TM2Spec.fst natEnc natEnc) (TM2Spec.snd natEnc natEnc)))
        (tmCappedPow M))
      (TM2Spec.snd natEnc natEnc))
    tmNatEq
  TM2Spec.cond mGe2 mPowEq (TM2Spec.const nat2Enc boolBitEnc false)

private lemma tmPpPred_cost (M : MulSpec) (p : ℕ × ℕ) :
    let L := (natEnc p.1).length + (natEnc p.2).length + 1
    let M2 := mulTimeBound M (2 * ((natEnc p.2).length + 1))
    (tmPpPred M).timeOf p ≤
      ((natEnc p.2).length + 1) * (((natEnc p.1).length + 1) * (75000000 * M2 + 15000000000000 * L)) ∧
    (tmPpPred M).spaceOf p ≤ mulSpace M (2 * ((natEnc p.2).length + 1)) + 310000 * L := by
  intro L M2
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  let a := intRoot p.2 p.1
  have haL : (natEnc a).length ≤ (natEnc p.2).length := natEnc_length_mono (intRoot_le_self p.2 p.1)
  have hIn : (nat2Enc p).length ≤ 4 * L := by simp only [nat2Enc_length, L]; omega
  have hpowL : (natEnc (min (a ^ p.1) (p.2 + 1))).length ≤ (natEnc p.2).length + 1 :=
    le_trans (natEnc_length_mono (min_le_right _ _)) (natEnc_length_succ_le p.2)
  have h2L : (natEnc 2).length = 2 := by decide
  have hposN : 1 ≤ (natEnc p.2).length + 1 := Nat.succ_pos _
  have hposB : 1 ≤ (natEnc p.1).length + 1 := Nat.succ_pos _
  have hposNB : 1 ≤ ((natEnc p.2).length + 1) * ((natEnc p.1).length + 1) := Nat.mul_pos hposN hposB
  dsimp only [tmPpPred]
  let mRoot := TM2Spec.comp (TM2Spec.pair (TM2Spec.snd natEnc natEnc) (TM2Spec.fst natEnc natEnc)) (tmIntRoot M)
  let mGe2 := TM2Spec.comp (TM2Spec.pair (TM2Spec.const nat2Enc natEnc 2) mRoot) tmNatLe
  let mPowEq := TM2Spec.comp
    (TM2Spec.pair
      (TM2Spec.comp (TM2Spec.pair mRoot (TM2Spec.pair (TM2Spec.fst natEnc natEnc) (TM2Spec.snd natEnc natEnc)))
        (tmCappedPow M))
      (TM2Spec.snd natEnc natEnc))
    tmNatEq
  constructor
  · have hF : (TM2Spec.fst natEnc natEnc).timeOf p ≤ 14 * L := by simp only [tm2Spec_fst_timeOf, L]; omega
    have hS : (TM2Spec.snd natEnc natEnc).timeOf p ≤ 14 * L := by simp only [tm2Spec_snd_timeOf, L]; omega
    have hSwap := pair_t (TM2Spec.snd natEnc natEnc) (TM2Spec.fst natEnc natEnc) p hS hF (l := 10 * L)
      (by simp only [pairBitEnc_length, L]; omega)
    have hir : (tmIntRoot M).timeOf (p.2, p.1) ≤
        ((natEnc p.2).length + 1) * (((natEnc p.1).length + 1) * (840000 * M2 + 160000000000 * L)) := by
      have h := (tmIntRoot_cost M (p.2, p.1)).1
      have heq : (natEnc p.2).length + (natEnc p.1).length + 1 = L := by dsimp only [L]; omega
      rw [heq] at h; exact h
    have hRoot_raw := comp_t _ (tmIntRoot M) p hSwap hir (l := 12 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L, a] at hIn haL ⊢; omega)
    have hRoot : mRoot.timeOf p ≤
        ((natEnc p.2).length + 1) * (((natEnc p.1).length + 1) * (1680000 * M2 + 320001000000 * L)) := by
      have hs := Nat.mul_le_mul_right (1000000 * L) hposNB
      have h1 : 1 * (1000000 * L) = 1000000 * L := Nat.one_mul _
      have hd : ((natEnc p.2).length + 1) * (((natEnc p.1).length + 1) * (1680000 * M2 + 320001000000 * L)) =
          2 * (((natEnc p.2).length + 1) * (((natEnc p.1).length + 1) * (840000 * M2 + 160000000000 * L))) +
            ((natEnc p.2).length + 1) * ((natEnc p.1).length + 1) * (1000000 * L) := by ring
      linarith only [hRoot_raw, hs, h1, hd]
    have hC2 : (TM2Spec.const nat2Enc natEnc 2).timeOf p ≤ 15 * L := by simp only [tm2Spec_const_timeOf]; omega
    have hpGe2 := pair_t _ _ p hC2 hRoot (l := 10 * L) (by rw [h2L]; dsimp only [L, a] at hIn haL ⊢; omega)
    have hle_t : tmNatLe.timeOf (2, a) ≤ 60 * L := by
      have h := tmNatLe_timeOf_le (2, a); rw [h2L] at h; dsimp only [L, a] at h haL ⊢; omega
    have hGe2 := comp_t _ tmNatLe p hpGe2 hle_t (l := 12 * L)
      (by simp only [pairBitEnc_length, boolBitEnc, List.length_singleton, h2L]; dsimp only [L, a] at hIn haL ⊢; omega)
    have hIdP := pair_t (TM2Spec.fst natEnc natEnc) (TM2Spec.snd natEnc natEnc) p hF hS (l := 10 * L)
      (by simp only [pairBitEnc_length, L]; omega)
    have hpCP := pair_t _ _ p hRoot hIdP (l := 12 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L, a] at hIn haL ⊢; omega)
    have hcpL : (natEnc a).length + (natEnc p.1).length + (natEnc p.2).length + 1 ≤ 2 * L := by
      dsimp only [L, a] at haL ⊢; omega
    have hcp : (tmCappedPow M).timeOf (a, (p.1, p.2)) ≤
        ((natEnc p.2).length + 1) * (((natEnc p.1).length + 1) * (6144 * M2 + 250000000 * L)) := by
      have h := (tmCappedPow_cost M (a, (p.1, p.2))).1
      have h1 := Nat.mul_le_mul_left 125000000 hcpL
      have h2 : 6144 * M2 + 125000000 * ((natEnc a).length + (natEnc p.1).length + (natEnc p.2).length + 1) ≤
          6144 * M2 + 250000000 * L := by linarith only [h1]
      have h3 := Nat.mul_le_mul_left ((natEnc p.1).length + 1) h2
      have h4 := Nat.mul_le_mul_right (((natEnc p.1).length + 1) * (6144 * M2 + 250000000 * L)) hposN
      have h5 : 1 * (((natEnc p.1).length + 1) * (6144 * M2 + 250000000 * L)) =
          ((natEnc p.1).length + 1) * (6144 * M2 + 250000000 * L) := Nat.one_mul _
      linarith only [h, h3, h4, h5]
    have hCP := comp_t _ (tmCappedPow M) p hpCP hcp (l := 18 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L, a] at haL hpowL ⊢; omega)
    have hpEq := pair_t _ (TM2Spec.snd natEnc natEnc) p hCP hS (l := 12 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L, a] at hpowL ⊢; omega)
    have heq_t : tmNatEq.timeOf (min (a ^ p.1) (p.2 + 1), p.2) ≤ 32 * L := by
      have h := tmNatEq_timeOf_le (min (a ^ p.1) (p.2 + 1), p.2); dsimp only [L, a] at h hpowL ⊢; omega
    have hPowEq := comp_t _ tmNatEq p hpEq heq_t (l := 14 * L)
      (by simp only [pairBitEnc_length, boolBitEnc, List.length_singleton]; dsimp only [L, a] at hIn hpowL ⊢; omega)
    have hFalse : (TM2Spec.const nat2Enc boolBitEnc false).timeOf p ≤ 15 * L := by
      simp only [tm2Spec_const_timeOf]; omega
    have hBr : (if decide (2 ≤ a) then mPowEq.timeOf p else (TM2Spec.const nat2Enc boolBitEnc false).timeOf p) ≤
        ((natEnc p.2).length + 1) * (((natEnc p.1).length + 1) * (30000000 * M2 + 5500000000000 * L)) := by
      have hs := Nat.mul_le_mul_right (1000000000 * L) hposNB
      have h1 : 1 * (1000000000 * L) = 1000000000 * L := Nat.one_mul _
      split_ifs
      · refine le_trans hPowEq ?_
        have hnn : 0 ≤ ((natEnc p.2).length + 1) * (((natEnc p.1).length + 1) * (3070848 * M2 + 376984000000 * L)) :=
          Nat.zero_le _
        have hd : ((natEnc p.2).length + 1) * (((natEnc p.1).length + 1) * (30000000 * M2 + 5500000000000 * L)) =
            16 * (((natEnc p.2).length + 1) * (((natEnc p.1).length + 1) * (1680000 * M2 + 320001000000 * L))) +
              8 * (((natEnc p.2).length + 1) * (((natEnc p.1).length + 1) * (6144 * M2 + 250000000 * L))) +
                ((natEnc p.2).length + 1) * (((natEnc p.1).length + 1) * (3070848 * M2 + 376984000000 * L)) +
                  ((natEnc p.2).length + 1) * ((natEnc p.1).length + 1) * (1000000000 * L) := by ring
        linarith only [hs, h1, hd, hnn]
      · refine le_trans hFalse ?_
        have hnn : 0 ≤ ((natEnc p.2).length + 1) * (((natEnc p.1).length + 1) * (30000000 * M2 + 5499000000000 * L)) :=
          Nat.zero_le _
        have hd : ((natEnc p.2).length + 1) * (((natEnc p.1).length + 1) * (30000000 * M2 + 5500000000000 * L)) =
            ((natEnc p.2).length + 1) * (((natEnc p.1).length + 1) * (30000000 * M2 + 5499000000000 * L)) +
              ((natEnc p.2).length + 1) * ((natEnc p.1).length + 1) * (1000000000 * L) := by ring
        linarith only [hs, h1, hd, hnn]
    refine le_trans (cond_t mGe2 mPowEq (TM2Spec.const nat2Enc boolBitEnc false) p hGe2 hBr (l := 8 * L)
      (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L] at hIn ⊢; omega)) ?_
    have hs := Nat.mul_le_mul_right (1000000000 * L) hposNB
    have h1 : 1 * (1000000000 * L) = 1000000000 * L := Nat.one_mul _
    have hnn : 0 ≤ ((natEnc p.2).length + 1) * (((natEnc p.1).length + 1) * (1560000 * M2 + 1438992000000 * L)) :=
      Nat.zero_le _
    have hd : ((natEnc p.2).length + 1) * (((natEnc p.1).length + 1) * (75000000 * M2 + 15000000000000 * L)) =
        8 * (((natEnc p.2).length + 1) * (((natEnc p.1).length + 1) * (1680000 * M2 + 320001000000 * L))) +
          2 * (((natEnc p.2).length + 1) * (((natEnc p.1).length + 1) * (30000000 * M2 + 5500000000000 * L))) +
            ((natEnc p.2).length + 1) * (((natEnc p.1).length + 1) * (1560000 * M2 + 1438992000000 * L)) +
              ((natEnc p.2).length + 1) * ((natEnc p.1).length + 1) * (1000000000 * L) := by ring
    linarith only [hs, h1, hd, hnn]
  · let ms := mulSpace M (2 * ((natEnc p.2).length + 1))
    have hms0 : 0 ≤ ms := Nat.zero_le _
    have hF : (TM2Spec.fst natEnc natEnc).spaceOf p ≤ 8 * L := by simp only [tm2Spec_fst_spaceOf, L]; omega
    have hS : (TM2Spec.snd natEnc natEnc).spaceOf p ≤ 8 * L := by simp only [tm2Spec_snd_spaceOf, L]; omega
    have hSwap := pair_s_flat _ _ p hS hF (l := 10 * L) (s := 170 * L)
      (by simp only [pairBitEnc_length, L]; omega) (by omega) (by omega)
    have hir : (tmIntRoot M).spaceOf (p.2, p.1) ≤ ms + 300000 * L := by
      have h := (tmIntRoot_cost M (p.2, p.1)).2
      have heq : (natEnc p.2).length + (natEnc p.1).length + 1 = L := by dsimp only [L]; omega
      rw [heq] at h; exact h
    have hRoot := comp_s_flat _ (tmIntRoot M) p hSwap hir (l := 12 * L) (s := ms + 300200 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L, a] at hIn haL ⊢; omega)
      (by linarith only [hms0]) (by linarith only [hms0])
    have hC2 : (TM2Spec.const nat2Enc natEnc 2).spaceOf p ≤ 8 * L := by
      simp only [tm2Spec_const_spaceOf, h2L]; omega
    have hpGe2 := pair_s_flat _ _ p hC2 hRoot (l := 10 * L) (s := ms + 300400 * L)
      (by rw [h2L]; dsimp only [L, a] at hIn haL ⊢; omega)
      (by linarith only [hms0]) (by linarith only [hms0])
    have hle_s : tmNatLe.spaceOf (2, a) ≤ 40 * L := by
      have h := tmNatLe_spaceOf_le (2, a); rw [h2L] at h; dsimp only [L, a] at h haL ⊢; omega
    have hGe2 := comp_s_flat _ tmNatLe p hpGe2 hle_s (l := 12 * L) (s := ms + 300600 * L)
      (by simp only [pairBitEnc_length, boolBitEnc, List.length_singleton, h2L]; dsimp only [L, a] at hIn haL ⊢; omega)
      (by linarith only [hms0]) (by linarith only [hms0])
    have hIdP := pair_s_flat _ _ p hF hS (l := 10 * L) (s := 170 * L)
      (by simp only [pairBitEnc_length, L]; omega) (by omega) (by omega)
    have hpCP := pair_s_flat _ _ p hRoot hIdP (l := 12 * L) (s := ms + 300500 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L, a] at hIn haL ⊢; omega)
      (by linarith only [hms0]) (by linarith only [hms0])
    have hcpL : (natEnc a).length + (natEnc p.1).length + (natEnc p.2).length + 1 ≤ 2 * L := by
      dsimp only [L, a] at haL ⊢; omega
    have hcp : (tmCappedPow M).spaceOf (a, (p.1, p.2)) ≤ ms + 60000 * L := by
      have h := (tmCappedPow_cost M (a, (p.1, p.2))).2
      have h1 := Nat.mul_le_mul_left 30000 hcpL
      dsimp only [ms] at h ⊢; linarith only [h, h1]
    have hCP := comp_s_flat _ (tmCappedPow M) p hpCP hcp (l := 18 * L) (s := ms + 300800 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L, a] at haL hpowL ⊢; omega)
      (by linarith only [hms0]) (by linarith only [hms0])
    have hpEq := pair_s_flat _ (TM2Spec.snd natEnc natEnc) p hCP hS (l := 12 * L) (s := ms + 301100 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L, a] at hpowL ⊢; omega)
      (by linarith only [hms0]) (by linarith only [hms0])
    have heq_s : tmNatEq.spaceOf (min (a ^ p.1) (p.2 + 1), p.2) ≤ 40 * L := by
      have h := tmNatEq_spaceOf_le (min (a ^ p.1) (p.2 + 1), p.2); dsimp only [L, a] at h hpowL ⊢; omega
    have hPowEq := comp_s_flat _ tmNatEq p hpEq heq_s (l := 14 * L) (s := ms + 301300 * L)
      (by simp only [pairBitEnc_length, boolBitEnc, List.length_singleton]; dsimp only [L, a] at hIn hpowL ⊢; omega)
      (by linarith only [hms0]) (by linarith only [hms0])
    have hFalse : (TM2Spec.const nat2Enc boolBitEnc false).spaceOf p ≤ 8 * L := by
      simp only [tm2Spec_const_spaceOf, boolBitEnc, List.length_singleton]; omega
    have hBr : (if decide (2 ≤ a) then mPowEq.spaceOf p
        else (TM2Spec.const nat2Enc boolBitEnc false).spaceOf p) ≤ ms + 301300 * L := by
      split_ifs
      · exact hPowEq
      · exact le_trans hFalse (by linarith only [hms0])
    exact cond_s_flat mGe2 mPowEq (TM2Spec.const nat2Enc boolBitEnc false) p hGe2 hBr (l := 8 * L) (s := ms + 310000 * L)
      (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L] at hIn ⊢; omega)
      (by linarith only [hms0]) (by linarith only [hms0])

private lemma ppPred_eq_true_iff (b n : ℕ) :
    ppPred (b, n) = true ↔ 2 ≤ intRoot n b ∧ (intRoot n b) ^ b = n := by
  unfold ppPred
  by_cases h2 : 2 ≤ intRoot n b
  · simp only [h2, decide_true, ↓reduceIte, decide_eq_true_eq, true_and]
    constructor
    · intro h; by_cases hle : (intRoot n b) ^ b ≤ n + 1
      · rwa [min_eq_left hle] at h
      · rw [min_eq_right (by omega)] at h; omega
    · intro h; rw [h, min_eq_left (Nat.le_succ n)]
  · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte, false_and]

private lemma isPerfectPower_eq_findFirst (n : ℕ) :
    isPerfectPower n =
      if decide (n ≤ 1) then false
      else !decide (findFirstFn ppPred 2 (Nat.log 2 n + 1) n = 0) := by
  by_cases hn1 : n ≤ 1
  · simp [isPerfectPower, hn1]
  · simp only [hn1, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hn2 : 2 ≤ n := by omega
    apply Bool.eq_iff_iff.mpr
    rw [Bool.not_eq_true', decide_eq_false_iff_not, findFirstFn_eq_zero_iff (by omega)]
    push Not
    simp only [Bool.ne_false_iff]
    rw [isPerfectPower_eq_true_iff hn2]
    constructor
    · rintro ⟨a, ha2, b, hb2, hab⟩
      have hlog : b ≤ Nat.log 2 n + 1 := by
        have h2b : 2 ^ b < 2 ^ (Nat.log 2 n + 1) := by
          calc 2 ^ b ≤ a ^ b := Nat.pow_le_pow_left ha2 b
            _ = n := hab
            _ < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
        have hlt := (Nat.pow_lt_pow_iff_right (show 1 < 2 by norm_num)).mp h2b
        omega
      refine ⟨b, hb2, hlog, (ppPred_eq_true_iff b n).mpr ?_⟩
      have ⟨hlo, hhi⟩ := intRoot_spec (n := n) (b := b) (by omega)
      have h1 : intRoot n b ≤ a := by
        by_contra hlt; push Not at hlt
        have := Nat.pow_lt_pow_left hlt (show b ≠ 0 by omega); omega
      have h2 : a ≤ intRoot n b := by
        by_contra hlt; push Not at hlt
        have := Nat.pow_le_pow_left (show intRoot n b + 1 ≤ a by omega) b; omega
      have heq : intRoot n b = a := by omega
      rw [heq]; exact ⟨ha2, hab⟩
    · rintro ⟨b, hb2, _, hpp⟩
      obtain ⟨ha2, hab⟩ := (ppPred_eq_true_iff b n).mp hpp
      exact ⟨intRoot n b, ha2, b, hb2, hab⟩

attribute [irreducible] tmPpPred

private noncomputable def tmPpSearch (M : MulSpec) :
    TM2Spec (pairBitEnc nat2Enc natEnc) natEnc (fun x => findFirstFn ppPred x.1.1 x.1.2 x.2) :=
  tmFindFirst (tmPpPred M)
    (fun p => ((natEnc p.2).length + 1) * (((natEnc p.1).length + 1) *
      (75000000 * mulTimeBound M (2 * ((natEnc p.2).length + 1)) +
        15000000000000 * ((natEnc p.1).length + (natEnc p.2).length + 1))))
    (fun p => mulSpace M (2 * ((natEnc p.2).length + 1)) +
      310000 * ((natEnc p.1).length + (natEnc p.2).length + 1))
    (fun j hi n hle => by
      have hjL : (natEnc j).length ≤ (natEnc hi).length := natEnc_length_mono hle
      have h := (tmPpPred_cost M (j, n)).1
      dsimp only at h ⊢
      have h1 : 75000000 * mulTimeBound M (2 * ((natEnc n).length + 1)) +
          15000000000000 * ((natEnc j).length + (natEnc n).length + 1) ≤
          75000000 * mulTimeBound M (2 * ((natEnc n).length + 1)) +
          15000000000000 * ((natEnc hi).length + (natEnc n).length + 1) := by linarith only [hjL]
      exact le_trans h (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) h1)))
    (fun j hi n hle => by
      have hjL : (natEnc j).length ≤ (natEnc hi).length := natEnc_length_mono hle
      have h := (tmPpPred_cost M (j, n)).2
      dsimp only at h ⊢; linarith only [h, hjL])

private lemma tmPpSearch_cost (M : MulSpec) (x : (ℕ × ℕ) × ℕ) :
    let L := (natEnc x.1.1).length + (natEnc x.1.2).length + (natEnc x.2).length + 1
    (tmPpSearch M).timeOf x ≤
      (x.1.2 + 1 - x.1.1 + 1) * (16 * (((natEnc x.2).length + 1) * (((natEnc x.1.2).length + 1) *
        (75000000 * mulTimeBound M (2 * ((natEnc x.2).length + 1)) +
          15000000000000 * ((natEnc x.1.2).length + (natEnc x.2).length + 1)))) + 1100000 * L) ∧
    (tmPpSearch M).spaceOf x ≤
      mulSpace M (2 * ((natEnc x.2).length + 1)) +
        310000 * ((natEnc x.1.2).length + (natEnc x.2).length + 1) + 5000 * L :=
  tmFindFirst_cost (tmPpPred M) _ _ _ _ x

attribute [irreducible] tmPpSearch

private noncomputable def tmIsPerfectPower (M : MulSpec) :
    TM2Spec natEnc boolBitEnc isPerfectPower :=
  let mHi := TM2Spec.comp tmNatLog2 tmNatSucc
  let mIn := TM2Spec.pair (TM2Spec.pair (TM2Spec.const natEnc natEnc 2) mHi) (TM2Spec.id natEnc)
  let mCheck := TM2Spec.comp (TM2Spec.comp (TM2Spec.comp mIn (tmPpSearch M)) tmNatIsZero) tmBoolNot
  let mFull := TM2Spec.cond
    (TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1)) tmNatLe)
    (TM2Spec.const natEnc boolBitEnc false)
    mCheck
  mFull.weaken (fun n => (isPerfectPower_eq_findFirst n).symm)
    mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmIsPerfectPower_cost (M : MulSpec) (n : ℕ) :
    let L := (natEnc n).length + 1
    let M2 := mulTimeBound M (2 * L)
    (tmIsPerfectPower M).timeOf n ≤ 5 * 10 ^ 16 * L ^ 4 * (M2 + 1) ∧
    (tmIsPerfectPower M).spaceOf n ≤ mulSpace M (2 * L) + 1000000 * L := by
  intro L M2
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hL2 : L ≤ L ^ 2 := by nlinarith only [hL1]
  have hL3 : L ^ 2 ≤ L ^ 3 := by nlinarith only [hL1, hL2]
  have hL4 : L ^ 3 ≤ L ^ 4 := by nlinarith only [hL1, hL3]
  let hi := Nat.log 2 n + 1
  have hhi_le : hi ≤ L := by
    by_cases hn : n = 0
    · subst hn; simp only [hi, Nat.log_zero_right, L, natEnc_length_zero]; omega
    · dsimp only [hi, L]; rw [natEnc_length_eq_log2_add_one hn]; omega
  have hhiL : (natEnc hi).length ≤ L := le_trans (natEnc_length_le_self hi) hhi_le
  have h2L : (natEnc 2).length = 2 := by decide
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hIn3L : (pairBitEnc nat2Enc natEnc ((2, hi), n)).length ≤ 16 * L := by
    simp only [pairBitEnc_length, h2L]; dsimp only [L, hi] at hhiL ⊢; omega
  have hResL : (natEnc (findFirstFn ppPred 2 hi n)).length ≤ L :=
    le_trans (natEnc_length_mono (findFirstFn_le ppPred 2 hi n)) hhiL
  dsimp only [tmIsPerfectPower, TM2Spec.weaken]
  let mHi := TM2Spec.comp tmNatLog2 tmNatSucc
  let mIn := TM2Spec.pair (TM2Spec.pair (TM2Spec.const natEnc natEnc 2) mHi) (TM2Spec.id natEnc)
  let mCheck := TM2Spec.comp (TM2Spec.comp (TM2Spec.comp mIn (tmPpSearch M)) tmNatIsZero) tmBoolNot
  constructor
  · have hId : (TM2Spec.id natEnc).timeOf n ≤ 10 * L := by simp only [tm2Spec_id_timeOf, L]; omega
    have hC1 : (TM2Spec.const natEnc natEnc 1).timeOf n ≤ 10 * L := by simp only [tm2Spec_const_timeOf, L]; omega
    have hle1_t : tmNatLe.timeOf (n, 1) ≤ 60 * L := by
      have h := tmNatLe_timeOf_le (n, 1); rw [h1L] at h; dsimp only [L] at h ⊢; omega
    have hLe1 := comp_t _ tmNatLe n
      (pair_t _ _ n hId hC1 (l := 4 * L) (by rw [h1L]; dsimp only [L]; omega))
      hle1_t
      (l := 6 * L) (by simp only [pairBitEnc_length, boolBitEnc, List.length_singleton, h1L]; dsimp only [L]; omega)
    have hCFalse : (TM2Spec.const natEnc boolBitEnc false).timeOf n ≤ 10 * L := by
      simp only [tm2Spec_const_timeOf, L]; omega
    have hLog : tmNatLog2.timeOf n ≤ 400 * L := by have h := tmNatLog2_timeOf_le n; dsimp only [L] at h ⊢; omega
    have hLogL : (natEnc (Nat.log 2 n)).length ≤ L := le_trans (natEnc_length_mono (Nat.le_succ _)) hhiL
    have hsucc_t : tmNatSucc.timeOf (Nat.log 2 n) ≤ 1300 * L := by
      have h := (tmNatSucc_cost (Nat.log 2 n)).1; dsimp only [L] at h hLogL ⊢; omega
    have hHi := comp_t tmNatLog2 tmNatSucc n hLog hsucc_t
      (l := 4 * L) (by dsimp only [L, hi] at hLogL hhiL ⊢; omega)
    have hC2 : (TM2Spec.const natEnc natEnc 2).timeOf n ≤ 10 * L := by simp only [tm2Spec_const_timeOf, L]; omega
    have hp2Hi := pair_t _ _ n hC2 hHi (l := 6 * L) (by rw [h2L]; dsimp only [L, hi] at hhiL ⊢; omega)
    have hInT := pair_t _ _ n hp2Hi hId (l := 12 * L)
      (by simp only [pairBitEnc_length, h2L]; dsimp only [L, hi] at hhiL ⊢; omega)
    have hSearch : (tmPpSearch M).timeOf ((2, hi), n) ≤
        2 * 10 ^ 15 * L ^ 4 * (M2 + 1) := by
      have h := (tmPpSearch_cost M ((2, hi), n)).1
      dsimp only at h
      have hM2_eq : mulTimeBound M (2 * ((natEnc n).length + 1)) = M2 := rfl
      rw [hM2_eq] at h
      have hiter : hi + 1 - 2 + 1 ≤ L := by omega
      have hLenc : (natEnc 2).length + (natEnc hi).length + (natEnc n).length + 1 ≤ 4 * L := by
        rw [h2L]; dsimp only [L, hi] at hhiL ⊢; omega
      have hT_le : ((natEnc n).length + 1) * (((natEnc hi).length + 1) *
            (75000000 * M2 + 15000000000000 * ((natEnc hi).length + (natEnc n).length + 1))) ≤
          10 ^ 14 * L ^ 3 * (M2 + 1) := by
        have hhi1 : (natEnc hi).length + 1 ≤ 2 * L := by omega
        have hsum : (natEnc hi).length + (natEnc n).length + 1 ≤ 2 * L := by dsimp only [L, hi] at hhiL ⊢; omega
        have hinner : 75000000 * M2 + 15000000000000 * ((natEnc hi).length + (natEnc n).length + 1) ≤
            30000000000000 * L * (M2 + 1) := by
          have ha : 75000000 * M2 ≤ 75000000 * L * M2 := by nlinarith only [hL1]
          have hb : 15000000000000 * ((natEnc hi).length + (natEnc n).length + 1) ≤ 30000000000000 * L := by omega
          nlinarith only [ha, hb, hL1]
        have hstep1 : ((natEnc hi).length + 1) *
            (75000000 * M2 + 15000000000000 * ((natEnc hi).length + (natEnc n).length + 1)) ≤
            60000000000000 * L ^ 2 * (M2 + 1) := by
          have := Nat.mul_le_mul hhi1 hinner
          nlinarith only [this]
        have hstep2 := Nat.mul_le_mul_left L hstep1
        have hLeq : (natEnc n).length + 1 = L := rfl
        have hmulL : L * (60000000000000 * L ^ 2 * (M2 + 1)) = 60000000000000 * L ^ 3 * (M2 + 1) := by ring
        have hnn : 0 ≤ L ^ 3 * (M2 + 1) := Nat.zero_le _
        rw [hLeq]; linarith only [hstep2, hmulL, hnn]
      have h16 : 16 * (((natEnc n).length + 1) * (((natEnc hi).length + 1) *
            (75000000 * M2 + 15000000000000 * ((natEnc hi).length + (natEnc n).length + 1)))) +
          1100000 * ((natEnc 2).length + (natEnc hi).length + (natEnc n).length + 1) ≤
          2 * 10 ^ 15 * L ^ 3 * (M2 + 1) := by
        have hlin : 1100000 * ((natEnc 2).length + (natEnc hi).length + (natEnc n).length + 1) ≤
            4400000 * L := by omega
        have hlin3 : 4400000 * L ≤ 4400000 * L ^ 3 * (M2 + 1) := by nlinarith only [hL1, hL2, hL3]
        nlinarith only [hT_le, hlin, hlin3]
      have hprod := Nat.mul_le_mul hiter h16
      have heq : L * (2 * 10 ^ 15 * L ^ 3 * (M2 + 1)) = 2 * 10 ^ 15 * L ^ 4 * (M2 + 1) := by ring
      exact le_trans h (le_trans hprod (le_of_eq heq))
    have hComp1 := comp_t _ _ n hInT hSearch (l := 20 * L)
      (by simp only [pairBitEnc_length, h2L]; dsimp only [L, hi] at hhiL hResL ⊢; omega)
    have hIsZ : tmNatIsZero.timeOf (findFirstFn ppPred 2 hi n) ≤ 1000 * L := by
      have h := (tmNatIsZero_cost (findFirstFn ppPred 2 hi n)).1; dsimp only [L, hi] at h hResL ⊢; omega
    have hComp2 := comp_t _ tmNatIsZero n hComp1 hIsZ (l := 6 * L)
      (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L, hi] at hResL ⊢; omega)
    have hCheck := comp_t _ tmBoolNot n hComp2 (tmBoolNot_timeOf_le _) (l := 4 * L)
      (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L]; omega)
    have hBr : (if decide (n ≤ 1) then (TM2Spec.const natEnc boolBitEnc false).timeOf n else mCheck.timeOf n) ≤
        2 * 10 ^ 16 * L ^ 4 * (M2 + 1) := by
      split_ifs
      · refine le_trans hCFalse ?_; nlinarith only [hL1, hL2, hL3, hL4]
      · refine le_trans hCheck ?_; nlinarith only [hL1, hL2, hL3, hL4]
    refine le_trans (cond_t _ (TM2Spec.const natEnc boolBitEnc false) mCheck n hLe1 hBr (l := 4 * L)
      (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L]; omega)) ?_
    nlinarith only [hL1, hL2, hL3, hL4]
  · have hId : (TM2Spec.id natEnc).spaceOf n ≤ 4 * L := by simp only [tm2Spec_id_spaceOf, L]; omega
    have hC1 : (TM2Spec.const natEnc natEnc 1).spaceOf n ≤ 3 * L := by
      simp only [tm2Spec_const_spaceOf, h1L, L]; omega
    have hp1 := pair_s_flat _ _ n hId hC1 (l := 4 * L) (s := 80 * L)
      (by rw [h1L]; dsimp only [L]; omega) (by omega) (by omega)
    have hle1_s : tmNatLe.spaceOf (n, 1) ≤ 40 * L := by
      have h := tmNatLe_spaceOf_le (n, 1); rw [h1L] at h; dsimp only [L] at h ⊢; omega
    have hLe1 := comp_s_flat _ tmNatLe n hp1 hle1_s (l := 6 * L) (s := 170 * L)
      (by simp only [pairBitEnc_length, boolBitEnc, List.length_singleton, h1L]; dsimp only [L]; omega)
      (by omega) (by omega)
    have hCFalse : (TM2Spec.const natEnc boolBitEnc false).spaceOf n ≤ 3 * L := by
      simp only [tm2Spec_const_spaceOf, boolBitEnc, List.length_singleton, L]; omega
    have hLog : tmNatLog2.spaceOf n ≤ 80 * L := by have h := tmNatLog2_spaceOf_le n; dsimp only [L] at h ⊢; omega
    have hLogL : (natEnc (Nat.log 2 n)).length ≤ L := le_trans (natEnc_length_mono (Nat.le_succ _)) hhiL
    have hsucc_s : tmNatSucc.spaceOf (Nat.log 2 n) ≤ 180 * L := by
      have h := (tmNatSucc_cost (Nat.log 2 n)).2; dsimp only [L] at h hLogL ⊢; omega
    have hHi := comp_s_flat tmNatLog2 tmNatSucc n hLog hsucc_s (l := 4 * L) (s := 220 * L)
      (by dsimp only [L, hi] at hLogL hhiL ⊢; omega) (by omega) (by omega)
    have hC2 : (TM2Spec.const natEnc natEnc 2).spaceOf n ≤ 4 * L := by
      simp only [tm2Spec_const_spaceOf, h2L, L]; omega
    have hp2Hi := pair_s_flat _ _ n hC2 hHi (l := 6 * L) (s := 280 * L)
      (by rw [h2L]; dsimp only [L, hi] at hhiL ⊢; omega) (by omega) (by omega)
    have hInS := pair_s_flat _ _ n hp2Hi hId (l := 12 * L) (s := 500 * L)
      (by simp only [pairBitEnc_length, h2L]; dsimp only [L, hi] at hhiL ⊢; omega) (by omega) (by omega)
    have hms0 : 0 ≤ mulSpace M (2 * L) := Nat.zero_le _
    have hSearch : (tmPpSearch M).spaceOf ((2, hi), n) ≤ mulSpace M (2 * L) + 650000 * L := by
      have h := (tmPpSearch_cost M ((2, hi), n)).2
      dsimp only at h
      have hLenc : (natEnc 2).length + (natEnc hi).length + (natEnc n).length + 1 ≤ 4 * L := by
        rw [h2L]; dsimp only [L, hi] at hhiL ⊢; omega
      have hsum : (natEnc hi).length + (natEnc n).length + 1 ≤ 2 * L := by dsimp only [L, hi] at hhiL ⊢; omega
      have hLeq : (natEnc n).length + 1 = L := rfl
      rw [hLeq] at h; linarith only [h, hLenc, hsum]
    have hComp1 := comp_s_flat _ _ n hInS hSearch (l := 20 * L) (s := mulSpace M (2 * L) + 651000 * L)
      (by simp only [pairBitEnc_length, h2L]; dsimp only [L, hi] at hhiL hResL ⊢; omega)
      (by linarith only [hms0]) (by linarith only [hms0])
    have hIsZ : tmNatIsZero.spaceOf (findFirstFn ppPred 2 hi n) ≤ 140 * L := by
      have h := (tmNatIsZero_cost (findFirstFn ppPred 2 hi n)).2; dsimp only [L, hi] at h hResL ⊢; omega
    have hComp2 := comp_s_flat _ tmNatIsZero n hComp1 hIsZ (l := 6 * L) (s := mulSpace M (2 * L) + 652000 * L)
      (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L, hi] at hResL ⊢; omega)
      (by linarith only [hms0]) (by linarith only [hms0])
    have hCheck := comp_s_flat _ tmBoolNot n hComp2 (tmBoolNot_spaceOf_le _) (l := 4 * L) (s := mulSpace M (2 * L) + 653000 * L)
      (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L]; omega)
      (by linarith only [hms0]) (by linarith only [hms0, hL1])
    have hBr : (if decide (n ≤ 1) then (TM2Spec.const natEnc boolBitEnc false).spaceOf n else mCheck.spaceOf n) ≤
        mulSpace M (2 * L) + 653000 * L := by
      split_ifs
      · exact le_trans hCFalse (by linarith only [hms0])
      · exact hCheck
    exact cond_s_flat _ (TM2Spec.const natEnc boolBitEnc false) mCheck n hLe1 hBr (l := 4 * L) (s := mulSpace M (2 * L) + 1000000 * L)
      (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L]; omega)
      (by linarith only [hms0]) (by linarith only [hms0])

attribute [irreducible] tmIsPerfectPower

/-! ### Capped Bounds `b2Capped`, `rMaxCapped` -/

private def b2Capped (n : ℕ) : ℕ :=
  let B := Nat.log 2 n + 1
  min (B * B) (n + 1)

private def b4Capped (n : ℕ) : ℕ :=
  let B2 := b2Capped n
  min (B2 * B2) (n + 1)

private def b5Capped (n : ℕ) : ℕ :=
  min (b4Capped n * (Nat.log 2 n + 1)) (n + 1)

private def rMaxCapped (n : ℕ) : ℕ :=
  min (max 3 (b5Capped n + 1)) (n + 1)

private lemma log2_add_one_le_succ (n : ℕ) : Nat.log 2 n + 1 ≤ n + 1 := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hlt : Nat.log 2 n < n := Nat.log_lt_self 2 hn
    omega

private lemma b2Capped_le_succ (n : ℕ) : b2Capped n ≤ n + 1 := min_le_right _ _
private lemma b4Capped_le_succ (n : ℕ) : b4Capped n ≤ n + 1 := min_le_right _ _
private lemma b5Capped_le_succ (n : ℕ) : b5Capped n ≤ n + 1 := min_le_right _ _
private lemma rMaxCapped_le_succ (n : ℕ) : rMaxCapped n ≤ n + 1 := min_le_right _ _

private lemma b5Capped_eq_min_pow (n : ℕ) :
    b5Capped n = min ((Nat.log 2 n + 1) ^ 5) (n + 1) := by
  set B := Nat.log 2 n + 1
  have hB : B ≤ n + 1 := log2_add_one_le_succ n
  have hb4 : b4Capped n = min (B ^ 4) (n + 1) := by
    unfold b4Capped b2Capped
    dsimp only
    rw [min_mul_min]
    congr 1; ring
  unfold b5Capped
  change min (b4Capped n * B) (n + 1) = min (B ^ 5) (n + 1)
  have hmul : min (B ^ 4) (n + 1) * B = min (B ^ 4) (n + 1) * min B (n + 1) := by
    rw [min_eq_left hB]
  rw [hb4, hmul, min_mul_min]; rfl

private lemma rMaxCapped_ge_iff (n : ℕ) : n ≤ rMaxCapped n ↔ n ≤ rSearchBound n := by
  unfold rMaxCapped rSearchBound
  rw [b5Capped_eq_min_pow, natLog2_eq_log_two]
  set B := Nat.log 2 n + 1
  by_cases h5 : B ^ 5 ≤ n + 1
  · rw [min_eq_left h5]
    simp only [le_min_iff]; omega
  · rw [min_eq_right (by omega)]
    omega

private lemma rMaxCapped_lt_spec {n : ℕ} (h : rMaxCapped n < n) :
    rMaxCapped n = rSearchBound n ∧ b2Capped n = (Nat.log 2 n + 1) ^ 2 ∧ 4 ≤ n := by
  have hrlt : rSearchBound n < n := by
    by_contra hge; exact absurd ((rMaxCapped_ge_iff n).mpr (by omega)) (by omega)
  unfold rMaxCapped at h ⊢
  unfold rSearchBound at hrlt ⊢
  rw [b5Capped_eq_min_pow] at h ⊢
  rw [natLog2_eq_log_two] at hrlt ⊢
  set B := Nat.log 2 n + 1
  have hB5 : B ^ 5 < n := by
    have : B ^ 5 + 1 ≤ max 3 (B ^ 5 + 1) := le_max_right _ _
    omega
  have hB2 : B * B ≤ n + 1 := by
    have hB1 : 1 ≤ B := by dsimp only [B]; omega
    have hpow : B ^ 2 ≤ B ^ 5 := Nat.pow_le_pow_right hB1 (by norm_num)
    rw [← sq]; omega
  have h3le : 3 ≤ max 3 (B ^ 5 + 1) := le_max_left _ _
  refine ⟨?_, ?_, by omega⟩
  · rw [min_eq_left (by omega : B ^ 5 ≤ n + 1), min_eq_left (by omega)]
  · unfold b2Capped; dsimp only; rw [min_eq_left hB2, sq]

private noncomputable def tmB2Capped (M : MulSpec) : TM2Spec natEnc natEnc b2Capped :=
  let mB := TM2Spec.comp tmNatLog2 tmNatSucc
  let m := TM2Spec.comp (TM2Spec.pair mB (TM2Spec.pair mB (TM2Spec.id natEnc))) (tmCappedMul M)
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmB2Capped_cost (M : MulSpec) (n : ℕ) :
    let L := (natEnc n).length + 1
    let M2 := mulTimeBound M (2 * L)
    (tmB2Capped M).timeOf n ≤ 64 * M2 + 300000 * L ∧
    (tmB2Capped M).spaceOf n ≤ mulSpace M (2 * L) + 3500 * L := by
  intro L M2
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  let B := Nat.log 2 n + 1
  have hB_le : B ≤ n + 1 := log2_add_one_le_succ n
  have hBL : (natEnc B).length ≤ L :=
    le_trans (natEnc_length_mono hB_le) (natEnc_length_succ_le n)
  have hLogL : (natEnc (Nat.log 2 n)).length ≤ L :=
    le_trans (natEnc_length_mono (Nat.le_succ _)) hBL
  have hOutL : (natEnc (min (B * B) (n + 1))).length ≤ L :=
    le_trans (natEnc_length_mono (min_le_right _ _)) (natEnc_length_succ_le n)
  have hmt : M.time ((natEnc B).length + (natEnc B).length) ≤ M2 :=
    le_mulTimeBound M (by dsimp only [L] at hBL ⊢; omega)
  dsimp only [tmB2Capped, TM2Spec.weaken]
  constructor
  · have hLog : tmNatLog2.timeOf n ≤ 400 * L := by have h := tmNatLog2_timeOf_le n; dsimp only [L] at h ⊢; omega
    have hsucc_t : tmNatSucc.timeOf (Nat.log 2 n) ≤ 1300 * L := by
      have h := (tmNatSucc_cost (Nat.log 2 n)).1; dsimp only [L] at h hLogL ⊢; omega
    have hB := comp_t tmNatLog2 tmNatSucc n hLog hsucc_t (l := 4 * L) (by dsimp only [L, B] at hLogL hBL ⊢; omega)
    have hId : (TM2Spec.id natEnc).timeOf n ≤ 10 * L := by simp only [tm2Spec_id_timeOf, L]; omega
    have hpR := pair_t _ (TM2Spec.id natEnc) n hB hId (l := 4 * L) (by dsimp only [L, B] at hBL ⊢; omega)
    have hpAll := pair_t _ _ n hB hpR (l := 8 * L) (by simp only [pairBitEnc_length]; dsimp only [L, B] at hBL ⊢; omega)
    have hcm : (tmCappedMul M).timeOf (B, (B, n)) ≤ 16 * M2 + 90000 * L := by
      have h := (tmCappedMul_cost M (B, (B, n))).1
      have hL3 : (natEnc B).length + (natEnc B).length + (natEnc n).length + 1 ≤ 3 * L := by
        dsimp only [L, B] at hBL ⊢; omega
      linarith only [h, hmt, hL3]
    refine le_trans (comp_t _ (tmCappedMul M) n hpAll hcm (l := 16 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L, B] at hBL hOutL ⊢; omega)) ?_
    have hnn : 0 ≤ M2 := Nat.zero_le _
    linarith only [hnn, hL1]
  · have hms0 : 0 ≤ mulSpace M (2 * L) := Nat.zero_le _
    have hLog : tmNatLog2.spaceOf n ≤ 80 * L := by have h := tmNatLog2_spaceOf_le n; dsimp only [L] at h ⊢; omega
    have hsucc_s : tmNatSucc.spaceOf (Nat.log 2 n) ≤ 180 * L := by
      have h := (tmNatSucc_cost (Nat.log 2 n)).2; dsimp only [L] at h hLogL ⊢; omega
    have hB := comp_s_flat tmNatLog2 tmNatSucc n hLog hsucc_s (l := 4 * L) (s := 220 * L)
      (by dsimp only [L, B] at hLogL hBL ⊢; omega) (by omega) (by omega)
    have hId : (TM2Spec.id natEnc).spaceOf n ≤ 4 * L := by simp only [tm2Spec_id_spaceOf, L]; omega
    have hpR := pair_s_flat _ (TM2Spec.id natEnc) n hB hId (l := 4 * L) (s := 250 * L)
      (by dsimp only [L, B] at hBL ⊢; omega) (by omega) (by omega)
    have hpAll := pair_s_flat _ _ n hB hpR (l := 8 * L) (s := 350 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L, B] at hBL ⊢; omega) (by omega) (by omega)
    have hcm : (tmCappedMul M).spaceOf (B, (B, n)) ≤ mulSpace M (2 * L) + 3000 * L := by
      have h := (tmCappedMul_cost M (B, (B, n))).2
      have hmp := Nat.mul_le_mul_right (maxPushCount M.tm) hmt
      have hL3 : (natEnc B).length + (natEnc B).length + (natEnc n).length + 1 ≤ 3 * L := by
        dsimp only [L, B] at hBL ⊢; omega
      dsimp only [mulSpace] at hmp ⊢; linarith only [h, hmp, hL3]
    exact comp_s_flat _ (tmCappedMul M) n hpAll hcm (l := 16 * L) (s := mulSpace M (2 * L) + 3500 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L, B] at hBL hOutL ⊢; omega)
      (by linarith only [hms0]) (by linarith only [hms0])

attribute [irreducible] tmB2Capped

private noncomputable def tmB4Capped (M : MulSpec) : TM2Spec natEnc natEnc b4Capped :=
  let m := TM2Spec.comp (TM2Spec.pair (tmB2Capped M) (TM2Spec.pair (tmB2Capped M) (TM2Spec.id natEnc))) (tmCappedMul M)
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmB4Capped_cost (M : MulSpec) (n : ℕ) :
    let L := (natEnc n).length + 1
    let M2 := mulTimeBound M (2 * L)
    (tmB4Capped M).timeOf n ≤ 1000 * M2 + 5000000 * L ∧
    (tmB4Capped M).spaceOf n ≤ mulSpace M (2 * L) + 4500 * L := by
  intro L M2
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hB2L : (natEnc (b2Capped n)).length ≤ L :=
    le_trans (natEnc_length_mono (b2Capped_le_succ n)) (natEnc_length_succ_le n)
  have hOutL : (natEnc (min (b2Capped n * b2Capped n) (n + 1))).length ≤ L :=
    le_trans (natEnc_length_mono (min_le_right _ _)) (natEnc_length_succ_le n)
  have hmt : M.time ((natEnc (b2Capped n)).length + (natEnc (b2Capped n)).length) ≤ M2 :=
    le_mulTimeBound M (by dsimp only [L] at hB2L ⊢; omega)
  dsimp only [tmB4Capped, TM2Spec.weaken]
  constructor
  · have hB2 : (tmB2Capped M).timeOf n ≤ 64 * M2 + 300000 * L := (tmB2Capped_cost M n).1
    have hId : (TM2Spec.id natEnc).timeOf n ≤ 10 * L := by simp only [tm2Spec_id_timeOf, L]; omega
    have hpR := pair_t (tmB2Capped M) (TM2Spec.id natEnc) n hB2 hId (l := 4 * L) (by dsimp only [L] at hB2L ⊢; omega)
    have hpAll := pair_t (tmB2Capped M) _ n hB2 hpR (l := 8 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L] at hB2L ⊢; omega)
    have hcm : (tmCappedMul M).timeOf (b2Capped n, (b2Capped n, n)) ≤ 16 * M2 + 90000 * L := by
      have h := (tmCappedMul_cost M (b2Capped n, (b2Capped n, n))).1
      have hL3 : (natEnc (b2Capped n)).length + (natEnc (b2Capped n)).length + (natEnc n).length + 1 ≤ 3 * L := by
        dsimp only [L] at hB2L ⊢; omega
      linarith only [h, hmt, hL3]
    refine le_trans (comp_t _ (tmCappedMul M) n hpAll hcm (l := 16 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L] at hB2L hOutL ⊢; omega)) ?_
    have hnn : 0 ≤ M2 := Nat.zero_le _
    linarith only [hnn, hL1]
  · have hms0 : 0 ≤ mulSpace M (2 * L) := Nat.zero_le _
    have hB2 : (tmB2Capped M).spaceOf n ≤ mulSpace M (2 * L) + 3500 * L := (tmB2Capped_cost M n).2
    have hId : (TM2Spec.id natEnc).spaceOf n ≤ 4 * L := by simp only [tm2Spec_id_spaceOf, L]; omega
    have hpR := pair_s_flat (tmB2Capped M) (TM2Spec.id natEnc) n hB2 hId (l := 4 * L) (s := mulSpace M (2 * L) + 3600 * L)
      (by dsimp only [L] at hB2L ⊢; omega) (by linarith only [hms0]) (by linarith only [hms0])
    have hpAll := pair_s_flat (tmB2Capped M) _ n hB2 hpR (l := 8 * L) (s := mulSpace M (2 * L) + 3800 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L] at hB2L ⊢; omega)
      (by linarith only [hms0]) (by linarith only [hms0])
    have hcm : (tmCappedMul M).spaceOf (b2Capped n, (b2Capped n, n)) ≤ mulSpace M (2 * L) + 3000 * L := by
      have h := (tmCappedMul_cost M (b2Capped n, (b2Capped n, n))).2
      have hmp := Nat.mul_le_mul_right (maxPushCount M.tm) hmt
      have hL3 : (natEnc (b2Capped n)).length + (natEnc (b2Capped n)).length + (natEnc n).length + 1 ≤ 3 * L := by
        dsimp only [L] at hB2L ⊢; omega
      dsimp only [mulSpace] at hmp ⊢; linarith only [h, hmp, hL3]
    exact comp_s_flat _ (tmCappedMul M) n hpAll hcm (l := 16 * L) (s := mulSpace M (2 * L) + 4500 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L] at hB2L hOutL ⊢; omega)
      (by linarith only [hms0]) (by linarith only [hms0])

attribute [irreducible] tmB4Capped

private noncomputable def tmRMaxCapped (M : MulSpec) : TM2Spec natEnc natEnc rMaxCapped :=
  let mB := TM2Spec.comp tmNatLog2 tmNatSucc
  let mB5 := TM2Spec.comp (TM2Spec.pair (tmB4Capped M) (TM2Spec.pair mB (TM2Spec.id natEnc))) (tmCappedMul M)
  let mMax := TM2Spec.comp (TM2Spec.pair (TM2Spec.const natEnc natEnc 3) (TM2Spec.comp mB5 tmNatSucc)) tmNatMax
  let m := TM2Spec.comp (TM2Spec.pair mMax (TM2Spec.comp (TM2Spec.id natEnc) tmNatSucc)) tmNatMin
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmRMaxCapped_cost (M : MulSpec) (n : ℕ) :
    let L := (natEnc n).length + 1
    let M2 := mulTimeBound M (2 * L)
    (tmRMaxCapped M).timeOf n ≤ 200000 * M2 + 10 ^ 9 * L ∧
    (tmRMaxCapped M).spaceOf n ≤ mulSpace M (2 * L) + 7000 * L := by
  intro L M2
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  let B := Nat.log 2 n + 1
  have hBL : (natEnc B).length ≤ L := le_trans (natEnc_length_mono (log2_add_one_le_succ n)) (natEnc_length_succ_le n)
  have hLogL : (natEnc (Nat.log 2 n)).length ≤ L := le_trans (natEnc_length_mono (Nat.le_succ _)) hBL
  have hB4L : (natEnc (b4Capped n)).length ≤ L := le_trans (natEnc_length_mono (b4Capped_le_succ n)) (natEnc_length_succ_le n)
  have hB5L : (natEnc (min (b4Capped n * B) (n + 1))).length ≤ L :=
    le_trans (natEnc_length_mono (min_le_right _ _)) (natEnc_length_succ_le n)
  have hB5sL : (natEnc (min (b4Capped n * B) (n + 1) + 1)).length ≤ L + 1 :=
    le_trans (natEnc_length_succ_le _) (Nat.add_le_add_right hB5L 1)
  have h3L : (natEnc 3).length = 2 := by decide
  have hMaxL : (natEnc (max 3 (min (b4Capped n * B) (n + 1) + 1))).length ≤ L + 2 := by
    rcases le_total 3 (min (b4Capped n * B) (n + 1) + 1) with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h, h3L]; omega
  have hnsL : (natEnc (n + 1)).length ≤ L := natEnc_length_succ_le n
  have hOutL : (natEnc (min (max 3 (min (b4Capped n * B) (n + 1) + 1)) (n + 1))).length ≤ L :=
    le_trans (natEnc_length_mono (min_le_right _ _)) hnsL
  have hmt : M.time ((natEnc (b4Capped n)).length + (natEnc B).length) ≤ M2 :=
    le_mulTimeBound M (by dsimp only [L, B] at hB4L hBL ⊢; omega)
  dsimp only [tmRMaxCapped, TM2Spec.weaken]
  constructor
  · have hLog : tmNatLog2.timeOf n ≤ 400 * L := by have h := tmNatLog2_timeOf_le n; dsimp only [L] at h ⊢; omega
    have hsucc_log : tmNatSucc.timeOf (Nat.log 2 n) ≤ 1300 * L := by
      have h := (tmNatSucc_cost (Nat.log 2 n)).1; dsimp only [L] at h hLogL ⊢; omega
    have hB := comp_t tmNatLog2 tmNatSucc n hLog hsucc_log (l := 4 * L) (by dsimp only [L, B] at hLogL hBL ⊢; omega)
    have hId : (TM2Spec.id natEnc).timeOf n ≤ 10 * L := by simp only [tm2Spec_id_timeOf, L]; omega
    have hpR := pair_t _ (TM2Spec.id natEnc) n hB hId (l := 4 * L) (by dsimp only [L, B] at hBL ⊢; omega)
    have hB4 : (tmB4Capped M).timeOf n ≤ 1000 * M2 + 5000000 * L := (tmB4Capped_cost M n).1
    have hp5 := pair_t (tmB4Capped M) _ n hB4 hpR (l := 8 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L, B] at hB4L hBL ⊢; omega)
    have hcm : (tmCappedMul M).timeOf (b4Capped n, (B, n)) ≤ 16 * M2 + 90000 * L := by
      have h := (tmCappedMul_cost M (b4Capped n, (B, n))).1
      have hL3 : (natEnc (b4Capped n)).length + (natEnc B).length + (natEnc n).length + 1 ≤ 3 * L := by
        dsimp only [L, B] at hB4L hBL ⊢; omega
      linarith only [h, hmt, hL3]
    have hB5 := comp_t _ (tmCappedMul M) n hp5 hcm (l := 16 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L, B] at hB4L hBL hB5L ⊢; omega)
    have hsucc_b5 : tmNatSucc.timeOf (min (b4Capped n * B) (n + 1)) ≤ 1300 * L := by
      have h := (tmNatSucc_cost (min (b4Capped n * B) (n + 1))).1; dsimp only [L, B] at h hB5L ⊢; omega
    have hB5s := comp_t _ tmNatSucc n hB5 hsucc_b5 (l := 6 * L) (by dsimp only [L, B] at hB5L hB5sL ⊢; omega)
    have hC3 : (TM2Spec.const natEnc natEnc 3).timeOf n ≤ 10 * L := by simp only [tm2Spec_const_timeOf, L]; omega
    have hpMax := pair_t _ _ n hC3 hB5s (l := 8 * L) (by rw [h3L]; dsimp only [L, B] at hB5sL ⊢; omega)
    have hmax_t : tmNatMax.timeOf (3, min (b4Capped n * B) (n + 1) + 1) ≤ 3000 * L := by
      have h := (tmNatMax_cost (3, min (b4Capped n * B) (n + 1) + 1)).1; rw [h3L] at h; dsimp only [L, B] at h hB5sL ⊢; omega
    have hMax := comp_t _ tmNatMax n hpMax hmax_t (l := 12 * L)
      (by simp only [pairBitEnc_length, h3L]; dsimp only [L, B] at hB5sL hMaxL ⊢; omega)
    have hsucc_n : tmNatSucc.timeOf n ≤ 650 * L := by have h := (tmNatSucc_cost n).1; dsimp only [L] at h ⊢; omega
    have hNs := comp_t (TM2Spec.id natEnc) tmNatSucc n hId hsucc_n (l := 4 * L) (by dsimp only [L] at hnsL ⊢; omega)
    have hpMin := pair_t _ _ n hMax hNs (l := 8 * L) (by dsimp only [L, B] at hMaxL hnsL ⊢; omega)
    have hmin_t : tmNatMin.timeOf (max 3 (min (b4Capped n * B) (n + 1) + 1), n + 1) ≤ 3000 * L := by
      have h := (tmNatMin_cost (max 3 (min (b4Capped n * B) (n + 1) + 1), n + 1)).1; dsimp only [L, B] at h hMaxL hnsL ⊢; omega
    refine le_trans (comp_t _ tmNatMin n hpMin hmin_t (l := 14 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L, B] at hMaxL hnsL hOutL ⊢; omega)) ?_
    have hnn : 0 ≤ M2 := Nat.zero_le _
    linarith only [hnn, hL1]
  · have hms0 : 0 ≤ mulSpace M (2 * L) := Nat.zero_le _
    have hLog : tmNatLog2.spaceOf n ≤ 80 * L := by have h := tmNatLog2_spaceOf_le n; dsimp only [L] at h ⊢; omega
    have hsucc_log : tmNatSucc.spaceOf (Nat.log 2 n) ≤ 180 * L := by
      have h := (tmNatSucc_cost (Nat.log 2 n)).2; dsimp only [L] at h hLogL ⊢; omega
    have hB := comp_s_flat tmNatLog2 tmNatSucc n hLog hsucc_log (l := 4 * L) (s := 220 * L)
      (by dsimp only [L, B] at hLogL hBL ⊢; omega) (by omega) (by omega)
    have hId : (TM2Spec.id natEnc).spaceOf n ≤ 4 * L := by simp only [tm2Spec_id_spaceOf, L]; omega
    have hpR := pair_s_flat _ (TM2Spec.id natEnc) n hB hId (l := 4 * L) (s := 250 * L)
      (by dsimp only [L, B] at hBL ⊢; omega) (by omega) (by omega)
    have hB4 : (tmB4Capped M).spaceOf n ≤ mulSpace M (2 * L) + 4500 * L := (tmB4Capped_cost M n).2
    have hp5 := pair_s_flat (tmB4Capped M) _ n hB4 hpR (l := 8 * L) (s := mulSpace M (2 * L) + 4600 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L, B] at hB4L hBL ⊢; omega)
      (by linarith only [hms0]) (by linarith only [hms0])
    have hcm : (tmCappedMul M).spaceOf (b4Capped n, (B, n)) ≤ mulSpace M (2 * L) + 3000 * L := by
      have h := (tmCappedMul_cost M (b4Capped n, (B, n))).2
      have hmp := Nat.mul_le_mul_right (maxPushCount M.tm) hmt
      have hL3 : (natEnc (b4Capped n)).length + (natEnc B).length + (natEnc n).length + 1 ≤ 3 * L := by
        dsimp only [L, B] at hB4L hBL ⊢; omega
      dsimp only [mulSpace] at hmp ⊢; linarith only [h, hmp, hL3]
    have hB5 := comp_s_flat _ (tmCappedMul M) n hp5 hcm (l := 16 * L) (s := mulSpace M (2 * L) + 4800 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L, B] at hB4L hBL hB5L ⊢; omega)
      (by linarith only [hms0]) (by linarith only [hms0])
    have hsucc_b5 : tmNatSucc.spaceOf (min (b4Capped n * B) (n + 1)) ≤ 180 * L := by
      have h := (tmNatSucc_cost (min (b4Capped n * B) (n + 1))).2; dsimp only [L, B] at h hB5L ⊢; omega
    have hB5s := comp_s_flat _ tmNatSucc n hB5 hsucc_b5 (l := 6 * L) (s := mulSpace M (2 * L) + 5000 * L)
      (by dsimp only [L, B] at hB5L hB5sL ⊢; omega) (by linarith only [hms0]) (by linarith only [hms0])
    have hC3 : (TM2Spec.const natEnc natEnc 3).spaceOf n ≤ 5 * L := by
      simp only [tm2Spec_const_spaceOf, h3L, L]; omega
    have hpMax := pair_s_flat _ _ n hC3 hB5s (l := 8 * L) (s := mulSpace M (2 * L) + 5200 * L)
      (by rw [h3L]; dsimp only [L, B] at hB5sL ⊢; omega) (by linarith only [hms0]) (by linarith only [hms0])
    have hmax_s : tmNatMax.spaceOf (3, min (b4Capped n * B) (n + 1) + 1) ≤ 400 * L := by
      have h := (tmNatMax_cost (3, min (b4Capped n * B) (n + 1) + 1)).2; rw [h3L] at h; dsimp only [L, B] at h hB5sL ⊢; omega
    have hMax := comp_s_flat _ tmNatMax n hpMax hmax_s (l := 12 * L) (s := mulSpace M (2 * L) + 5500 * L)
      (by simp only [pairBitEnc_length, h3L]; dsimp only [L, B] at hB5sL hMaxL ⊢; omega)
      (by linarith only [hms0]) (by linarith only [hms0])
    have hsucc_n : tmNatSucc.spaceOf n ≤ 90 * L := by have h := (tmNatSucc_cost n).2; dsimp only [L] at h ⊢; omega
    have hNs := comp_s_flat (TM2Spec.id natEnc) tmNatSucc n hId hsucc_n (l := 4 * L) (s := 150 * L)
      (by dsimp only [L] at hnsL ⊢; omega) (by omega) (by omega)
    have hpMin := pair_s_flat _ _ n hMax hNs (l := 8 * L) (s := mulSpace M (2 * L) + 6000 * L)
      (by dsimp only [L, B] at hMaxL hnsL ⊢; omega) (by linarith only [hms0]) (by linarith only [hms0])
    have hmin_s : tmNatMin.spaceOf (max 3 (min (b4Capped n * B) (n + 1) + 1), n + 1) ≤ 400 * L := by
      have h := (tmNatMin_cost (max 3 (min (b4Capped n * B) (n + 1) + 1), n + 1)).2; dsimp only [L, B] at h hMaxL hnsL ⊢; omega
    exact comp_s_flat _ tmNatMin n hpMin hmin_s (l := 14 * L) (s := mulSpace M (2 * L) + 7000 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L, B] at hMaxL hnsL hOutL ⊢; omega)
      (by linarith only [hms0]) (by linarith only [hms0])

attribute [irreducible] tmRMaxCapped

/-! ### Multiplicative Order Check (`tmHasLargeOrder`), `tmFindR`, and `tmNoSmallFactor` -/

private def orderPred (p : ℕ × (ℕ × ℕ)) : Bool :=
  decide (natPowMod p.2.1 p.1 p.2.2 = 1)

private noncomputable def tmOrderPred (M : MulSpec) : TM2Spec nat3Enc boolBitEnc orderPred :=
  let m := TM2Spec.comp
    (TM2Spec.comp
      (TM2Spec.pair tmProj3_2 (TM2Spec.pair tmProj3_1 tmProj3_3))
      (tmNatPowMod M))
    (tmNatEqConst 1)
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmOrderPred_cost (M : MulSpec) (p : ℕ × (ℕ × ℕ)) :
    let L := (natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1
    let M2 := mulTimeBound M (2 * (natEnc p.2.2).length)
    (tmOrderPred M).timeOf p ≤ 10 ^ 6 * L * M2 + 10 ^ 16 * L ^ 3 ∧
    (tmOrderPred M).spaceOf p ≤ 2 * mulSpace M (2 * (natEnc p.2.2).length) + 10 ^ 6 * L := by
  intro L M2
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hL2 : L ≤ L ^ 2 := by nlinarith only [hL1]
  have hL3 : L ^ 2 ≤ L ^ 3 := by nlinarith only [hL1, hL2]
  have hp3 := tmProj3_cost p
  change tmProj3_1.timeOf p ≤ 25 * L ∧ tmProj3_1.spaceOf p ≤ 15 * L ∧
    tmProj3_2.timeOf p ≤ 260 * L ∧ tmProj3_2.spaceOf p ≤ 50 * L ∧
    tmProj3_3.timeOf p ≤ 260 * L ∧ tmProj3_3.spaceOf p ≤ 50 * L at hp3
  have hIn : (nat3Enc p).length ≤ 10 * L := by simp only [nat3Enc_length, L]; omega
  have hPowL : (natEnc (natPowMod p.2.1 p.1 p.2.2)).length ≤ (natEnc p.2.2).length := by
    by_cases hr : p.2.2 = 0
    · simp [natPowMod, hr]
    · rw [natPowMod_eq_pow_mod hr]; exact natEnc_length_mod_le_right hr
  dsimp only [tmOrderPred, TM2Spec.weaken]
  constructor
  · have hp13 := pair_t tmProj3_1 tmProj3_3 p hp3.1 hp3.2.2.2.2.1 (l := 12 * L) (by dsimp only [L] at hIn ⊢; omega)
    have hpAll := pair_t tmProj3_2 _ p hp3.2.2.1 hp13 (l := 16 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L] at hIn ⊢; omega)
    have hpm : (tmNatPowMod M).timeOf (p.2.1, (p.1, p.2.2)) ≤ 10 ^ 5 * (L * M2) + 10 ^ 15 * L ^ 3 := by
      have h := tmNatPowMod_timeOf_le M (p.2.1, (p.1, p.2.2))
      dsimp only at h
      have hk : (natEnc p.1).length + 1 ≤ L := by dsimp only [L]; omega
      have hsum : (natEnc p.2.2).length + (natEnc p.1).length + 1 ≤ L := by dsimp only [L]; omega
      have h1 : ((natEnc p.1).length + 1) * M2 ≤ L * M2 := Nat.mul_le_mul_right M2 hk
      have h2 : ((natEnc p.1).length + 1) * ((natEnc p.2.2).length + (natEnc p.1).length + 1) ^ 2 ≤ L ^ 3 := by
        have hsq : ((natEnc p.2.2).length + (natEnc p.1).length + 1) ^ 2 ≤ L ^ 2 := by nlinarith only [hsum]
        have := Nat.mul_le_mul hk hsq
        have hLcube : L * L ^ 2 = L ^ 3 := by ring
        rwa [hLcube] at this
      have h4 : (natEnc p.2.1).length + (natEnc p.1).length + (natEnc p.2.2).length + 1 ≤ L := by dsimp only [L]; omega
      have h4sq : ((natEnc p.2.1).length + (natEnc p.1).length + (natEnc p.2.2).length + 1) ^ 2 ≤ L ^ 2 := by
        nlinarith only [h4]
      have hM2_eq : mulTimeBound M (2 * (natEnc p.2.2).length) = M2 := rfl
      rw [hM2_eq] at h
      have hnn1 : 0 ≤ L * M2 := Nat.zero_le _
      linarith only [h, h1, h2, h4sq, hk, hL1, hL2, hL3, hnn1]
    have hComp1 := comp_t _ (tmNatPowMod M) p hpAll hpm (l := 22 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L] at hIn hPowL ⊢; omega)
    have heq1 : (tmNatEqConst 1).timeOf (natPowMod p.2.1 p.1 p.2.2) ≤ 1200 * L := by
      have h := (tmNatEqConst_cost 1 (natPowMod p.2.1 p.1 p.2.2)).1
      have h1L : (natEnc 1).length = 1 := natEnc_length_one
      rw [h1L] at h; dsimp only [L] at h hPowL ⊢; omega
    refine le_trans (comp_t _ (tmNatEqConst 1) p hComp1 heq1 (l := 14 * L)
      (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L] at hIn hPowL ⊢; omega)) ?_
    have hnn : 0 ≤ L * M2 := Nat.zero_le _
    linarith only [hnn, hL1, hL2, hL3]
  · have hms0 : 0 ≤ 2 * mulSpace M (2 * (natEnc p.2.2).length) := Nat.zero_le _
    have hp13 := pair_s_flat tmProj3_1 tmProj3_3 p hp3.2.1 hp3.2.2.2.2.2 (l := 12 * L) (s := 150 * L)
      (by dsimp only [L] at hIn ⊢; omega) (by omega) (by omega)
    have hpAll := pair_s_flat tmProj3_2 _ p hp3.2.2.2.1 hp13 (l := 16 * L) (s := 300 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L] at hIn ⊢; omega) (by omega) (by omega)
    have hpm : (tmNatPowMod M).spaceOf (p.2.1, (p.1, p.2.2)) ≤
        2 * mulSpace M (2 * (natEnc p.2.2).length) + 800000 * L := by
      have h := tmNatPowMod_spaceOf_le M (p.2.1, (p.1, p.2.2))
      have hsum : (natEnc p.2.1).length + (natEnc p.1).length + (natEnc p.2.2).length + 1 = L := by
        dsimp only [L]; omega
      rw [hsum] at h; dsimp only [mulSpace]; linarith only [h, hL1]
    have hComp1 := comp_s_flat _ (tmNatPowMod M) p hpAll hpm (l := 22 * L)
      (s := 2 * mulSpace M (2 * (natEnc p.2.2).length) + 900000 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L] at hIn hPowL ⊢; omega)
      (by linarith only [hms0]) (by linarith only [hms0])
    have heq1 : (tmNatEqConst 1).spaceOf (natPowMod p.2.1 p.1 p.2.2) ≤ 200 * L := by
      have h := (tmNatEqConst_cost 1 (natPowMod p.2.1 p.1 p.2.2)).2
      have h1L : (natEnc 1).length = 1 := natEnc_length_one
      rw [h1L] at h; dsimp only [L] at h hPowL ⊢; omega
    exact comp_s_flat _ (tmNatEqConst 1) p hComp1 heq1 (l := 14 * L)
      (s := 2 * mulSpace M (2 * (natEnc p.2.2).length) + 10 ^ 6 * L)
      (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L] at hIn hPowL ⊢; omega)
      (by linarith only [hms0]) (by linarith only [hms0])

attribute [irreducible] tmOrderPred

private noncomputable def tmOrderSearch (M : MulSpec) :
    TM2Spec (pairBitEnc nat2Enc nat2Enc) natEnc (fun x => findFirstFn orderPred x.1.1 x.1.2 x.2) :=
  tmFindFirst (tmOrderPred M)
    (fun p =>
      let L := (natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1
      10 ^ 6 * L * mulTimeBound M (2 * (natEnc p.2.2).length) + 10 ^ 16 * L ^ 3)
    (fun p =>
      let L := (natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1
      2 * mulSpace M (2 * (natEnc p.2.2).length) + 10 ^ 6 * L)
    (fun j hi ctx hle => by
      have hjL : (natEnc j).length ≤ (natEnc hi).length := natEnc_length_mono hle
      have h := (tmOrderPred_cost M (j, ctx)).1
      dsimp only at h ⊢
      have hLle : (natEnc j).length + (natEnc ctx.1).length + (natEnc ctx.2).length + 1 ≤
          (natEnc hi).length + (natEnc ctx.1).length + (natEnc ctx.2).length + 1 := by omega
      have h1 := Nat.mul_le_mul_right (mulTimeBound M (2 * (natEnc ctx.2).length)) (Nat.mul_le_mul_left (10 ^ 6) hLle)
      have h2 := Nat.mul_le_mul_left (10 ^ 16) (Nat.pow_le_pow_left hLle 3)
      linarith only [h, h1, h2])
    (fun j hi ctx hle => by
      have hjL : (natEnc j).length ≤ (natEnc hi).length := natEnc_length_mono hle
      have h := (tmOrderPred_cost M (j, ctx)).2
      dsimp only at h ⊢; linarith only [h, hjL])

private lemma tmOrderSearch_cost (M : MulSpec) (x : (ℕ × ℕ) × (ℕ × ℕ)) :
    let L := (natEnc x.1.1).length + (natEnc x.1.2).length + (nat2Enc x.2).length + 1
    let Lhi := (natEnc x.1.2).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
    (tmOrderSearch M).timeOf x ≤
      (x.1.2 + 1 - x.1.1 + 1) *
        (16 * (10 ^ 6 * Lhi * mulTimeBound M (2 * (natEnc x.2.2).length) + 10 ^ 16 * Lhi ^ 3) + 1100000 * L) ∧
    (tmOrderSearch M).spaceOf x ≤
      2 * mulSpace M (2 * (natEnc x.2.2).length) + 10 ^ 6 * Lhi + 5000 * L :=
  tmFindFirst_cost (tmOrderPred M) _ _ _ _ x

attribute [irreducible] tmOrderSearch

private def hasLargeOrderExec (x : ℕ × (ℕ × ℕ)) : Bool :=
  if decide (Nat.gcd x.2.2 x.1 = 1) then
    decide (findFirstFn orderPred 1 x.2.1 (x.2.2, x.1) = 0)
  else false

private lemma hasLargeOrderExec_eq {n r K : ℕ} (hr : 2 ≤ r) :
    hasLargeOrderExec (r, (K, n)) = hasLargeOrder n r K := by
  have hr_ne : NeZero r := ⟨by omega⟩
  apply Bool.eq_iff_iff.mpr
  unfold hasLargeOrderExec hasLargeOrder
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Nat.Coprime]
  by_cases hcop : Nat.gcd n r = 1
  · simp only [hcop, ↓reduceIte, decide_eq_true_eq, true_and]
    rw [findFirstFn_eq_zero_iff (by omega : 1 ≤ 1)]
    constructor
    · intro hall k hk
      by_cases hk0 : k = 0
      · exact Or.inl hk0
      · right
        intro hpow1
        have hbad := hall k (by omega) (by omega)
        unfold orderPred at hbad
        rw [decide_eq_false_iff_not, natPowMod_eq_pow_mod (by omega : r ≠ 0)] at hbad
        apply hbad
        have hcast : ((n ^ k : ℕ) : ZMod r) = ((1 : ℕ) : ZMod r) := by
          simpa [Nat.cast_pow] using hpow1
        have hmod := (ZMod.natCast_eq_natCast_iff' (n ^ k) 1 r).mp hcast
        rwa [Nat.mod_eq_of_lt (by omega : 1 < r)] at hmod
    · intro hall k hk1 hkK
      unfold orderPred
      rw [decide_eq_false_iff_not, natPowMod_eq_pow_mod (by omega : r ≠ 0)]
      intro hmod
      rcases hall k (by omega) with hk0 | hne
      · omega
      · apply hne
        have hmod' : (n ^ k) % r = 1 % r := by rw [Nat.mod_eq_of_lt (by omega : 1 < r)]; exact hmod
        have hcast := (ZMod.natCast_eq_natCast_iff' (n ^ k) 1 r).mpr hmod'
        simpa [Nat.cast_pow] using hcast
  · simp [hcop]

private noncomputable def tmHasLargeOrder (M : MulSpec) : TM2Spec nat3Enc boolBitEnc hasLargeOrderExec :=
  let mCop := TM2Spec.comp (TM2Spec.comp (TM2Spec.pair tmProj3_3 tmProj3_1) tmNatGcd) (tmNatEqConst 1)
  let mIn := TM2Spec.pair
    (TM2Spec.pair (TM2Spec.const nat3Enc natEnc 1) tmProj3_2)
    (TM2Spec.pair tmProj3_3 tmProj3_1)
  let mOrd := TM2Spec.comp (TM2Spec.comp mIn (tmOrderSearch M)) tmNatIsZero
  TM2Spec.cond mCop mOrd (TM2Spec.const nat3Enc boolBitEnc false)

private lemma tmHasLargeOrder_cost (M : MulSpec) (x : ℕ × (ℕ × ℕ)) :
    let L := (natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
    let M2 := mulTimeBound M (2 * (natEnc x.1).length)
    (tmHasLargeOrder M).timeOf x ≤ (x.2.1 + 1) * (10 ^ 9 * L * M2 + 10 ^ 19 * L ^ 3) ∧
    (tmHasLargeOrder M).spaceOf x ≤ 2 * mulSpace M (2 * (natEnc x.1).length) + 2 * 10 ^ 6 * L := by
  intro L M2
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hL2 : L ≤ L ^ 2 := by nlinarith only [hL1]
  have hL3 : L ^ 2 ≤ L ^ 3 := by nlinarith only [hL1, hL2]
  have hp3 := tmProj3_cost x
  change tmProj3_1.timeOf x ≤ 25 * L ∧ tmProj3_1.spaceOf x ≤ 15 * L ∧
    tmProj3_2.timeOf x ≤ 260 * L ∧ tmProj3_2.spaceOf x ≤ 50 * L ∧
    tmProj3_3.timeOf x ≤ 260 * L ∧ tmProj3_3.spaceOf x ≤ 50 * L at hp3
  have hIn : (nat3Enc x).length ≤ 10 * L := by simp only [nat3Enc_length, L]; omega
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hgcdL : (natEnc (Nat.gcd x.2.2 x.1)).length ≤ (natEnc x.2.2).length + (natEnc x.1).length := by
    by_cases h0 : x.2.2 = 0
    · rw [h0, Nat.gcd_zero_left]; omega
    · exact le_trans (natEnc_length_mono (Nat.gcd_le_left _ (Nat.pos_of_ne_zero h0))) (by omega)
  have hResL : (natEnc (findFirstFn orderPred 1 x.2.1 (x.2.2, x.1))).length ≤ (natEnc x.2.1).length :=
    natEnc_length_mono (findFirstFn_le orderPred 1 x.2.1 (x.2.2, x.1))
  dsimp only [tmHasLargeOrder]
  let mCop := TM2Spec.comp (TM2Spec.comp (TM2Spec.pair tmProj3_3 tmProj3_1) tmNatGcd) (tmNatEqConst 1)
  let mIn := TM2Spec.pair
    (TM2Spec.pair (TM2Spec.const nat3Enc natEnc 1) tmProj3_2)
    (TM2Spec.pair tmProj3_3 tmProj3_1)
  let mOrd := TM2Spec.comp (TM2Spec.comp mIn (tmOrderSearch M)) tmNatIsZero
  constructor
  · have hp31 := pair_t tmProj3_3 tmProj3_1 x hp3.2.2.2.2.1 hp3.1 (l := 12 * L) (by dsimp only [L] at hIn ⊢; omega)
    have hgcd_t : tmNatGcd.timeOf (x.2.2, x.1) ≤ 2 * 10 ^ 11 * L ^ 3 := by
      have h := tmNatGcd_timeOf_le (x.2.2, x.1)
      have hle : (natEnc x.2.2).length + (natEnc x.1).length + 1 ≤ L := by dsimp only [L]; omega
      have hcube : ((natEnc x.2.2).length + (natEnc x.1).length + 1) ^ 3 ≤ L ^ 3 := Nat.pow_le_pow_left hle 3
      linarith only [h, hcube, hL1, hL2, hL3]
    have hGcd := comp_t _ tmNatGcd x hp31 hgcd_t (l := 16 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L] at hIn hgcdL ⊢; omega)
    have heq1 : (tmNatEqConst 1).timeOf (Nat.gcd x.2.2 x.1) ≤ 1200 * L := by
      have h := (tmNatEqConst_cost 1 (Nat.gcd x.2.2 x.1)).1
      rw [h1L] at h; dsimp only [L] at h hgcdL ⊢; omega
    have hCop := comp_t _ (tmNatEqConst 1) x hGcd heq1 (l := 14 * L)
      (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L] at hIn hgcdL ⊢; omega)
    have hC1 : (TM2Spec.const nat3Enc natEnc 1).timeOf x ≤ 25 * L := by simp only [tm2Spec_const_timeOf]; omega
    have hpL := pair_t _ tmProj3_2 x hC1 hp3.2.2.1 (l := 12 * L) (by rw [h1L]; dsimp only [L] at hIn ⊢; omega)
    have hInT := pair_t _ _ x hpL hp31 (l := 18 * L)
      (by simp only [pairBitEnc_length, h1L]; dsimp only [L] at hIn ⊢; omega)
    have hSearch : (tmOrderSearch M).timeOf ((1, x.2.1), (x.2.2, x.1)) ≤
        (x.2.1 + 1) * (10 ^ 8 * L * M2 + 10 ^ 18 * L ^ 3) := by
      have h := (tmOrderSearch_cost M ((1, x.2.1), (x.2.2, x.1))).1
      dsimp only at h
      have hiter : x.2.1 + 1 - 1 + 1 = x.2.1 + 1 := by omega
      rw [hiter] at h
      have hLhi : (natEnc x.2.1).length + (natEnc x.2.2).length + (natEnc x.1).length + 1 = L := by
        dsimp only [L]; omega
      rw [hLhi] at h
      have hM2_eq : mulTimeBound M (2 * (natEnc x.1).length) = M2 := rfl
      rw [hM2_eq] at h
      have hLenc : (natEnc 1).length + (natEnc x.2.1).length + (nat2Enc (x.2.2, x.1)).length + 1 ≤ 6 * L := by
        simp only [nat2Enc_length, h1L]; dsimp only [L]; omega
      have hinner : 16 * (10 ^ 6 * L * M2 + 10 ^ 16 * L ^ 3) +
          1100000 * ((natEnc 1).length + (natEnc x.2.1).length + (nat2Enc (x.2.2, x.1)).length + 1) ≤
          10 ^ 8 * L * M2 + 10 ^ 18 * L ^ 3 := by
        have hnn : 0 ≤ L * M2 := Nat.zero_le _
        linarith only [hLenc, hL1, hL2, hL3, hnn]
      exact le_trans h (Nat.mul_le_mul_left (x.2.1 + 1) hinner)
    have hComp1 := comp_t _ (tmOrderSearch M) x hInT hSearch (l := 26 * L)
      (by simp only [pairBitEnc_length, h1L]; dsimp only [L] at hIn hResL ⊢; omega)
    have hIsZ : tmNatIsZero.timeOf (findFirstFn orderPred 1 x.2.1 (x.2.2, x.1)) ≤ 600 * L := by
      have h := (tmNatIsZero_cost (findFirstFn orderPred 1 x.2.1 (x.2.2, x.1))).1
      dsimp only [L] at h hResL ⊢; omega
    have hOrd := comp_t _ tmNatIsZero x hComp1 hIsZ (l := 14 * L)
      (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L] at hIn hResL ⊢; omega)
    have hCFalse : (TM2Spec.const nat3Enc boolBitEnc false).timeOf x ≤ 25 * L := by
      simp only [tm2Spec_const_timeOf]; omega
    have hposK : 1 ≤ x.2.1 + 1 := Nat.succ_pos _
    have hslack := Nat.mul_le_mul_right (10 ^ 17 * L ^ 3) hposK
    have h1s : 1 * (10 ^ 17 * L ^ 3) = 10 ^ 17 * L ^ 3 := Nat.one_mul _
    have hBr : (if decide (Nat.gcd x.2.2 x.1 = 1) then mOrd.timeOf x
        else (TM2Spec.const nat3Enc boolBitEnc false).timeOf x) ≤
        (x.2.1 + 1) * (4 * 10 ^ 8 * L * M2 + 42 * 10 ^ 17 * L ^ 3) := by
      split_ifs
      · refine le_trans hOrd ?_
        have hd : (x.2.1 + 1) * (4 * 10 ^ 8 * L * M2 + 42 * 10 ^ 17 * L ^ 3) =
            4 * ((x.2.1 + 1) * (10 ^ 8 * L * M2 + 10 ^ 18 * L ^ 3)) +
              2 * ((x.2.1 + 1) * (10 ^ 17 * L ^ 3)) := by ring
        linarith only [hslack, h1s, hd, hL1, hL2, hL3]
      · refine le_trans hCFalse ?_
        have hnn : 0 ≤ (x.2.1 + 1) * (4 * 10 ^ 8 * L * M2 + 41 * 10 ^ 17 * L ^ 3) := Nat.zero_le _
        have hd : (x.2.1 + 1) * (4 * 10 ^ 8 * L * M2 + 42 * 10 ^ 17 * L ^ 3) =
            (x.2.1 + 1) * (4 * 10 ^ 8 * L * M2 + 41 * 10 ^ 17 * L ^ 3) +
              (x.2.1 + 1) * (10 ^ 17 * L ^ 3) := by ring
        linarith only [hslack, h1s, hd, hnn, hL1, hL2, hL3]
    refine le_trans (cond_t mCop mOrd (TM2Spec.const nat3Enc boolBitEnc false) x hCop hBr (l := 12 * L)
      (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L] at hIn ⊢; omega)) ?_
    have hnn : 0 ≤ (x.2.1 + 1) * (2 * 10 ^ 8 * L * M2 + 15 * 10 ^ 17 * L ^ 3) := Nat.zero_le _
    have hd : (x.2.1 + 1) * (10 ^ 9 * L * M2 + 10 ^ 19 * L ^ 3) =
        2 * ((x.2.1 + 1) * (4 * 10 ^ 8 * L * M2 + 42 * 10 ^ 17 * L ^ 3)) +
          (x.2.1 + 1) * (2 * 10 ^ 8 * L * M2 + 15 * 10 ^ 17 * L ^ 3) +
            (x.2.1 + 1) * (10 ^ 17 * L ^ 3) := by ring
    linarith only [hslack, h1s, hd, hnn, hL1, hL2, hL3]
  · have hms0 : 0 ≤ 2 * mulSpace M (2 * (natEnc x.1).length) := Nat.zero_le _
    have hp31 := pair_s_flat tmProj3_3 tmProj3_1 x hp3.2.2.2.2.2 hp3.2.1 (l := 12 * L) (s := 150 * L)
      (by dsimp only [L] at hIn ⊢; omega) (by omega) (by omega)
    have hgcd_s : tmNatGcd.spaceOf (x.2.2, x.1) ≤ 120000 * L := by
      have h := tmNatGcd_spaceOf_le (x.2.2, x.1); dsimp only [L] at h ⊢; omega
    have hGcd := comp_s_flat _ tmNatGcd x hp31 hgcd_s (l := 16 * L) (s := 121000 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L] at hIn hgcdL ⊢; omega) (by omega) (by omega)
    have heq1 : (tmNatEqConst 1).spaceOf (Nat.gcd x.2.2 x.1) ≤ 300 * L := by
      have h := (tmNatEqConst_cost 1 (Nat.gcd x.2.2 x.1)).2
      rw [h1L] at h; dsimp only [L] at h hgcdL ⊢; omega
    have hCop := comp_s_flat _ (tmNatEqConst 1) x hGcd heq1 (l := 14 * L) (s := 122000 * L)
      (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L] at hIn hgcdL ⊢; omega)
      (by omega) (by omega)
    have hC1 : (TM2Spec.const nat3Enc natEnc 1).spaceOf x ≤ 12 * L := by
      simp only [tm2Spec_const_spaceOf, h1L]; omega
    have hpL := pair_s_flat _ tmProj3_2 x hC1 hp3.2.2.2.1 (l := 12 * L) (s := 150 * L)
      (by rw [h1L]; dsimp only [L] at hIn ⊢; omega) (by omega) (by omega)
    have hInS := pair_s_flat _ _ x hpL hp31 (l := 18 * L) (s := 300 * L)
      (by simp only [pairBitEnc_length, h1L]; dsimp only [L] at hIn ⊢; omega) (by omega) (by omega)
    have hSearch : (tmOrderSearch M).spaceOf ((1, x.2.1), (x.2.2, x.1)) ≤
        2 * mulSpace M (2 * (natEnc x.1).length) + 1100000 * L := by
      have h := (tmOrderSearch_cost M ((1, x.2.1), (x.2.2, x.1))).2
      dsimp only at h
      have hLhi : (natEnc x.2.1).length + (natEnc x.2.2).length + (natEnc x.1).length + 1 = L := by
        dsimp only [L]; omega
      rw [hLhi] at h
      have hLenc : (natEnc 1).length + (natEnc x.2.1).length + (nat2Enc (x.2.2, x.1)).length + 1 ≤ 6 * L := by
        simp only [nat2Enc_length, h1L]; dsimp only [L]; omega
      linarith only [h, hLenc]
    have hComp1 := comp_s_flat _ (tmOrderSearch M) x hInS hSearch (l := 26 * L)
      (s := 2 * mulSpace M (2 * (natEnc x.1).length) + 1200000 * L)
      (by simp only [pairBitEnc_length, h1L]; dsimp only [L] at hIn hResL ⊢; omega)
      (by linarith only [hms0]) (by linarith only [hms0])
    have hIsZ : tmNatIsZero.spaceOf (findFirstFn orderPred 1 x.2.1 (x.2.2, x.1)) ≤ 100 * L := by
      have h := (tmNatIsZero_cost (findFirstFn orderPred 1 x.2.1 (x.2.2, x.1))).2
      dsimp only [L] at h hResL ⊢; omega
    have hOrd := comp_s_flat _ tmNatIsZero x hComp1 hIsZ (l := 14 * L)
      (s := 2 * mulSpace M (2 * (natEnc x.1).length) + 1300000 * L)
      (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L] at hIn hResL ⊢; omega)
      (by linarith only [hms0]) (by linarith only [hms0])
    have hCFalse : (TM2Spec.const nat3Enc boolBitEnc false).spaceOf x ≤ 12 * L := by
      simp only [tm2Spec_const_spaceOf, boolBitEnc, List.length_singleton]; omega
    have hBr : (if decide (Nat.gcd x.2.2 x.1 = 1) then mOrd.spaceOf x
        else (TM2Spec.const nat3Enc boolBitEnc false).spaceOf x) ≤
        2 * mulSpace M (2 * (natEnc x.1).length) + 1300000 * L := by
      split_ifs
      · exact hOrd
      · exact le_trans hCFalse (by linarith only [hms0])
    exact cond_s_flat mCop mOrd (TM2Spec.const nat3Enc boolBitEnc false) x hCop hBr (l := 12 * L)
      (s := 2 * mulSpace M (2 * (natEnc x.1).length) + 2 * 10 ^ 6 * L)
      (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L] at hIn ⊢; omega)
      (by linarith only [hms0]) (by linarith only [hms0])

attribute [irreducible] tmHasLargeOrder

private def findRExec (rMax K n : ℕ) : ℕ :=
  findFirstFn hasLargeOrderExec 2 rMax (K, n)

private lemma findFirstFn_minimal {γ : Type} (P : ℕ × γ → Bool) (i hi : ℕ) (ctx : γ)
    (hres : findFirstFn P i hi ctx ≠ 0) (j : ℕ) (hji : i ≤ j) (hjlt : j < findFirstFn P i hi ctx) :
    P (j, ctx) = false := by
  induction hd : hi + 1 - i generalizing i with
  | zero =>
    rw [findFirstFn] at hres
    have hgt : hi < i := by omega
    simp [hgt] at hres
  | succ d ih =>
    have hle : ¬ hi < i := by omega
    rw [findFirstFn] at hres hjlt
    simp only [hle, ↓reduceIte] at hres hjlt
    cases hp : P (i, ctx) with
    | true =>
      simp only [hp, ↓reduceIte] at hjlt; omega
    | false =>
      simp only [hp, Bool.false_eq_true, ↓reduceIte] at hres hjlt
      by_cases hji_eq : j = i
      · subst hji_eq; exact hp
      · exact ih (i + 1) hres (by omega) hjlt (by omega)

private lemma findRExec_eq_findR (n : ℕ) :
    findRExec (rSearchBound n) ((Nat.log 2 n + 1) ^ 2) n = (findR n).getD 0 := by
  unfold findRExec findR
  set rMax := rSearchBound n
  set K := (Nat.log 2 n + 1) ^ 2
  have hKeq : (Nat.log2 n + 1) ^ 2 = K := by rw [natLog2_eq_log_two]
  rw [hKeq]
  cases hfind : (List.range (rMax + 1)).find? (fun r => decide (2 ≤ r) && hasLargeOrder n r K) with
  | none =>
    simp only [Option.getD_none]
    rw [findFirstFn_eq_zero_iff (by omega : 1 ≤ 2)]
    intro r hr2 hrmax
    rw [hasLargeOrderExec_eq hr2]
    have hnone := List.find?_eq_none.mp hfind r (List.mem_range.mpr (by omega))
    simp only [hr2, decide_true, Bool.true_and, Bool.not_eq_true] at hnone
    exact hnone
  | some r =>
    simp only [Option.getD_some]
    have hmem := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    simp only [List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hmem hpred
    rcases hpred with ⟨hr2, hord⟩
    have hne0 : findFirstFn hasLargeOrderExec 2 rMax (K, n) ≠ 0 := by
      intro h0
      have hbad := (findFirstFn_eq_zero_iff (by omega : 1 ≤ 2)).mp h0 r hr2 (by omega)
      rw [hasLargeOrderExec_eq hr2, hord] at hbad
      exact Bool.noConfusion hbad
    obtain ⟨hge2, hle_max, hpass, _⟩ := findFirstFn_ne_zero_spec (by omega : 1 ≤ 2) hne0
    set r' := findFirstFn hasLargeOrderExec 2 rMax (K, n)
    have hle1 : r' ≤ r := by
      by_contra hgt; push Not at hgt
      have hfalse := findFirstFn_minimal hasLargeOrderExec 2 rMax (K, n) hne0 r hr2 hgt
      rw [hasLargeOrderExec_eq hr2, hord] at hfalse
      exact Bool.noConfusion hfalse
    have hle2 : r ≤ r' := by
      by_contra hgt; push Not at hgt
      obtain ⟨_, l1, l2, hrange, hbefore⟩ := List.find?_eq_some_iff_append.mp hfind
      have hr'_in_l1 : r' ∈ l1 := by
        have hlen_lt : l1.length < (l1 ++ r :: l2).length := by simp
        have hl1_len : l1.length = r := by
          have h1 : (l1 ++ r :: l2)[l1.length]'hlen_lt = r := by simp
          have h2 : (l1 ++ r :: l2)[l1.length]'hlen_lt = l1.length := by
            have hlt : l1.length < (List.range (rMax + 1)).length := by rw [hrange]; exact hlen_lt
            have heq : (List.range (rMax + 1))[l1.length]'hlt = l1.length := List.getElem_range hlt
            simpa [hrange] using heq
          omega
        have hr'_lt_l1 : r' < l1.length := by omega
        have hr'_lt_all : r' < (l1 ++ r :: l2).length := by simp; omega
        have h1 : (l1 ++ r :: l2)[r']'hr'_lt_all = l1[r']'hr'_lt_l1 := List.getElem_append_left hr'_lt_l1
        have h2 : (l1 ++ r :: l2)[r']'hr'_lt_all = r' := by
          have hlt : r' < (List.range (rMax + 1)).length := by rw [hrange]; exact hr'_lt_all
          have heq : (List.range (rMax + 1))[r']'hlt = r' := List.getElem_range hlt
          simpa [hrange] using heq
        rw [← h2, h1]
        exact List.getElem_mem hr'_lt_l1
      have hbad := hbefore r' hr'_in_l1
      rw [hasLargeOrderExec_eq hge2] at hpass
      simp [hge2, hpass] at hbad
    omega

private noncomputable def tmFindRSearch (M : MulSpec) :
    TM2Spec (pairBitEnc nat2Enc nat2Enc) natEnc (fun x => findFirstFn hasLargeOrderExec x.1.1 x.1.2 x.2) :=
  tmFindFirst (tmHasLargeOrder M)
    (fun p =>
      let L := (natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1
      (p.2.1 + 1) * (10 ^ 9 * L * mulTimeBound M (2 * (natEnc p.1).length) + 10 ^ 19 * L ^ 3))
    (fun p =>
      let L := (natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1
      2 * mulSpace M (2 * (natEnc p.1).length) + 2 * 10 ^ 6 * L)
    (fun j hi ctx hle => by
      have hjL : (natEnc j).length ≤ (natEnc hi).length := natEnc_length_mono hle
      have h := (tmHasLargeOrder_cost M (j, ctx)).1
      dsimp only at h ⊢
      have hLle : (natEnc j).length + (natEnc ctx.1).length + (natEnc ctx.2).length + 1 ≤
          (natEnc hi).length + (natEnc ctx.1).length + (natEnc ctx.2).length + 1 := by omega
      have hMle : mulTimeBound M (2 * (natEnc j).length) ≤ mulTimeBound M (2 * (natEnc hi).length) :=
        mulTimeBound_mono M (by omega)
      have h1 : 10 ^ 9 * ((natEnc j).length + (natEnc ctx.1).length + (natEnc ctx.2).length + 1) *
          mulTimeBound M (2 * (natEnc j).length) ≤
          10 ^ 9 * ((natEnc hi).length + (natEnc ctx.1).length + (natEnc ctx.2).length + 1) *
          mulTimeBound M (2 * (natEnc hi).length) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hLle) hMle
      have h2 := Nat.mul_le_mul_left (10 ^ 19) (Nat.pow_le_pow_left hLle 3)
      exact le_trans h (Nat.mul_le_mul_left (ctx.1 + 1) (by linarith only [h1, h2])))
    (fun j hi ctx hle => by
      have hjL : (natEnc j).length ≤ (natEnc hi).length := natEnc_length_mono hle
      have h := (tmHasLargeOrder_cost M (j, ctx)).2
      dsimp only at h ⊢
      have hMle : mulSpace M (2 * (natEnc j).length) ≤ mulSpace M (2 * (natEnc hi).length) :=
        Nat.mul_le_mul_right (maxPushCount M.tm) (mulTimeBound_mono M (by omega))
      linarith only [h, hMle, hjL])

private lemma tmFindRSearch_cost (M : MulSpec) (x : (ℕ × ℕ) × (ℕ × ℕ)) :
    let L := (natEnc x.1.1).length + (natEnc x.1.2).length + (nat2Enc x.2).length + 1
    let Lhi := (natEnc x.1.2).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
    (tmFindRSearch M).timeOf x ≤
      (x.1.2 + 1 - x.1.1 + 1) *
        (16 * ((x.2.1 + 1) * (10 ^ 9 * Lhi * mulTimeBound M (2 * (natEnc x.1.2).length) + 10 ^ 19 * Lhi ^ 3)) +
          1100000 * L) ∧
    (tmFindRSearch M).spaceOf x ≤
      2 * mulSpace M (2 * (natEnc x.1.2).length) + 2 * 10 ^ 6 * Lhi + 5000 * L :=
  tmFindFirst_cost (tmHasLargeOrder M) _ _ _ _ x

attribute [irreducible] tmFindRSearch

private noncomputable def tmFindR (M : MulSpec) :
    TM2Spec nat3Enc natEnc (fun x => findRExec x.1 x.2.1 x.2.2) :=
  let mIn := TM2Spec.pair
    (TM2Spec.pair (TM2Spec.const nat3Enc natEnc 2) tmProj3_1)
    (TM2Spec.pair tmProj3_2 tmProj3_3)
  TM2Spec.comp mIn (tmFindRSearch M)

private lemma tmFindR_cost (M : MulSpec) (x : ℕ × (ℕ × ℕ)) :
    let L := (natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
    let M2 := mulTimeBound M (2 * (natEnc x.1).length)
    (tmFindR M).timeOf x ≤ (x.1 + 1) * (x.2.1 + 1) * (10 ^ 11 * L * M2 + 10 ^ 21 * L ^ 3) ∧
    (tmFindR M).spaceOf x ≤ 2 * mulSpace M (2 * (natEnc x.1).length) + 3 * 10 ^ 6 * L := by
  intro L M2
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hL2 : L ≤ L ^ 2 := by nlinarith only [hL1]
  have hL3 : L ^ 2 ≤ L ^ 3 := by nlinarith only [hL1, hL2]
  have hp3 := tmProj3_cost x
  change tmProj3_1.timeOf x ≤ 25 * L ∧ tmProj3_1.spaceOf x ≤ 15 * L ∧
    tmProj3_2.timeOf x ≤ 260 * L ∧ tmProj3_2.spaceOf x ≤ 50 * L ∧
    tmProj3_3.timeOf x ≤ 260 * L ∧ tmProj3_3.spaceOf x ≤ 50 * L at hp3
  have hIn : (nat3Enc x).length ≤ 10 * L := by simp only [nat3Enc_length, L]; omega
  have h2L : (natEnc 2).length = 2 := by decide
  have hResL : (natEnc (findFirstFn hasLargeOrderExec 2 x.1 (x.2.1, x.2.2))).length ≤ (natEnc x.1).length :=
    natEnc_length_mono (findFirstFn_le hasLargeOrderExec 2 x.1 (x.2.1, x.2.2))
  dsimp only [tmFindR]
  constructor
  · have hC2 : (TM2Spec.const nat3Enc natEnc 2).timeOf x ≤ 25 * L := by simp only [tm2Spec_const_timeOf]; omega
    have hpL := pair_t _ tmProj3_1 x hC2 hp3.1 (l := 14 * L) (by rw [h2L]; dsimp only [L] at hIn ⊢; omega)
    have hpR := pair_t tmProj3_2 tmProj3_3 x hp3.2.2.1 hp3.2.2.2.2.1 (l := 12 * L) (by dsimp only [L] at hIn ⊢; omega)
    have hInT := pair_t _ _ x hpL hpR (l := 20 * L)
      (by simp only [pairBitEnc_length, h2L]; dsimp only [L] at hIn ⊢; omega)
    have hSearch : (tmFindRSearch M).timeOf ((2, x.1), (x.2.1, x.2.2)) ≤
        (x.1 + 1) * (x.2.1 + 1) * (2 * 10 ^ 10 * L * M2 + 2 * 10 ^ 20 * L ^ 3) := by
      have h := (tmFindRSearch_cost M ((2, x.1), (x.2.1, x.2.2))).1
      dsimp only at h
      have hiter : x.1 + 1 - 2 + 1 ≤ x.1 + 1 := by omega
      have hLenc : (natEnc 2).length + (natEnc x.1).length + (nat2Enc (x.2.1, x.2.2)).length + 1 ≤ 6 * L := by
        simp only [nat2Enc_length, h2L]; dsimp only [L]; omega
      have hposK : 1 ≤ x.2.1 + 1 := Nat.succ_pos _
      have hsl := Nat.mul_le_mul_right (10 ^ 19 * L ^ 3) hposK
      have h1s : 1 * (10 ^ 19 * L ^ 3) = 10 ^ 19 * L ^ 3 := Nat.one_mul _
      have hM2_eq : mulTimeBound M (2 * (natEnc x.1).length) = M2 := rfl
      have hLhi_eq : (natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1 = L := rfl
      rw [hM2_eq, hLhi_eq] at h
      have hinner : 16 * ((x.2.1 + 1) * (10 ^ 9 * L * M2 + 10 ^ 19 * L ^ 3)) +
          1100000 * ((natEnc 2).length + (natEnc x.1).length + (nat2Enc (x.2.1, x.2.2)).length + 1) ≤
          (x.2.1 + 1) * (2 * 10 ^ 10 * L * M2 + 2 * 10 ^ 20 * L ^ 3) := by
        have hnn : 0 ≤ (x.2.1 + 1) * (4 * 10 ^ 9 * L * M2 + 3 * 10 ^ 19 * L ^ 3) := Nat.zero_le _
        have hd : (x.2.1 + 1) * (2 * 10 ^ 10 * L * M2 + 2 * 10 ^ 20 * L ^ 3) =
            16 * ((x.2.1 + 1) * (10 ^ 9 * L * M2 + 10 ^ 19 * L ^ 3)) +
              (x.2.1 + 1) * (4 * 10 ^ 9 * L * M2 + 3 * 10 ^ 19 * L ^ 3) +
                (x.2.1 + 1) * (10 ^ 19 * L ^ 3) := by ring
        linarith only [hLenc, hsl, h1s, hd, hnn, hL1, hL2, hL3]
      have hprod := Nat.mul_le_mul hiter hinner
      have hassoc : (x.1 + 1) * ((x.2.1 + 1) * (2 * 10 ^ 10 * L * M2 + 2 * 10 ^ 20 * L ^ 3)) =
          (x.1 + 1) * (x.2.1 + 1) * (2 * 10 ^ 10 * L * M2 + 2 * 10 ^ 20 * L ^ 3) := by ring
      exact le_trans h (le_trans hprod (le_of_eq hassoc))
    refine le_trans (comp_t _ (tmFindRSearch M) x hInT hSearch (l := 28 * L)
      (by simp only [pairBitEnc_length, h2L]; dsimp only [L] at hIn hResL ⊢; omega)) ?_
    have hpos : 1 ≤ (x.1 + 1) * (x.2.1 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hsl := Nat.mul_le_mul_right (10 ^ 20 * L ^ 3) hpos
    have h1s : 1 * (10 ^ 20 * L ^ 3) = 10 ^ 20 * L ^ 3 := Nat.one_mul _
    have hnn : 0 ≤ (x.1 + 1) * (x.2.1 + 1) * (6 * 10 ^ 10 * L * M2 + 5 * 10 ^ 20 * L ^ 3) := Nat.zero_le _
    have hd : (x.1 + 1) * (x.2.1 + 1) * (10 ^ 11 * L * M2 + 10 ^ 21 * L ^ 3) =
        2 * ((x.1 + 1) * (x.2.1 + 1) * (2 * 10 ^ 10 * L * M2 + 2 * 10 ^ 20 * L ^ 3)) +
          (x.1 + 1) * (x.2.1 + 1) * (6 * 10 ^ 10 * L * M2 + 5 * 10 ^ 20 * L ^ 3) +
            (x.1 + 1) * (x.2.1 + 1) * (10 ^ 20 * L ^ 3) := by ring
    linarith only [hsl, h1s, hd, hnn, hL1, hL2, hL3]
  · have hms0 : 0 ≤ 2 * mulSpace M (2 * (natEnc x.1).length) := Nat.zero_le _
    have hC2 : (TM2Spec.const nat3Enc natEnc 2).spaceOf x ≤ 14 * L := by
      simp only [tm2Spec_const_spaceOf, h2L]; omega
    have hpL := pair_s_flat _ tmProj3_1 x hC2 hp3.2.1 (l := 14 * L) (s := 150 * L)
      (by rw [h2L]; dsimp only [L] at hIn ⊢; omega) (by omega) (by omega)
    have hpR := pair_s_flat tmProj3_2 tmProj3_3 x hp3.2.2.2.1 hp3.2.2.2.2.2 (l := 12 * L) (s := 150 * L)
      (by dsimp only [L] at hIn ⊢; omega) (by omega) (by omega)
    have hInS := pair_s_flat _ _ x hpL hpR (l := 20 * L) (s := 350 * L)
      (by simp only [pairBitEnc_length, h2L]; dsimp only [L] at hIn ⊢; omega) (by omega) (by omega)
    have hSearch : (tmFindRSearch M).spaceOf ((2, x.1), (x.2.1, x.2.2)) ≤
        2 * mulSpace M (2 * (natEnc x.1).length) + 2100000 * L := by
      have h := (tmFindRSearch_cost M ((2, x.1), (x.2.1, x.2.2))).2
      dsimp only at h
      have hLenc : (natEnc 2).length + (natEnc x.1).length + (nat2Enc (x.2.1, x.2.2)).length + 1 ≤ 6 * L := by
        simp only [nat2Enc_length, h2L]; dsimp only [L]; omega
      have hLhi_eq : (natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1 = L := rfl
      rw [hLhi_eq] at h; linarith only [h, hLenc]
    exact comp_s_flat _ (tmFindRSearch M) x hInS hSearch (l := 28 * L)
      (s := 2 * mulSpace M (2 * (natEnc x.1).length) + 3 * 10 ^ 6 * L)
      (by simp only [pairBitEnc_length, h2L]; dsimp only [L] at hIn hResL ⊢; omega)
      (by linarith only [hms0]) (by linarith only [hms0])

attribute [irreducible] tmFindR

/-! ### Small-Factor Coprimality Test (`tmNoSmallFactor`) -/

private def notCoprimePred (p : ℕ × ℕ) : Bool :=
  !decide (Nat.gcd p.1 p.2 = 1)

private noncomputable def tmNotCoprime : TM2Spec nat2Enc boolBitEnc notCoprimePred :=
  let m := TM2Spec.comp (TM2Spec.comp tmNatGcd (tmNatEqConst 1)) tmBoolNot
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmNotCoprime_cost (p : ℕ × ℕ) :
    let L := (natEnc p.1).length + (natEnc p.2).length + 1
    tmNotCoprime.timeOf p ≤ 10 ^ 12 * L ^ 3 ∧ tmNotCoprime.spaceOf p ≤ 150000 * L := by
  intro L
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hL2 : L ≤ L ^ 2 := by nlinarith only [hL1]
  have hL3 : L ^ 2 ≤ L ^ 3 := by nlinarith only [hL1, hL2]
  have hIn : (nat2Enc p).length ≤ 4 * L := by simp only [nat2Enc_length, L]; omega
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hgcdL : (natEnc (Nat.gcd p.1 p.2)).length ≤ L := by
    by_cases h0 : p.1 = 0
    · rw [h0, Nat.gcd_zero_left]; dsimp only [L]; omega
    · exact le_trans (natEnc_length_mono (Nat.gcd_le_left _ (Nat.pos_of_ne_zero h0))) (by dsimp only [L]; omega)
  dsimp only [tmNotCoprime, TM2Spec.weaken]
  constructor
  · have hgcd : tmNatGcd.timeOf p ≤ 2 * 10 ^ 11 * L ^ 3 := by
      have h := tmNatGcd_timeOf_le p
      have hLeq : (natEnc p.1).length + (natEnc p.2).length + 1 = L := rfl
      rw [hLeq] at h; linarith only [h, hL1, hL2, hL3]
    have heq1 : (tmNatEqConst 1).timeOf (Nat.gcd p.1 p.2) ≤ 1700 * L := by
      have h := (tmNatEqConst_cost 1 (Nat.gcd p.1 p.2)).1
      rw [h1L] at h; dsimp only [L] at h hgcdL ⊢; omega
    have h1 := comp_t tmNatGcd (tmNatEqConst 1) p hgcd heq1 (l := 8 * L)
      (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L] at hIn hgcdL ⊢; omega)
    refine le_trans (comp_t _ tmBoolNot p h1 (tmBoolNot_timeOf_le _) (l := 8 * L)
      (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L] at hIn ⊢; omega)) ?_
    linarith only [hL1, hL2, hL3]
  · have hgcd : tmNatGcd.spaceOf p ≤ 120000 * L := by
      have h := tmNatGcd_spaceOf_le p; dsimp only [L] at h ⊢; omega
    have heq1 : (tmNatEqConst 1).spaceOf (Nat.gcd p.1 p.2) ≤ 200 * L := by
      have h := (tmNatEqConst_cost 1 (Nat.gcd p.1 p.2)).2
      rw [h1L] at h; dsimp only [L] at h hgcdL ⊢; omega
    have h1 := comp_s_flat tmNatGcd (tmNatEqConst 1) p hgcd heq1 (l := 8 * L) (s := 130000 * L)
      (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L] at hIn hgcdL ⊢; omega)
      (by omega) (by omega)
    exact comp_s_flat _ tmBoolNot p h1 (tmBoolNot_spaceOf_le _) (l := 8 * L) (s := 150000 * L)
      (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L] at hIn ⊢; omega)
      (by omega) (by omega)

attribute [irreducible] tmNotCoprime

private noncomputable def tmNoSmallFactorSearch :
    TM2Spec (pairBitEnc nat2Enc natEnc) natEnc (fun x => findFirstFn notCoprimePred x.1.1 x.1.2 x.2) :=
  tmFindFirst tmNotCoprime
    (fun p => 10 ^ 12 * ((natEnc p.1).length + (natEnc p.2).length + 1) ^ 3)
    (fun p => 150000 * ((natEnc p.1).length + (natEnc p.2).length + 1))
    (fun j hi n hle => by
      have hjL : (natEnc j).length ≤ (natEnc hi).length := natEnc_length_mono hle
      have h := (tmNotCoprime_cost (j, n)).1
      dsimp only at h ⊢
      exact le_trans h (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)))
    (fun j hi n hle => by
      have hjL : (natEnc j).length ≤ (natEnc hi).length := natEnc_length_mono hle
      have h := (tmNotCoprime_cost (j, n)).2; dsimp only at h ⊢; omega)

private lemma tmNoSmallFactorSearch_cost (x : (ℕ × ℕ) × ℕ) :
    let L := (natEnc x.1.1).length + (natEnc x.1.2).length + (natEnc x.2).length + 1
    tmNoSmallFactorSearch.timeOf x ≤
      (x.1.2 + 1 - x.1.1 + 1) * (16 * (10 ^ 12 * ((natEnc x.1.2).length + (natEnc x.2).length + 1) ^ 3) + 1100000 * L) ∧
    tmNoSmallFactorSearch.spaceOf x ≤ 150000 * ((natEnc x.1.2).length + (natEnc x.2).length + 1) + 5000 * L :=
  tmFindFirst_cost tmNotCoprime _ _ _ _ x

attribute [irreducible] tmNoSmallFactorSearch

private def noSmallFactorExec (lim n : ℕ) : Bool :=
  decide (findFirstFn notCoprimePred 2 lim n = 0)

private lemma noSmallFactorExec_eq_true_iff (lim n : ℕ) :
    noSmallFactorExec lim n = true ↔ ∀ a, 2 ≤ a → a ≤ lim → Nat.gcd a n = 1 := by
  unfold noSmallFactorExec
  rw [decide_eq_true_eq, findFirstFn_eq_zero_iff (by omega : 1 ≤ 2)]
  constructor
  · intro h a ha2 halim
    have h1 := h a ha2 halim
    unfold notCoprimePred at h1
    simpa [Bool.not_eq_false'] using h1
  · intro h a ha2 halim
    unfold notCoprimePred
    simp [h a ha2 halim]

private noncomputable def tmNoSmallFactor :
    TM2Spec nat2Enc boolBitEnc (fun p => noSmallFactorExec p.1 p.2) :=
  let mIn := TM2Spec.pair
    (TM2Spec.pair (TM2Spec.const nat2Enc natEnc 2) (TM2Spec.fst natEnc natEnc))
    (TM2Spec.snd natEnc natEnc)
  TM2Spec.comp (TM2Spec.comp mIn tmNoSmallFactorSearch) tmNatIsZero

private lemma tmNoSmallFactor_cost (p : ℕ × ℕ) :
    let L := (natEnc p.1).length + (natEnc p.2).length + 1
    tmNoSmallFactor.timeOf p ≤ (p.1 + 1) * (10 ^ 14 * L ^ 3) ∧
    tmNoSmallFactor.spaceOf p ≤ 200000 * L := by
  intro L
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hL2 : L ≤ L ^ 2 := by nlinarith only [hL1]
  have hL3 : L ^ 2 ≤ L ^ 3 := by nlinarith only [hL1, hL2]
  have hIn : (nat2Enc p).length ≤ 4 * L := by simp only [nat2Enc_length, L]; omega
  have h2L : (natEnc 2).length = 2 := by decide
  have hResL : (natEnc (findFirstFn notCoprimePred 2 p.1 p.2)).length ≤ (natEnc p.1).length :=
    natEnc_length_mono (findFirstFn_le notCoprimePred 2 p.1 p.2)
  dsimp only [tmNoSmallFactor]
  constructor
  · have hC2 : (TM2Spec.const nat2Enc natEnc 2).timeOf p ≤ 15 * L := by simp only [tm2Spec_const_timeOf]; omega
    have hF : (TM2Spec.fst natEnc natEnc).timeOf p ≤ 14 * L := by simp only [tm2Spec_fst_timeOf, L]; omega
    have hS : (TM2Spec.snd natEnc natEnc).timeOf p ≤ 14 * L := by simp only [tm2Spec_snd_timeOf, L]; omega
    have hpL := pair_t _ _ p hC2 hF (l := 10 * L) (by rw [h2L]; dsimp only [L] at hIn ⊢; omega)
    have hInT := pair_t _ _ p hpL hS (l := 16 * L) (by simp only [pairBitEnc_length, h2L]; dsimp only [L] at hIn ⊢; omega)
    have hSearch : tmNoSmallFactorSearch.timeOf ((2, p.1), p.2) ≤ (p.1 + 1) * (2 * 10 ^ 13 * L ^ 3) := by
      have h := (tmNoSmallFactorSearch_cost ((2, p.1), p.2)).1
      dsimp only at h
      have hiter : p.1 + 1 - 2 + 1 ≤ p.1 + 1 := by omega
      have hLenc : (natEnc 2).length + (natEnc p.1).length + (natEnc p.2).length + 1 ≤ 3 * L := by
        rw [h2L]; dsimp only [L]; omega
      have hLeq : (natEnc p.1).length + (natEnc p.2).length + 1 = L := rfl
      rw [hLeq] at h
      have hinner : 16 * (10 ^ 12 * L ^ 3) + 1100000 * ((natEnc 2).length + (natEnc p.1).length + (natEnc p.2).length + 1) ≤
          2 * 10 ^ 13 * L ^ 3 := by linarith only [hLenc, hL1, hL2, hL3]
      exact le_trans h (Nat.mul_le_mul hiter hinner)
    have hComp1 := comp_t _ tmNoSmallFactorSearch p hInT hSearch (l := 22 * L)
      (by simp only [pairBitEnc_length, h2L]; dsimp only [L] at hIn hResL ⊢; omega)
    have hIsZ : tmNatIsZero.timeOf (findFirstFn notCoprimePred 2 p.1 p.2) ≤ 600 * L := by
      have h := (tmNatIsZero_cost (findFirstFn notCoprimePred 2 p.1 p.2)).1; dsimp only [L] at h hResL ⊢; omega
    refine le_trans (comp_t _ tmNatIsZero p hComp1 hIsZ (l := 10 * L)
      (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L] at hIn hResL ⊢; omega)) ?_
    have hpos : 1 ≤ p.1 + 1 := Nat.succ_pos _
    have hsl := Nat.mul_le_mul_right (10 ^ 13 * L ^ 3) hpos
    have h1s : 1 * (10 ^ 13 * L ^ 3) = 10 ^ 13 * L ^ 3 := Nat.one_mul _
    have hnn : 0 ≤ (p.1 + 1) * (10 ^ 13 * L ^ 3) := Nat.zero_le _
    have hd : (p.1 + 1) * (10 ^ 14 * L ^ 3) =
        4 * ((p.1 + 1) * (2 * 10 ^ 13 * L ^ 3)) +
          (p.1 + 1) * (10 ^ 13 * L ^ 3) + (p.1 + 1) * (10 ^ 13 * L ^ 3) := by ring
    linarith only [hsl, h1s, hd, hnn, hL1, hL2, hL3]
  · have hC2 : (TM2Spec.const nat2Enc natEnc 2).spaceOf p ≤ 8 * L := by
      simp only [tm2Spec_const_spaceOf, h2L]; omega
    have hF : (TM2Spec.fst natEnc natEnc).spaceOf p ≤ 8 * L := by simp only [tm2Spec_fst_spaceOf, L]; omega
    have hS : (TM2Spec.snd natEnc natEnc).spaceOf p ≤ 8 * L := by simp only [tm2Spec_snd_spaceOf, L]; omega
    have hpL := pair_s_flat _ _ p hC2 hF (l := 10 * L) (s := 100 * L)
      (by rw [h2L]; dsimp only [L] at hIn ⊢; omega) (by omega) (by omega)
    have hInS := pair_s_flat _ _ p hpL hS (l := 16 * L) (s := 250 * L)
      (by simp only [pairBitEnc_length, h2L]; dsimp only [L] at hIn ⊢; omega) (by omega) (by omega)
    have hSearch : tmNoSmallFactorSearch.spaceOf ((2, p.1), p.2) ≤ 170000 * L := by
      have h := (tmNoSmallFactorSearch_cost ((2, p.1), p.2)).2
      dsimp only at h
      have hLenc : (natEnc 2).length + (natEnc p.1).length + (natEnc p.2).length + 1 ≤ 3 * L := by
        rw [h2L]; dsimp only [L]; omega
      have hLeq : (natEnc p.1).length + (natEnc p.2).length + 1 = L := rfl
      rw [hLeq] at h; linarith only [h, hLenc]
    have hComp1 := comp_s_flat _ tmNoSmallFactorSearch p hInS hSearch (l := 22 * L) (s := 180000 * L)
      (by simp only [pairBitEnc_length, h2L]; dsimp only [L] at hIn hResL ⊢; omega) (by omega) (by omega)
    have hIsZ : tmNatIsZero.spaceOf (findFirstFn notCoprimePred 2 p.1 p.2) ≤ 100 * L := by
      have h := (tmNatIsZero_cost (findFirstFn notCoprimePred 2 p.1 p.2)).2; dsimp only [L] at h hResL ⊢; omega
    exact comp_s_flat _ tmNatIsZero p hComp1 hIsZ (l := 10 * L) (s := 200000 * L)
      (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L] at hIn hResL ⊢; omega)
      (by omega) (by omega)

attribute [irreducible] tmNoSmallFactor

end NumberTheoryMachines

/-! ## Section 3: List Primitives & Cyclic Polynomial Arithmetic -/

section CyclicPolyMachines

/-! ### Auxiliary List & Polynomial Bit-Length Lemmas -/

private lemma list_length_le_polyEnc_length (xs : List ℕ) :
    xs.length ≤ (polyEnc xs).length := by
  induction xs with
  | nil => simp [polyEnc, listBitEnc]
  | cons x xs' ih =>
    rw [List.length_cons, polyEnc_cons_length]
    omega

private def maxNatEncLen (xs : List ℕ) : ℕ :=
  xs.foldl (fun acc c => max acc (natEnc c).length) 0

private lemma foldl_max_ge_init (xs : List ℕ) (init : ℕ) :
    init ≤ xs.foldl (fun acc c => max acc (natEnc c).length) init := by
  induction xs generalizing init with
  | nil => exact le_rfl
  | cons x xs' ih =>
    simp only [List.foldl_cons]
    exact le_trans (le_max_left _ _) (ih _)

private lemma foldl_max_mem (xs : List ℕ) (init : ℕ) {c : ℕ} (hc : c ∈ xs) :
    (natEnc c).length ≤ xs.foldl (fun acc x => max acc (natEnc x).length) init := by
  induction xs generalizing init with
  | nil => cases hc
  | cons x xs' ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hc with rfl | hmem
    · exact le_trans (le_max_right _ _) (foldl_max_ge_init xs' _)
    · exact ih _ hmem

private lemma foldl_max_le (xs : List ℕ) (init B : ℕ)
    (hinit : init ≤ B) (hmem : ∀ c ∈ xs, (natEnc c).length ≤ B) :
    xs.foldl (fun acc c => max acc (natEnc c).length) init ≤ B := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons x xs' ih =>
    simp only [List.foldl_cons]
    exact ih _ (max_le hinit (hmem x (List.mem_cons_self ..)))
      (fun c hc => hmem c (List.mem_cons_of_mem _ hc))

private lemma natEnc_getD_le_maxNatEncLen (xs : List ℕ) (i : ℕ) :
    (natEnc (xs.getD i 0)).length ≤ maxNatEncLen xs := by
  by_cases hi : i < xs.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact foldl_max_mem xs 0 (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi), natEnc_length_zero]
    exact Nat.zero_le _

private lemma maxNatEncLen_le_of_mem {xs : List ℕ} {B : ℕ}
    (h : ∀ c ∈ xs, (natEnc c).length ≤ B) : maxNatEncLen xs ≤ B :=
  foldl_max_le xs 0 B (Nat.zero_le _) h

private lemma maxNatEncLen_le_of_lt {xs : List ℕ} {n : ℕ}
    (h : ∀ c ∈ xs, c < n) : maxNatEncLen xs ≤ (natEnc n).length :=
  maxNatEncLen_le_of_mem (fun c hc => natEnc_length_mono (Nat.le_of_lt (h c hc)))

private lemma maxNatEncLen_le_polyEnc (xs : List ℕ) :
    maxNatEncLen xs ≤ (polyEnc xs).length := by
  refine maxNatEncLen_le_of_mem ?_
  induction xs with
  | nil => intro c hc; cases hc
  | cons x xs' ih =>
    intro c hc
    rw [polyEnc_cons_length]
    rcases List.mem_cons.mp hc with rfl | hmem
    · omega
    · have := ih c hmem; omega

/-! ### List Head, Tail, Indexing (`tmListGetD`), and Equality (`tmListEq`) -/

private noncomputable def tmListHeadTail :
    TM2Spec polyEnc (pairBitEnc natEnc polyEnc) (fun xs => (xs.headD 0, xs.tail)) :=
  let mPad := TM2Spec.cond (tmListIsNil natEnc) (TM2Spec.const polyEnc polyEnc [0]) (TM2Spec.id polyEnc)
  { tm := mPad.tm
    inputAlphabet := mPad.inputAlphabet
    outputAlphabet := mPad.outputAlphabet
    timeOf := mPad.timeOf
    spaceOf := mPad.spaceOf
    runs := fun xs => by
      have h := mPad.runs xs
      have henc : polyEnc (if xs.isEmpty then [0] else xs) =
          pairBitEnc natEnc polyEnc (xs.headD 0, xs.tail) := by
        cases xs with
        | nil => rfl
        | cons x xs' => rfl
      dsimp only [polyEnc] at h henc ⊢
      rw [← henc]
      exact h }

private lemma tmListHeadTail_cost (xs : List ℕ) :
    let L := (polyEnc xs).length + 1
    tmListHeadTail.timeOf xs ≤ 140 * L ∧ tmListHeadTail.spaceOf xs ≤ 30 * L := by
  intro L
  have h0L : (polyEnc [0]).length = 2 := by
    rw [polyEnc_cons_length, natEnc_length_zero]; rfl
  have hOutL : (polyEnc (if xs.isEmpty then [0] else xs)).length ≤ L + 2 := by
    cases xs with
    | nil => simp [h0L, L]
    | cons x xs' => dsimp only [L]; simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]; omega
  dsimp only [tmListHeadTail]
  constructor
  · have hp : (tmListIsNil natEnc).timeOf xs ≤ 2 * (polyEnc xs).length + 5 := tmListIsNil_timeOf_le natEnc xs
    have hBr : (if xs.isEmpty then (TM2Spec.const polyEnc polyEnc [0]).timeOf xs
        else (TM2Spec.id polyEnc).timeOf xs) ≤ 4 * L + 6 := by
      split_ifs
      · simp only [tm2Spec_const_timeOf, L]; omega
      · simp only [tm2Spec_id_timeOf, L]; omega
    refine le_trans (cond_t (tmListIsNil natEnc) (TM2Spec.const polyEnc polyEnc [0]) (TM2Spec.id polyEnc)
      xs hp hBr (l := 3 * L + 2)
      (by change (polyEnc xs).length + (polyEnc (if xs.isEmpty then [0] else xs)).length + 1 ≤ 3 * L + 2
          dsimp only [L] at hOutL ⊢; omega)) ?_
    dsimp only [L]; omega
  · have hp : (tmListIsNil natEnc).spaceOf xs ≤ (polyEnc xs).length + 2 := tmListIsNil_spaceOf_le natEnc xs
    have hBr : (if xs.isEmpty then (TM2Spec.const polyEnc polyEnc [0]).spaceOf xs
        else (TM2Spec.id polyEnc).spaceOf xs) ≤ 3 * L + 3 := by
      split_ifs
      · simp only [tm2Spec_const_spaceOf, h0L, L]; omega
      · simp only [tm2Spec_id_spaceOf, L]; omega
    exact cond_s_flat (tmListIsNil natEnc) (TM2Spec.const polyEnc polyEnc [0]) (TM2Spec.id polyEnc)
      xs hp hBr (l := 3 * L + 2) (s := 30 * L)
      (by change (polyEnc xs).length + (polyEnc (if xs.isEmpty then [0] else xs)).length + 1 ≤ 3 * L + 2
          dsimp only [L] at hOutL ⊢; omega)
      (by dsimp only [L]; omega) (by dsimp only [L]; omega)

attribute [irreducible] tmListHeadTail

private noncomputable def tmListHeadD : TM2Spec polyEnc natEnc (fun xs => xs.headD 0) :=
  TM2Spec.comp tmListHeadTail (TM2Spec.fst natEnc polyEnc)

private lemma tmListHeadD_cost (xs : List ℕ) :
    let L := (polyEnc xs).length + 1
    tmListHeadD.timeOf xs ≤ 450 * L ∧ tmListHeadD.spaceOf xs ≤ 60 * L := by
  intro L
  have hh := polyEnc_headD_le xs
  have ht := polyEnc_tail_le xs
  have hPairL : (pairBitEnc natEnc polyEnc (xs.headD 0, xs.tail)).length ≤ 3 * L := by
    rw [pairBitEnc_length]; dsimp only [L] at hh ht ⊢; omega
  dsimp only [tmListHeadD]
  constructor
  · have h1 := (tmListHeadTail_cost xs).1
    have h2 : (TM2Spec.fst natEnc polyEnc).timeOf (xs.headD 0, xs.tail) ≤ 14 * L := by
      simp only [tm2Spec_fst_timeOf]; dsimp only [L] at hh ht ⊢; omega
    refine le_trans (comp_t tmListHeadTail (TM2Spec.fst natEnc polyEnc) xs h1 h2 (l := 5 * L)
      (by dsimp only [L] at hPairL hh ⊢; omega)) ?_
    dsimp only [L]; omega
  · have h1 := (tmListHeadTail_cost xs).2
    have h2 : (TM2Spec.fst natEnc polyEnc).spaceOf (xs.headD 0, xs.tail) ≤ 10 * L := by
      simp only [tm2Spec_fst_spaceOf]; dsimp only [L] at hh ht ⊢; omega
    exact comp_s_flat tmListHeadTail (TM2Spec.fst natEnc polyEnc) xs h1 h2 (l := 5 * L) (s := 60 * L)
      (by dsimp only [L] at hPairL hh ⊢; omega) (by dsimp only [L]; omega) (by dsimp only [L]; omega)

attribute [irreducible] tmListHeadD

private noncomputable def tmListTail : TM2Spec polyEnc polyEnc List.tail :=
  let m := TM2Spec.comp tmListHeadTail (TM2Spec.snd natEnc polyEnc)
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmListTail_cost (xs : List ℕ) :
    let L := (polyEnc xs).length + 1
    tmListTail.timeOf xs ≤ 450 * L ∧ tmListTail.spaceOf xs ≤ 60 * L := by
  intro L
  have hh := polyEnc_headD_le xs
  have ht := polyEnc_tail_le xs
  have hPairL : (pairBitEnc natEnc polyEnc (xs.headD 0, xs.tail)).length ≤ 3 * L := by
    rw [pairBitEnc_length]; dsimp only [L] at hh ht ⊢; omega
  dsimp only [tmListTail, TM2Spec.weaken]
  constructor
  · have h1 := (tmListHeadTail_cost xs).1
    have h2 : (TM2Spec.snd natEnc polyEnc).timeOf (xs.headD 0, xs.tail) ≤ 14 * L := by
      simp only [tm2Spec_snd_timeOf]; dsimp only [L] at hh ht ⊢; omega
    refine le_trans (comp_t tmListHeadTail (TM2Spec.snd natEnc polyEnc) xs h1 h2 (l := 5 * L)
      (by dsimp only [L] at hPairL ht ⊢; omega)) ?_
    dsimp only [L]; omega
  · have h1 := (tmListHeadTail_cost xs).2
    have h2 : (TM2Spec.snd natEnc polyEnc).spaceOf (xs.headD 0, xs.tail) ≤ 10 * L := by
      simp only [tm2Spec_snd_spaceOf]; dsimp only [L] at hh ht ⊢; omega
    exact comp_s_flat tmListHeadTail (TM2Spec.snd natEnc polyEnc) xs h1 h2 (l := 5 * L) (s := 60 * L)
      (by dsimp only [L] at hPairL ht ⊢; omega) (by dsimp only [L]; omega) (by dsimp only [L]; omega)

attribute [irreducible] tmListTail

private def listGetDStepFn (p : List ℕ × ℕ) : (List ℕ × ℕ) ⊕ ℕ :=
  if p.1.isEmpty then .inr 0
  else if decide (p.2 = 0) then .inr (p.1.headD 0)
  else .inl (p.1.tail, p.2 - 1)

private noncomputable def tmListGetDStep :
    TM2Spec (pairBitEnc polyEnc natEnc) (sumBitEnc (pairBitEnc polyEnc natEnc) natEnc) listGetDStepFn :=
  let ea := pairBitEnc polyEnc natEnc
  let pXs := TM2Spec.fst polyEnc natEnc
  let pIdx := TM2Spec.snd polyEnc natEnc
  let mIsNil := TM2Spec.comp pXs (tmListIsNil natEnc)
  let mZero := TM2Spec.comp (TM2Spec.const ea natEnc 0) (tmInr ea natEnc)
  let mIdx0 := TM2Spec.comp pIdx tmNatIsZero
  let mHead := TM2Spec.comp (TM2Spec.comp pXs tmListHeadD) (tmInr ea natEnc)
  let mNext := TM2Spec.comp
    (TM2Spec.pair (TM2Spec.comp pXs tmListTail) (TM2Spec.comp pIdx tmNatPred))
    (tmInl ea natEnc)
  let m := TM2Spec.cond mIsNil mZero (TM2Spec.cond mIdx0 mHead mNext)
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmListGetDStep_cost (p : List ℕ × ℕ) :
    let L := (polyEnc p.1).length + (natEnc p.2).length + 1
    tmListGetDStep.timeOf p ≤ 55000 * L ∧ tmListGetDStep.spaceOf p ≤ 800 * L := by
  intro L
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hIn : (pairBitEnc polyEnc natEnc p).length ≤ 4 * L := by simp only [pairBitEnc_length, L]; omega
  have hh := polyEnc_headD_le p.1
  have ht := polyEnc_tail_le p.1
  have hP := natEnc_length_sub_le p.2 1
  have hNextL : (pairBitEnc polyEnc natEnc (p.1.tail, p.2 - 1)).length ≤ 4 * L := by
    simp only [pairBitEnc_length]; dsimp only [L] at ht hP ⊢; omega
  have hOutInner : (sumBitEnc (pairBitEnc polyEnc natEnc) natEnc
      (if decide (p.2 = 0) then .inr (p.1.headD 0) else .inl (p.1.tail, p.2 - 1))).length ≤ 5 * L := by
    split_ifs <;> simp only [sumBitEnc, List.length_cons] <;> dsimp only [L] at hh hNextL ⊢ <;> omega
  have hOutAll : (sumBitEnc (pairBitEnc polyEnc natEnc) natEnc (listGetDStepFn p)).length ≤ 5 * L := by
    unfold listGetDStepFn
    split_ifs
    · simp only [sumBitEnc, List.length_cons, natEnc_length_zero]; omega
    · simp only [sumBitEnc, List.length_cons]; dsimp only [L] at hh ⊢; omega
    · simp only [sumBitEnc, List.length_cons]; omega
  dsimp only [tmListGetDStep, TM2Spec.weaken]
  constructor
  · have hF : (TM2Spec.fst polyEnc natEnc).timeOf p ≤ 14 * L := by simp only [tm2Spec_fst_timeOf, L]; omega
    have hS : (TM2Spec.snd polyEnc natEnc).timeOf p ≤ 14 * L := by simp only [tm2Spec_snd_timeOf, L]; omega
    have hNil : (TM2Spec.comp (TM2Spec.fst polyEnc natEnc) (tmListIsNil natEnc)).timeOf p ≤ 150 * L := by
      have hn : (tmListIsNil natEnc).timeOf p.1 ≤ 2 * (polyEnc p.1).length + 5 := tmListIsNil_timeOf_le natEnc p.1
      refine le_trans (comp_t _ (tmListIsNil natEnc) p hF hn (l := 6 * L)
        (by change (pairBitEnc polyEnc natEnc p).length + (polyEnc p.1).length + (boolBitEnc p.1.isEmpty).length + 1 ≤ 6 * L
            simp only [boolBitEnc, List.length_singleton]; dsimp only [L] at hIn ⊢; omega)) ?_
      dsimp only [L]; omega
    have hZero : (TM2Spec.comp (TM2Spec.const (pairBitEnc polyEnc natEnc) natEnc 0)
        (tmInr (pairBitEnc polyEnc natEnc) natEnc)).timeOf p ≤ 200 * L := by
      have hc : (TM2Spec.const (pairBitEnc polyEnc natEnc) natEnc 0).timeOf p ≤ 15 * L := by
        simp only [tm2Spec_const_timeOf]; omega
      refine le_trans (comp_t _ (tmInr (pairBitEnc polyEnc natEnc) natEnc) p hc
        (tmInr_timeOf_le (pairBitEnc polyEnc natEnc) natEnc 0) (l := 6 * L)
        (by simp only [sumBitEnc, List.length_cons, natEnc_length_zero]; omega)) ?_
      simp only [natEnc_length_zero]; omega
    have hIdx0 : (TM2Spec.comp (TM2Spec.snd polyEnc natEnc) tmNatIsZero).timeOf p ≤ 1400 * L := by
      have hz : tmNatIsZero.timeOf p.2 ≤ 600 * L := by have h := (tmNatIsZero_cost p.2).1; dsimp only [L] at h ⊢; omega
      refine le_trans (comp_t _ tmNatIsZero p hS hz (l := 6 * L)
        (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L] at hIn ⊢; omega)) ?_
      omega
    have hHead : (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst polyEnc natEnc) tmListHeadD)
        (tmInr (pairBitEnc polyEnc natEnc) natEnc)).timeOf p ≤ 2500 * L := by
      have hh1 : tmListHeadD.timeOf p.1 ≤ 450 * L := by have h := (tmListHeadD_cost p.1).1; dsimp only [L] at h ⊢; omega
      have h1 := comp_t _ tmListHeadD p hF hh1 (l := 6 * L) (by dsimp only [L] at hIn hh ⊢; omega)
      refine le_trans (comp_t _ (tmInr (pairBitEnc polyEnc natEnc) natEnc) p h1
        (tmInr_timeOf_le (pairBitEnc polyEnc natEnc) natEnc _) (l := 8 * L)
        (by simp only [sumBitEnc, List.length_cons]; dsimp only [L] at hIn hh ⊢; omega)) ?_
      dsimp only [L] at hh ⊢; omega
    have hNext : (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.fst polyEnc natEnc) tmListTail)
        (TM2Spec.comp (TM2Spec.snd polyEnc natEnc) tmNatPred))
        (tmInl (pairBitEnc polyEnc natEnc) natEnc)).timeOf p ≤ 11000 * L := by
      have ht1 : tmListTail.timeOf p.1 ≤ 450 * L := by have h := (tmListTail_cost p.1).1; dsimp only [L] at h ⊢; omega
      have hT := comp_t _ tmListTail p hF ht1 (l := 6 * L) (by dsimp only [L] at hIn ht ⊢; omega)
      have hp1 : tmNatPred.timeOf p.2 ≤ 650 * L := by have h := (tmNatPred_cost p.2).1; dsimp only [L] at h ⊢; omega
      have hPr := comp_t _ tmNatPred p hS hp1 (l := 6 * L) (by dsimp only [L] at hIn hP ⊢; omega)
      have hPa := pair_t _ _ p hT hPr (l := 6 * L) (by dsimp only [L] at hIn ht hP ⊢; omega)
      refine le_trans (comp_t _ (tmInl (pairBitEnc polyEnc natEnc) natEnc) p hPa
        (tmInl_timeOf_le (pairBitEnc polyEnc natEnc) natEnc _) (l := 14 * L)
        (by simp only [sumBitEnc, List.length_cons]; dsimp only [L] at hIn hNextL ⊢; omega)) ?_
      dsimp only [L] at hNextL ⊢; omega
    have hInner := cond_t _ _ _ p hIdx0 (t1 := 11000 * L)
      (by
        split_ifs
        · exact le_trans hHead (by omega)
        · exact hNext)
      (l := 10 * L) (by omega)
    refine le_trans (cond_t _ _ _ p hNil (t1 := 26000 * L)
      (by
        split_ifs
        · exact le_trans hZero (by omega)
        · exact le_trans hInner (by omega))
      (l := 10 * L)
      (by change (pairBitEnc polyEnc natEnc p).length +
            (sumBitEnc (pairBitEnc polyEnc natEnc) natEnc (listGetDStepFn p)).length + 1 ≤ 10 * L; omega)) ?_
    omega
  · have hF : (TM2Spec.fst polyEnc natEnc).spaceOf p ≤ 8 * L := by simp only [tm2Spec_fst_spaceOf, L]; omega
    have hS : (TM2Spec.snd polyEnc natEnc).spaceOf p ≤ 8 * L := by simp only [tm2Spec_snd_spaceOf, L]; omega
    have hNil : (TM2Spec.comp (TM2Spec.fst polyEnc natEnc) (tmListIsNil natEnc)).spaceOf p ≤ 30 * L := by
      have hn : (tmListIsNil natEnc).spaceOf p.1 ≤ (polyEnc p.1).length + 2 := tmListIsNil_spaceOf_le natEnc p.1
      exact comp_s_flat (TM2Spec.fst polyEnc natEnc) (tmListIsNil natEnc) p hF hn (l := 6 * L) (s := 30 * L)
        (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L] at hIn ⊢; omega)
        (by omega) (by dsimp only [L]; omega)
    have hZero : (TM2Spec.comp (TM2Spec.const (pairBitEnc polyEnc natEnc) natEnc 0)
        (tmInr (pairBitEnc polyEnc natEnc) natEnc)).spaceOf p ≤ 30 * L := by
      have hc : (TM2Spec.const (pairBitEnc polyEnc natEnc) natEnc 0).spaceOf p ≤ 6 * L := by
        simp only [tm2Spec_const_spaceOf, natEnc_length_zero]; omega
      exact comp_s_flat _ (tmInr (pairBitEnc polyEnc natEnc) natEnc) p hc
        (tmInr_spaceOf_le (pairBitEnc polyEnc natEnc) natEnc 0) (l := 6 * L) (s := 30 * L)
        (by simp only [sumBitEnc, List.length_cons, natEnc_length_zero]; omega)
        (by omega) (by simp only [natEnc_length_zero]; omega)
    have hIdx0 : (TM2Spec.comp (TM2Spec.snd polyEnc natEnc) tmNatIsZero).spaceOf p ≤ 100 * L := by
      have hz : tmNatIsZero.spaceOf p.2 ≤ 60 * L := by have h := (tmNatIsZero_cost p.2).2; dsimp only [L] at h ⊢; omega
      exact comp_s_flat _ tmNatIsZero p hS hz (l := 6 * L) (s := 100 * L)
        (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L] at hIn ⊢; omega) (by omega) (by omega)
    have hHead : (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst polyEnc natEnc) tmListHeadD)
        (tmInr (pairBitEnc polyEnc natEnc) natEnc)).spaceOf p ≤ 120 * L := by
      have hh1 : tmListHeadD.spaceOf p.1 ≤ 60 * L := by have h := (tmListHeadD_cost p.1).2; dsimp only [L] at h ⊢; omega
      have h1 := comp_s_flat _ tmListHeadD p hF hh1 (l := 6 * L) (s := 80 * L)
        (by dsimp only [L] at hIn hh ⊢; omega) (by omega) (by omega)
      exact comp_s_flat _ (tmInr (pairBitEnc polyEnc natEnc) natEnc) p h1
        (tmInr_spaceOf_le (pairBitEnc polyEnc natEnc) natEnc _) (l := 8 * L) (s := 120 * L)
        (by simp only [sumBitEnc, List.length_cons]; dsimp only [L] at hIn hh ⊢; omega)
        (by omega) (by dsimp only [L] at hh ⊢; omega)
    have hNext : (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.fst polyEnc natEnc) tmListTail)
        (TM2Spec.comp (TM2Spec.snd polyEnc natEnc) tmNatPred))
        (tmInl (pairBitEnc polyEnc natEnc) natEnc)).spaceOf p ≤ 300 * L := by
      have ht1 : tmListTail.spaceOf p.1 ≤ 60 * L := by have h := (tmListTail_cost p.1).2; dsimp only [L] at h ⊢; omega
      have hT := comp_s_flat _ tmListTail p hF ht1 (l := 6 * L) (s := 80 * L)
        (by dsimp only [L] at hIn ht ⊢; omega) (by omega) (by omega)
      have hp1 : tmNatPred.spaceOf p.2 ≤ 80 * L := by have h := (tmNatPred_cost p.2).2; dsimp only [L] at h ⊢; omega
      have hPr := comp_s_flat _ tmNatPred p hS hp1 (l := 6 * L) (s := 100 * L)
        (by dsimp only [L] at hIn hP ⊢; omega) (by omega) (by omega)
      have hPa := pair_s_flat _ _ p hT hPr (l := 6 * L) (s := 150 * L)
        (by dsimp only [L] at hIn ht hP ⊢; omega) (by omega) (by omega)
      exact comp_s_flat _ (tmInl (pairBitEnc polyEnc natEnc) natEnc) p hPa
        (tmInl_spaceOf_le (pairBitEnc polyEnc natEnc) natEnc _) (l := 14 * L) (s := 300 * L)
        (by simp only [sumBitEnc, List.length_cons]; dsimp only [L] at hIn hNextL ⊢; omega)
        (by omega) (by dsimp only [L] at hNextL ⊢; omega)
    have hInner := cond_s_flat _ _ _ p hIdx0 (sb := 300 * L)
      (by
        split_ifs
        · exact le_trans hHead (by omega)
        · exact hNext)
      (l := 10 * L) (s := 400 * L)
      (by omega) (by omega) (by omega)
    exact cond_s_flat _ _ _ p hNil (sb := 400 * L)
      (by
        split_ifs
        · exact le_trans hZero (by omega)
        · exact hInner)
      (l := 10 * L) (s := 800 * L)
      (by change (pairBitEnc polyEnc natEnc p).length +
            (sumBitEnc (pairBitEnc polyEnc natEnc) natEnc (listGetDStepFn p)).length + 1 ≤ 10 * L; omega)
      (by omega) (by omega)

attribute [irreducible] tmListGetDStep

private noncomputable def tmListGetD :
    TM2Spec (pairBitEnc polyEnc natEnc) natEnc (fun p => p.1.getD p.2 0) :=
  tmLoopBounded (fun p => p.1.getD p.2 0) tmListGetDStep
    (fun p => (p.1.length + 1) * (111000 * ((polyEnc p.1).length + (natEnc p.2).length + 1)))
    (fun p => 900 * ((polyEnc p.1).length + (natEnc p.2).length + 1))
    (fun p => by
      let L0 := (polyEnc p.1).length + (natEnc p.2).length + 1
      have hL01 : 1 ≤ L0 := by dsimp only [L0]; omega
      let I : List ℕ × ℕ → Prop := fun y => (polyEnc y.1).length + (natEnc y.2).length + 1 ≤ L0
      let Φ : List ℕ × ℕ → ℕ := fun y => y.1.length
      refine loopTrace_of_measure I Φ (fun y => y.1.getD y.2 0) (111000 * L0) (900 * L0) (fun y hy => by
        have hc := tmListGetDStep_cost y
        have hInL : (pairBitEnc polyEnc natEnc y).length ≤ 4 * L0 := by
          simp only [pairBitEnc_length]; dsimp only [I] at hy; omega
        have hh := polyEnc_headD_le y.1
        have ht := polyEnc_tail_le y.1
        have hP := natEnc_length_sub_le y.2 1
        have hOutL : (match listGetDStepFn y with
            | .inl y' => (pairBitEnc polyEnc natEnc y').length | .inr b => (natEnc b).length) ≤ 4 * L0 := by
          unfold listGetDStepFn
          by_cases h1 : y.1.isEmpty
          · simp only [h1, ↓reduceIte, natEnc_length_zero]; omega
          · simp only [h1, Bool.false_eq_true, ↓reduceIte]
            by_cases h2 : y.2 = 0
            · simp only [h2, decide_true, ↓reduceIte]; dsimp only [I] at hy; omega
            · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
              change (pairBitEnc polyEnc natEnc (y.1.tail, y.2 - 1)).length ≤ 4 * L0
              simp only [pairBitEnc_length]; dsimp only [I] at hy; omega
        refine ⟨?_, ?_, ?_⟩
        · have h1 : 2 * tmListGetDStep.timeOf y ≤ 110000 * L0 := by dsimp only [I] at hy; linarith only [hc.1, hy]
          cases hs : listGetDStepFn y <;> rw [hs] at hOutL <;> linarith only [h1, hInL, hOutL, hL01]
        · have hs1 : tmListGetDStep.spaceOf y ≤ 900 * L0 := by dsimp only [I] at hy; linarith only [hc.2, hy]
          cases hs : listGetDStepFn y <;> rw [hs] at hOutL <;>
            exact max_le hs1 (max_le (by linarith only [hInL, hL01]) (by linarith only [hOutL, hL01]))
        · cases hxs : y.1 with
          | nil => simp [listGetDStepFn, hxs]
          | cons a as =>
            by_cases hi : y.2 = 0
            · simp [listGetDStepFn, hxs, hi]
            · simp only [listGetDStepFn, hxs, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
                hi, decide_false, List.tail_cons]
              refine ⟨?_, ?_, ?_⟩
              · dsimp only [I] at hy ⊢
                have ht' : (polyEnc as).length ≤ (polyEnc y.1).length := by simpa [hxs] using ht
                omega
              · cases hi' : y.2 with
                | zero => exact absurd hi' hi
                | succ m => simp
              · dsimp only [Φ]; rw [hxs]; simp) p le_rfl)

private lemma tmListGetD_cost (p : List ℕ × ℕ) :
    let L := (polyEnc p.1).length + (natEnc p.2).length + 1
    tmListGetD.timeOf p ≤ (p.1.length + 1) * (112000 * L) ∧ tmListGetD.spaceOf p ≤ 1000 * L := by
  intro L
  have hgetL : (natEnc (p.1.getD p.2 0)).length ≤ (polyEnc p.1).length :=
    le_trans (natEnc_getD_le_maxNatEncLen p.1 p.2) (maxNatEncLen_le_polyEnc p.1)
  have hIn : (pairBitEnc polyEnc natEnc p).length ≤ 4 * L := by simp only [pairBitEnc_length, L]; omega
  have hLeq : (polyEnc p.1).length + (natEnc p.2).length + 1 = L := rfl
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  dsimp only [tmListGetD]
  constructor
  · rw [tmLoopBounded_timeOf, hLeq]
    have hpos : 1 ≤ p.1.length + 1 := Nat.succ_pos _
    have h1 : 1000 * L ≤ (p.1.length + 1) * (1000 * L) := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (1000 * L) hpos
    have hdist : (p.1.length + 1) * (112000 * L) = (p.1.length + 1) * (111000 * L) + (p.1.length + 1) * (1000 * L) := by ring
    have hgetL' : (natEnc (p.1.getD p.2 0)).length ≤ L := by dsimp only [L] at hgetL ⊢; omega
    linarith only [hIn, hgetL', h1, hdist, hL1]
  · rw [tmLoopBounded_spaceOf, hLeq]
    have hgetL' : (natEnc (p.1.getD p.2 0)).length ≤ L := by dsimp only [L] at hgetL ⊢; omega
    have hm1 : max (pairBitEnc polyEnc natEnc p).length (natEnc (p.1.getD p.2 0)).length ≤ 4 * L :=
      max_le hIn (by omega)
    have hm2 : max (900 * L) (max (pairBitEnc polyEnc natEnc p).length (natEnc (p.1.getD p.2 0)).length) ≤ 900 * L :=
      max_le le_rfl (by omega)
    linarith only [hm2, hIn, hgetL', hL1]

attribute [irreducible] tmListGetD

private def listEqStepFn (p : List ℕ × List ℕ) : (List ℕ × List ℕ) ⊕ Bool :=
  if p.1.isEmpty then .inr p.2.isEmpty
  else if p.2.isEmpty then .inr false
  else if decide (p.1.headD 0 = p.2.headD 0) then .inl (p.1.tail, p.2.tail)
  else .inr false

private noncomputable def tmListEqStep :
    TM2Spec (pairBitEnc polyEnc polyEnc) (sumBitEnc (pairBitEnc polyEnc polyEnc) boolBitEnc) listEqStepFn :=
  let ea := pairBitEnc polyEnc polyEnc
  let p1 := TM2Spec.fst polyEnc polyEnc
  let p2 := TM2Spec.snd polyEnc polyEnc
  let mNil1 := TM2Spec.comp p1 (tmListIsNil natEnc)
  let mNil2 := TM2Spec.comp p2 (tmListIsNil natEnc)
  let mInrNil2 := TM2Spec.comp mNil2 (tmInr ea boolBitEnc)
  let mFalse := TM2Spec.comp (TM2Spec.const ea boolBitEnc false) (tmInr ea boolBitEnc)
  let mEqHead := TM2Spec.comp
    (TM2Spec.pair (TM2Spec.comp p1 tmListHeadD) (TM2Spec.comp p2 tmListHeadD)) tmNatEq
  let mNext := TM2Spec.comp
    (TM2Spec.pair (TM2Spec.comp p1 tmListTail) (TM2Spec.comp p2 tmListTail)) (tmInl ea boolBitEnc)
  let m := TM2Spec.cond mNil1 mInrNil2 (TM2Spec.cond mNil2 mFalse (TM2Spec.cond mEqHead mNext mFalse))
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmListEqStep_cost (p : List ℕ × List ℕ) :
    let L := (polyEnc p.1).length + (polyEnc p.2).length + 1
    tmListEqStep.timeOf p ≤ 200000 * L ∧ tmListEqStep.spaceOf p ≤ 1200 * L := by
  intro L
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hIn : (pairBitEnc polyEnc polyEnc p).length ≤ 4 * L := by simp only [pairBitEnc_length, L]; omega
  have hh1 := polyEnc_headD_le p.1
  have hh2 := polyEnc_headD_le p.2
  have ht1 := polyEnc_tail_le p.1
  have ht2 := polyEnc_tail_le p.2
  have hNextL : (pairBitEnc polyEnc polyEnc (p.1.tail, p.2.tail)).length ≤ 4 * L := by
    simp only [pairBitEnc_length]; dsimp only [L] at ht1 ht2 ⊢; omega
  have hOutAll : (sumBitEnc (pairBitEnc polyEnc polyEnc) boolBitEnc (listEqStepFn p)).length ≤ 5 * L := by
    unfold listEqStepFn
    split_ifs
    · simp only [sumBitEnc, boolBitEnc, List.length_cons, List.length_nil]; omega
    · simp only [sumBitEnc, boolBitEnc, List.length_cons, List.length_nil]; omega
    · simp only [sumBitEnc, List.length_cons]; omega
    · simp only [sumBitEnc, boolBitEnc, List.length_cons, List.length_nil]; omega
  dsimp only [tmListEqStep, TM2Spec.weaken]
  constructor
  · have hF : (TM2Spec.fst polyEnc polyEnc).timeOf p ≤ 14 * L := by simp only [tm2Spec_fst_timeOf, L]; omega
    have hS : (TM2Spec.snd polyEnc polyEnc).timeOf p ≤ 14 * L := by simp only [tm2Spec_snd_timeOf, L]; omega
    have hNil1 : (TM2Spec.comp (TM2Spec.fst polyEnc polyEnc) (tmListIsNil natEnc)).timeOf p ≤ 150 * L := by
      have hn : (tmListIsNil natEnc).timeOf p.1 ≤ 2 * (polyEnc p.1).length + 5 := tmListIsNil_timeOf_le natEnc p.1
      refine le_trans (comp_t _ (tmListIsNil natEnc) p hF hn (l := 6 * L)
        (by change (pairBitEnc polyEnc polyEnc p).length + (polyEnc p.1).length + (boolBitEnc p.1.isEmpty).length + 1 ≤ 6 * L
            simp only [boolBitEnc, List.length_singleton]; dsimp only [L] at hIn ⊢; omega)) ?_
      dsimp only [L]; omega
    have hNil2 : (TM2Spec.comp (TM2Spec.snd polyEnc polyEnc) (tmListIsNil natEnc)).timeOf p ≤ 150 * L := by
      have hn : (tmListIsNil natEnc).timeOf p.2 ≤ 2 * (polyEnc p.2).length + 5 := tmListIsNil_timeOf_le natEnc p.2
      refine le_trans (comp_t _ (tmListIsNil natEnc) p hS hn (l := 6 * L)
        (by change (pairBitEnc polyEnc polyEnc p).length + (polyEnc p.2).length + (boolBitEnc p.2.isEmpty).length + 1 ≤ 6 * L
            simp only [boolBitEnc, List.length_singleton]; dsimp only [L] at hIn ⊢; omega)) ?_
      dsimp only [L]; omega
    have hInr2 : (TM2Spec.comp (TM2Spec.comp (TM2Spec.snd polyEnc polyEnc) (tmListIsNil natEnc))
        (tmInr (pairBitEnc polyEnc polyEnc) boolBitEnc)).timeOf p ≤ 500 * L := by
      refine le_trans (comp_t _ (tmInr (pairBitEnc polyEnc polyEnc) boolBitEnc) p hNil2
        (tmInr_timeOf_le (pairBitEnc polyEnc polyEnc) boolBitEnc _) (l := 8 * L)
        (by simp only [sumBitEnc, boolBitEnc, List.length_cons, List.length_nil]; omega)) ?_
      simp only [boolBitEnc, List.length_singleton]; omega
    have hFalse : (TM2Spec.comp (TM2Spec.const (pairBitEnc polyEnc polyEnc) boolBitEnc false)
        (tmInr (pairBitEnc polyEnc polyEnc) boolBitEnc)).timeOf p ≤ 300 * L := by
      have hc : (TM2Spec.const (pairBitEnc polyEnc polyEnc) boolBitEnc false).timeOf p ≤ 15 * L := by
        simp only [tm2Spec_const_timeOf]; omega
      refine le_trans (comp_t _ (tmInr (pairBitEnc polyEnc polyEnc) boolBitEnc) p hc
        (tmInr_timeOf_le (pairBitEnc polyEnc polyEnc) boolBitEnc false) (l := 8 * L)
        (by simp only [sumBitEnc, boolBitEnc, List.length_cons, List.length_nil]; omega)) ?_
      simp only [boolBitEnc, List.length_singleton]; omega
    have hEqH : (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.fst polyEnc polyEnc) tmListHeadD)
        (TM2Spec.comp (TM2Spec.snd polyEnc polyEnc) tmListHeadD)) tmNatEq).timeOf p ≤ 10000 * L := by
      have h1 : tmListHeadD.timeOf p.1 ≤ 450 * L := by have h := (tmListHeadD_cost p.1).1; dsimp only [L] at h ⊢; omega
      have h2 : tmListHeadD.timeOf p.2 ≤ 450 * L := by have h := (tmListHeadD_cost p.2).1; dsimp only [L] at h ⊢; omega
      have hc1 := comp_t _ tmListHeadD p hF h1 (l := 6 * L) (by dsimp only [L] at hIn hh1 ⊢; omega)
      have hc2 := comp_t _ tmListHeadD p hS h2 (l := 6 * L) (by dsimp only [L] at hIn hh2 ⊢; omega)
      have hp := pair_t _ _ p hc1 hc2 (l := 6 * L) (by dsimp only [L] at hIn hh1 hh2 ⊢; omega)
      have heq : tmNatEq.timeOf (p.1.headD 0, p.2.headD 0) ≤ 100 * L := by
        have h := tmNatEq_timeOf_le (p.1.headD 0, p.2.headD 0); dsimp only [L] at h hh1 hh2 ⊢; omega
      refine le_trans (comp_t _ tmNatEq p hp heq (l := 10 * L)
        (by simp only [pairBitEnc_length, boolBitEnc, List.length_singleton]; dsimp only [L] at hIn hh1 hh2 ⊢; omega)) ?_
      omega
    have hNext : (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.fst polyEnc polyEnc) tmListTail)
        (TM2Spec.comp (TM2Spec.snd polyEnc polyEnc) tmListTail))
        (tmInl (pairBitEnc polyEnc polyEnc) boolBitEnc)).timeOf p ≤ 12000 * L := by
      have h1 : tmListTail.timeOf p.1 ≤ 450 * L := by have h := (tmListTail_cost p.1).1; dsimp only [L] at h ⊢; omega
      have h2 : tmListTail.timeOf p.2 ≤ 450 * L := by have h := (tmListTail_cost p.2).1; dsimp only [L] at h ⊢; omega
      have hc1 := comp_t _ tmListTail p hF h1 (l := 6 * L) (by dsimp only [L] at hIn ht1 ⊢; omega)
      have hc2 := comp_t _ tmListTail p hS h2 (l := 6 * L) (by dsimp only [L] at hIn ht2 ⊢; omega)
      have hp := pair_t _ _ p hc1 hc2 (l := 6 * L) (by dsimp only [L] at hIn ht1 ht2 ⊢; omega)
      refine le_trans (comp_t _ (tmInl (pairBitEnc polyEnc polyEnc) boolBitEnc) p hp
        (tmInl_timeOf_le (pairBitEnc polyEnc polyEnc) boolBitEnc _) (l := 14 * L)
        (by simp only [sumBitEnc, List.length_cons]; dsimp only [L] at hIn hNextL ⊢; omega)) ?_
      dsimp only [L] at hNextL ⊢; omega
    have hOutC2 : (sumBitEnc (pairBitEnc polyEnc polyEnc) boolBitEnc
        (if decide (p.1.headD 0 = p.2.headD 0) then .inl (p.1.tail, p.2.tail) else .inr false)).length ≤ 5 * L := by
      split_ifs
      · simp only [sumBitEnc, List.length_cons]; omega
      · simp only [sumBitEnc, boolBitEnc, List.length_cons, List.length_nil]; omega
    have hC2 := cond_t _ _ _ p hEqH (t1 := 12000 * L)
      (by
        split_ifs
        · exact hNext
        · exact le_trans hFalse (by omega))
      (l := 10 * L)
      (by change (pairBitEnc polyEnc polyEnc p).length + (sumBitEnc (pairBitEnc polyEnc polyEnc) boolBitEnc
            (if decide (p.1.headD 0 = p.2.headD 0) then .inl (p.1.tail, p.2.tail) else .inr false)).length + 1 ≤ 10 * L
          omega)
    have hOutC1 : (sumBitEnc (pairBitEnc polyEnc polyEnc) boolBitEnc
        (if p.2.isEmpty then .inr false else if decide (p.1.headD 0 = p.2.headD 0) then .inl (p.1.tail, p.2.tail)
          else .inr false)).length ≤ 5 * L := by
      split_ifs
      · simp only [sumBitEnc, boolBitEnc, List.length_cons, List.length_nil]; omega
      · simp only [sumBitEnc, List.length_cons]; omega
      · simp only [sumBitEnc, boolBitEnc, List.length_cons, List.length_nil]; omega
    have hC1 := cond_t _ _ _ p hNil2 (t1 := 45000 * L)
      (by
        split_ifs
        · exact le_trans hFalse (by omega)
        · exact le_trans hC2 (by omega))
      (l := 10 * L)
      (by change (pairBitEnc polyEnc polyEnc p).length + (sumBitEnc (pairBitEnc polyEnc polyEnc) boolBitEnc
            (if p.2.isEmpty then .inr false else if decide (p.1.headD 0 = p.2.headD 0) then .inl (p.1.tail, p.2.tail)
              else .inr false)).length + 1 ≤ 10 * L
          omega)
    refine le_trans (cond_t _ _ _ p hNil1 (t1 := 92000 * L)
      (by
        split_ifs
        · exact le_trans hInr2 (by omega)
        · exact le_trans hC1 (by omega))
      (l := 10 * L)
      (by change (pairBitEnc polyEnc polyEnc p).length +
            (sumBitEnc (pairBitEnc polyEnc polyEnc) boolBitEnc (listEqStepFn p)).length + 1 ≤ 10 * L; omega)) ?_
    omega
  · have hF : (TM2Spec.fst polyEnc polyEnc).spaceOf p ≤ 8 * L := by simp only [tm2Spec_fst_spaceOf, L]; omega
    have hS : (TM2Spec.snd polyEnc polyEnc).spaceOf p ≤ 8 * L := by simp only [tm2Spec_snd_spaceOf, L]; omega
    have hNil1 : (TM2Spec.comp (TM2Spec.fst polyEnc polyEnc) (tmListIsNil natEnc)).spaceOf p ≤ 30 * L := by
      have hn : (tmListIsNil natEnc).spaceOf p.1 ≤ (polyEnc p.1).length + 2 := tmListIsNil_spaceOf_le natEnc p.1
      exact comp_s_flat _ (tmListIsNil natEnc) p hF hn (l := 6 * L) (s := 30 * L)
        (by change (pairBitEnc polyEnc polyEnc p).length + (polyEnc p.1).length + (boolBitEnc p.1.isEmpty).length + 1 ≤ 6 * L
            simp only [boolBitEnc, List.length_singleton]; dsimp only [L] at hIn ⊢; omega)
        (by omega) (by dsimp only [L]; omega)
    have hNil2 : (TM2Spec.comp (TM2Spec.snd polyEnc polyEnc) (tmListIsNil natEnc)).spaceOf p ≤ 30 * L := by
      have hn : (tmListIsNil natEnc).spaceOf p.2 ≤ (polyEnc p.2).length + 2 := tmListIsNil_spaceOf_le natEnc p.2
      exact comp_s_flat _ (tmListIsNil natEnc) p hS hn (l := 6 * L) (s := 30 * L)
        (by change (pairBitEnc polyEnc polyEnc p).length + (polyEnc p.2).length + (boolBitEnc p.2.isEmpty).length + 1 ≤ 6 * L
            simp only [boolBitEnc, List.length_singleton]; dsimp only [L] at hIn ⊢; omega)
        (by omega) (by dsimp only [L]; omega)
    have hInr2 := comp_s_flat _ (tmInr (pairBitEnc polyEnc polyEnc) boolBitEnc) p hNil2
      (tmInr_spaceOf_le (pairBitEnc polyEnc polyEnc) boolBitEnc _) (l := 8 * L) (s := 60 * L)
      (by simp only [sumBitEnc, boolBitEnc, List.length_cons, List.length_nil]; omega)
      (by omega) (by simp only [boolBitEnc, List.length_singleton]; omega)
    have hFalse : (TM2Spec.comp (TM2Spec.const (pairBitEnc polyEnc polyEnc) boolBitEnc false)
        (tmInr (pairBitEnc polyEnc polyEnc) boolBitEnc)).spaceOf p ≤ 60 * L := by
      have hc : (TM2Spec.const (pairBitEnc polyEnc polyEnc) boolBitEnc false).spaceOf p ≤ 6 * L := by
        simp only [tm2Spec_const_spaceOf, boolBitEnc, List.length_singleton]; omega
      exact comp_s_flat _ (tmInr (pairBitEnc polyEnc polyEnc) boolBitEnc) p hc
        (tmInr_spaceOf_le (pairBitEnc polyEnc polyEnc) boolBitEnc false) (l := 8 * L) (s := 60 * L)
        (by simp only [sumBitEnc, boolBitEnc, List.length_cons, List.length_nil]; omega)
        (by omega) (by simp only [boolBitEnc, List.length_singleton]; omega)
    have hEqH : (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.fst polyEnc polyEnc) tmListHeadD)
        (TM2Spec.comp (TM2Spec.snd polyEnc polyEnc) tmListHeadD)) tmNatEq).spaceOf p ≤ 250 * L := by
      have h1 : tmListHeadD.spaceOf p.1 ≤ 60 * L := by have h := (tmListHeadD_cost p.1).2; dsimp only [L] at h ⊢; omega
      have h2 : tmListHeadD.spaceOf p.2 ≤ 60 * L := by have h := (tmListHeadD_cost p.2).2; dsimp only [L] at h ⊢; omega
      have hc1 := comp_s_flat _ tmListHeadD p hF h1 (l := 6 * L) (s := 80 * L)
        (by dsimp only [L] at hIn hh1 ⊢; omega) (by omega) (by omega)
      have hc2 := comp_s_flat _ tmListHeadD p hS h2 (l := 6 * L) (s := 80 * L)
        (by dsimp only [L] at hIn hh2 ⊢; omega) (by omega) (by omega)
      have hp := pair_s_flat _ _ p hc1 hc2 (l := 6 * L) (s := 130 * L)
        (by dsimp only [L] at hIn hh1 hh2 ⊢; omega) (by omega) (by omega)
      have heq : tmNatEq.spaceOf (p.1.headD 0, p.2.headD 0) ≤ 40 * L := by
        have h := tmNatEq_spaceOf_le (p.1.headD 0, p.2.headD 0); dsimp only [L] at h hh1 hh2 ⊢; omega
      exact comp_s_flat _ tmNatEq p hp heq (l := 10 * L) (s := 250 * L)
        (by simp only [pairBitEnc_length, boolBitEnc, List.length_singleton]; dsimp only [L] at hIn hh1 hh2 ⊢; omega)
        (by omega) (by omega)
    have hNext : (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.fst polyEnc polyEnc) tmListTail)
        (TM2Spec.comp (TM2Spec.snd polyEnc polyEnc) tmListTail))
        (tmInl (pairBitEnc polyEnc polyEnc) boolBitEnc)).spaceOf p ≤ 300 * L := by
      have h1 : tmListTail.spaceOf p.1 ≤ 60 * L := by have h := (tmListTail_cost p.1).2; dsimp only [L] at h ⊢; omega
      have h2 : tmListTail.spaceOf p.2 ≤ 60 * L := by have h := (tmListTail_cost p.2).2; dsimp only [L] at h ⊢; omega
      have hc1 := comp_s_flat _ tmListTail p hF h1 (l := 6 * L) (s := 80 * L)
        (by dsimp only [L] at hIn ht1 ⊢; omega) (by omega) (by omega)
      have hc2 := comp_s_flat _ tmListTail p hS h2 (l := 6 * L) (s := 80 * L)
        (by dsimp only [L] at hIn ht2 ⊢; omega) (by omega) (by omega)
      have hp := pair_s_flat _ _ p hc1 hc2 (l := 6 * L) (s := 130 * L)
        (by dsimp only [L] at hIn ht1 ht2 ⊢; omega) (by omega) (by omega)
      exact comp_s_flat _ (tmInl (pairBitEnc polyEnc polyEnc) boolBitEnc) p hp
        (tmInl_spaceOf_le (pairBitEnc polyEnc polyEnc) boolBitEnc _) (l := 14 * L) (s := 300 * L)
        (by simp only [sumBitEnc, List.length_cons]; dsimp only [L] at hIn hNextL ⊢; omega)
        (by omega) (by dsimp only [L] at hNextL ⊢; omega)
    have hOutC2 : (sumBitEnc (pairBitEnc polyEnc polyEnc) boolBitEnc
        (if decide (p.1.headD 0 = p.2.headD 0) then .inl (p.1.tail, p.2.tail) else .inr false)).length ≤ 5 * L := by
      split_ifs
      · simp only [sumBitEnc, List.length_cons]; omega
      · simp only [sumBitEnc, boolBitEnc, List.length_cons, List.length_nil]; omega
    have hC2 := cond_s_flat _ _ _ p hEqH (sb := 300 * L)
      (by
        split_ifs
        · exact hNext
        · exact le_trans hFalse (by omega))
      (l := 10 * L) (s := 400 * L)
      (by change (pairBitEnc polyEnc polyEnc p).length + (sumBitEnc (pairBitEnc polyEnc polyEnc) boolBitEnc
            (if decide (p.1.headD 0 = p.2.headD 0) then .inl (p.1.tail, p.2.tail) else .inr false)).length + 1 ≤ 10 * L
          omega)
      (by omega) (by omega)
    have hOutC1 : (sumBitEnc (pairBitEnc polyEnc polyEnc) boolBitEnc
        (if p.2.isEmpty then .inr false else if decide (p.1.headD 0 = p.2.headD 0) then .inl (p.1.tail, p.2.tail)
          else .inr false)).length ≤ 5 * L := by
      split_ifs
      · simp only [sumBitEnc, boolBitEnc, List.length_cons, List.length_nil]; omega
      · simp only [sumBitEnc, List.length_cons]; omega
      · simp only [sumBitEnc, boolBitEnc, List.length_cons, List.length_nil]; omega
    have hC1 := cond_s_flat _ _ _ p hNil2 (sb := 400 * L)
      (by
        split_ifs
        · exact le_trans hFalse (by omega)
        · exact hC2)
      (l := 10 * L) (s := 600 * L)
      (by change (pairBitEnc polyEnc polyEnc p).length + (sumBitEnc (pairBitEnc polyEnc polyEnc) boolBitEnc
            (if p.2.isEmpty then .inr false else if decide (p.1.headD 0 = p.2.headD 0) then .inl (p.1.tail, p.2.tail)
              else .inr false)).length + 1 ≤ 10 * L
          omega)
      (by omega) (by omega)
    exact cond_s_flat _ _ _ p hNil1 (sb := 600 * L)
      (by
        split_ifs
        · exact le_trans hInr2 (by omega)
        · exact hC1)
      (l := 10 * L) (s := 1200 * L)
      (by change (pairBitEnc polyEnc polyEnc p).length +
            (sumBitEnc (pairBitEnc polyEnc polyEnc) boolBitEnc (listEqStepFn p)).length + 1 ≤ 10 * L; omega)
      (by omega) (by omega)

attribute [irreducible] tmListEqStep

private noncomputable def tmListEq :
    TM2Spec (pairBitEnc polyEnc polyEnc) boolBitEnc (fun p => decide (p.1 = p.2)) :=
  tmLoopBounded (fun p => decide (p.1 = p.2)) tmListEqStep
    (fun p => (p.1.length + 1) * (401000 * ((polyEnc p.1).length + (polyEnc p.2).length + 1)))
    (fun p => 1400 * ((polyEnc p.1).length + (polyEnc p.2).length + 1))
    (fun p => by
      let L0 := (polyEnc p.1).length + (polyEnc p.2).length + 1
      have hL01 : 1 ≤ L0 := by dsimp only [L0]; omega
      let I : List ℕ × List ℕ → Prop := fun y => (polyEnc y.1).length + (polyEnc y.2).length + 1 ≤ L0
      let Φ : List ℕ × List ℕ → ℕ := fun y => y.1.length
      refine loopTrace_of_measure I Φ (fun y => decide (y.1 = y.2)) (401000 * L0) (1400 * L0) (fun y hy => by
        have hc := tmListEqStep_cost y
        have hInL : (pairBitEnc polyEnc polyEnc y).length ≤ 4 * L0 := by
          simp only [pairBitEnc_length]; dsimp only [I] at hy; omega
        have ht1 := polyEnc_tail_le y.1
        have ht2 := polyEnc_tail_le y.2
        have hOutL : (match listEqStepFn y with
            | .inl y' => (pairBitEnc polyEnc polyEnc y').length | .inr b => (boolBitEnc b).length) ≤ 4 * L0 := by
          unfold listEqStepFn
          by_cases h1 : y.1.isEmpty
          · simp only [h1, ↓reduceIte, boolBitEnc, List.length_singleton]; omega
          · simp only [h1, Bool.false_eq_true, ↓reduceIte]
            by_cases h2 : y.2.isEmpty
            · simp only [h2, ↓reduceIte, boolBitEnc, List.length_singleton]; omega
            · simp only [h2, Bool.false_eq_true, ↓reduceIte]
              by_cases h3 : y.1.headD 0 = y.2.headD 0
              · simp only [h3, decide_true, ↓reduceIte]
                change (pairBitEnc polyEnc polyEnc (y.1.tail, y.2.tail)).length ≤ 4 * L0
                simp only [pairBitEnc_length]; dsimp only [I] at hy; omega
              · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte, boolBitEnc, List.length_singleton]; omega
        refine ⟨?_, ?_, ?_⟩
        · have h1 : 2 * tmListEqStep.timeOf y ≤ 400000 * L0 := by dsimp only [I] at hy; linarith only [hc.1, hy]
          cases hs : listEqStepFn y <;> rw [hs] at hOutL <;> linarith only [h1, hInL, hOutL, hL01]
        · have hs1 : tmListEqStep.spaceOf y ≤ 1400 * L0 := by dsimp only [I] at hy; linarith only [hc.2, hy]
          cases hs : listEqStepFn y <;> rw [hs] at hOutL <;>
            exact max_le hs1 (max_le (by linarith only [hInL, hL01]) (by linarith only [hOutL, hL01]))
        · cases h1 : y.1 with
          | nil =>
            simp only [listEqStepFn, h1, List.isEmpty_nil, ↓reduceIte]
            cases y.2 <;> simp
          | cons a as =>
            cases h2 : y.2 with
            | nil => simp [listEqStepFn, h1, h2]
            | cons b bs =>
              by_cases hab : a = b
              · simp only [listEqStepFn, h1, h2, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
                  List.headD_cons, hab, decide_true, List.tail_cons]
                refine ⟨?_, ?_, ?_⟩
                · dsimp only [I] at hy ⊢
                  have ht1' : (polyEnc as).length ≤ (polyEnc y.1).length := by simpa [h1] using ht1
                  have ht2' : (polyEnc bs).length ≤ (polyEnc y.2).length := by simpa [h2] using ht2
                  omega
                · simp
                · dsimp only [Φ]; rw [h1]; simp
              · simp [listEqStepFn, h1, h2, hab]) p le_rfl)

private lemma tmListEq_cost (p : List ℕ × List ℕ) :
    let L := (polyEnc p.1).length + (polyEnc p.2).length + 1
    tmListEq.timeOf p ≤ (p.1.length + 1) * (402000 * L) ∧ tmListEq.spaceOf p ≤ 1500 * L := by
  intro L
  have hIn : (pairBitEnc polyEnc polyEnc p).length ≤ 4 * L := by simp only [pairBitEnc_length, L]; omega
  have hLeq : (polyEnc p.1).length + (polyEnc p.2).length + 1 = L := rfl
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  dsimp only [tmListEq]
  constructor
  · rw [tmLoopBounded_timeOf, hLeq]
    have hpos : 1 ≤ p.1.length + 1 := Nat.succ_pos _
    have h1 : 1000 * L ≤ (p.1.length + 1) * (1000 * L) := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (1000 * L) hpos
    have hdist : (p.1.length + 1) * (402000 * L) = (p.1.length + 1) * (401000 * L) + (p.1.length + 1) * (1000 * L) := by ring
    simp only [boolBitEnc, List.length_singleton]
    linarith only [hIn, h1, hdist, hL1]
  · rw [tmLoopBounded_spaceOf, hLeq]
    simp only [boolBitEnc, List.length_singleton]
    have hm1 : max (pairBitEnc polyEnc polyEnc p).length 1 ≤ 4 * L := max_le hIn (by omega)
    have hm2 : max (1400 * L) (max (pairBitEnc polyEnc polyEnc p).length 1) ≤ 1400 * L := max_le le_rfl (by omega)
    linarith only [hm2, hIn, hL1]

attribute [irreducible] tmListEq

/-! ### Construction of `X^e + a mod (X^r - 1, n)` (`tmPolyXExpPlusC`) -/

private def polyXExpPlusCCoeff (p : ℕ × (ℕ × (ℕ × ℕ))) : ℕ :=
  ((if decide (p.1 = 0) then p.2.2.1 else 0) + (if decide (p.1 = p.2.2.2) then 1 else 0)) % p.2.1

private def polyXExpPlusCList (n r a e : ℕ) : List ℕ :=
  (List.range r).map fun j => polyXExpPlusCCoeff (j, (n, (a, e % r)))

private noncomputable def tmPolyXExpPlusCCoeff :
    TM2Spec (pairBitEnc natEnc nat3Enc) natEnc polyXExpPlusCCoeff :=
  let ea := pairBitEnc natEnc nat3Enc
  let pJ := TM2Spec.fst natEnc nat3Enc
  let pCtx := TM2Spec.snd natEnc nat3Enc
  let pN := TM2Spec.comp pCtx tmProj3_1
  let pA := TM2Spec.comp pCtx tmProj3_2
  let pE := TM2Spec.comp pCtx tmProj3_3
  let mT1 := TM2Spec.cond (TM2Spec.comp pJ tmNatIsZero) pA (TM2Spec.const ea natEnc 0)
  let mT2 := TM2Spec.cond
    (TM2Spec.comp (TM2Spec.pair pJ pE) tmNatEq)
    (TM2Spec.const ea natEnc 1)
    (TM2Spec.const ea natEnc 0)
  let mSum := TM2Spec.comp (TM2Spec.pair mT1 mT2) tmNatAdd
  let m := TM2Spec.comp (TM2Spec.pair mSum pN) tmNatMod
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmPolyXExpPlusCCoeff_cost (p : ℕ × (ℕ × (ℕ × ℕ))) :
    let L := (natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2.1).length + (natEnc p.2.2.2).length + 1
    tmPolyXExpPlusCCoeff.timeOf p ≤ 20000000000 * L ^ 2 ∧ tmPolyXExpPlusCCoeff.spaceOf p ≤ 200000 * L := by
  intro L
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hL2 : L ≤ L ^ 2 := by nlinarith only [hL1]
  have hIn : (pairBitEnc natEnc nat3Enc p).length ≤ 14 * L := by
    simp only [pairBitEnc_length, L]; omega
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hp3 := tmProj3_cost p.2
  have hL3 : (natEnc p.2.1).length + (natEnc p.2.2.1).length + (natEnc p.2.2.2).length + 1 ≤ L := by dsimp only [L]; omega
  have hT1L : (natEnc (if decide (p.1 = 0) then p.2.2.1 else 0)).length ≤ L := by
    split_ifs
    · dsimp only [L]; omega
    · simp only [natEnc_length_zero]; omega
  have hT2L : (natEnc (if decide (p.1 = p.2.2.2) then 1 else 0)).length ≤ 1 := by
    split_ifs
    · rw [h1L]
    · simp only [natEnc_length_zero]; omega
  have hSumL : (natEnc ((if decide (p.1 = 0) then p.2.2.1 else 0) +
      (if decide (p.1 = p.2.2.2) then 1 else 0))).length ≤ 2 * L := by
    have h := natEnc_length_add_le (if decide (p.1 = 0) then p.2.2.1 else 0)
      (if decide (p.1 = p.2.2.2) then 1 else 0)
    omega
  have hOutL : (natEnc (((if decide (p.1 = 0) then p.2.2.1 else 0) +
      (if decide (p.1 = p.2.2.2) then 1 else 0)) % p.2.1)).length ≤ 2 * L :=
    le_trans (natEnc_length_mod_le _ _) hSumL
  dsimp only [tmPolyXExpPlusCCoeff, TM2Spec.weaken]
  constructor
  · have hF : (TM2Spec.fst natEnc nat3Enc).timeOf p ≤ 50 * L := by
      simp only [tm2Spec_fst_timeOf, nat3Enc_length, L]; omega
    have hS : (TM2Spec.snd natEnc nat3Enc).timeOf p ≤ 50 * L := by
      simp only [tm2Spec_snd_timeOf, nat3Enc_length, L]; omega
    have hN : (TM2Spec.comp (TM2Spec.snd natEnc nat3Enc) tmProj3_1).timeOf p ≤ 1000 * L := by
      refine le_trans (comp_t _ tmProj3_1 p hS hp3.1 (l := 26 * L)
        (by simp only [nat3Enc_length]; dsimp only [L] at hIn ⊢; omega)) ?_
      omega
    have hA : (TM2Spec.comp (TM2Spec.snd natEnc nat3Enc) tmProj3_2).timeOf p ≤ 1500 * L := by
      refine le_trans (comp_t _ tmProj3_2 p hS hp3.2.2.1 (l := 26 * L)
        (by simp only [nat3Enc_length]; dsimp only [L] at hIn ⊢; omega)) ?_
      omega
    have hE : (TM2Spec.comp (TM2Spec.snd natEnc nat3Enc) tmProj3_3).timeOf p ≤ 1500 * L := by
      refine le_trans (comp_t _ tmProj3_3 p hS hp3.2.2.2.2.1 (l := 26 * L)
        (by simp only [nat3Enc_length]; dsimp only [L] at hIn ⊢; omega)) ?_
      omega
    have hIsZ : (TM2Spec.comp (TM2Spec.fst natEnc nat3Enc) tmNatIsZero).timeOf p ≤ 1700 * L := by
      have hz : tmNatIsZero.timeOf p.1 ≤ 600 * L := by have h := (tmNatIsZero_cost p.1).1; dsimp only [L] at h ⊢; omega
      refine le_trans (comp_t _ tmNatIsZero p hF hz (l := 18 * L)
        (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L] at hIn ⊢; omega)) ?_
      omega
    have hC0 : (TM2Spec.const (pairBitEnc natEnc nat3Enc) natEnc 0).timeOf p ≤ 50 * L := by
      simp only [tm2Spec_const_timeOf]; omega
    have hC1 : (TM2Spec.const (pairBitEnc natEnc nat3Enc) natEnc 1).timeOf p ≤ 50 * L := by
      simp only [tm2Spec_const_timeOf]; omega
    have hT1 := cond_t _ _ _ p hIsZ (t1 := 1500 * L)
      (by
        split_ifs
        · exact hA
        · exact le_trans hC0 (by omega))
      (l := 18 * L) (by omega)
    have hJE := pair_t _ _ p hF hE (l := 18 * L) (by dsimp only [L] at hIn ⊢; omega)
    have heq_t : tmNatEq.timeOf (p.1, p.2.2.2) ≤ 100 * L := by
      have h := tmNatEq_timeOf_le (p.1, p.2.2.2); dsimp only [L] at h ⊢; omega
    have hEqJE := comp_t _ tmNatEq p hJE heq_t (l := 22 * L)
      (by simp only [pairBitEnc_length, boolBitEnc, List.length_singleton]; dsimp only [L] at hIn ⊢; omega)
    have hT2 := cond_t _ _ _ p hEqJE (t1 := 50 * L)
      (by
        split_ifs
        · exact hC1
        · exact hC0)
      (l := 18 * L)
      (by change (pairBitEnc natEnc nat3Enc p).length + (natEnc (if decide (p.1 = p.2.2.2) then 1 else 0)).length + 1 ≤ 18 * L
          omega)
    have hPT := pair_t _ _ p hT1 hT2 (l := 18 * L)
      (by change (pairBitEnc natEnc nat3Enc p).length + (natEnc (if decide (p.1 = 0) then p.2.2.1 else 0)).length +
            (natEnc (if decide (p.1 = p.2.2.2) then 1 else 0)).length + 1 ≤ 18 * L
          omega)
    have hadd_t : tmNatAdd.timeOf (if decide (p.1 = 0) then p.2.2.1 else 0,
        if decide (p.1 = p.2.2.2) then 1 else 0) ≤ 300 * L := by
      have h := tmNatAdd_timeOf_le (if decide (p.1 = 0) then p.2.2.1 else 0,
        if decide (p.1 = p.2.2.2) then 1 else 0)
      dsimp only at h; omega
    have hSum := comp_t _ tmNatAdd p hPT hadd_t (l := 22 * L)
      (by simp only [pairBitEnc_length]; omega)
    have hPSN := pair_t _ _ p hSum hN (l := 20 * L) (by dsimp only [L] at hIn hSumL ⊢; omega)
    have hmod_t : tmNatMod.timeOf ((if decide (p.1 = 0) then p.2.2.1 else 0) +
        (if decide (p.1 = p.2.2.2) then 1 else 0), p.2.1) ≤ 7000000000 * L ^ 2 := by
      have h := tmNatMod_timeOf_le ((if decide (p.1 = 0) then p.2.2.1 else 0) +
        (if decide (p.1 = p.2.2.2) then 1 else 0), p.2.1)
      have hsum : (natEnc ((if decide (p.1 = 0) then p.2.2.1 else 0) +
          (if decide (p.1 = p.2.2.2) then 1 else 0))).length + (natEnc p.2.1).length + 1 ≤ 3 * L := by
        dsimp only [L] at hSumL ⊢; omega
      have hsq : ((natEnc ((if decide (p.1 = 0) then p.2.2.1 else 0) +
          (if decide (p.1 = p.2.2.2) then 1 else 0))).length + (natEnc p.2.1).length + 1) ^ 2 ≤ 9 * L ^ 2 := by
        nlinarith only [hsum]
      linarith only [h, hsq, hL1, hL2]
    refine le_trans (comp_t _ tmNatMod p hPSN hmod_t (l := 26 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L] at hIn hSumL hOutL ⊢; omega)) ?_
    linarith only [hL1, hL2]
  · have hF : (TM2Spec.fst natEnc nat3Enc).spaceOf p ≤ 30 * L := by
      simp only [tm2Spec_fst_spaceOf, nat3Enc_length, L]; omega
    have hS : (TM2Spec.snd natEnc nat3Enc).spaceOf p ≤ 30 * L := by
      simp only [tm2Spec_snd_spaceOf, nat3Enc_length, L]; omega
    have hN := comp_s_flat _ tmProj3_1 p hS hp3.2.1 (l := 26 * L) (s := 100 * L)
      (by simp only [nat3Enc_length]; dsimp only [L] at hIn ⊢; omega) (by omega) (by omega)
    have hA := comp_s_flat _ tmProj3_2 p hS hp3.2.2.2.1 (l := 26 * L) (s := 120 * L)
      (by simp only [nat3Enc_length]; dsimp only [L] at hIn ⊢; omega) (by omega) (by omega)
    have hE := comp_s_flat _ tmProj3_3 p hS hp3.2.2.2.2.2 (l := 26 * L) (s := 120 * L)
      (by simp only [nat3Enc_length]; dsimp only [L] at hIn ⊢; omega) (by omega) (by omega)
    have hIsZ : (TM2Spec.comp (TM2Spec.fst natEnc nat3Enc) tmNatIsZero).spaceOf p ≤ 120 * L := by
      have hz : tmNatIsZero.spaceOf p.1 ≤ 60 * L := by have h := (tmNatIsZero_cost p.1).2; dsimp only [L] at h ⊢; omega
      exact comp_s_flat _ tmNatIsZero p hF hz (l := 18 * L) (s := 120 * L)
        (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L] at hIn ⊢; omega) (by omega) (by omega)
    have hC0 : (TM2Spec.const (pairBitEnc natEnc nat3Enc) natEnc 0).spaceOf p ≤ 20 * L := by
      simp only [tm2Spec_const_spaceOf, natEnc_length_zero]; omega
    have hC1 : (TM2Spec.const (pairBitEnc natEnc nat3Enc) natEnc 1).spaceOf p ≤ 20 * L := by
      simp only [tm2Spec_const_spaceOf, h1L]; omega
    have hT1 := cond_s_flat _ _ _ p hIsZ (sb := 120 * L)
      (by
        split_ifs
        · exact hA
        · exact le_trans hC0 (by omega))
      (l := 18 * L) (s := 200 * L)
      (by omega) (by omega) (by omega)
    have hJE := pair_s_flat _ _ p hF hE (l := 18 * L) (s := 250 * L) (by dsimp only [L] at hIn ⊢; omega)
      (by omega) (by omega)
    have heq_s : tmNatEq.spaceOf (p.1, p.2.2.2) ≤ 40 * L := by
      have h := tmNatEq_spaceOf_le (p.1, p.2.2.2); dsimp only [L] at h ⊢; omega
    have hEqJE := comp_s_flat _ tmNatEq p hJE heq_s (l := 22 * L) (s := 350 * L)
      (by simp only [pairBitEnc_length, boolBitEnc, List.length_singleton]; dsimp only [L] at hIn ⊢; omega)
      (by omega) (by omega)
    have hT2 := cond_s_flat _ _ _ p hEqJE (sb := 20 * L)
      (by
        split_ifs
        · exact hC1
        · exact hC0)
      (l := 18 * L) (s := 450 * L)
      (by change (pairBitEnc natEnc nat3Enc p).length + (natEnc (if decide (p.1 = p.2.2.2) then 1 else 0)).length + 1 ≤ 18 * L
          omega)
      (by omega) (by omega)
    have hPT := pair_s_flat _ _ p hT1 hT2 (l := 18 * L) (s := 600 * L)
      (by change (pairBitEnc natEnc nat3Enc p).length + (natEnc (if decide (p.1 = 0) then p.2.2.1 else 0)).length +
            (natEnc (if decide (p.1 = p.2.2.2) then 1 else 0)).length + 1 ≤ 18 * L
          omega)
      (by omega) (by omega)
    have hadd_s : tmNatAdd.spaceOf (if decide (p.1 = 0) then p.2.2.1 else 0,
        if decide (p.1 = p.2.2.2) then 1 else 0) ≤ 100 * L := by
      have h := tmNatAdd_spaceOf_le (if decide (p.1 = 0) then p.2.2.1 else 0,
        if decide (p.1 = p.2.2.2) then 1 else 0)
      dsimp only at h; omega
    have hSum := comp_s_flat _ tmNatAdd p hPT hadd_s (l := 22 * L) (s := 700 * L)
      (by simp only [pairBitEnc_length]; omega) (by omega) (by omega)
    have hPSN := pair_s_flat _ _ p hSum hN (l := 20 * L) (s := 900 * L)
      (by dsimp only [L] at hIn hSumL ⊢; omega) (by omega) (by omega)
    have hmod_s : tmNatMod.spaceOf ((if decide (p.1 = 0) then p.2.2.1 else 0) +
        (if decide (p.1 = p.2.2.2) then 1 else 0), p.2.1) ≤ 100000 * L := by
      have h := tmNatMod_spaceOf_le ((if decide (p.1 = 0) then p.2.2.1 else 0) +
        (if decide (p.1 = p.2.2.2) then 1 else 0), p.2.1)
      have hsum : (natEnc ((if decide (p.1 = 0) then p.2.2.1 else 0) +
          (if decide (p.1 = p.2.2.2) then 1 else 0))).length + (natEnc p.2.1).length + 1 ≤ 3 * L := by
        dsimp only [L] at hSumL ⊢; omega
      linarith only [h, hsum, hL1]
    exact comp_s_flat _ tmNatMod p hPSN hmod_s (l := 26 * L) (s := 200000 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L] at hIn hSumL hOutL ⊢; omega)
      (by omega) (by omega)

attribute [irreducible] tmPolyXExpPlusCCoeff

private noncomputable def tmPolyXExpPlusCBuild :
    TM2Spec (pairBitEnc natEnc nat3Enc) polyEnc
      (fun x => (List.range x.1).map (fun j => polyXExpPlusCCoeff (j, x.2))) :=
  tmBuildList tmPolyXExpPlusCCoeff
    (fun x => 20000000000 * ((natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2.1).length + (natEnc x.2.2.2).length + 1) ^ 2)
    (fun x => 200000 * ((natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2.1).length + (natEnc x.2.2.2).length + 1))
    (fun x => (natEnc x.2.2.1).length + 1)
    (fun j r ctx hlt => by
      have hjL : (natEnc j).length ≤ (natEnc r).length := natEnc_length_mono (Nat.le_of_lt hlt)
      have h := (tmPolyXExpPlusCCoeff_cost (j, ctx)).1
      dsimp only at h ⊢
      exact le_trans h (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)))
    (fun j r ctx hlt => by
      have hjL : (natEnc j).length ≤ (natEnc r).length := natEnc_length_mono (Nat.le_of_lt hlt)
      have h := (tmPolyXExpPlusCCoeff_cost (j, ctx)).2
      dsimp only at h ⊢; omega)
    (fun j r ctx _ => by
      unfold polyXExpPlusCCoeff
      have hle : ((if decide (j = 0) then ctx.2.1 else 0) + (if decide (j = ctx.2.2) then 1 else 0)) % ctx.1 ≤ ctx.2.1 + 1 := by
        refine le_trans (Nat.mod_le _ _) ?_
        split_ifs <;> omega
      exact le_trans (natEnc_length_mono hle) (natEnc_length_succ_le _))

private lemma tmPolyXExpPlusCBuild_cost (x : ℕ × (ℕ × (ℕ × ℕ))) :
    let L := (natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2.1).length + (natEnc x.2.2.2).length + 1
    let Lm := (natEnc x.1).length + x.1 * (2 * ((natEnc x.2.2.1).length + 1) + 2) +
      (nat3Enc x.2).length + ((natEnc x.2.2.1).length + 1) + 1
    tmPolyXExpPlusCBuild.timeOf x ≤ (x.1 + 1) * (512 * (20000000000 * L ^ 2) + 3700000 * Lm) ∧
    tmPolyXExpPlusCBuild.spaceOf x ≤ 200000 * L + 3200 * Lm :=
  tmBuildList_cost tmPolyXExpPlusCCoeff _ _ _ _ _ _ x

attribute [irreducible] tmPolyXExpPlusCBuild

private noncomputable def tmPolyXExpPlusC :
    TM2Spec nat4Enc polyEnc (fun x => polyXExpPlusCList x.1.1 x.1.2 x.2.1 x.2.2) :=
  let mMod := TM2Spec.comp (TM2Spec.pair tmProj4_4 tmProj4_2) tmNatMod
  let mIn := TM2Spec.pair tmProj4_2 (TM2Spec.pair tmProj4_1 (TM2Spec.pair tmProj4_3 mMod))
  let m := TM2Spec.comp mIn tmPolyXExpPlusCBuild
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmPolyXExpPlusC_cost (x : (ℕ × ℕ) × (ℕ × ℕ)) :
    let L := (natEnc x.1.1).length + (natEnc x.1.2).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
    tmPolyXExpPlusC.timeOf x ≤ (x.1.2 + 1) ^ 2 * (10 ^ 14 * L ^ 2) ∧
    tmPolyXExpPlusC.spaceOf x ≤ (x.1.2 + 1) * (300000 * L) := by
  intro L
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hL2 : L ≤ L ^ 2 := by nlinarith only [hL1]
  have hp4 := tmProj4_cost x
  have hLeq : (natEnc x.1.1).length + (natEnc x.1.2).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1 = L := rfl
  dsimp only at hp4; rw [hLeq] at hp4
  have hRL0 : 0 ≤ (x.1.2 + 1) * L := Nat.zero_le _
  have hRL20 : 0 ≤ (x.1.2 + 1) * L ^ 2 := Nat.zero_le _
  have hR2L20 : 0 ≤ (x.1.2 + 1) ^ 2 * L ^ 2 := Nat.zero_le _
  have hIn : (nat4Enc x).length ≤ 14 * L := by simp only [nat4Enc_length, L]; omega
  have hModL : (natEnc (x.2.2 % x.1.2)).length ≤ (natEnc x.2.2).length := natEnc_length_mod_le _ _
  have hOutL : (polyEnc (polyXExpPlusCList x.1.1 x.1.2 x.2.1 x.2.2)).length ≤ x.1.2 * (2 * L + 2) := by
    have hmem : ∀ c ∈ polyXExpPlusCList x.1.1 x.1.2 x.2.1 x.2.2, (natEnc c).length ≤ L := by
      intro c hc
      rcases List.mem_map.mp hc with ⟨j, _, rfl⟩
      unfold polyXExpPlusCCoeff
      have hle : ((if decide (j = 0) then x.2.1 else 0) + (if decide (j = x.2.2 % x.1.2) then 1 else 0)) % x.1.1 ≤ x.2.1 + 1 := by
        refine le_trans (Nat.mod_le _ _) ?_; split_ifs <;> omega
      exact le_trans (natEnc_length_mono hle) (le_trans (natEnc_length_succ_le _) (by dsimp only [L]; omega))
    have h1 := polyEnc_length_le hmem
    simpa only [polyXExpPlusCList, List.length_map, List.length_range] using h1
  have hLm_le : (natEnc x.1.2).length + x.1.2 * (2 * ((natEnc x.2.1).length + 1) + 2) +
      (nat3Enc (x.1.1, (x.2.1, x.2.2 % x.1.2))).length + ((natEnc x.2.1).length + 1) + 1 ≤
      16 * ((x.1.2 + 1) * L) := by
    have h0 : (natEnc x.1.2).length + ((natEnc x.2.1).length + 1) + 1 ≤ 3 * L := by dsimp only [L]; omega
    have h3 : (nat3Enc (x.1.1, (x.2.1, x.2.2 % x.1.2))).length ≤ 10 * L := by
      simp only [nat3Enc_length]; dsimp only [L] at hModL ⊢; omega
    have hm : x.1.2 * (2 * ((natEnc x.2.1).length + 1) + 2) ≤ x.1.2 * (4 * L) :=
      Nat.mul_le_mul_left _ (by dsimp only [L]; omega)
    have hdist : 16 * ((x.1.2 + 1) * L) = 16 * (x.1.2 * L) + 16 * L := by ring
    have h4 : x.1.2 * (4 * L) = 4 * (x.1.2 * L) := by ring
    have hnn : 0 ≤ x.1.2 * L := Nat.zero_le _
    linarith only [h0, h3, hm, hdist, h4, hnn]
  have hOutL' : (polyEnc ((List.range x.1.2).map fun j => polyXExpPlusCCoeff (j, (x.1.1, (x.2.1, x.2.2 % x.1.2))))).length ≤
      4 * ((x.1.2 + 1) * L) := by
    have h1 : x.1.2 * (2 * L + 2) ≤ x.1.2 * (4 * L) := Nat.mul_le_mul_left _ (by omega)
    have h2 : x.1.2 * (4 * L) ≤ (x.1.2 + 1) * (4 * L) := Nat.mul_le_mul_right _ (Nat.le_succ _)
    have h3 : (x.1.2 + 1) * (4 * L) = 4 * ((x.1.2 + 1) * L) := by ring
    exact le_trans hOutL (by linarith only [h1, h2, h3])
  have hposR : 1 ≤ x.1.2 + 1 := Nat.succ_pos _
  have hRleSq : x.1.2 + 1 ≤ (x.1.2 + 1) ^ 2 := by nlinarith only [hposR]
  have hLleRL : L ≤ (x.1.2 + 1) * L := by
    have := Nat.mul_le_mul_right L hposR; rwa [Nat.one_mul] at this
  have hCompLen : (nat4Enc x).length + (pairBitEnc natEnc nat3Enc (x.1.2, (x.1.1, (x.2.1, x.2.2 % x.1.2)))).length +
      (polyEnc ((List.range x.1.2).map fun j => polyXExpPlusCCoeff (j, (x.1.1, (x.2.1, x.2.2 % x.1.2))))).length + 1 ≤
      36 * ((x.1.2 + 1) * L) := by
    have h1 : (nat4Enc x).length + (pairBitEnc natEnc nat3Enc (x.1.2, (x.1.1, (x.2.1, x.2.2 % x.1.2)))).length + 1 ≤ 30 * L := by
      simp only [pairBitEnc_length]; dsimp only [L] at hIn hModL ⊢; omega
    linarith only [h1, hOutL', hLleRL]
  dsimp only [tmPolyXExpPlusC, TM2Spec.weaken]
  constructor
  · have hp42 := pair_t tmProj4_4 tmProj4_2 x hp4.2.2.2.2.2.2.1 hp4.2.2.1 (l := 18 * L) (by dsimp only [L] at hIn ⊢; omega)
    have hmod_t : tmNatMod.timeOf (x.2.2, x.1.2) ≤ 10 ^ 9 * L ^ 2 := by
      have h := tmNatMod_timeOf_le (x.2.2, x.1.2)
      have hle : (natEnc x.2.2).length + (natEnc x.1.2).length + 1 ≤ L := by dsimp only [L]; omega
      have hsq : ((natEnc x.2.2).length + (natEnc x.1.2).length + 1) ^ 2 ≤ L ^ 2 := by nlinarith only [hle]
      linarith only [h, hsq, hL1, hL2]
    have hMod := comp_t _ tmNatMod x hp42 hmod_t (l := 22 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L] at hIn hModL ⊢; omega)
    have hp3M := pair_t tmProj4_3 _ x hp4.2.2.2.2.1 hMod (l := 20 * L) (by dsimp only [L] at hIn hModL ⊢; omega)
    have hp13 := pair_t tmProj4_1 _ x hp4.1 hp3M (l := 24 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L] at hIn hModL ⊢; omega)
    have hInT := pair_t tmProj4_2 _ x hp4.2.2.1 hp13 (l := 30 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L] at hIn hModL ⊢; omega)
    have hBuild : tmPolyXExpPlusCBuild.timeOf (x.1.2, (x.1.1, (x.2.1, x.2.2 % x.1.2))) ≤
        (x.1.2 + 1) ^ 2 * (20000000000000 * L ^ 2) := by
      have h := (tmPolyXExpPlusCBuild_cost (x.1.2, (x.1.1, (x.2.1, x.2.2 % x.1.2)))).1
      dsimp only at h
      have hLle : (natEnc x.1.2).length + (natEnc x.1.1).length + (natEnc x.2.1).length + (natEnc (x.2.2 % x.1.2)).length + 1 ≤ L := by
        dsimp only [L] at hModL ⊢; omega
      have hLsq : ((natEnc x.1.2).length + (natEnc x.1.1).length + (natEnc x.2.1).length + (natEnc (x.2.2 % x.1.2)).length + 1) ^ 2 ≤ L ^ 2 := by
        nlinarith only [hLle]
      have hLm2 : 3700000 * ((natEnc x.1.2).length + x.1.2 * (2 * ((natEnc x.2.1).length + 1) + 2) +
          (nat3Enc (x.1.1, (x.2.1, x.2.2 % x.1.2))).length + ((natEnc x.2.1).length + 1) + 1) ≤
          60000000 * ((x.1.2 + 1) * L ^ 2) := by
        have h1 : 3700000 * ((natEnc x.1.2).length + x.1.2 * (2 * ((natEnc x.2.1).length + 1) + 2) +
            (nat3Enc (x.1.1, (x.2.1, x.2.2 % x.1.2))).length + ((natEnc x.2.1).length + 1) + 1) ≤
            60000000 * ((x.1.2 + 1) * L) := by linarith only [hLm_le, hRL0]
        have h2 : (x.1.2 + 1) * L ≤ (x.1.2 + 1) * L ^ 2 := Nat.mul_le_mul_left _ hL2
        linarith only [h1, h2]
      have hinner : 512 * (20000000000 * ((natEnc x.1.2).length + (natEnc x.1.1).length + (natEnc x.2.1).length +
            (natEnc (x.2.2 % x.1.2)).length + 1) ^ 2) +
          3700000 * ((natEnc x.1.2).length + x.1.2 * (2 * ((natEnc x.2.1).length + 1) + 2) +
            (nat3Enc (x.1.1, (x.2.1, x.2.2 % x.1.2))).length + ((natEnc x.2.1).length + 1) + 1) ≤
          (x.1.2 + 1) * (20000000000000 * L ^ 2) := by
        have hR1 : L ^ 2 ≤ (x.1.2 + 1) * L ^ 2 := by
          have := Nat.mul_le_mul_right (L ^ 2) hposR; rwa [Nat.one_mul] at this
        have hdist : (x.1.2 + 1) * (20000000000000 * L ^ 2) = 20000000000000 * ((x.1.2 + 1) * L ^ 2) := by ring
        linarith only [hLsq, hLm2, hR1, hdist, hRL20]
      have hprod := Nat.mul_le_mul_left (x.1.2 + 1) hinner
      have hsq : (x.1.2 + 1) * ((x.1.2 + 1) * (20000000000000 * L ^ 2)) =
          (x.1.2 + 1) ^ 2 * (20000000000000 * L ^ 2) := by ring
      exact le_trans h (le_trans hprod (le_of_eq hsq))
    refine le_trans (comp_t _ tmPolyXExpPlusCBuild x hInT hBuild (l := 36 * ((x.1.2 + 1) * L)) hCompLen) ?_
    have hLsq1 : L ^ 2 ≤ (x.1.2 + 1) ^ 2 * L ^ 2 := by
      have := Nat.mul_le_mul_right (L ^ 2) (by nlinarith only [hposR] : 1 ≤ (x.1.2 + 1) ^ 2)
      rwa [Nat.one_mul] at this
    have hRLsq : (x.1.2 + 1) * L ≤ (x.1.2 + 1) ^ 2 * L ^ 2 := Nat.mul_le_mul hRleSq hL2
    have hdist1 : (x.1.2 + 1) ^ 2 * (10 ^ 14 * L ^ 2) = 100000000000000 * ((x.1.2 + 1) ^ 2 * L ^ 2) := by ring
    have hdist2 : (x.1.2 + 1) ^ 2 * (20000000000000 * L ^ 2) = 20000000000000 * ((x.1.2 + 1) ^ 2 * L ^ 2) := by ring
    linarith only [hL1, hL2, hLsq1, hRLsq, hdist1, hdist2, hR2L20]
  · have hp42 := pair_s_flat tmProj4_4 tmProj4_2 x hp4.2.2.2.2.2.2.2 hp4.2.2.2.1 (l := 18 * L) (s := 300 * L)
      (by dsimp only [L] at hIn ⊢; omega) (by omega) (by omega)
    have hmod_s : tmNatMod.spaceOf (x.2.2, x.1.2) ≤ 60000 * L := by
      have h := tmNatMod_spaceOf_le (x.2.2, x.1.2); dsimp only [L] at h ⊢; omega
    have hMod := comp_s_flat _ tmNatMod x hp42 hmod_s (l := 22 * L) (s := 61000 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L] at hIn hModL ⊢; omega) (by omega) (by omega)
    have hp3M := pair_s_flat tmProj4_3 _ x hp4.2.2.2.2.2.1 hMod (l := 20 * L) (s := 62000 * L)
      (by dsimp only [L] at hIn hModL ⊢; omega) (by omega) (by omega)
    have hp13 := pair_s_flat tmProj4_1 _ x hp4.2.1 hp3M (l := 24 * L) (s := 63000 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L] at hIn hModL ⊢; omega) (by omega) (by omega)
    have hInS := pair_s_flat tmProj4_2 _ x hp4.2.2.2.1 hp13 (l := 30 * L) (s := 65000 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L] at hIn hModL ⊢; omega) (by omega) (by omega)
    have hBuild : tmPolyXExpPlusCBuild.spaceOf (x.1.2, (x.1.1, (x.2.1, x.2.2 % x.1.2))) ≤
        260000 * ((x.1.2 + 1) * L) := by
      have h := (tmPolyXExpPlusCBuild_cost (x.1.2, (x.1.1, (x.2.1, x.2.2 % x.1.2)))).2
      dsimp only at h
      have hLle : (natEnc x.1.2).length + (natEnc x.1.1).length + (natEnc x.2.1).length + (natEnc (x.2.2 % x.1.2)).length + 1 ≤ L := by
        dsimp only [L] at hModL ⊢; omega
      linarith only [h, hLle, hLm_le, hLleRL]
    have hdist : (x.1.2 + 1) * (300000 * L) = 300000 * ((x.1.2 + 1) * L) := by ring
    exact comp_s_flat _ tmPolyXExpPlusCBuild x hInS hBuild (l := 36 * ((x.1.2 + 1) * L))
      (s := (x.1.2 + 1) * (300000 * L)) hCompLen
      (by linarith only [hLleRL, hdist, hRL0]) (by linarith only [hdist, hRL0])

attribute [irreducible] tmPolyXExpPlusC

/-! ### Cyclic Polynomial Multiplication `tmPolyMulModCyclic` -/

private def polyMulIdx (k r i : ℕ) : ℕ :=
  if decide (i ≤ k) then k - i else (k + r) - i

private noncomputable def tmPolyMulIdx :
    TM2Spec nat3Enc natEnc (fun x => polyMulIdx x.1 x.2.1 x.2.2) :=
  let mCond := TM2Spec.comp (TM2Spec.pair tmProj3_3 tmProj3_1) tmNatLe
  let mThen := TM2Spec.comp (TM2Spec.pair tmProj3_1 tmProj3_3) tmNatSub
  let mAdd := TM2Spec.comp (TM2Spec.pair tmProj3_1 tmProj3_2) tmNatAdd
  let mElse := TM2Spec.comp (TM2Spec.pair mAdd tmProj3_3) tmNatSub
  let m := TM2Spec.cond mCond mThen mElse
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmPolyMulIdx_cost (x : ℕ × (ℕ × ℕ)) :
    let L := (natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
    tmPolyMulIdx.timeOf x ≤ 30000 * L ∧ tmPolyMulIdx.spaceOf x ≤ 1000 * L := by
  intro L
  have hp3 := tmProj3_cost x
  have hIn : (nat3Enc x).length ≤ 10 * L := by simp only [nat3Enc_length, L]; omega
  have hSub1L := natEnc_length_sub_le x.1 x.2.2
  have hAddL := natEnc_length_add_le x.1 x.2.1
  have hSub2L := natEnc_length_sub_le (x.1 + x.2.1) x.2.2
  have hOutL : (natEnc (polyMulIdx x.1 x.2.1 x.2.2)).length ≤ 2 * L := by
    unfold polyMulIdx; split_ifs <;> dsimp only [L] at hSub1L hAddL hSub2L ⊢ <;> omega
  dsimp only [tmPolyMulIdx, TM2Spec.weaken]
  constructor
  · have hp31 := pair_t tmProj3_3 tmProj3_1 x hp3.2.2.2.2.1 hp3.1 (l := 12 * L) (by dsimp only [L] at hIn ⊢; omega)
    have hle_t : tmNatLe.timeOf (x.2.2, x.1) ≤ 60 * L := by have h := tmNatLe_timeOf_le (x.2.2, x.1); dsimp only [L] at h ⊢; omega
    have hCond := comp_t _ tmNatLe x hp31 hle_t (l := 14 * L)
      (by simp only [pairBitEnc_length, boolBitEnc, List.length_singleton]; dsimp only [L] at hIn ⊢; omega)
    have hp13 := pair_t tmProj3_1 tmProj3_3 x hp3.1 hp3.2.2.2.2.1 (l := 12 * L) (by dsimp only [L] at hIn ⊢; omega)
    have hsub1_t : tmNatSub.timeOf (x.1, x.2.2) ≤ 60 * L := by have h := tmNatSub_timeOf_le (x.1, x.2.2); dsimp only [L] at h ⊢; omega
    have hThen := comp_t _ tmNatSub x hp13 hsub1_t (l := 16 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L] at hIn hSub1L ⊢; omega)
    have hp12 := pair_t tmProj3_1 tmProj3_2 x hp3.1 hp3.2.2.1 (l := 12 * L) (by dsimp only [L] at hIn ⊢; omega)
    have hadd_t : tmNatAdd.timeOf (x.1, x.2.1) ≤ 60 * L := by have h := tmNatAdd_timeOf_le (x.1, x.2.1); dsimp only [L] at h ⊢; omega
    have hAdd := comp_t _ tmNatAdd x hp12 hadd_t (l := 16 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L] at hIn hAddL ⊢; omega)
    have hpA3 := pair_t _ tmProj3_3 x hAdd hp3.2.2.2.2.1 (l := 14 * L) (by dsimp only [L] at hIn hAddL ⊢; omega)
    have hsub2_t : tmNatSub.timeOf (x.1 + x.2.1, x.2.2) ≤ 100 * L := by
      have h := tmNatSub_timeOf_le (x.1 + x.2.1, x.2.2); dsimp only [L] at h hAddL ⊢; omega
    have hElse := comp_t _ tmNatSub x hpA3 hsub2_t (l := 18 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L] at hIn hAddL hSub2L ⊢; omega)
    refine le_trans (cond_t _ _ _ x hCond (t1 := 12000 * L)
      (by
        split_ifs
        · exact le_trans hThen (by omega)
        · exact le_trans hElse (by omega))
      (l := 14 * L)
      (by change (nat3Enc x).length + (natEnc (polyMulIdx x.1 x.2.1 x.2.2)).length + 1 ≤ 14 * L; omega)) ?_
    omega
  · have hp31 := pair_s_flat tmProj3_3 tmProj3_1 x hp3.2.2.2.2.2 hp3.2.1 (l := 12 * L) (s := 150 * L)
      (by dsimp only [L] at hIn ⊢; omega) (by omega) (by omega)
    have hle_s : tmNatLe.spaceOf (x.2.2, x.1) ≤ 40 * L := by have h := tmNatLe_spaceOf_le (x.2.2, x.1); dsimp only [L] at h ⊢; omega
    have hCond := comp_s_flat _ tmNatLe x hp31 hle_s (l := 14 * L) (s := 200 * L)
      (by simp only [pairBitEnc_length, boolBitEnc, List.length_singleton]; dsimp only [L] at hIn ⊢; omega)
      (by omega) (by omega)
    have hp13 := pair_s_flat tmProj3_1 tmProj3_3 x hp3.2.1 hp3.2.2.2.2.2 (l := 12 * L) (s := 150 * L)
      (by dsimp only [L] at hIn ⊢; omega) (by omega) (by omega)
    have hsub1_s : tmNatSub.spaceOf (x.1, x.2.2) ≤ 40 * L := by have h := tmNatSub_spaceOf_le (x.1, x.2.2); dsimp only [L] at h ⊢; omega
    have hThen := comp_s_flat _ tmNatSub x hp13 hsub1_s (l := 16 * L) (s := 200 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L] at hIn hSub1L ⊢; omega) (by omega) (by omega)
    have hp12 := pair_s_flat tmProj3_1 tmProj3_2 x hp3.2.1 hp3.2.2.2.1 (l := 12 * L) (s := 150 * L)
      (by dsimp only [L] at hIn ⊢; omega) (by omega) (by omega)
    have hadd_s : tmNatAdd.spaceOf (x.1, x.2.1) ≤ 40 * L := by have h := tmNatAdd_spaceOf_le (x.1, x.2.1); dsimp only [L] at h ⊢; omega
    have hAdd := comp_s_flat _ tmNatAdd x hp12 hadd_s (l := 16 * L) (s := 200 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L] at hIn hAddL ⊢; omega) (by omega) (by omega)
    have hpA3 := pair_s_flat _ tmProj3_3 x hAdd hp3.2.2.2.2.2 (l := 14 * L) (s := 300 * L)
      (by dsimp only [L] at hIn hAddL ⊢; omega) (by omega) (by omega)
    have hsub2_s : tmNatSub.spaceOf (x.1 + x.2.1, x.2.2) ≤ 60 * L := by
      have h := tmNatSub_spaceOf_le (x.1 + x.2.1, x.2.2); dsimp only [L] at h hAddL ⊢; omega
    have hElse := comp_s_flat _ tmNatSub x hpA3 hsub2_s (l := 18 * L) (s := 400 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L] at hIn hAddL hSub2L ⊢; omega) (by omega) (by omega)
    exact cond_s_flat _ _ _ x hCond (sb := 400 * L)
      (by
        split_ifs
        · exact le_trans hThen (by omega)
        · exact hElse)
      (l := 14 * L) (s := 1000 * L)
      (by change (nat3Enc x).length + (natEnc (polyMulIdx x.1 x.2.1 x.2.2)).length + 1 ≤ 14 * L; omega)
      (by omega) (by omega)

attribute [irreducible] tmPolyMulIdx

private abbrev PolyMulCtx := (ℕ × (ℕ × ℕ)) × (List ℕ × List ℕ)
private abbrev polyMulCtxEnc : PolyMulCtx → List Bool :=
  pairBitEnc nat3Enc (pairBitEnc polyEnc polyEnc)

private def polyMulTerm (x : ℕ × PolyMulCtx) : ℕ :=
  let i := x.1
  let k := x.2.1.1
  let n := x.2.1.2.1
  let r := x.2.1.2.2
  let p := x.2.2.1
  let q := x.2.2.2
  (p.getD i 0 * q.getD (polyMulIdx k r i) 0) % n

private noncomputable def tmPolyMulTerm (M : MulSpec) :
    TM2Spec (pairBitEnc natEnc polyMulCtxEnc) natEnc polyMulTerm :=
  let pI := TM2Spec.fst natEnc polyMulCtxEnc
  let pCtx := TM2Spec.snd natEnc polyMulCtxEnc
  let pKNR := TM2Spec.comp pCtx (TM2Spec.fst nat3Enc (pairBitEnc polyEnc polyEnc))
  let pPQ := TM2Spec.comp pCtx (TM2Spec.snd nat3Enc (pairBitEnc polyEnc polyEnc))
  let pK := TM2Spec.comp pKNR tmProj3_1
  let pN := TM2Spec.comp pKNR tmProj3_2
  let pR := TM2Spec.comp pKNR tmProj3_3
  let pP := TM2Spec.comp pPQ (TM2Spec.fst polyEnc polyEnc)
  let pQ := TM2Spec.comp pPQ (TM2Spec.snd polyEnc polyEnc)
  let mA := TM2Spec.comp (TM2Spec.pair pP pI) tmListGetD
  let mJ := TM2Spec.comp (TM2Spec.pair pK (TM2Spec.pair pR pI)) tmPolyMulIdx
  let mB := TM2Spec.comp (TM2Spec.pair pQ mJ) tmListGetD
  let m := TM2Spec.comp (TM2Spec.pair mA (TM2Spec.pair mB pN)) (tmNatMulMod M)
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmPolyMulTerm_cost (M : MulSpec) (x : ℕ × PolyMulCtx) :
    let L := (natEnc x.1).length + (natEnc x.2.1.1).length + (natEnc x.2.1.2.1).length +
      (natEnc x.2.1.2.2).length + (polyEnc x.2.2.1).length + (polyEnc x.2.2.2).length + 1
    let W := maxNatEncLen x.2.2.1 + maxNatEncLen x.2.2.2
    let M2 := mulTimeBound M W
    (tmPolyMulTerm M).timeOf x ≤ 64 * M2 + 10 ^ 11 * L ^ 2 ∧
    (tmPolyMulTerm M).spaceOf x ≤ mulSpace M W + 200000 * L := by
  intro L W M2
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hL2 : L ≤ L ^ 2 := by nlinarith only [hL1]
  have hKNR : (nat3Enc x.2.1).length ≤ 10 * L := by simp only [nat3Enc_length, L]; omega
  have hPQ : (pairBitEnc polyEnc polyEnc x.2.2).length ≤ 4 * L := by simp only [pairBitEnc_length, L]; omega
  have hCtx : (polyMulCtxEnc x.2).length ≤ 26 * L := by
    dsimp only [polyMulCtxEnc]; simp only [pairBitEnc_length]; omega
  have hIn : (pairBitEnc natEnc polyMulCtxEnc x).length ≤ 30 * L := by
    simp only [pairBitEnc_length]; dsimp only [L] at hCtx ⊢; omega
  let a := x.2.2.1.getD x.1 0
  let j := polyMulIdx x.2.1.1 x.2.1.2.2 x.1
  let b := x.2.2.2.getD j 0
  have haW : (natEnc a).length ≤ maxNatEncLen x.2.2.1 := natEnc_getD_le_maxNatEncLen _ _
  have hbW : (natEnc b).length ≤ maxNatEncLen x.2.2.2 := natEnc_getD_le_maxNatEncLen _ _
  have haL : (natEnc a).length ≤ L := le_trans (le_trans haW (maxNatEncLen_le_polyEnc _)) (by dsimp only [L]; omega)
  have hbL : (natEnc b).length ≤ L := le_trans (le_trans hbW (maxNatEncLen_le_polyEnc _)) (by dsimp only [L]; omega)
  have hjL : (natEnc j).length ≤ 2 * L := by
    dsimp only [j]; unfold polyMulIdx
    have h1 := natEnc_length_sub_le x.2.1.1 x.1
    have h2 := natEnc_length_add_le x.2.1.1 x.2.1.2.2
    have h3 := natEnc_length_sub_le (x.2.1.1 + x.2.1.2.2) x.1
    split_ifs <;> dsimp only [L] at h1 h2 h3 ⊢ <;> omega
  have hOutL : (natEnc ((a * b) % x.2.1.2.1)).length ≤ 2 * L := by
    have h1 := natEnc_length_mod_le (a * b) x.2.1.2.1
    have h2 := natEnc_length_mul_le a b
    omega
  have hmt : M.time ((natEnc a).length + (natEnc b).length) ≤ M2 :=
    le_mulTimeBound M (by dsimp only [W]; omega)
  have hp3 := tmProj3_cost x.2.1
  have hL3 : (natEnc x.2.1.1).length + (natEnc x.2.1.2.1).length + (natEnc x.2.1.2.2).length + 1 ≤ L := by
    dsimp only [L]; omega
  have hpLen : x.2.2.1.length ≤ L := le_trans (list_length_le_polyEnc_length _) (by dsimp only [L]; omega)
  have hqLen : x.2.2.2.length ≤ L := le_trans (list_length_le_polyEnc_length _) (by dsimp only [L]; omega)
  dsimp only [tmPolyMulTerm, TM2Spec.weaken]
  constructor
  · have hI : (TM2Spec.fst natEnc polyMulCtxEnc).timeOf x ≤ 160 * L := by
      simp only [tm2Spec_fst_timeOf]; omega
    have hC : (TM2Spec.snd natEnc polyMulCtxEnc).timeOf x ≤ 160 * L := by
      simp only [tm2Spec_snd_timeOf]; omega
    have hKNR_t : (TM2Spec.comp (TM2Spec.snd natEnc polyMulCtxEnc)
        (TM2Spec.fst nat3Enc (pairBitEnc polyEnc polyEnc))).timeOf x ≤ 2000 * L := by
      have hf : (TM2Spec.fst nat3Enc (pairBitEnc polyEnc polyEnc)).timeOf x.2 ≤ 120 * L := by
        simp only [tm2Spec_fst_timeOf]; omega
      refine le_trans (comp_t _ _ x hC hf (l := 70 * L) (by omega)) ?_; omega
    have hPQ_t : (TM2Spec.comp (TM2Spec.snd natEnc polyMulCtxEnc)
        (TM2Spec.snd nat3Enc (pairBitEnc polyEnc polyEnc))).timeOf x ≤ 2000 * L := by
      have hs : (TM2Spec.snd nat3Enc (pairBitEnc polyEnc polyEnc)).timeOf x.2 ≤ 120 * L := by
        simp only [tm2Spec_snd_timeOf]; omega
      refine le_trans (comp_t _ _ x hC hs (l := 65 * L) (by omega)) ?_; omega
    have hK := le_trans (comp_t _ tmProj3_1 x hKNR_t hp3.1 (l := 44 * L) (by dsimp only [L] at hIn hKNR ⊢; omega)) (by omega : _ ≤ 5000 * L)
    have hN := le_trans (comp_t _ tmProj3_2 x hKNR_t hp3.2.2.1 (l := 44 * L) (by dsimp only [L] at hIn hKNR ⊢; omega)) (by omega : _ ≤ 6000 * L)
    have hR := le_trans (comp_t _ tmProj3_3 x hKNR_t hp3.2.2.2.2.1 (l := 44 * L) (by dsimp only [L] at hIn hKNR ⊢; omega)) (by omega : _ ≤ 6000 * L)
    have hP := le_trans (comp_t _ (TM2Spec.fst polyEnc polyEnc) x hPQ_t
      (by simp only [tm2Spec_fst_timeOf]; omega : (TM2Spec.fst polyEnc polyEnc).timeOf x.2.2 ≤ 20 * L)
      (l := 38 * L) (by dsimp only [L] at hIn hPQ ⊢; omega)) (by omega : _ ≤ 5000 * L)
    have hQ := le_trans (comp_t _ (TM2Spec.snd polyEnc polyEnc) x hPQ_t
      (by simp only [tm2Spec_snd_timeOf]; omega : (TM2Spec.snd polyEnc polyEnc).timeOf x.2.2 ≤ 20 * L)
      (l := 38 * L) (by dsimp only [L] at hIn hPQ ⊢; omega)) (by omega : _ ≤ 5000 * L)
    have hPI := pair_t _ _ x hP hI (l := 34 * L) (by dsimp only [L] at hIn ⊢; omega)
    have hgetA : tmListGetD.timeOf (x.2.2.1, x.1) ≤ 3 * 10 ^ 5 * L ^ 2 := by
      have h := (tmListGetD_cost (x.2.2.1, x.1)).1
      have h1 : (polyEnc x.2.2.1).length + (natEnc x.1).length + 1 ≤ L := by dsimp only [L]; omega
      have h2 : (x.2.2.1.length + 1) * (112000 * ((polyEnc x.2.2.1).length + (natEnc x.1).length + 1)) ≤
          (L + 1) * (112000 * L) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ h1)
      have h3 : (L + 1) * (112000 * L) ≤ 3 * 10 ^ 5 * L ^ 2 := by nlinarith only [hL1, hL2]
      exact le_trans h (le_trans h2 h3)
    have hA := comp_t _ tmListGetD x hPI hgetA (l := 38 * L)
      (by simp only [pairBitEnc_length]; dsimp only [a] at haL; dsimp only [L] at hIn haL ⊢; omega)
    have hRI := pair_t _ _ x hR hI (l := 34 * L) (by dsimp only [L] at hIn ⊢; omega)
    have hKRI := pair_t _ _ x hK hRI (l := 38 * L) (by simp only [pairBitEnc_length]; dsimp only [L] at hIn ⊢; omega)
    have hidx_t : tmPolyMulIdx.timeOf (x.2.1.1, (x.2.1.2.2, x.1)) ≤ 30000 * L := by
      have h := (tmPolyMulIdx_cost (x.2.1.1, (x.2.1.2.2, x.1))).1
      have hle : (natEnc x.2.1.1).length + (natEnc x.2.1.2.2).length + (natEnc x.1).length + 1 ≤ L := by dsimp only [L]; omega
      linarith only [h, hle]
    have hJ := comp_t _ tmPolyMulIdx x hKRI hidx_t (l := 44 * L)
      (by simp only [pairBitEnc_length]; dsimp only [j] at hjL; dsimp only [L] at hIn hjL ⊢; omega)
    have hQJ := pair_t _ _ x hQ hJ (l := 36 * L) (by dsimp only [j] at hjL; dsimp only [L] at hIn hjL ⊢; omega)
    have hgetB : tmListGetD.timeOf (x.2.2.2, j) ≤ 8 * 10 ^ 5 * L ^ 2 := by
      have h := (tmListGetD_cost (x.2.2.2, j)).1
      have h1 : (polyEnc x.2.2.2).length + (natEnc j).length + 1 ≤ 3 * L := by dsimp only [L] at hjL ⊢; omega
      have h2 : (x.2.2.2.length + 1) * (112000 * ((polyEnc x.2.2.2).length + (natEnc j).length + 1)) ≤
          (L + 1) * (112000 * (3 * L)) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ h1)
      have h3 : (L + 1) * (112000 * (3 * L)) ≤ 8 * 10 ^ 5 * L ^ 2 := by nlinarith only [hL1, hL2]
      exact le_trans h (le_trans h2 h3)
    have hB := comp_t _ tmListGetD x hQJ hgetB (l := 44 * L)
      (by simp only [pairBitEnc_length]; dsimp only [j, b] at hjL hbL; dsimp only [L] at hIn hjL hbL ⊢; omega)
    have hBN := pair_t _ _ x hB hN (l := 36 * L) (by dsimp only [b, j] at hbL; dsimp only [L] at hIn hbL ⊢; omega)
    have hABN := pair_t _ _ x hA hBN (l := 40 * L)
      (by simp only [pairBitEnc_length]; dsimp only [a, b, j] at haL hbL; dsimp only [L] at hIn haL hbL ⊢; omega)
    have hmm_t : (tmNatMulMod M).timeOf (a, (b, x.2.1.2.1)) ≤ 16 * M2 + 10 ^ 10 * L ^ 2 := by
      have h := tmNatMulMod_timeOf_le M (a, (b, x.2.1.2.1))
      have hsum : (natEnc a).length + (natEnc b).length + (natEnc x.2.1.2.1).length + 1 ≤ 3 * L := by
        dsimp only [L] at haL hbL ⊢; omega
      have hsq : ((natEnc a).length + (natEnc b).length + (natEnc x.2.1.2.1).length + 1) ^ 2 ≤ 9 * L ^ 2 := by
        nlinarith only [hsum]
      linarith only [h, hmt, hsq, hL1, hL2]
    refine le_trans (comp_t _ (tmNatMulMod M) x hABN hmm_t (l := 44 * L)
      (by simp only [pairBitEnc_length]; dsimp only [a, b, j] at haL hbL hOutL; dsimp only [L] at hIn haL hbL hOutL ⊢; omega)) ?_
    have hnn : 0 ≤ M2 := Nat.zero_le _
    linarith only [hnn, hL1, hL2]
  · have hms0 : 0 ≤ mulSpace M W := Nat.zero_le _
    have hI : (TM2Spec.fst natEnc polyMulCtxEnc).spaceOf x ≤ 100 * L := by simp only [tm2Spec_fst_spaceOf]; omega
    have hC : (TM2Spec.snd natEnc polyMulCtxEnc).spaceOf x ≤ 100 * L := by simp only [tm2Spec_snd_spaceOf]; omega
    have hKNR_s : (TM2Spec.comp (TM2Spec.snd natEnc polyMulCtxEnc)
        (TM2Spec.fst nat3Enc (pairBitEnc polyEnc polyEnc))).spaceOf x ≤ 260 * L := by
      have hf : (TM2Spec.fst nat3Enc (pairBitEnc polyEnc polyEnc)).spaceOf x.2 ≤ 85 * L := by
        simp only [tm2Spec_fst_spaceOf]; omega
      exact comp_s_flat _ _ x hC hf (l := 70 * L) (s := 260 * L) (by omega) (by omega) (by omega)
    have hPQ_s : (TM2Spec.comp (TM2Spec.snd natEnc polyMulCtxEnc)
        (TM2Spec.snd nat3Enc (pairBitEnc polyEnc polyEnc))).spaceOf x ≤ 260 * L := by
      have hs : (TM2Spec.snd nat3Enc (pairBitEnc polyEnc polyEnc)).spaceOf x.2 ≤ 85 * L := by
        simp only [tm2Spec_snd_spaceOf]; omega
      exact comp_s_flat _ _ x hC hs (l := 65 * L) (s := 260 * L) (by omega) (by omega) (by omega)
    have hK := comp_s_flat _ tmProj3_1 x hKNR_s hp3.2.1 (l := 42 * L) (s := 400 * L)
      (by dsimp only [L] at hIn hKNR ⊢; omega) (by omega) (by omega)
    have hN := comp_s_flat _ tmProj3_2 x hKNR_s hp3.2.2.2.1 (l := 42 * L) (s := 400 * L)
      (by dsimp only [L] at hIn hKNR ⊢; omega) (by omega) (by omega)
    have hR := comp_s_flat _ tmProj3_3 x hKNR_s hp3.2.2.2.2.2 (l := 42 * L) (s := 400 * L)
      (by dsimp only [L] at hIn hKNR ⊢; omega) (by omega) (by omega)
    have hP := comp_s_flat _ (TM2Spec.fst polyEnc polyEnc) x hPQ_s
      (by simp only [tm2Spec_fst_spaceOf]; omega : (TM2Spec.fst polyEnc polyEnc).spaceOf x.2.2 ≤ 15 * L)
      (l := 36 * L) (s := 400 * L) (by dsimp only [L] at hIn hPQ ⊢; omega) (by omega) (by omega)
    have hQ := comp_s_flat _ (TM2Spec.snd polyEnc polyEnc) x hPQ_s
      (by simp only [tm2Spec_snd_spaceOf]; omega : (TM2Spec.snd polyEnc polyEnc).spaceOf x.2.2 ≤ 15 * L)
      (l := 36 * L) (s := 400 * L) (by dsimp only [L] at hIn hPQ ⊢; omega) (by omega) (by omega)
    have hPI := pair_s_flat _ _ x hP hI (l := 34 * L) (s := 600 * L) (by dsimp only [L] at hIn ⊢; omega) (by omega) (by omega)
    have hgetA : tmListGetD.spaceOf (x.2.2.1, x.1) ≤ 1000 * L := by
      have h := (tmListGetD_cost (x.2.2.1, x.1)).2; dsimp only [L] at h ⊢; omega
    have hA := comp_s_flat _ tmListGetD x hPI hgetA (l := 38 * L) (s := 1200 * L)
      (by simp only [pairBitEnc_length]; dsimp only [a] at haL; dsimp only [L] at hIn haL ⊢; omega) (by omega) (by omega)
    have hRI := pair_s_flat _ _ x hR hI (l := 34 * L) (s := 600 * L) (by dsimp only [L] at hIn ⊢; omega) (by omega) (by omega)
    have hKRI := pair_s_flat _ _ x hK hRI (l := 38 * L) (s := 900 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L] at hIn ⊢; omega) (by omega) (by omega)
    have hidx_s : tmPolyMulIdx.spaceOf (x.2.1.1, (x.2.1.2.2, x.1)) ≤ 1000 * L := by
      have h := (tmPolyMulIdx_cost (x.2.1.1, (x.2.1.2.2, x.1))).2; dsimp only [L] at h ⊢; omega
    have hJ := comp_s_flat _ tmPolyMulIdx x hKRI hidx_s (l := 44 * L) (s := 1200 * L)
      (by simp only [pairBitEnc_length]; dsimp only [j] at hjL; dsimp only [L] at hIn hjL ⊢; omega) (by omega) (by omega)
    have hQJ := pair_s_flat _ _ x hQ hJ (l := 36 * L) (s := 1500 * L)
      (by dsimp only [j] at hjL; dsimp only [L] at hIn hjL ⊢; omega) (by omega) (by omega)
    have hgetB : tmListGetD.spaceOf (x.2.2.2, j) ≤ 3000 * L := by
      have h := (tmListGetD_cost (x.2.2.2, j)).2; dsimp only [L] at h hjL ⊢; omega
    have hB := comp_s_flat _ tmListGetD x hQJ hgetB (l := 44 * L) (s := 3200 * L)
      (by simp only [pairBitEnc_length]; dsimp only [j, b] at hjL hbL; dsimp only [L] at hIn hjL hbL ⊢; omega)
      (by omega) (by omega)
    have hBN := pair_s_flat _ _ x hB hN (l := 36 * L) (s := 3500 * L)
      (by dsimp only [b, j] at hbL; dsimp only [L] at hIn hbL ⊢; omega) (by omega) (by omega)
    have hABN := pair_s_flat _ _ x hA hBN (l := 40 * L) (s := 3800 * L)
      (by simp only [pairBitEnc_length]; dsimp only [a, b, j] at haL hbL; dsimp only [L] at hIn haL hbL ⊢; omega)
      (by omega) (by omega)
    have hmm_s : (tmNatMulMod M).spaceOf (a, (b, x.2.1.2.1)) ≤ mulSpace M W + 100000 * L := by
      have h := tmNatMulMod_spaceOf_le M (a, (b, x.2.1.2.1))
      have hmp := Nat.mul_le_mul_right (maxPushCount M.tm) hmt
      have hsum : (natEnc a).length + (natEnc b).length + (natEnc x.2.1.2.1).length + 1 ≤ 3 * L := by
        dsimp only [L] at haL hbL ⊢; omega
      dsimp only [mulSpace] at hmp ⊢; linarith only [h, hmp, hsum, hL1]
    exact comp_s_flat _ (tmNatMulMod M) x hABN hmm_s (l := 44 * L) (s := mulSpace M W + 200000 * L)
      (by simp only [pairBitEnc_length]; dsimp only [a, b, j] at haL hbL hOutL; dsimp only [L] at hIn haL hbL hOutL ⊢; omega)
      (by linarith only [hms0, hL1]) (by linarith only [hms0, hL1])

attribute [irreducible] tmPolyMulTerm

private abbrev PolyMulState := (ℕ × ℕ) × PolyMulCtx
private abbrev polyMulStateEnc : PolyMulState → List Bool :=
  pairBitEnc nat2Enc polyMulCtxEnc

private def polyMulCoeffStepFn (s : PolyMulState) : PolyMulState ⊕ ℕ :=
  if decide (s.2.1.2.1 = 0) then .inr 0
  else if decide (s.1.1 = 0) then .inr s.1.2
  else
    let i' := s.1.1 - 1
    let term := polyMulTerm (i', s.2)
    .inl ((i', (s.1.2 + term) % s.2.1.2.1), s.2)

private def polyMulCoeffAux (n r k : ℕ) (p q : List ℕ) (i acc : ℕ) : ℕ :=
  if n = 0 then 0
  else if i = 0 then acc
  else polyMulCoeffAux n r k p q (i - 1) ((acc + polyMulTerm (i - 1, ((k, (n, r)), (p, q)))) % n)

private def polyMulCoeffList (n r k : ℕ) (p q : List ℕ) : ℕ :=
  polyMulCoeffAux n r k p q r 0

private lemma polyMulCoeffAux_lt {n r k : ℕ} {p q : List ℕ} {i acc : ℕ}
    (hn : n ≠ 0) (hacc : acc < n) : polyMulCoeffAux n r k p q i acc < n := by
  induction i generalizing acc with
  | zero => rw [polyMulCoeffAux]; simp [hn, hacc]
  | succ i ih =>
    rw [polyMulCoeffAux]
    simp only [hn, ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel]
    exact ih (Nat.mod_lt _ (Nat.pos_of_ne_zero hn))

private lemma polyMulCoeffList_lt {n r k : ℕ} {p q : List ℕ} (hn : n ≠ 0) :
    polyMulCoeffList n r k p q < n :=
  polyMulCoeffAux_lt hn (Nat.pos_of_ne_zero hn)

private noncomputable def tmPolyMulAccNew (M : MulSpec) :
    TM2Spec polyMulStateEnc natEnc (fun s => (s.1.2 + polyMulTerm (s.1.1 - 1, s.2)) % s.2.1.2.1) :=
  let pIA := TM2Spec.fst nat2Enc polyMulCtxEnc
  let pCtx := TM2Spec.snd nat2Enc polyMulCtxEnc
  let pI := TM2Spec.comp pIA (TM2Spec.fst natEnc natEnc)
  let pAcc := TM2Spec.comp pIA (TM2Spec.snd natEnc natEnc)
  let pKNR := TM2Spec.comp pCtx (TM2Spec.fst nat3Enc (pairBitEnc polyEnc polyEnc))
  let pN := TM2Spec.comp pKNR tmProj3_2
  let mIp := TM2Spec.comp pI tmNatPred
  let mTerm := TM2Spec.comp (TM2Spec.pair mIp pCtx) (tmPolyMulTerm M)
  let m := TM2Spec.comp (TM2Spec.pair pAcc (TM2Spec.pair mTerm pN)) tmNatAddMod
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmPolyMulAccNew_cost (M : MulSpec) (s : PolyMulState) :
    let L := (natEnc s.1.1).length + (natEnc s.1.2).length + (natEnc s.2.1.1).length +
      (natEnc s.2.1.2.1).length + (natEnc s.2.1.2.2).length +
      (polyEnc s.2.2.1).length + (polyEnc s.2.2.2).length + 1
    let W := maxNatEncLen s.2.2.1 + maxNatEncLen s.2.2.2
    let M2 := mulTimeBound M W
    (tmPolyMulAccNew M).timeOf s ≤ 1200 * M2 + 18 * 10 ^ 11 * L ^ 2 ∧
    (tmPolyMulAccNew M).spaceOf s ≤ mulSpace M W + 310000 * L := by
  intro L W M2
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hL2 : L ≤ L ^ 2 := by nlinarith only [hL1]
  have hIA : (nat2Enc s.1).length ≤ 4 * L := by simp only [nat2Enc_length, L]; omega
  have hKNR : (nat3Enc s.2.1).length ≤ 10 * L := by simp only [nat3Enc_length, L]; omega
  have hPQ : (pairBitEnc polyEnc polyEnc s.2.2).length ≤ 4 * L := by simp only [pairBitEnc_length, L]; omega
  have hCtx : (polyMulCtxEnc s.2).length ≤ 26 * L := by
    dsimp only [polyMulCtxEnc]; simp only [pairBitEnc_length]; omega
  have hIn : (pairBitEnc nat2Enc polyMulCtxEnc s).length ≤ 36 * L := by
    simp only [pairBitEnc_length]; omega
  have hIpL := natEnc_length_sub_le s.1.1 1
  let i' := s.1.1 - 1
  let term := polyMulTerm (i', s.2)
  have hTermL : (natEnc term).length ≤ 2 * L := by
    dsimp only [term, polyMulTerm]
    have h1 := natEnc_length_mod_le (s.2.2.1.getD i' 0 * s.2.2.2.getD (polyMulIdx s.2.1.1 s.2.1.2.2 i') 0) s.2.1.2.1
    have h2 := natEnc_length_mul_le (s.2.2.1.getD i' 0) (s.2.2.2.getD (polyMulIdx s.2.1.1 s.2.1.2.2 i') 0)
    have ha := le_trans (natEnc_getD_le_maxNatEncLen s.2.2.1 i') (maxNatEncLen_le_polyEnc _)
    have hb := le_trans (natEnc_getD_le_maxNatEncLen s.2.2.2 (polyMulIdx s.2.1.1 s.2.1.2.2 i')) (maxNatEncLen_le_polyEnc _)
    dsimp only [L]; omega
  have hAcc'L : (natEnc ((s.1.2 + term) % s.2.1.2.1)).length ≤ 3 * L := by
    have h1 := natEnc_length_mod_le (s.1.2 + term) s.2.1.2.1
    have h2 := natEnc_length_add_le s.1.2 term
    dsimp only [L] at hTermL ⊢; omega
  have hp3 := tmProj3_cost s.2.1
  have hL3 : (natEnc s.2.1.1).length + (natEnc s.2.1.2.1).length + (natEnc s.2.1.2.2).length + 1 ≤ L := by
    dsimp only [L]; omega
  dsimp only [tmPolyMulAccNew, TM2Spec.weaken]
  constructor
  · have hIA_t : (TM2Spec.fst nat2Enc polyMulCtxEnc).timeOf s ≤ 200 * L := by simp only [tm2Spec_fst_timeOf]; omega
    have hCtx_t : (TM2Spec.snd nat2Enc polyMulCtxEnc).timeOf s ≤ 200 * L := by simp only [tm2Spec_snd_timeOf]; omega
    have hI_t : (TM2Spec.comp (TM2Spec.fst nat2Enc polyMulCtxEnc) (TM2Spec.fst natEnc natEnc)).timeOf s ≤ 1400 * L := by
      have hf : (TM2Spec.fst natEnc natEnc).timeOf s.1 ≤ 20 * L := by simp only [tm2Spec_fst_timeOf]; omega
      refine le_trans (comp_t _ _ s hIA_t hf (l := 44 * L) (by dsimp only [L] at hIn hIA ⊢; omega)) ?_; omega
    have hAcc_t : (TM2Spec.comp (TM2Spec.fst nat2Enc polyMulCtxEnc) (TM2Spec.snd natEnc natEnc)).timeOf s ≤ 1400 * L := by
      have hs : (TM2Spec.snd natEnc natEnc).timeOf s.1 ≤ 20 * L := by simp only [tm2Spec_snd_timeOf]; omega
      refine le_trans (comp_t _ _ s hIA_t hs (l := 44 * L) (by dsimp only [L] at hIn hIA ⊢; omega)) ?_; omega
    have hKNR_t : (TM2Spec.comp (TM2Spec.snd nat2Enc polyMulCtxEnc)
        (TM2Spec.fst nat3Enc (pairBitEnc polyEnc polyEnc))).timeOf s ≤ 2500 * L := by
      have hf : (TM2Spec.fst nat3Enc (pairBitEnc polyEnc polyEnc)).timeOf s.2 ≤ 120 * L := by
        simp only [tm2Spec_fst_timeOf]; omega
      refine le_trans (comp_t _ _ s hCtx_t hf (l := 76 * L) (by omega)) ?_; omega
    have hN_t := le_trans (comp_t _ tmProj3_2 s hKNR_t hp3.2.2.1 (l := 50 * L) (by dsimp only [L] at hIn hKNR ⊢; omega)) (by omega : _ ≤ 7000 * L)
    have hIp_t := le_trans (comp_t _ tmNatPred s hI_t
      (by have h := (tmNatPred_cost s.1.1).1; dsimp only [L] at h ⊢; omega : tmNatPred.timeOf s.1.1 ≤ 650 * L)
      (l := 40 * L) (by dsimp only [L] at hIn hIpL ⊢; omega)) (by omega : _ ≤ 5000 * L)
    have hIpCtx := pair_t _ _ s hIp_t hCtx_t (l := 66 * L) (by dsimp only [L] at hIn hIpL hCtx ⊢; omega)
    have hTerm_raw : (tmPolyMulTerm M).timeOf (i', s.2) ≤ 64 * M2 + 10 ^ 11 * L ^ 2 := by
      have h := (tmPolyMulTerm_cost M (i', s.2)).1
      have hle : (natEnc i').length + (natEnc s.2.1.1).length + (natEnc s.2.1.2.1).length +
          (natEnc s.2.1.2.2).length + (polyEnc s.2.2.1).length + (polyEnc s.2.2.2).length + 1 ≤ L := by
        dsimp only [i', L] at hIpL ⊢; omega
      have hsq : ((natEnc i').length + (natEnc s.2.1.1).length + (natEnc s.2.1.2.1).length +
          (natEnc s.2.1.2.2).length + (polyEnc s.2.2.1).length + (polyEnc s.2.2.2).length + 1) ^ 2 ≤ L ^ 2 := by
        nlinarith only [hle]
      have hM2_eq : mulTimeBound M (maxNatEncLen s.2.2.1 + maxNatEncLen s.2.2.2) = M2 := rfl
      rw [hM2_eq] at h; linarith only [h, hsq]
    have hTerm := comp_t _ (tmPolyMulTerm M) s hIpCtx hTerm_raw (l := 74 * L)
      (by simp only [pairBitEnc_length]; dsimp only [i', term] at hIpL hTermL ⊢; dsimp only [L] at hIn hCtx hIpL hTermL ⊢; omega)
    have hTN := pair_t _ _ s hTerm hN_t (l := 42 * L)
      (by dsimp only [i', term] at hTermL ⊢; dsimp only [L] at hIn hTermL ⊢; omega)
    have hATN := pair_t _ _ s hAcc_t hTN (l := 46 * L)
      (by simp only [pairBitEnc_length]; dsimp only [i', term] at hTermL ⊢; dsimp only [L] at hIn hTermL ⊢; omega)
    have ham_t : tmNatAddMod.timeOf (s.1.2, (term, s.2.1.2.1)) ≤ 7 * 10 ^ 10 * L ^ 2 := by
      have h := (tmNatAddMod_cost (s.1.2, (term, s.2.1.2.1))).1
      dsimp only at h
      have hsum : (natEnc s.1.2).length + (natEnc term).length + (natEnc s.2.1.2.1).length + 1 ≤ 4 * L := by
        dsimp only [L] at hTermL ⊢; omega
      have hsq : ((natEnc s.1.2).length + (natEnc term).length + (natEnc s.2.1.2.1).length + 1) ^ 2 ≤ 16 * L ^ 2 := by
        nlinarith only [hsum]
      linarith only [h, hsq, hL1, hL2]
    refine le_trans (comp_t _ tmNatAddMod s hATN ham_t (l := 52 * L)
      (by simp only [pairBitEnc_length]; dsimp only [i', term] at hTermL hAcc'L ⊢; dsimp only [L] at hIn hTermL hAcc'L ⊢; omega)) ?_
    have hnn : 0 ≤ M2 := Nat.zero_le _
    linarith only [hL1, hL2, hnn]
  · have hms0 : 0 ≤ mulSpace M W := Nat.zero_le _
    have hIA_s : (TM2Spec.fst nat2Enc polyMulCtxEnc).spaceOf s ≤ 120 * L := by simp only [tm2Spec_fst_spaceOf]; omega
    have hCtx_s : (TM2Spec.snd nat2Enc polyMulCtxEnc).spaceOf s ≤ 120 * L := by simp only [tm2Spec_snd_spaceOf]; omega
    have hI_s : (TM2Spec.comp (TM2Spec.fst nat2Enc polyMulCtxEnc) (TM2Spec.fst natEnc natEnc)).spaceOf s ≤ 250 * L := by
      have hf : (TM2Spec.fst natEnc natEnc).spaceOf s.1 ≤ 15 * L := by simp only [tm2Spec_fst_spaceOf]; omega
      exact comp_s_flat _ _ s hIA_s hf (l := 44 * L) (s := 250 * L) (by dsimp only [L] at hIn hIA ⊢; omega) (by omega) (by omega)
    have hAcc_s : (TM2Spec.comp (TM2Spec.fst nat2Enc polyMulCtxEnc) (TM2Spec.snd natEnc natEnc)).spaceOf s ≤ 250 * L := by
      have hs : (TM2Spec.snd natEnc natEnc).spaceOf s.1 ≤ 15 * L := by simp only [tm2Spec_snd_spaceOf]; omega
      exact comp_s_flat _ _ s hIA_s hs (l := 44 * L) (s := 250 * L) (by dsimp only [L] at hIn hIA ⊢; omega) (by omega) (by omega)
    have hKNR_s : (TM2Spec.comp (TM2Spec.snd nat2Enc polyMulCtxEnc)
        (TM2Spec.fst nat3Enc (pairBitEnc polyEnc polyEnc))).spaceOf s ≤ 320 * L := by
      have hf : (TM2Spec.fst nat3Enc (pairBitEnc polyEnc polyEnc)).spaceOf s.2 ≤ 70 * L := by
        simp only [tm2Spec_fst_spaceOf]; omega
      exact comp_s_flat _ _ s hCtx_s hf (l := 76 * L) (s := 320 * L) (by omega) (by omega) (by omega)
    have hN_s := comp_s_flat _ tmProj3_2 s hKNR_s hp3.2.2.2.1 (l := 50 * L) (s := 500 * L)
      (by dsimp only [L] at hIn hKNR ⊢; omega) (by omega) (by omega)
    have hIp_s := comp_s_flat _ tmNatPred s hI_s
      (by have h := (tmNatPred_cost s.1.1).2; dsimp only [L] at h ⊢; omega : tmNatPred.spaceOf s.1.1 ≤ 80 * L)
      (l := 40 * L) (s := 400 * L) (by dsimp only [L] at hIn hIpL ⊢; omega) (by omega) (by omega)
    have hIpCtx := pair_s_flat _ _ s hIp_s hCtx_s (l := 66 * L) (s := 800 * L)
      (by dsimp only [L] at hIn hIpL hCtx ⊢; omega) (by omega) (by omega)
    have hTerm_raw : (tmPolyMulTerm M).spaceOf (i', s.2) ≤ mulSpace M W + 200000 * L := by
      have h := (tmPolyMulTerm_cost M (i', s.2)).2
      have hle : (natEnc i').length + (natEnc s.2.1.1).length + (natEnc s.2.1.2.1).length +
          (natEnc s.2.1.2.2).length + (polyEnc s.2.2.1).length + (polyEnc s.2.2.2).length + 1 ≤ L := by
        dsimp only [i', L] at hIpL ⊢; omega
      linarith only [h, hle]
    have hTerm := comp_s_flat _ (tmPolyMulTerm M) s hIpCtx hTerm_raw (l := 74 * L) (s := mulSpace M W + 201000 * L)
      (by simp only [pairBitEnc_length]; dsimp only [i', term] at hIpL hTermL ⊢; dsimp only [L] at hIn hCtx hIpL hTermL ⊢; omega)
      (by linarith only [hms0, hL1]) (by linarith only [hms0, hL1])
    have hTN := pair_s_flat _ _ s hTerm hN_s (l := 42 * L) (s := mulSpace M W + 202000 * L)
      (by dsimp only [i', term] at hTermL ⊢; dsimp only [L] at hIn hTermL ⊢; omega)
      (by linarith only [hms0, hL1]) (by linarith only [hms0, hL1])
    have hATN := pair_s_flat _ _ s hAcc_s hTN (l := 46 * L) (s := mulSpace M W + 203000 * L)
      (by simp only [pairBitEnc_length]; dsimp only [i', term] at hTermL ⊢; dsimp only [L] at hIn hTermL ⊢; omega)
      (by linarith only [hms0, hL1]) (by linarith only [hms0, hL1])
    have ham_s : tmNatAddMod.spaceOf (s.1.2, (term, s.2.1.2.1)) ≤ 300000 * L := by
      have h := (tmNatAddMod_cost (s.1.2, (term, s.2.1.2.1))).2
      dsimp only at h
      have hsum : (natEnc s.1.2).length + (natEnc term).length + (natEnc s.2.1.2.1).length + 1 ≤ 4 * L := by
        dsimp only [L] at hTermL ⊢; omega
      linarith only [h, hsum]
    exact comp_s_flat _ tmNatAddMod s hATN ham_s (l := 52 * L) (s := mulSpace M W + 310000 * L)
      (by simp only [pairBitEnc_length]; dsimp only [i', term] at hTermL hAcc'L ⊢; dsimp only [L] at hIn hTermL hAcc'L ⊢; omega)
      (by linarith only [hms0, hL1]) (by linarith only [hms0, hL1])

attribute [irreducible] tmPolyMulAccNew

private noncomputable def tmPolyMulCoeffStep (M : MulSpec) :
    TM2Spec polyMulStateEnc (sumBitEnc polyMulStateEnc natEnc) polyMulCoeffStepFn :=
  let pIA := TM2Spec.fst nat2Enc polyMulCtxEnc
  let pCtx := TM2Spec.snd nat2Enc polyMulCtxEnc
  let pI := TM2Spec.comp pIA (TM2Spec.fst natEnc natEnc)
  let pAcc := TM2Spec.comp pIA (TM2Spec.snd natEnc natEnc)
  let pKNR := TM2Spec.comp pCtx (TM2Spec.fst nat3Enc (pairBitEnc polyEnc polyEnc))
  let pN := TM2Spec.comp pKNR tmProj3_2
  let mN0 := TM2Spec.comp pN tmNatIsZero
  let mI0 := TM2Spec.comp pI tmNatIsZero
  let mRet0 := TM2Spec.comp (TM2Spec.const polyMulStateEnc natEnc 0) (tmInr polyMulStateEnc natEnc)
  let mRetAcc := TM2Spec.comp pAcc (tmInr polyMulStateEnc natEnc)
  let mIp := TM2Spec.comp pI tmNatPred
  let mNext := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mIp (tmPolyMulAccNew M)) pCtx) (tmInl polyMulStateEnc natEnc)
  let m := TM2Spec.cond mN0 mRet0 (TM2Spec.cond mI0 mRetAcc mNext)
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmPolyMulCoeffStep_cost (M : MulSpec) (s : PolyMulState) :
    let L := (natEnc s.1.1).length + (natEnc s.1.2).length + (natEnc s.2.1.1).length +
      (natEnc s.2.1.2.1).length + (natEnc s.2.1.2.2).length +
      (polyEnc s.2.2.1).length + (polyEnc s.2.2.2).length + 1
    let W := maxNatEncLen s.2.2.1 + maxNatEncLen s.2.2.2
    let M2 := mulTimeBound M W
    (tmPolyMulCoeffStep M).timeOf s ≤ 40000 * M2 + 7 * 10 ^ 13 * L ^ 2 ∧
    (tmPolyMulCoeffStep M).spaceOf s ≤ mulSpace M W + 400000 * L := by
  intro L W M2
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hL2 : L ≤ L ^ 2 := by nlinarith only [hL1]
  have hIA : (nat2Enc s.1).length ≤ 4 * L := by simp only [nat2Enc_length, L]; omega
  have hKNR : (nat3Enc s.2.1).length ≤ 10 * L := by simp only [nat3Enc_length, L]; omega
  have hPQ : (pairBitEnc polyEnc polyEnc s.2.2).length ≤ 4 * L := by simp only [pairBitEnc_length, L]; omega
  have hCtx : (polyMulCtxEnc s.2).length ≤ 26 * L := by
    dsimp only [polyMulCtxEnc]; simp only [pairBitEnc_length]; omega
  have hIn : (pairBitEnc nat2Enc polyMulCtxEnc s).length ≤ 36 * L := by
    simp only [pairBitEnc_length]; omega
  have hIn' : (polyMulStateEnc s).length ≤ 36 * L := hIn
  have hIpL := natEnc_length_sub_le s.1.1 1
  let i' := s.1.1 - 1
  let term := polyMulTerm (i', s.2)
  have hTermL : (natEnc term).length ≤ 2 * L := by
    dsimp only [term, polyMulTerm]
    have h1 := natEnc_length_mod_le (s.2.2.1.getD i' 0 * s.2.2.2.getD (polyMulIdx s.2.1.1 s.2.1.2.2 i') 0) s.2.1.2.1
    have h2 := natEnc_length_mul_le (s.2.2.1.getD i' 0) (s.2.2.2.getD (polyMulIdx s.2.1.1 s.2.1.2.2 i') 0)
    have ha := le_trans (natEnc_getD_le_maxNatEncLen s.2.2.1 i') (maxNatEncLen_le_polyEnc _)
    have hb := le_trans (natEnc_getD_le_maxNatEncLen s.2.2.2 (polyMulIdx s.2.1.1 s.2.1.2.2 i')) (maxNatEncLen_le_polyEnc _)
    dsimp only [L]; omega
  let acc' := (s.1.2 + term) % s.2.1.2.1
  have hAcc'L : (natEnc acc').length ≤ 3 * L := by
    dsimp only [acc']
    have h1 := natEnc_length_mod_le (s.1.2 + term) s.2.1.2.1
    have h2 := natEnc_length_add_le s.1.2 term
    dsimp only [L] at hTermL ⊢; omega
  have hNextL : (polyMulStateEnc ((i', acc'), s.2)).length ≤ 42 * L := by
    simp only [pairBitEnc_length]
    dsimp only [i', acc'] at hIpL hAcc'L ⊢; dsimp only [L] at hCtx hIpL hAcc'L ⊢; omega
  have hOutInner : (sumBitEnc polyMulStateEnc natEnc
      (if decide (s.1.1 = 0) then .inr s.1.2 else .inl ((i', acc'), s.2))).length ≤ 44 * L := by
    split_ifs <;> simp only [sumBitEnc, List.length_cons] <;> dsimp only [L] at hNextL ⊢ <;> omega
  have hOutAll : (sumBitEnc polyMulStateEnc natEnc (polyMulCoeffStepFn s)).length ≤ 44 * L := by
    unfold polyMulCoeffStepFn
    split_ifs
    · simp only [sumBitEnc, List.length_cons, natEnc_length_zero]; omega
    · simp only [sumBitEnc, List.length_cons]; dsimp only [L]; omega
    · simp only [sumBitEnc, List.length_cons]
      change (polyMulStateEnc ((i', acc'), s.2)).length + 1 ≤ 44 * L
      omega
  have hp3 := tmProj3_cost s.2.1
  have hL3 : (natEnc s.2.1.1).length + (natEnc s.2.1.2.1).length + (natEnc s.2.1.2.2).length + 1 ≤ L := by
    dsimp only [L]; omega
  have hAccNewCost := tmPolyMulAccNew_cost M s
  dsimp only at hAccNewCost
  dsimp only [tmPolyMulCoeffStep, TM2Spec.weaken]
  constructor
  · have hIA_t : (TM2Spec.fst nat2Enc polyMulCtxEnc).timeOf s ≤ 200 * L := by simp only [tm2Spec_fst_timeOf]; omega
    have hCtx_t : (TM2Spec.snd nat2Enc polyMulCtxEnc).timeOf s ≤ 200 * L := by simp only [tm2Spec_snd_timeOf]; omega
    have hI_t : (TM2Spec.comp (TM2Spec.fst nat2Enc polyMulCtxEnc) (TM2Spec.fst natEnc natEnc)).timeOf s ≤ 1400 * L := by
      have hf : (TM2Spec.fst natEnc natEnc).timeOf s.1 ≤ 20 * L := by simp only [tm2Spec_fst_timeOf]; omega
      refine le_trans (comp_t _ _ s hIA_t hf (l := 44 * L) (by dsimp only [L] at hIn hIA ⊢; omega)) ?_; omega
    have hAcc_t : (TM2Spec.comp (TM2Spec.fst nat2Enc polyMulCtxEnc) (TM2Spec.snd natEnc natEnc)).timeOf s ≤ 1400 * L := by
      have hs : (TM2Spec.snd natEnc natEnc).timeOf s.1 ≤ 20 * L := by simp only [tm2Spec_snd_timeOf]; omega
      refine le_trans (comp_t _ _ s hIA_t hs (l := 44 * L) (by dsimp only [L] at hIn hIA ⊢; omega)) ?_; omega
    have hKNR_t : (TM2Spec.comp (TM2Spec.snd nat2Enc polyMulCtxEnc)
        (TM2Spec.fst nat3Enc (pairBitEnc polyEnc polyEnc))).timeOf s ≤ 2500 * L := by
      have hf : (TM2Spec.fst nat3Enc (pairBitEnc polyEnc polyEnc)).timeOf s.2 ≤ 120 * L := by
        simp only [tm2Spec_fst_timeOf]; omega
      refine le_trans (comp_t _ _ s hCtx_t hf (l := 76 * L) (by omega)) ?_; omega
    have hN_t := le_trans (comp_t _ tmProj3_2 s hKNR_t hp3.2.2.1 (l := 50 * L) (by dsimp only [L] at hIn hKNR ⊢; omega)) (by omega : _ ≤ 7000 * L)
    have hN0 := le_trans (comp_t _ tmNatIsZero s hN_t
      (by have h := (tmNatIsZero_cost s.2.1.2.1).1; dsimp only [L] at h ⊢; omega : tmNatIsZero.timeOf s.2.1.2.1 ≤ 600 * L)
      (l := 40 * L) (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L] at hIn ⊢; omega)) (by omega : _ ≤ 17000 * L)
    have hI0 := le_trans (comp_t _ tmNatIsZero s hI_t
      (by have h := (tmNatIsZero_cost s.1.1).1; dsimp only [L] at h ⊢; omega : tmNatIsZero.timeOf s.1.1 ≤ 600 * L)
      (l := 40 * L) (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L] at hIn ⊢; omega)) (by omega : _ ≤ 5500 * L)
    have hRet0 : (TM2Spec.comp (TM2Spec.const polyMulStateEnc natEnc 0) (tmInr polyMulStateEnc natEnc)).timeOf s ≤ 1200 * L := by
      have hc : (TM2Spec.const polyMulStateEnc natEnc 0).timeOf s ≤ 160 * L := by
        simp only [tm2Spec_const_timeOf]; omega
      refine le_trans (comp_t _ (tmInr polyMulStateEnc natEnc) s hc (tmInr_timeOf_le polyMulStateEnc natEnc 0) (l := 40 * L)
        (by simp only [sumBitEnc, List.length_cons, natEnc_length_zero]; omega)) ?_
      simp only [natEnc_length_zero]; omega
    have hRetAcc := le_trans (comp_t _ (tmInr polyMulStateEnc natEnc) s hAcc_t (tmInr_timeOf_le polyMulStateEnc natEnc _) (l := 42 * L)
      (by simp only [sumBitEnc, List.length_cons]; dsimp only [L] at hIn ⊢; omega)) (by dsimp only [L]; omega : _ ≤ 4000 * L)
    have hIp_t := le_trans (comp_t _ tmNatPred s hI_t
      (by have h := (tmNatPred_cost s.1.1).1; dsimp only [L] at h ⊢; omega : tmNatPred.timeOf s.1.1 ≤ 650 * L)
      (l := 40 * L) (by dsimp only [L] at hIn hIpL ⊢; omega)) (by omega : _ ≤ 5000 * L)
    have hAccNew : (tmPolyMulAccNew M).timeOf s ≤ 1200 * M2 + 18 * 10 ^ 11 * L ^ 2 := hAccNewCost.1
    have hIAnew := pair_t _ (tmPolyMulAccNew M) s hIp_t hAccNew (l := 44 * L)
      (by dsimp only [i', term, acc'] at hIpL hAcc'L ⊢; dsimp only [L] at hIn hIpL hAcc'L ⊢; omega)
    have hAll := pair_t _ _ s hIAnew hCtx_t (l := 74 * L)
      (by simp only [pairBitEnc_length]; dsimp only [i', term, acc'] at hIpL hAcc'L ⊢; dsimp only [L] at hIn hCtx hIpL hAcc'L ⊢; omega)
    have hNext := comp_t _ (tmInl polyMulStateEnc natEnc) s hAll (tmInl_timeOf_le polyMulStateEnc natEnc _) (l := 125 * L)
      (by simp only [sumBitEnc, List.length_cons]; dsimp only [i', term, acc'] at hNextL ⊢; omega)
    have hnn : 0 ≤ M2 := Nat.zero_le _
    have hNext' : (TM2Spec.comp
        (TM2Spec.pair (TM2Spec.pair (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst nat2Enc polyMulCtxEnc)
          (TM2Spec.fst natEnc natEnc)) tmNatPred) (tmPolyMulAccNew M))
          (TM2Spec.snd nat2Enc polyMulCtxEnc))
        (tmInl polyMulStateEnc natEnc)).timeOf s ≤ 10000 * M2 + 15 * 10 ^ 12 * L ^ 2 := by
      dsimp only [i', term, acc'] at hNextL
      linarith only [hNext, hNextL, hL1, hL2, hnn]
    have hInner := cond_t _ _ _ s hI0 (t1 := 10000 * M2 + 15 * 10 ^ 12 * L ^ 2)
      (by split_ifs
          · linarith only [hRetAcc, hL1, hL2, hnn]
          · exact hNext')
      (l := 82 * L) (by dsimp only [i', term, acc'] at hOutInner; omega)
    refine le_trans (cond_t _ _ _ s hN0 (t1 := 20000 * M2 + 31 * 10 ^ 12 * L ^ 2)
      (by split_ifs
          · linarith only [hRet0, hL1, hL2, hnn]
          · linarith only [hInner, hL1, hL2, hnn])
      (l := 82 * L)
      (by change (polyMulStateEnc s).length + (sumBitEnc polyMulStateEnc natEnc (polyMulCoeffStepFn s)).length + 1 ≤ 82 * L; omega)) ?_
    linarith only [hL1, hL2, hnn]
  · have hms0 : 0 ≤ mulSpace M W := Nat.zero_le _
    have hIA_s : (TM2Spec.fst nat2Enc polyMulCtxEnc).spaceOf s ≤ 120 * L := by simp only [tm2Spec_fst_spaceOf]; omega
    have hCtx_s : (TM2Spec.snd nat2Enc polyMulCtxEnc).spaceOf s ≤ 120 * L := by simp only [tm2Spec_snd_spaceOf]; omega
    have hI_s : (TM2Spec.comp (TM2Spec.fst nat2Enc polyMulCtxEnc) (TM2Spec.fst natEnc natEnc)).spaceOf s ≤ 250 * L := by
      have hf : (TM2Spec.fst natEnc natEnc).spaceOf s.1 ≤ 15 * L := by simp only [tm2Spec_fst_spaceOf]; omega
      exact comp_s_flat _ _ s hIA_s hf (l := 44 * L) (s := 250 * L) (by dsimp only [L] at hIn hIA ⊢; omega) (by omega) (by omega)
    have hAcc_s : (TM2Spec.comp (TM2Spec.fst nat2Enc polyMulCtxEnc) (TM2Spec.snd natEnc natEnc)).spaceOf s ≤ 250 * L := by
      have hs : (TM2Spec.snd natEnc natEnc).spaceOf s.1 ≤ 15 * L := by simp only [tm2Spec_snd_spaceOf]; omega
      exact comp_s_flat _ _ s hIA_s hs (l := 44 * L) (s := 250 * L) (by dsimp only [L] at hIn hIA ⊢; omega) (by omega) (by omega)
    have hKNR_s : (TM2Spec.comp (TM2Spec.snd nat2Enc polyMulCtxEnc)
        (TM2Spec.fst nat3Enc (pairBitEnc polyEnc polyEnc))).spaceOf s ≤ 320 * L := by
      have hf : (TM2Spec.fst nat3Enc (pairBitEnc polyEnc polyEnc)).spaceOf s.2 ≤ 70 * L := by
        simp only [tm2Spec_fst_spaceOf]; omega
      exact comp_s_flat _ _ s hCtx_s hf (l := 76 * L) (s := 320 * L) (by omega) (by omega) (by omega)
    have hN_s := comp_s_flat _ tmProj3_2 s hKNR_s hp3.2.2.2.1 (l := 50 * L) (s := 500 * L)
      (by dsimp only [L] at hIn hKNR ⊢; omega) (by omega) (by omega)
    have hN0 := comp_s_flat _ tmNatIsZero s hN_s
      (by have h := (tmNatIsZero_cost s.2.1.2.1).2; dsimp only [L] at h ⊢; omega : tmNatIsZero.spaceOf s.2.1.2.1 ≤ 60 * L)
      (l := 40 * L) (s := 700 * L)
      (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L] at hIn ⊢; omega) (by omega) (by omega)
    have hI0 := comp_s_flat _ tmNatIsZero s hI_s
      (by have h := (tmNatIsZero_cost s.1.1).2; dsimp only [L] at h ⊢; omega : tmNatIsZero.spaceOf s.1.1 ≤ 60 * L)
      (l := 40 * L) (s := 400 * L)
      (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L] at hIn ⊢; omega) (by omega) (by omega)
    have hRet0 : (TM2Spec.comp (TM2Spec.const polyMulStateEnc natEnc 0) (tmInr polyMulStateEnc natEnc)).spaceOf s ≤ 300 * L := by
      have hc : (TM2Spec.const polyMulStateEnc natEnc 0).spaceOf s ≤ 50 * L := by
        simp only [tm2Spec_const_spaceOf, natEnc_length_zero]; omega
      exact comp_s_flat _ (tmInr polyMulStateEnc natEnc) s hc (tmInr_spaceOf_le polyMulStateEnc natEnc 0) (l := 40 * L) (s := 300 * L)
        (by simp only [sumBitEnc, List.length_cons, natEnc_length_zero]; omega)
        (by omega) (by simp only [natEnc_length_zero]; omega)
    have hRetAcc := comp_s_flat _ (tmInr polyMulStateEnc natEnc) s hAcc_s (tmInr_spaceOf_le polyMulStateEnc natEnc _)
      (l := 42 * L) (s := 400 * L)
      (by simp only [sumBitEnc, List.length_cons]; dsimp only [L] at hIn ⊢; omega)
      (by omega) (by dsimp only [L]; omega)
    have hIp_s := comp_s_flat _ tmNatPred s hI_s
      (by have h := (tmNatPred_cost s.1.1).2; dsimp only [L] at h ⊢; omega : tmNatPred.spaceOf s.1.1 ≤ 80 * L)
      (l := 40 * L) (s := 400 * L) (by dsimp only [L] at hIn hIpL ⊢; omega) (by omega) (by omega)
    have hAccNew : (tmPolyMulAccNew M).spaceOf s ≤ mulSpace M W + 310000 * L := hAccNewCost.2
    have hIAnew := pair_s_flat _ (tmPolyMulAccNew M) s hIp_s hAccNew (l := 44 * L) (s := mulSpace M W + 312000 * L)
      (by dsimp only [i', term, acc'] at hIpL hAcc'L ⊢; dsimp only [L] at hIn hIpL hAcc'L ⊢; omega)
      (by linarith only [hms0, hL1]) (by linarith only [hms0, hL1])
    have hAll := pair_s_flat _ _ s hIAnew hCtx_s (l := 74 * L) (s := mulSpace M W + 314000 * L)
      (by simp only [pairBitEnc_length]; dsimp only [i', term, acc'] at hIpL hAcc'L ⊢; dsimp only [L] at hIn hCtx hIpL hAcc'L ⊢; omega)
      (by linarith only [hms0, hL1]) (by linarith only [hms0, hL1])
    have hNext := comp_s_flat _ (tmInl polyMulStateEnc natEnc) s hAll (tmInl_spaceOf_le polyMulStateEnc natEnc _)
      (l := 125 * L) (s := mulSpace M W + 320000 * L)
      (by simp only [sumBitEnc, List.length_cons]; dsimp only [i', term, acc'] at hNextL ⊢; omega)
      (by linarith only [hms0, hL1]) (by dsimp only [i', term, acc'] at hNextL; linarith only [hms0, hNextL, hL1])
    have hInner := cond_s_flat _ _ _ s hI0 (sb := mulSpace M W + 320000 * L)
      (by split_ifs
          · linarith only [hRetAcc, hms0, hL1]
          · exact hNext)
      (l := 82 * L) (s := mulSpace M W + 350000 * L)
      (by dsimp only [i', term, acc'] at hOutInner; omega)
      (by linarith only [hms0, hL1]) (by linarith only [hms0, hL1])
    exact cond_s_flat _ _ _ s hN0 (sb := mulSpace M W + 350000 * L)
      (by split_ifs
          · linarith only [hRet0, hms0, hL1]
          · exact hInner)
      (l := 82 * L) (s := mulSpace M W + 400000 * L)
      (by change (polyMulStateEnc s).length + (sumBitEnc polyMulStateEnc natEnc (polyMulCoeffStepFn s)).length + 1 ≤ 82 * L; omega)
      (by linarith only [hms0, hL1]) (by linarith only [hms0, hL1])

attribute [irreducible] tmPolyMulCoeffStep

private noncomputable def tmPolyMulCoeffLoop (M : MulSpec) :
    TM2Spec polyMulStateEnc natEnc
      (fun s => polyMulCoeffAux s.2.1.2.1 s.2.1.2.2 s.2.1.1 s.2.2.1 s.2.2.2 s.1.1 s.1.2) :=
  let L_of : PolyMulState → ℕ := fun s =>
    (natEnc s.1.1).length + (natEnc s.1.2).length + (natEnc s.2.1.1).length +
      2 * (natEnc s.2.1.2.1).length + (natEnc s.2.1.2.2).length +
      (polyEnc s.2.2.1).length + (polyEnc s.2.2.2).length + 1
  tmLoopBounded (fun s => polyMulCoeffAux s.2.1.2.1 s.2.1.2.2 s.2.1.1 s.2.2.1 s.2.2.2 s.1.1 s.1.2)
    (tmPolyMulCoeffStep M)
    (fun s =>
      let W := maxNatEncLen s.2.2.1 + maxNatEncLen s.2.2.2
      (s.1.1 + 1) * (80000 * mulTimeBound M W + 15 * 10 ^ 13 * L_of s ^ 2))
    (fun s =>
      let W := maxNatEncLen s.2.2.1 + maxNatEncLen s.2.2.2
      mulSpace M W + 450000 * L_of s)
    (fun s0 => by
      let L0 := L_of s0
      let W := maxNatEncLen s0.2.2.1 + maxNatEncLen s0.2.2.2
      let M2 := mulTimeBound M W
      have hL01 : 1 ≤ L0 := by dsimp only [L0, L_of]; omega
      have hL02 : L0 ≤ L0 ^ 2 := by nlinarith only [hL01]
      let I : PolyMulState → Prop := fun y =>
        y.2 = s0.2 ∧ (natEnc y.1.1).length ≤ (natEnc s0.1.1).length ∧
          (natEnc y.1.2).length ≤ (natEnc s0.1.2).length + (natEnc s0.2.1.2.1).length
      let Φ : PolyMulState → ℕ := fun y => y.1.1
      refine loopTrace_of_measure I Φ
        (fun y => polyMulCoeffAux y.2.1.2.1 y.2.1.2.2 y.2.1.1 y.2.2.1 y.2.2.2 y.1.1 y.1.2)
        (80000 * M2 + 15 * 10 ^ 13 * L0 ^ 2) (mulSpace M W + 450000 * L0)
        (fun y hy => by
          rcases hy with ⟨hyctx, hyiL, hyaccL⟩
          have hc := tmPolyMulCoeffStep_cost M y
          dsimp only at hc
          have hLle : (natEnc y.1.1).length + (natEnc y.1.2).length + (natEnc y.2.1.1).length +
              (natEnc y.2.1.2.1).length + (natEnc y.2.1.2.2).length +
              (polyEnc y.2.2.1).length + (polyEnc y.2.2.2).length + 1 ≤ L0 := by
            rw [hyctx]; dsimp only [L0, L_of]; omega
          have hLsq : ((natEnc y.1.1).length + (natEnc y.1.2).length + (natEnc y.2.1.1).length +
              (natEnc y.2.1.2.1).length + (natEnc y.2.1.2.2).length +
              (polyEnc y.2.2.1).length + (polyEnc y.2.2.2).length + 1) ^ 2 ≤ L0 ^ 2 := by
            nlinarith only [hLle]
          have hInL : (polyMulStateEnc y).length ≤ 36 * L0 := by
            simp only [pairBitEnc_length]
            rw [hyctx]; dsimp only [L0, L_of]; omega
          have hW_eq : maxNatEncLen y.2.2.1 + maxNatEncLen y.2.2.2 = W := by rw [hyctx]
          have hOutL : (match polyMulCoeffStepFn y with
              | .inl y' => (polyMulStateEnc y').length | .inr b => (natEnc b).length) ≤ 36 * L0 := by
            unfold polyMulCoeffStepFn
            by_cases hn0 : y.2.1.2.1 = 0
            · simp only [hn0, decide_true, ↓reduceIte, natEnc_length_zero]; omega
            · simp only [hn0, decide_false, Bool.false_eq_true, ↓reduceIte]
              by_cases hi0 : y.1.1 = 0
              · simp only [hi0, decide_true, ↓reduceIte]; dsimp only [L0, L_of]; omega
              · simp only [hi0, decide_false, Bool.false_eq_true, ↓reduceIte]
                have hipL : (natEnc (y.1.1 - 1)).length ≤ (natEnc s0.1.1).length :=
                  le_trans (natEnc_length_sub_le y.1.1 1) hyiL
                have hacc'L : (natEnc ((y.1.2 + polyMulTerm (y.1.1 - 1, y.2)) % y.2.1.2.1)).length ≤
                    (natEnc s0.1.2).length + (natEnc s0.2.1.2.1).length := by
                  have h := natEnc_length_mod_le_right (a := y.1.2 + polyMulTerm (y.1.1 - 1, y.2)) hn0
                  rw [hyctx] at h ⊢; omega
                change (polyMulStateEnc ((y.1.1 - 1, (y.1.2 + polyMulTerm (y.1.1 - 1, y.2)) % y.2.1.2.1), y.2)).length ≤ 36 * L0
                simp only [pairBitEnc_length]
                rw [hyctx] at hacc'L ⊢; dsimp only [L0, L_of]; omega
          have hms0 : 0 ≤ mulSpace M W := Nat.zero_le _
          have hnn : 0 ≤ M2 := Nat.zero_le _
          refine ⟨?_, ?_, ?_⟩
          · have h1 : 2 * (tmPolyMulCoeffStep M).timeOf y ≤ 80000 * M2 + 14 * 10 ^ 13 * L0 ^ 2 := by
              rw [hW_eq] at hc; linarith only [hc.1, hLsq]
            cases hs : polyMulCoeffStepFn y <;> rw [hs] at hOutL <;> linarith only [h1, hInL, hOutL, hL01, hL02, hnn]
          · have hs1 : (tmPolyMulCoeffStep M).spaceOf y ≤ mulSpace M W + 450000 * L0 := by
              rw [hW_eq] at hc; linarith only [hc.2, hLle]
            cases hs : polyMulCoeffStepFn y <;> rw [hs] at hOutL <;>
              exact max_le hs1 (max_le (by linarith only [hInL, hms0, hL01]) (by linarith only [hOutL, hms0, hL01]))
          · unfold polyMulCoeffStepFn
            by_cases hn0 : y.2.1.2.1 = 0
            · simp only [hn0, decide_true, ↓reduceIte]; rw [polyMulCoeffAux]; simp
            · simp only [hn0, decide_false, Bool.false_eq_true, ↓reduceIte]
              by_cases hi0 : y.1.1 = 0
              · simp only [hi0, decide_true, ↓reduceIte]; rw [polyMulCoeffAux]; simp [hn0]
              · simp only [hi0, decide_false, Bool.false_eq_true, ↓reduceIte]
                refine ⟨⟨hyctx, le_trans (natEnc_length_sub_le y.1.1 1) hyiL, ?_⟩, ?_, ?_⟩
                · have h := natEnc_length_mod_le_right (a := y.1.2 + polyMulTerm (y.1.1 - 1, y.2)) hn0
                  rw [hyctx] at h ⊢; dsimp only; omega
                · symm; rw [polyMulCoeffAux]; simp [hn0, hi0]
                · dsimp only [Φ]; omega) s0 ⟨rfl, le_rfl, by omega⟩)

attribute [irreducible] tmPolyMulCoeffLoop

private abbrev PolyMulIn := (ℕ × ℕ) × (List ℕ × List ℕ)
private abbrev polyMulInEnc : PolyMulIn → List Bool :=
  pairBitEnc nat2Enc (pairBitEnc polyEnc polyEnc)

private noncomputable def tmPolyMulCoeff (M : MulSpec) :
    TM2Spec (pairBitEnc natEnc polyMulInEnc) natEnc
      (fun x => polyMulCoeffList x.2.1.1 x.2.1.2 x.1 x.2.2.1 x.2.2.2) :=
  let ea := pairBitEnc natEnc polyMulInEnc
  let pK := TM2Spec.fst natEnc polyMulInEnc
  let pIn := TM2Spec.snd natEnc polyMulInEnc
  let pNR := TM2Spec.comp pIn (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc))
  let pPQ := TM2Spec.comp pIn (TM2Spec.snd nat2Enc (pairBitEnc polyEnc polyEnc))
  let pN := TM2Spec.comp pNR (TM2Spec.fst natEnc natEnc)
  let pR := TM2Spec.comp pNR (TM2Spec.snd natEnc natEnc)
  let mInit := TM2Spec.pair
    (TM2Spec.pair pR (TM2Spec.const ea natEnc 0))
    (TM2Spec.pair (TM2Spec.pair pK (TM2Spec.pair pN pR)) pPQ)
  let m := TM2Spec.comp mInit (tmPolyMulCoeffLoop M)
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmPolyMulCoeff_cost (M : MulSpec) (x : ℕ × PolyMulIn) :
    let L := (natEnc x.1).length + (natEnc x.2.1.1).length + (natEnc x.2.1.2).length +
      (polyEnc x.2.2.1).length + (polyEnc x.2.2.2).length + 1
    let W := maxNatEncLen x.2.2.1 + maxNatEncLen x.2.2.2
    let M2 := mulTimeBound M W
    (tmPolyMulCoeff M).timeOf x ≤ (x.2.1.2 + 1) * (200000 * M2 + 4 * 10 ^ 15 * L ^ 2) ∧
    (tmPolyMulCoeff M).spaceOf x ≤ mulSpace M W + 1500000 * L := by
  intro L W M2
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hL2 : L ≤ L ^ 2 := by nlinarith only [hL1]
  have hNR : (nat2Enc x.2.1).length ≤ 4 * L := by simp only [nat2Enc_length, L]; omega
  have hNR' : (pairBitEnc natEnc natEnc x.2.1).length ≤ 4 * L := hNR
  have hPQ : (pairBitEnc polyEnc polyEnc x.2.2).length ≤ 4 * L := by simp only [pairBitEnc_length, L]; omega
  have hIn2 : (polyMulInEnc x.2).length ≤ 14 * L := by dsimp only [polyMulInEnc]; simp only [pairBitEnc_length]; omega
  have hIn : (pairBitEnc natEnc polyMulInEnc x).length ≤ 18 * L := by
    simp only [pairBitEnc_length]; dsimp only [L] at hIn2 ⊢; omega
  let s0 : PolyMulState := ((x.2.1.2, 0), ((x.1, (x.2.1.1, x.2.1.2)), x.2.2))
  have hS0 : (polyMulStateEnc s0).length ≤ 36 * L := by
    dsimp only [s0]; simp only [pairBitEnc_length, natEnc_length_zero, L]; omega
  have hOutL : (natEnc (polyMulCoeffList x.2.1.1 x.2.1.2 x.1 x.2.2.1 x.2.2.2)).length ≤ L := by
    by_cases hn0 : x.2.1.1 = 0
    · unfold polyMulCoeffList; rw [polyMulCoeffAux]; simp [hn0, natEnc_length_zero]
    · exact le_trans (natEnc_length_mono (Nat.le_of_lt (polyMulCoeffList_lt hn0))) (by dsimp only [L]; omega)
  have hLs0 : (natEnc s0.1.1).length + (natEnc s0.1.2).length + (natEnc s0.2.1.1).length +
      2 * (natEnc s0.2.1.2.1).length + (natEnc s0.2.1.2.2).length +
      (polyEnc s0.2.2.1).length + (polyEnc s0.2.2.2).length + 1 ≤ 3 * L := by
    dsimp only [s0, L]; simp only [natEnc_length_zero]; omega
  dsimp only [tmPolyMulCoeff, TM2Spec.weaken]
  constructor
  · have hK : (TM2Spec.fst natEnc polyMulInEnc).timeOf x ≤ 100 * L := by simp only [tm2Spec_fst_timeOf]; omega
    have hPin : (TM2Spec.snd natEnc polyMulInEnc).timeOf x ≤ 100 * L := by simp only [tm2Spec_snd_timeOf]; omega
    have hNR_t : (TM2Spec.comp (TM2Spec.snd natEnc polyMulInEnc)
        (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc))).timeOf x ≤ 1200 * L := by
      have hf : (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)).timeOf x.2 ≤ 80 * L := by
        simp only [tm2Spec_fst_timeOf]; omega
      refine le_trans (comp_t _ _ x hPin hf (l := 40 * L) (by omega)) ?_; omega
    have hPQ_t : (TM2Spec.comp (TM2Spec.snd natEnc polyMulInEnc)
        (TM2Spec.snd nat2Enc (pairBitEnc polyEnc polyEnc))).timeOf x ≤ 1200 * L := by
      have hs : (TM2Spec.snd nat2Enc (pairBitEnc polyEnc polyEnc)).timeOf x.2 ≤ 80 * L := by
        simp only [tm2Spec_snd_timeOf]; omega
      refine le_trans (comp_t _ _ x hPin hs (l := 40 * L) (by omega)) ?_; omega
    have hN := le_trans (comp_t _ (TM2Spec.fst natEnc natEnc) x hNR_t
      (by simp only [tm2Spec_fst_timeOf]; omega : (TM2Spec.fst natEnc natEnc).timeOf x.2.1 ≤ 20 * L)
      (l := 26 * L) (by dsimp only [L] at hIn hNR ⊢; omega)) (by omega : _ ≤ 3200 * L)
    have hR := le_trans (comp_t _ (TM2Spec.snd natEnc natEnc) x hNR_t
      (by simp only [tm2Spec_snd_timeOf]; omega : (TM2Spec.snd natEnc natEnc).timeOf x.2.1 ≤ 20 * L)
      (l := 26 * L) (by dsimp only [L] at hIn hNR ⊢; omega)) (by omega : _ ≤ 3200 * L)
    have hC0 : (TM2Spec.const (pairBitEnc natEnc polyMulInEnc) natEnc 0).timeOf x ≤ 80 * L := by
      simp only [tm2Spec_const_timeOf]; omega
    have hR0 := pair_t _ _ x hR hC0 (l := 22 * L) (by simp only [natEnc_length_zero]; dsimp only [L] at hIn ⊢; omega)
    have hNRp := pair_t _ _ x hN hR (l := 22 * L) (by dsimp only [L] at hIn ⊢; omega)
    have hKNR := pair_t _ _ x hK hNRp (l := 26 * L) (by simp only [pairBitEnc_length]; dsimp only [L] at hIn ⊢; omega)
    have hCtx := pair_t _ _ x hKNR hPQ_t (l := 36 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L] at hIn hPQ ⊢; omega)
    have hInit := pair_t _ _ x hR0 hCtx (l := 52 * L)
      (by simp only [pairBitEnc_length, natEnc_length_zero]; dsimp only [L]; omega)
    have hLoop : (tmPolyMulCoeffLoop M).timeOf s0 ≤ (x.2.1.2 + 1) * (80000 * M2 + 15 * 10 ^ 14 * L ^ 2) := by
      unfold tmPolyMulCoeffLoop
      rw [tmLoopBounded_timeOf]
      dsimp only
      have hsq : ((natEnc s0.1.1).length + (natEnc s0.1.2).length + (natEnc s0.2.1.1).length +
          2 * (natEnc s0.2.1.2.1).length + (natEnc s0.2.1.2.2).length +
          (polyEnc s0.2.2.1).length + (polyEnc s0.2.2.2).length + 1) ^ 2 ≤ 9 * L ^ 2 := by
        nlinarith only [hLs0]
      have hM2_eq : mulTimeBound M (maxNatEncLen s0.2.2.1 + maxNatEncLen s0.2.2.2) = M2 := rfl
      rw [hM2_eq]
      have hpos : 1 ≤ x.2.1.2 + 1 := Nat.succ_pos _
      have hsl := Nat.mul_le_mul_right (10 ^ 14 * L ^ 2) hpos
      have h1s : 1 * (10 ^ 14 * L ^ 2) = 10 ^ 14 * L ^ 2 := Nat.one_mul _
      have hsr : s0.1.1 = x.2.1.2 := rfl
      rw [hsr]
      have h1 : (x.2.1.2 + 1) * (80000 * M2 + 15 * 10 ^ 13 *
          ((natEnc s0.1.1).length + (natEnc s0.1.2).length + (natEnc s0.2.1.1).length +
            2 * (natEnc s0.2.1.2.1).length + (natEnc s0.2.1.2.2).length +
            (polyEnc s0.2.2.1).length + (polyEnc s0.2.2.2).length + 1) ^ 2) ≤
          (x.2.1.2 + 1) * (80000 * M2 + 135 * 10 ^ 13 * L ^ 2) :=
        Nat.mul_le_mul_left _ (by linarith only [hsq])
      have hdist : (x.2.1.2 + 1) * (80000 * M2 + 15 * 10 ^ 14 * L ^ 2) =
          (x.2.1.2 + 1) * (80000 * M2 + 135 * 10 ^ 13 * L ^ 2) +
            (x.2.1.2 + 1) * (10 ^ 14 * L ^ 2) + (x.2.1.2 + 1) * (5 * 10 ^ 13 * L ^ 2) := by ring
      have hnn1 : 0 ≤ (x.2.1.2 + 1) * (5 * 10 ^ 13 * L ^ 2) := Nat.zero_le _
      have hOutL' : (natEnc (polyMulCoeffAux s0.2.1.2.1 s0.2.1.2.2 s0.2.1.1 s0.2.2.1 s0.2.2.2 s0.1.1 s0.1.2)).length ≤ L :=
        hOutL
      linarith only [h1, hsl, h1s, hdist, hnn1, hS0, hOutL', hL1, hL2]
    refine le_trans (comp_t _ (tmPolyMulCoeffLoop M) x hInit hLoop (l := 60 * L)
      (by change (pairBitEnc natEnc polyMulInEnc x).length + (polyMulStateEnc s0).length +
            (natEnc (polyMulCoeffList x.2.1.1 x.2.1.2 x.1 x.2.2.1 x.2.2.2)).length + 1 ≤ 60 * L
          omega)) ?_
    have hpos : 1 ≤ x.2.1.2 + 1 := Nat.succ_pos _
    have hsl := Nat.mul_le_mul_right (5 * 10 ^ 14 * L ^ 2) hpos
    have h1s : 1 * (5 * 10 ^ 14 * L ^ 2) = 5 * 10 ^ 14 * L ^ 2 := Nat.one_mul _
    have hnn : 0 ≤ (x.2.1.2 + 1) * (40000 * M2 + 5 * 10 ^ 14 * L ^ 2) := Nat.zero_le _
    have hdist : (x.2.1.2 + 1) * (200000 * M2 + 4 * 10 ^ 15 * L ^ 2) =
        2 * ((x.2.1.2 + 1) * (80000 * M2 + 15 * 10 ^ 14 * L ^ 2)) +
          (x.2.1.2 + 1) * (40000 * M2 + 5 * 10 ^ 14 * L ^ 2) +
            (x.2.1.2 + 1) * (5 * 10 ^ 14 * L ^ 2) := by ring
    linarith only [hsl, h1s, hnn, hdist, hL1, hL2]
  · have hms0 : 0 ≤ mulSpace M W := Nat.zero_le _
    have hK : (TM2Spec.fst natEnc polyMulInEnc).spaceOf x ≤ 60 * L := by simp only [tm2Spec_fst_spaceOf]; omega
    have hPin : (TM2Spec.snd natEnc polyMulInEnc).spaceOf x ≤ 60 * L := by simp only [tm2Spec_snd_spaceOf]; omega
    have hNR_s : (TM2Spec.comp (TM2Spec.snd natEnc polyMulInEnc)
        (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc))).spaceOf x ≤ 180 * L := by
      have hf : (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)).spaceOf x.2 ≤ 50 * L := by
        simp only [tm2Spec_fst_spaceOf]; omega
      exact comp_s_flat _ _ x hPin hf (l := 40 * L) (s := 180 * L) (by omega) (by omega) (by omega)
    have hPQ_s : (TM2Spec.comp (TM2Spec.snd natEnc polyMulInEnc)
        (TM2Spec.snd nat2Enc (pairBitEnc polyEnc polyEnc))).spaceOf x ≤ 180 * L := by
      have hs : (TM2Spec.snd nat2Enc (pairBitEnc polyEnc polyEnc)).spaceOf x.2 ≤ 50 * L := by
        simp only [tm2Spec_snd_spaceOf]; omega
      exact comp_s_flat _ _ x hPin hs (l := 40 * L) (s := 180 * L) (by omega) (by omega) (by omega)
    have hN := comp_s_flat _ (TM2Spec.fst natEnc natEnc) x hNR_s
      (by simp only [tm2Spec_fst_spaceOf]; omega : (TM2Spec.fst natEnc natEnc).spaceOf x.2.1 ≤ 15 * L)
      (l := 26 * L) (s := 250 * L) (by dsimp only [L] at hIn hNR ⊢; omega) (by omega) (by omega)
    have hR := comp_s_flat _ (TM2Spec.snd natEnc natEnc) x hNR_s
      (by simp only [tm2Spec_snd_spaceOf]; omega : (TM2Spec.snd natEnc natEnc).spaceOf x.2.1 ≤ 15 * L)
      (l := 26 * L) (s := 250 * L) (by dsimp only [L] at hIn hNR ⊢; omega) (by omega) (by omega)
    have hC0 : (TM2Spec.const (pairBitEnc natEnc polyMulInEnc) natEnc 0).spaceOf x ≤ 25 * L := by
      simp only [tm2Spec_const_spaceOf, natEnc_length_zero]; omega
    have hR0 := pair_s_flat _ _ x hR hC0 (l := 22 * L) (s := 400 * L)
      (by simp only [natEnc_length_zero]; dsimp only [L] at hIn ⊢; omega) (by omega) (by omega)
    have hNRp := pair_s_flat _ _ x hN hR (l := 22 * L) (s := 400 * L) (by dsimp only [L] at hIn ⊢; omega) (by omega) (by omega)
    have hKNR := pair_s_flat _ _ x hK hNRp (l := 26 * L) (s := 600 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L] at hIn ⊢; omega) (by omega) (by omega)
    have hCtx := pair_s_flat _ _ x hKNR hPQ_s (l := 36 * L) (s := 800 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L] at hIn hPQ ⊢; omega) (by omega) (by omega)
    have hInit := pair_s_flat _ _ x hR0 hCtx (l := 52 * L) (s := 1200 * L)
      (by simp only [pairBitEnc_length, natEnc_length_zero]; dsimp only [L]; omega) (by omega) (by omega)
    have hLoop : (tmPolyMulCoeffLoop M).spaceOf s0 ≤ mulSpace M W + 1400000 * L := by
      unfold tmPolyMulCoeffLoop
      rw [tmLoopBounded_spaceOf]
      dsimp only
      have hOutL' : (natEnc (polyMulCoeffAux s0.2.1.2.1 s0.2.1.2.2 s0.2.1.1 s0.2.2.1 s0.2.2.2 s0.1.1 s0.1.2)).length ≤ L :=
        hOutL
      have hm1 : max (polyMulStateEnc s0).length
          (natEnc (polyMulCoeffAux s0.2.1.2.1 s0.2.1.2.2 s0.2.1.1 s0.2.2.1 s0.2.2.2 s0.1.1 s0.1.2)).length ≤ 36 * L :=
        max_le hS0 (by omega)
      have h45 : 450000 * ((natEnc s0.1.1).length + (natEnc s0.1.2).length + (natEnc s0.2.1.1).length +
          2 * (natEnc s0.2.1.2.1).length + (natEnc s0.2.1.2.2).length +
          (polyEnc s0.2.2.1).length + (polyEnc s0.2.2.2).length + 1) ≤ 1350000 * L := by
        linarith only [hLs0]
      have hW_eq : mulSpace M (maxNatEncLen s0.2.2.1 + maxNatEncLen s0.2.2.2) = mulSpace M W := rfl
      rw [hW_eq]
      have hm2 : max (mulSpace M W + 450000 * ((natEnc s0.1.1).length + (natEnc s0.1.2).length + (natEnc s0.2.1.1).length +
            2 * (natEnc s0.2.1.2.1).length + (natEnc s0.2.1.2.2).length +
            (polyEnc s0.2.2.1).length + (polyEnc s0.2.2.2).length + 1))
          (max (polyMulStateEnc s0).length
            (natEnc (polyMulCoeffAux s0.2.1.2.1 s0.2.1.2.2 s0.2.1.1 s0.2.2.1 s0.2.2.2 s0.1.1 s0.1.2)).length) ≤
          mulSpace M W + 1350000 * L :=
        max_le (by linarith only [h45]) (by linarith only [hm1, hms0])
      linarith only [hm2, hS0, hOutL', hL1]
    exact comp_s_flat _ (tmPolyMulCoeffLoop M) x hInit hLoop (l := 60 * L) (s := mulSpace M W + 1500000 * L)
      (by change (pairBitEnc natEnc polyMulInEnc x).length + (polyMulStateEnc s0).length +
            (natEnc (polyMulCoeffList x.2.1.1 x.2.1.2 x.1 x.2.2.1 x.2.2.2)).length + 1 ≤ 60 * L
          omega)
      (by linarith only [hms0]) (by linarith only [hms0])

attribute [irreducible] tmPolyMulCoeff

private def polyMulList (n r : ℕ) (p q : List ℕ) : List ℕ :=
  (List.range r).map fun k => polyMulCoeffList n r k p q

private noncomputable def tmPolyMulBuild (M : MulSpec) :
    TM2Spec (pairBitEnc natEnc polyMulInEnc) polyEnc
      (fun x => (List.range x.1).map (fun k => polyMulCoeffList x.2.1.1 x.2.1.2 k x.2.2.1 x.2.2.2)) :=
  tmBuildList (tmPolyMulCoeff M)
    (fun x =>
      let L := (natEnc x.1).length + (natEnc x.2.1.1).length + (natEnc x.2.1.2).length +
        (polyEnc x.2.2.1).length + (polyEnc x.2.2.2).length + 1
      let W := maxNatEncLen x.2.2.1 + maxNatEncLen x.2.2.2
      (x.2.1.2 + 1) * (200000 * mulTimeBound M W + 4 * 10 ^ 15 * L ^ 2))
    (fun x =>
      let L := (natEnc x.1).length + (natEnc x.2.1.1).length + (natEnc x.2.1.2).length +
        (polyEnc x.2.2.1).length + (polyEnc x.2.2.2).length + 1
      let W := maxNatEncLen x.2.2.1 + maxNatEncLen x.2.2.2
      mulSpace M W + 1500000 * L)
    (fun x => (natEnc x.2.1.1).length)
    (fun k r ctx hlt => by
      have hkL : (natEnc k).length ≤ (natEnc r).length := natEnc_length_mono (Nat.le_of_lt hlt)
      have h := (tmPolyMulCoeff_cost M (k, ctx)).1
      dsimp only at h ⊢
      have hLle : (natEnc k).length + (natEnc ctx.1.1).length + (natEnc ctx.1.2).length +
          (polyEnc ctx.2.1).length + (polyEnc ctx.2.2).length + 1 ≤
          (natEnc r).length + (natEnc ctx.1.1).length + (natEnc ctx.1.2).length +
          (polyEnc ctx.2.1).length + (polyEnc ctx.2.2).length + 1 := by omega
      have hsq := Nat.pow_le_pow_left hLle 2
      exact le_trans h (Nat.mul_le_mul_left _ (by linarith only [hsq])))
    (fun k r ctx hlt => by
      have hkL : (natEnc k).length ≤ (natEnc r).length := natEnc_length_mono (Nat.le_of_lt hlt)
      have h := (tmPolyMulCoeff_cost M (k, ctx)).2
      dsimp only at h ⊢; linarith only [h, hkL])
    (fun k r ctx _ => by
      by_cases hn0 : ctx.1.1 = 0
      · simp [polyMulCoeffList, polyMulCoeffAux, hn0]
      · exact natEnc_length_mono (Nat.le_of_lt (polyMulCoeffList_lt hn0)))

private lemma tmPolyMulBuild_cost (M : MulSpec) (x : ℕ × PolyMulIn) :
    let L := (natEnc x.1).length + (natEnc x.2.1.1).length + (natEnc x.2.1.2).length +
      (polyEnc x.2.2.1).length + (polyEnc x.2.2.2).length + 1
    let W := maxNatEncLen x.2.2.1 + maxNatEncLen x.2.2.2
    let Lm := (natEnc x.1).length + x.1 * (2 * (natEnc x.2.1.1).length + 2) +
      (polyMulInEnc x.2).length + (natEnc x.2.1.1).length + 1
    (tmPolyMulBuild M).timeOf x ≤
      (x.1 + 1) * (512 * ((x.2.1.2 + 1) * (200000 * mulTimeBound M W + 4 * 10 ^ 15 * L ^ 2)) + 3700000 * Lm) ∧
    (tmPolyMulBuild M).spaceOf x ≤ mulSpace M W + 1500000 * L + 3200 * Lm :=
  tmBuildList_cost (tmPolyMulCoeff M) _ _ _ _ _ _ x

attribute [irreducible] tmPolyMulBuild

private noncomputable def tmPolyMulModCyclic (M : MulSpec) :
    TM2Spec polyMulInEnc polyEnc (fun x => polyMulList x.1.1 x.1.2 x.2.1 x.2.2) :=
  let pR := TM2Spec.comp (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.snd natEnc natEnc)
  let m := TM2Spec.comp (TM2Spec.pair pR (TM2Spec.id polyMulInEnc)) (tmPolyMulBuild M)
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmPolyMulModCyclic_cost (M : MulSpec) (x : PolyMulIn) :
    let L := (natEnc x.1.1).length + (natEnc x.1.2).length + (polyEnc x.2.1).length + (polyEnc x.2.2).length + 1
    let W := maxNatEncLen x.2.1 + maxNatEncLen x.2.2
    let M2 := mulTimeBound M W
    (tmPolyMulModCyclic M).timeOf x ≤ (x.1.2 + 1) ^ 2 * (10 ^ 9 * M2 + 3 * 10 ^ 19 * L ^ 2) ∧
    (tmPolyMulModCyclic M).spaceOf x ≤ mulSpace M W + 4000000 * ((x.1.2 + 1) * L) := by
  intro L W M2
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hL2 : L ≤ L ^ 2 := by nlinarith only [hL1]
  have hNR : (nat2Enc x.1).length ≤ 4 * L := by simp only [nat2Enc_length, L]; omega
  have hPQ : (pairBitEnc polyEnc polyEnc x.2).length ≤ 4 * L := by simp only [pairBitEnc_length, L]; omega
  have hIn : (pairBitEnc nat2Enc (pairBitEnc polyEnc polyEnc) x).length ≤ 14 * L := by
    simp only [pairBitEnc_length]; omega
  have hIn' : (polyMulInEnc x).length ≤ 14 * L := hIn
  have hposR : 1 ≤ x.1.2 + 1 := Nat.succ_pos _
  have hRL0 : 0 ≤ (x.1.2 + 1) * L := Nat.zero_le _
  have hLleRL : L ≤ (x.1.2 + 1) * L := by
    have := Nat.mul_le_mul_right L hposR; rwa [Nat.one_mul] at this
  have hOutL : (polyEnc ((List.range x.1.2).map fun k => polyMulCoeffList x.1.1 x.1.2 k x.2.1 x.2.2)).length ≤
      4 * ((x.1.2 + 1) * L) := by
    have hmem : ∀ c ∈ (List.range x.1.2).map (fun k => polyMulCoeffList x.1.1 x.1.2 k x.2.1 x.2.2),
        (natEnc c).length ≤ (natEnc x.1.1).length := by
      intro c hc
      rcases List.mem_map.mp hc with ⟨k, _, rfl⟩
      by_cases hn0 : x.1.1 = 0
      · unfold polyMulCoeffList; rw [polyMulCoeffAux]; simp [hn0]
      · exact natEnc_length_mono (Nat.le_of_lt (polyMulCoeffList_lt hn0))
    have h1 := polyEnc_length_le hmem
    simp only [List.length_map, List.length_range] at h1
    have h2 : x.1.2 * (2 * (natEnc x.1.1).length + 2) ≤ (x.1.2 + 1) * (4 * L) :=
      Nat.mul_le_mul (Nat.le_succ _) (by dsimp only [L]; omega)
    have h3 : (x.1.2 + 1) * (4 * L) = 4 * ((x.1.2 + 1) * L) := by ring
    linarith only [h1, h2, h3]
  have hLm_le : (natEnc x.1.2).length + x.1.2 * (2 * (natEnc x.1.1).length + 2) +
      (polyMulInEnc x).length + (natEnc x.1.1).length + 1 ≤ 20 * ((x.1.2 + 1) * L) := by
    have h1 : x.1.2 * (2 * (natEnc x.1.1).length + 2) ≤ 4 * ((x.1.2 + 1) * L) := by
      have ha := Nat.mul_le_mul (Nat.le_succ x.1.2) (by dsimp only [L]; omega : 2 * (natEnc x.1.1).length + 2 ≤ 4 * L)
      have hb : (x.1.2 + 1) * (4 * L) = 4 * ((x.1.2 + 1) * L) := by ring
      linarith only [ha, hb]
    have h2 : (natEnc x.1.2).length + (polyMulInEnc x).length + (natEnc x.1.1).length + 1 ≤ 16 * L := by
      dsimp only [L] at hIn ⊢; omega
    linarith only [h1, h2, hLleRL]
  have hCompLen : (polyMulInEnc x).length + (pairBitEnc natEnc polyMulInEnc (x.1.2, x)).length +
      (polyEnc ((List.range x.1.2).map fun k => polyMulCoeffList x.1.1 x.1.2 k x.2.1 x.2.2)).length + 1 ≤
      40 * ((x.1.2 + 1) * L) := by
    have h1 : (polyMulInEnc x).length + (pairBitEnc natEnc polyMulInEnc (x.1.2, x)).length + 1 ≤ 34 * L := by
      simp only [pairBitEnc_length]; dsimp only [L] at hIn ⊢; omega
    linarith only [h1, hOutL, hLleRL]
  dsimp only [tmPolyMulModCyclic, TM2Spec.weaken]
  constructor
  · have hNR_t : (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)).timeOf x ≤ 80 * L := by
      simp only [tm2Spec_fst_timeOf]; omega
    have hR : (TM2Spec.comp (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.snd natEnc natEnc)).timeOf x ≤ 700 * L := by
      have hs : (TM2Spec.snd natEnc natEnc).timeOf x.1 ≤ 20 * L := by simp only [tm2Spec_snd_timeOf]; omega
      refine le_trans (comp_t _ _ x hNR_t hs (l := 22 * L) (by dsimp only [L] at hIn hNR ⊢; omega)) ?_; omega
    have hId : (TM2Spec.id polyMulInEnc).timeOf x ≤ 80 * L := by simp only [tm2Spec_id_timeOf]; omega
    have hPair := pair_t _ (TM2Spec.id polyMulInEnc) x hR hId (l := 34 * L) (by dsimp only [L] at hIn ⊢; omega)
    have hBuild : (tmPolyMulBuild M).timeOf (x.1.2, x) ≤ (x.1.2 + 1) ^ 2 * (2 * 10 ^ 8 * M2 + 10 ^ 19 * L ^ 2) := by
      have h := (tmPolyMulBuild_cost M (x.1.2, x)).1
      dsimp only at h
      have hL2x : (natEnc x.1.2).length + (natEnc x.1.1).length + (natEnc x.1.2).length +
          (polyEnc x.2.1).length + (polyEnc x.2.2).length + 1 ≤ 2 * L := by dsimp only [L]; omega
      have hL2sq : ((natEnc x.1.2).length + (natEnc x.1.1).length + (natEnc x.1.2).length +
          (polyEnc x.2.1).length + (polyEnc x.2.2).length + 1) ^ 2 ≤ 4 * L ^ 2 := by nlinarith only [hL2x]
      have hM2_eq : mulTimeBound M (maxNatEncLen x.2.1 + maxNatEncLen x.2.2) = M2 := rfl
      rw [hM2_eq] at h
      have h1 : (x.1.2 + 1) * (200000 * M2 + 4 * 10 ^ 15 * ((natEnc x.1.2).length + (natEnc x.1.1).length +
            (natEnc x.1.2).length + (polyEnc x.2.1).length + (polyEnc x.2.2).length + 1) ^ 2) ≤
          (x.1.2 + 1) * (200000 * M2 + 16 * 10 ^ 15 * L ^ 2) :=
        Nat.mul_le_mul_left _ (by linarith only [hL2sq])
      have hLm2 : 3700000 * ((natEnc x.1.2).length + x.1.2 * (2 * (natEnc x.1.1).length + 2) +
          (polyMulInEnc x).length + (natEnc x.1.1).length + 1) ≤ (x.1.2 + 1) * (80000000 * L ^ 2) := by
        have ha : 3700000 * ((natEnc x.1.2).length + x.1.2 * (2 * (natEnc x.1.1).length + 2) +
            (polyMulInEnc x).length + (natEnc x.1.1).length + 1) ≤ 80000000 * ((x.1.2 + 1) * L) := by
          linarith only [hLm_le, hRL0]
        have hb : (x.1.2 + 1) * L ≤ (x.1.2 + 1) * L ^ 2 := Nat.mul_le_mul_left _ hL2
        have hc : (x.1.2 + 1) * (80000000 * L ^ 2) = 80000000 * ((x.1.2 + 1) * L ^ 2) := by ring
        linarith only [ha, hb, hc]
      have hinner : 512 * ((x.1.2 + 1) * (200000 * M2 + 4 * 10 ^ 15 * ((natEnc x.1.2).length + (natEnc x.1.1).length +
            (natEnc x.1.2).length + (polyEnc x.2.1).length + (polyEnc x.2.2).length + 1) ^ 2)) +
          3700000 * ((natEnc x.1.2).length + x.1.2 * (2 * (natEnc x.1.1).length + 2) +
            (polyMulInEnc x).length + (natEnc x.1.1).length + 1) ≤
          (x.1.2 + 1) * (2 * 10 ^ 8 * M2 + 10 ^ 19 * L ^ 2) := by
        have hdist : (x.1.2 + 1) * (2 * 10 ^ 8 * M2 + 10 ^ 19 * L ^ 2) =
            512 * ((x.1.2 + 1) * (200000 * M2 + 16 * 10 ^ 15 * L ^ 2)) +
              (x.1.2 + 1) * (80000000 * L ^ 2) +
                (x.1.2 + 1) * (97600000 * M2 + 1807999999920000000 * L ^ 2) := by ring
        have hnn : 0 ≤ (x.1.2 + 1) * (97600000 * M2 + 1807999999920000000 * L ^ 2) := Nat.zero_le _
        linarith only [h1, hLm2, hdist, hnn]
      have hprod := Nat.mul_le_mul_left (x.1.2 + 1) hinner
      have hsq : (x.1.2 + 1) * ((x.1.2 + 1) * (2 * 10 ^ 8 * M2 + 10 ^ 19 * L ^ 2)) =
          (x.1.2 + 1) ^ 2 * (2 * 10 ^ 8 * M2 + 10 ^ 19 * L ^ 2) := by ring
      exact le_trans h (le_trans hprod (le_of_eq hsq))
    refine le_trans (comp_t _ (tmPolyMulBuild M) x hPair hBuild (l := 40 * ((x.1.2 + 1) * L)) hCompLen) ?_
    have hRsq : 1 ≤ (x.1.2 + 1) ^ 2 := by nlinarith only [hposR]
    have hRLsq : (x.1.2 + 1) * L ≤ (x.1.2 + 1) ^ 2 * L ^ 2 :=
      Nat.mul_le_mul (by nlinarith only [hposR]) hL2
    have hLsq1 : L ^ 2 ≤ (x.1.2 + 1) ^ 2 * L ^ 2 := by
      have := Nat.mul_le_mul_right (L ^ 2) hRsq; rwa [Nat.one_mul] at this
    have hdist : (x.1.2 + 1) ^ 2 * (10 ^ 9 * M2 + 3 * 10 ^ 19 * L ^ 2) =
        2 * ((x.1.2 + 1) ^ 2 * (2 * 10 ^ 8 * M2 + 10 ^ 19 * L ^ 2)) +
          (x.1.2 + 1) ^ 2 * (6 * 10 ^ 8 * M2 + 9 * 10 ^ 18 * L ^ 2) +
            10 ^ 18 * ((x.1.2 + 1) ^ 2 * L ^ 2) := by ring
    have hnn : 0 ≤ (x.1.2 + 1) ^ 2 * (6 * 10 ^ 8 * M2 + 9 * 10 ^ 18 * L ^ 2) := Nat.zero_le _
    linarith only [hL1, hL2, hRLsq, hLsq1, hdist, hnn]
  · have hms0 : 0 ≤ mulSpace M W := Nat.zero_le _
    have hNR_s : (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)).spaceOf x ≤ 50 * L := by
      simp only [tm2Spec_fst_spaceOf]; omega
    have hR : (TM2Spec.comp (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.snd natEnc natEnc)).spaceOf x ≤ 120 * L := by
      have hs : (TM2Spec.snd natEnc natEnc).spaceOf x.1 ≤ 15 * L := by simp only [tm2Spec_snd_spaceOf]; omega
      exact comp_s_flat _ _ x hNR_s hs (l := 22 * L) (s := 120 * L) (by dsimp only [L] at hIn hNR ⊢; omega) (by omega) (by omega)
    have hId : (TM2Spec.id polyMulInEnc).spaceOf x ≤ 50 * L := by simp only [tm2Spec_id_spaceOf]; omega
    have hPair := pair_s_flat _ (TM2Spec.id polyMulInEnc) x hR hId (l := 34 * L) (s := 320 * L)
      (by dsimp only [L] at hIn ⊢; omega) (by omega) (by omega)
    have hBuild : (tmPolyMulBuild M).spaceOf (x.1.2, x) ≤ mulSpace M W + 3500000 * ((x.1.2 + 1) * L) := by
      have h := (tmPolyMulBuild_cost M (x.1.2, x)).2
      dsimp only at h
      have hL2x : (natEnc x.1.2).length + (natEnc x.1.1).length + (natEnc x.1.2).length +
          (polyEnc x.2.1).length + (polyEnc x.2.2).length + 1 ≤ 2 * L := by dsimp only [L]; omega
      linarith only [h, hL2x, hLm_le, hLleRL]
    exact comp_s_flat _ (tmPolyMulBuild M) x hPair hBuild (l := 40 * ((x.1.2 + 1) * L))
      (s := mulSpace M W + 4000000 * ((x.1.2 + 1) * L)) hCompLen
      (by linarith only [hms0, hLleRL, hRL0]) (by linarith only [hms0, hRL0])

attribute [irreducible] tmPolyMulModCyclic

/-! ### Cyclic Polynomial Binary Exponentiation `tmPolyPowModCyclic` -/

private lemma polyXExpPlusCList_length (n r a e : ℕ) : (polyXExpPlusCList n r a e).length = r := by
  simp [polyXExpPlusCList]

private lemma polyXExpPlusCList_lt {n r a e c : ℕ} (hn : n ≠ 0) (hc : c ∈ polyXExpPlusCList n r a e) : c < n := by
  rcases List.mem_map.mp hc with ⟨j, _, rfl⟩
  exact Nat.mod_lt _ (Nat.pos_of_ne_zero hn)

private lemma polyXExpPlusCList_maxNatEncLen {n r a e : ℕ} (hn : n ≠ 0) :
    maxNatEncLen (polyXExpPlusCList n r a e) ≤ (natEnc n).length :=
  maxNatEncLen_le_of_lt (fun _ hc => polyXExpPlusCList_lt hn hc)

private lemma polyXExpPlusCList_polyEnc_le {n r a e : ℕ} (hn : n ≠ 0) :
    (polyEnc (polyXExpPlusCList n r a e)).length ≤ r * (2 * (natEnc n).length + 2) := by
  have h1 := polyEnc_length_le (xs := polyXExpPlusCList n r a e) (W := (natEnc n).length)
    (fun _ hc => natEnc_length_mono (Nat.le_of_lt (polyXExpPlusCList_lt hn hc)))
  rwa [polyXExpPlusCList_length] at h1

private lemma polyMulList_length (n r : ℕ) (p q : List ℕ) : (polyMulList n r p q).length = r := by
  simp [polyMulList]

private lemma polyMulList_lt {n r : ℕ} {p q : List ℕ} {c : ℕ} (hn : n ≠ 0) (hc : c ∈ polyMulList n r p q) : c < n := by
  rcases List.mem_map.mp hc with ⟨k, _, rfl⟩
  exact polyMulCoeffList_lt hn

private lemma polyMulList_maxNatEncLen (n r : ℕ) (p q : List ℕ) :
    maxNatEncLen (polyMulList n r p q) ≤ (natEnc n).length := by
  refine maxNatEncLen_le_of_mem fun c hc => ?_
  rcases List.mem_map.mp hc with ⟨k, _, rfl⟩
  by_cases hn0 : n = 0
  · simp [polyMulCoeffList, polyMulCoeffAux, hn0]
  · exact natEnc_length_mono (Nat.le_of_lt (polyMulCoeffList_lt hn0))

private lemma polyMulList_polyEnc_le (n r : ℕ) (p q : List ℕ) :
    (polyEnc (polyMulList n r p q)).length ≤ r * (2 * (natEnc n).length + 2) := by
  have h1 := polyEnc_length_le (xs := polyMulList n r p q) (W := (natEnc n).length) (fun c hc => by
    rcases List.mem_map.mp hc with ⟨k, _, rfl⟩
    by_cases hn0 : n = 0
    · simp [polyMulCoeffList, polyMulCoeffAux, hn0]
    · exact natEnc_length_mono (Nat.le_of_lt (polyMulCoeffList_lt hn0)))
  rwa [polyMulList_length] at h1

private abbrev PolyPowState := (ℕ × (ℕ × ℕ)) × (List ℕ × List ℕ)
private abbrev polyPowStateEnc : PolyPowState → List Bool :=
  pairBitEnc nat3Enc (pairBitEnc polyEnc polyEnc)

private def polyPowStepFn (s : PolyPowState) : PolyPowState ⊕ List ℕ :=
  if decide (s.1.1 = 0) then .inr s.2.1
  else
    let acc' := if decide (s.1.1 % 2 = 1) then polyMulList s.1.2.1 s.1.2.2 s.2.1 s.2.2 else s.2.1
    let base' := polyMulList s.1.2.1 s.1.2.2 s.2.2 s.2.2
    .inl ((s.1.1 / 2, s.1.2), (acc', base'))

private def polyPowAux (n r : ℕ) (acc base : List ℕ) (e : ℕ) : List ℕ :=
  if _h : e = 0 then acc
  else polyPowAux n r
    (if decide (e % 2 = 1) then polyMulList n r acc base else acc)
    (polyMulList n r base base) (e / 2)
termination_by e
decreasing_by omega

private def polyPowList (n r a e : ℕ) : List ℕ :=
  if decide (n = 0) then []
  else polyPowAux n r (polyXExpPlusCList n r 0 0) (polyXExpPlusCList n r a 1) e

private noncomputable def tmPolyPowAcc' (M : MulSpec) :
    TM2Spec polyPowStateEnc polyEnc
      (fun s => if decide (s.1.1 % 2 = 1) then polyMulList s.1.2.1 s.1.2.2 s.2.1 s.2.2 else s.2.1) :=
  let pENR := TM2Spec.fst nat3Enc (pairBitEnc polyEnc polyEnc)
  let pAB := TM2Spec.snd nat3Enc (pairBitEnc polyEnc polyEnc)
  let pE := TM2Spec.comp pENR (TM2Spec.fst natEnc nat2Enc)
  let pNR := TM2Spec.comp pENR (TM2Spec.snd natEnc nat2Enc)
  let pAcc := TM2Spec.comp pAB (TM2Spec.fst polyEnc polyEnc)
  let mOdd := TM2Spec.comp pE tmNatMod2
  let mMul := TM2Spec.comp (TM2Spec.pair pNR pAB) (tmPolyMulModCyclic M)
  let m := TM2Spec.cond mOdd mMul pAcc
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmPolyPowAcc'_cost (M : MulSpec) (s : PolyPowState) :
    let L := (natEnc s.1.1).length + (natEnc s.1.2.1).length + (natEnc s.1.2.2).length +
      (polyEnc s.2.1).length + (polyEnc s.2.2).length + 1
    let W := 2 * max (maxNatEncLen s.2.1) (maxNatEncLen s.2.2)
    let M2 := mulTimeBound M W
    (tmPolyPowAcc' M).timeOf s ≤ (s.1.2.2 + 1) ^ 2 * (10 ^ 10 * M2 + 2 * 10 ^ 20 * L ^ 2) ∧
    (tmPolyPowAcc' M).spaceOf s ≤ mulSpace M W + 4500000 * ((s.1.2.2 + 1) * L) := by
  intro L W M2
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hL2 : L ≤ L ^ 2 := by nlinarith only [hL1]
  have hposR : 1 ≤ s.1.2.2 + 1 := Nat.succ_pos _
  have hRsq : 1 ≤ (s.1.2.2 + 1) ^ 2 := by nlinarith only [hposR]
  have hRL0 : 0 ≤ (s.1.2.2 + 1) * L := Nat.zero_le _
  have hLleRL : L ≤ (s.1.2.2 + 1) * L := by
    have := Nat.mul_le_mul_right L hposR; rwa [Nat.one_mul] at this
  have hRLsq : (s.1.2.2 + 1) * L ≤ (s.1.2.2 + 1) ^ 2 * L ^ 2 :=
    Nat.mul_le_mul (by nlinarith only [hposR]) hL2
  have hLsq1 : L ^ 2 ≤ (s.1.2.2 + 1) ^ 2 * L ^ 2 := by
    have := Nat.mul_le_mul_right (L ^ 2) hRsq; rwa [Nat.one_mul] at this
  have hENR : (nat3Enc s.1).length ≤ 10 * L := by simp only [nat3Enc_length, L]; omega
  have hENR' : (pairBitEnc natEnc nat2Enc s.1).length ≤ 10 * L := hENR
  have hNR : (nat2Enc s.1.2).length ≤ 4 * L := by simp only [nat2Enc_length, L]; omega
  have hAB : (pairBitEnc polyEnc polyEnc s.2).length ≤ 4 * L := by simp only [pairBitEnc_length, L]; omega
  have hIn : (pairBitEnc nat3Enc (pairBitEnc polyEnc polyEnc) s).length ≤ 26 * L := by
    simp only [pairBitEnc_length]; omega
  have hIn' : (polyPowStateEnc s).length ≤ 26 * L := hIn
  have hMulOut : (polyEnc (polyMulList s.1.2.1 s.1.2.2 s.2.1 s.2.2)).length ≤ 4 * ((s.1.2.2 + 1) * L) := by
    have h1 := polyMulList_polyEnc_le s.1.2.1 s.1.2.2 s.2.1 s.2.2
    have h2 : s.1.2.2 * (2 * (natEnc s.1.2.1).length + 2) ≤ (s.1.2.2 + 1) * (4 * L) :=
      Nat.mul_le_mul (Nat.le_succ _) (by dsimp only [L]; omega)
    have h3 : (s.1.2.2 + 1) * (4 * L) = 4 * ((s.1.2.2 + 1) * L) := by ring
    linarith only [h1, h2, h3]
  have hOutL : (polyEnc (if decide (s.1.1 % 2 = 1) then polyMulList s.1.2.1 s.1.2.2 s.2.1 s.2.2 else s.2.1)).length ≤
      4 * ((s.1.2.2 + 1) * L) := by
    split_ifs
    · exact hMulOut
    · have : (polyEnc s.2.1).length ≤ L := by dsimp only [L]; omega
      linarith only [this, hLleRL]
  have hWle : maxNatEncLen s.2.1 + maxNatEncLen s.2.2 ≤ W := by
    dsimp only [W]; have := le_max_left (maxNatEncLen s.2.1) (maxNatEncLen s.2.2)
    have := le_max_right (maxNatEncLen s.2.1) (maxNatEncLen s.2.2); omega
  have hMmono : mulTimeBound M (maxNatEncLen s.2.1 + maxNatEncLen s.2.2) ≤ M2 := mulTimeBound_mono M hWle
  have hSmono : mulSpace M (maxNatEncLen s.2.1 + maxNatEncLen s.2.2) ≤ mulSpace M W :=
    Nat.mul_le_mul_right _ hMmono
  have hMulIn : (polyMulInEnc (s.1.2, s.2)).length ≤ 14 * L := by
    dsimp only [polyMulInEnc]; simp only [pairBitEnc_length]; omega
  dsimp only [tmPolyPowAcc', TM2Spec.weaken]
  constructor
  · have hENR_t : (TM2Spec.fst nat3Enc (pairBitEnc polyEnc polyEnc)).timeOf s ≤ 140 * L := by
      simp only [tm2Spec_fst_timeOf]; omega
    have hAB_t : (TM2Spec.snd nat3Enc (pairBitEnc polyEnc polyEnc)).timeOf s ≤ 140 * L := by
      simp only [tm2Spec_snd_timeOf]; omega
    have hE_t : (TM2Spec.comp (TM2Spec.fst nat3Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.fst natEnc nat2Enc)).timeOf s ≤ 1600 * L := by
      have hf : (TM2Spec.fst natEnc nat2Enc).timeOf s.1 ≤ 60 * L := by simp only [tm2Spec_fst_timeOf]; omega
      refine le_trans (comp_t _ _ s hENR_t hf (l := 40 * L) (by dsimp only [L] at hIn hENR' ⊢; omega)) ?_; omega
    have hNR_t : (TM2Spec.comp (TM2Spec.fst nat3Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.snd natEnc nat2Enc)).timeOf s ≤ 1600 * L := by
      have hs : (TM2Spec.snd natEnc nat2Enc).timeOf s.1 ≤ 60 * L := by simp only [tm2Spec_snd_timeOf]; omega
      refine le_trans (comp_t _ _ s hENR_t hs (l := 44 * L) (by dsimp only [L] at hIn hENR' hNR ⊢; omega)) ?_; omega
    have hAcc_t : (TM2Spec.comp (TM2Spec.snd nat3Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.fst polyEnc polyEnc)).timeOf s ≤ 1400 * L := by
      have hf : (TM2Spec.fst polyEnc polyEnc).timeOf s.2 ≤ 20 * L := by simp only [tm2Spec_fst_timeOf]; omega
      refine le_trans (comp_t _ _ s hAB_t hf (l := 34 * L) (by dsimp only [L] at hIn hAB ⊢; omega)) ?_; omega
    have hOdd_t := le_trans (comp_t _ tmNatMod2 s hE_t
      (by have h := tmNatMod2_timeOf_le s.1.1; dsimp only [L] at h ⊢; omega : tmNatMod2.timeOf s.1.1 ≤ 10 * L)
      (l := 30 * L) (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L] at hIn ⊢; omega)) (by omega : _ ≤ 4000 * L)
    have hPair_t := pair_t _ _ s hNR_t hAB_t (l := 36 * L) (by omega)
    have hMul_raw : (tmPolyMulModCyclic M).timeOf (s.1.2, s.2) ≤ (s.1.2.2 + 1) ^ 2 * (10 ^ 9 * M2 + 3 * 10 ^ 19 * L ^ 2) := by
      have h := (tmPolyMulModCyclic_cost M (s.1.2, s.2)).1
      dsimp only at h
      have hle : (natEnc s.1.2.1).length + (natEnc s.1.2.2).length + (polyEnc s.2.1).length + (polyEnc s.2.2).length + 1 ≤ L := by
        dsimp only [L]; omega
      have hsq : ((natEnc s.1.2.1).length + (natEnc s.1.2.2).length + (polyEnc s.2.1).length + (polyEnc s.2.2).length + 1) ^ 2 ≤ L ^ 2 := by
        nlinarith only [hle]
      exact le_trans h (Nat.mul_le_mul_left _ (by linarith only [hMmono, hsq]))
    have hMul_t := comp_t _ (tmPolyMulModCyclic M) s hPair_t hMul_raw (l := 48 * ((s.1.2.2 + 1) * L))
      (by dsimp only; linarith only [hIn, hMulIn, hMulOut, hLleRL, hL1])
    have hMul_t' : (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.fst nat3Enc (pairBitEnc polyEnc polyEnc))
          (TM2Spec.snd natEnc nat2Enc)) (TM2Spec.snd nat3Enc (pairBitEnc polyEnc polyEnc)))
        (tmPolyMulModCyclic M)).timeOf s ≤ (s.1.2.2 + 1) ^ 2 * (2 * 10 ^ 9 * M2 + 7 * 10 ^ 19 * L ^ 2) := by
      have hdist : (s.1.2.2 + 1) ^ 2 * (2 * 10 ^ 9 * M2 + 7 * 10 ^ 19 * L ^ 2) =
          2 * ((s.1.2.2 + 1) ^ 2 * (10 ^ 9 * M2 + 3 * 10 ^ 19 * L ^ 2)) +
            10 ^ 19 * ((s.1.2.2 + 1) ^ 2 * L ^ 2) := by ring
      linarith only [hMul_t, hL1, hL2, hRLsq, hLsq1, hdist]
    have hnn : 0 ≤ M2 := Nat.zero_le _
    refine le_trans (cond_t _ _ _ s hOdd_t (t1 := (s.1.2.2 + 1) ^ 2 * (2 * 10 ^ 9 * M2 + 7 * 10 ^ 19 * L ^ 2))
      (by split_ifs
          · exact hMul_t'
          · have hdist : (s.1.2.2 + 1) ^ 2 * (2 * 10 ^ 9 * M2 + 7 * 10 ^ 19 * L ^ 2) =
                (s.1.2.2 + 1) ^ 2 * (2 * 10 ^ 9 * M2) + 7 * 10 ^ 19 * ((s.1.2.2 + 1) ^ 2 * L ^ 2) := by ring
            have hnn2 : 0 ≤ (s.1.2.2 + 1) ^ 2 * (2 * 10 ^ 9 * M2) := Nat.zero_le _
            linarith only [hAcc_t, hL1, hL2, hLsq1, hdist, hnn2])
      (l := 32 * ((s.1.2.2 + 1) * L))
      (by linarith only [hIn, hOutL, hLleRL, hL1])) ?_
    have hdist : (s.1.2.2 + 1) ^ 2 * (10 ^ 10 * M2 + 2 * 10 ^ 20 * L ^ 2) =
        2 * ((s.1.2.2 + 1) ^ 2 * (2 * 10 ^ 9 * M2 + 7 * 10 ^ 19 * L ^ 2)) +
          (s.1.2.2 + 1) ^ 2 * (6 * 10 ^ 9 * M2) + 6 * 10 ^ 19 * ((s.1.2.2 + 1) ^ 2 * L ^ 2) := by ring
    have hnn2 : 0 ≤ (s.1.2.2 + 1) ^ 2 * (6 * 10 ^ 9 * M2) := Nat.zero_le _
    linarith only [hL1, hL2, hRLsq, hLsq1, hdist, hnn2]
  · have hms0 : 0 ≤ mulSpace M W := Nat.zero_le _
    have hENR_s : (TM2Spec.fst nat3Enc (pairBitEnc polyEnc polyEnc)).spaceOf s ≤ 90 * L := by
      simp only [tm2Spec_fst_spaceOf]; omega
    have hAB_s : (TM2Spec.snd nat3Enc (pairBitEnc polyEnc polyEnc)).spaceOf s ≤ 90 * L := by
      simp only [tm2Spec_snd_spaceOf]; omega
    have hE_s : (TM2Spec.comp (TM2Spec.fst nat3Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.fst natEnc nat2Enc)).spaceOf s ≤ 200 * L := by
      have hf : (TM2Spec.fst natEnc nat2Enc).spaceOf s.1 ≤ 40 * L := by simp only [tm2Spec_fst_spaceOf]; omega
      exact comp_s_flat _ _ s hENR_s hf (l := 40 * L) (s := 200 * L) (by dsimp only [L] at hIn hENR' ⊢; omega) (by omega) (by omega)
    have hNR_s : (TM2Spec.comp (TM2Spec.fst nat3Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.snd natEnc nat2Enc)).spaceOf s ≤ 200 * L := by
      have hs : (TM2Spec.snd natEnc nat2Enc).spaceOf s.1 ≤ 40 * L := by simp only [tm2Spec_snd_spaceOf]; omega
      exact comp_s_flat _ _ s hENR_s hs (l := 44 * L) (s := 200 * L) (by dsimp only [L] at hIn hENR' hNR ⊢; omega) (by omega) (by omega)
    have hAcc_s : (TM2Spec.comp (TM2Spec.snd nat3Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.fst polyEnc polyEnc)).spaceOf s ≤ 200 * L := by
      have hf : (TM2Spec.fst polyEnc polyEnc).spaceOf s.2 ≤ 15 * L := by simp only [tm2Spec_fst_spaceOf]; omega
      exact comp_s_flat _ _ s hAB_s hf (l := 34 * L) (s := 200 * L) (by dsimp only [L] at hIn hAB ⊢; omega) (by omega) (by omega)
    have hOdd_s := comp_s_flat _ tmNatMod2 s hE_s
      (by have h := tmNatMod2_spaceOf_le s.1.1; dsimp only [L] at h ⊢; omega : tmNatMod2.spaceOf s.1.1 ≤ 10 * L)
      (l := 30 * L) (s := 300 * L)
      (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L] at hIn ⊢; omega) (by omega) (by omega)
    have hPair_s := pair_s_flat _ _ s hNR_s hAB_s (l := 36 * L) (s := 400 * L) (by omega) (by omega) (by omega)
    have hMul_raw : (tmPolyMulModCyclic M).spaceOf (s.1.2, s.2) ≤ mulSpace M W + 4000000 * ((s.1.2.2 + 1) * L) := by
      have h := (tmPolyMulModCyclic_cost M (s.1.2, s.2)).2
      dsimp only at h
      have hle : (natEnc s.1.2.1).length + (natEnc s.1.2.2).length + (polyEnc s.2.1).length + (polyEnc s.2.2).length + 1 ≤ L := by
        dsimp only [L]; omega
      have hmul := Nat.mul_le_mul_left (s.1.2.2 + 1) hle
      linarith only [h, hSmono, hmul]
    have hMul_s := comp_s_flat _ (tmPolyMulModCyclic M) s hPair_s hMul_raw (l := 48 * ((s.1.2.2 + 1) * L))
      (s := mulSpace M W + 4200000 * ((s.1.2.2 + 1) * L))
      (by dsimp only; linarith only [hIn, hMulIn, hMulOut, hLleRL, hL1])
      (by linarith only [hms0, hLleRL, hRL0]) (by linarith only [hms0, hRL0])
    exact cond_s_flat _ _ _ s hOdd_s (sb := mulSpace M W + 4200000 * ((s.1.2.2 + 1) * L))
      (by split_ifs
          · exact hMul_s
          · linarith only [hAcc_s, hms0, hLleRL, hRL0])
      (l := 32 * ((s.1.2.2 + 1) * L)) (s := mulSpace M W + 4500000 * ((s.1.2.2 + 1) * L))
      (by linarith only [hIn, hOutL, hLleRL, hL1])
      (by linarith only [hms0, hLleRL, hRL0]) (by linarith only [hms0, hRL0])

attribute [irreducible] tmPolyPowAcc'

private noncomputable def tmPolyPowBase' (M : MulSpec) :
    TM2Spec polyPowStateEnc polyEnc (fun s => polyMulList s.1.2.1 s.1.2.2 s.2.2 s.2.2) :=
  let pENR := TM2Spec.fst nat3Enc (pairBitEnc polyEnc polyEnc)
  let pAB := TM2Spec.snd nat3Enc (pairBitEnc polyEnc polyEnc)
  let pNR := TM2Spec.comp pENR (TM2Spec.snd natEnc nat2Enc)
  let pBase := TM2Spec.comp pAB (TM2Spec.snd polyEnc polyEnc)
  let m := TM2Spec.comp (TM2Spec.pair pNR (TM2Spec.pair pBase pBase)) (tmPolyMulModCyclic M)
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmPolyPowBase'_cost (M : MulSpec) (s : PolyPowState) :
    let L := (natEnc s.1.1).length + (natEnc s.1.2.1).length + (natEnc s.1.2.2).length +
      (polyEnc s.2.1).length + (polyEnc s.2.2).length + 1
    let W := 2 * max (maxNatEncLen s.2.1) (maxNatEncLen s.2.2)
    let M2 := mulTimeBound M W
    (tmPolyPowBase' M).timeOf s ≤ (s.1.2.2 + 1) ^ 2 * (10 ^ 10 * M2 + 3 * 10 ^ 20 * L ^ 2) ∧
    (tmPolyPowBase' M).spaceOf s ≤ mulSpace M W + 8500000 * ((s.1.2.2 + 1) * L) := by
  intro L W M2
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hL2 : L ≤ L ^ 2 := by nlinarith only [hL1]
  have hposR : 1 ≤ s.1.2.2 + 1 := Nat.succ_pos _
  have hRsq : 1 ≤ (s.1.2.2 + 1) ^ 2 := by nlinarith only [hposR]
  have hRL0 : 0 ≤ (s.1.2.2 + 1) * L := Nat.zero_le _
  have hLleRL : L ≤ (s.1.2.2 + 1) * L := by
    have := Nat.mul_le_mul_right L hposR; rwa [Nat.one_mul] at this
  have hRLsq : (s.1.2.2 + 1) * L ≤ (s.1.2.2 + 1) ^ 2 * L ^ 2 :=
    Nat.mul_le_mul (by nlinarith only [hposR]) hL2
  have hLsq1 : L ^ 2 ≤ (s.1.2.2 + 1) ^ 2 * L ^ 2 := by
    have := Nat.mul_le_mul_right (L ^ 2) hRsq; rwa [Nat.one_mul] at this
  have hENR : (nat3Enc s.1).length ≤ 10 * L := by simp only [nat3Enc_length, L]; omega
  have hENR' : (pairBitEnc natEnc nat2Enc s.1).length ≤ 10 * L := hENR
  have hNR : (nat2Enc s.1.2).length ≤ 4 * L := by simp only [nat2Enc_length, L]; omega
  have hAB : (pairBitEnc polyEnc polyEnc s.2).length ≤ 4 * L := by simp only [pairBitEnc_length, L]; omega
  have hIn : (pairBitEnc nat3Enc (pairBitEnc polyEnc polyEnc) s).length ≤ 26 * L := by
    simp only [pairBitEnc_length]; omega
  have hBB : (pairBitEnc polyEnc polyEnc (s.2.2, s.2.2)).length ≤ 5 * L := by
    simp only [pairBitEnc_length, L]; omega
  have hMulIn : (polyMulInEnc (s.1.2, (s.2.2, s.2.2))).length ≤ 16 * L := by
    dsimp only [polyMulInEnc]; simp only [pairBitEnc_length]; omega
  have hMulOut : (polyEnc (polyMulList s.1.2.1 s.1.2.2 s.2.2 s.2.2)).length ≤ 4 * ((s.1.2.2 + 1) * L) := by
    have h1 := polyMulList_polyEnc_le s.1.2.1 s.1.2.2 s.2.2 s.2.2
    have h2 : s.1.2.2 * (2 * (natEnc s.1.2.1).length + 2) ≤ (s.1.2.2 + 1) * (4 * L) :=
      Nat.mul_le_mul (Nat.le_succ _) (by dsimp only [L]; omega)
    have h3 : (s.1.2.2 + 1) * (4 * L) = 4 * ((s.1.2.2 + 1) * L) := by ring
    linarith only [h1, h2, h3]
  have hWle : maxNatEncLen s.2.2 + maxNatEncLen s.2.2 ≤ W := by
    dsimp only [W]; have := le_max_right (maxNatEncLen s.2.1) (maxNatEncLen s.2.2); omega
  have hMmono : mulTimeBound M (maxNatEncLen s.2.2 + maxNatEncLen s.2.2) ≤ M2 := mulTimeBound_mono M hWle
  have hSmono : mulSpace M (maxNatEncLen s.2.2 + maxNatEncLen s.2.2) ≤ mulSpace M W :=
    Nat.mul_le_mul_right _ hMmono
  dsimp only [tmPolyPowBase', TM2Spec.weaken]
  constructor
  · have hENR_t : (TM2Spec.fst nat3Enc (pairBitEnc polyEnc polyEnc)).timeOf s ≤ 140 * L := by
      simp only [tm2Spec_fst_timeOf]; omega
    have hAB_t : (TM2Spec.snd nat3Enc (pairBitEnc polyEnc polyEnc)).timeOf s ≤ 140 * L := by
      simp only [tm2Spec_snd_timeOf]; omega
    have hNR_t : (TM2Spec.comp (TM2Spec.fst nat3Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.snd natEnc nat2Enc)).timeOf s ≤ 1600 * L := by
      have hs : (TM2Spec.snd natEnc nat2Enc).timeOf s.1 ≤ 60 * L := by simp only [tm2Spec_snd_timeOf]; omega
      refine le_trans (comp_t _ _ s hENR_t hs (l := 44 * L) (by dsimp only [L] at hIn hENR' hNR ⊢; omega)) ?_; omega
    have hBase_t : (TM2Spec.comp (TM2Spec.snd nat3Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.snd polyEnc polyEnc)).timeOf s ≤ 1400 * L := by
      have hs : (TM2Spec.snd polyEnc polyEnc).timeOf s.2 ≤ 20 * L := by simp only [tm2Spec_snd_timeOf]; omega
      refine le_trans (comp_t _ _ s hAB_t hs (l := 34 * L) (by dsimp only [L] at hIn hAB ⊢; omega)) ?_; omega
    have hBB_t := pair_t _ _ s hBase_t hBase_t (l := 30 * L) (by dsimp only [L] at hIn ⊢; omega)
    have hPair_t := pair_t _ _ s hNR_t hBB_t (l := 38 * L) (by omega)
    have hMul_raw : (tmPolyMulModCyclic M).timeOf (s.1.2, (s.2.2, s.2.2)) ≤
        (s.1.2.2 + 1) ^ 2 * (10 ^ 9 * M2 + 12 * 10 ^ 19 * L ^ 2) := by
      have h := (tmPolyMulModCyclic_cost M (s.1.2, (s.2.2, s.2.2))).1
      dsimp only at h
      have hle : (natEnc s.1.2.1).length + (natEnc s.1.2.2).length + (polyEnc s.2.2).length + (polyEnc s.2.2).length + 1 ≤ 2 * L := by
        dsimp only [L]; omega
      have hsq : ((natEnc s.1.2.1).length + (natEnc s.1.2.2).length + (polyEnc s.2.2).length + (polyEnc s.2.2).length + 1) ^ 2 ≤ 4 * L ^ 2 := by
        nlinarith only [hle]
      exact le_trans h (Nat.mul_le_mul_left _ (by linarith only [hMmono, hsq]))
    refine le_trans (comp_t _ (tmPolyMulModCyclic M) s hPair_t hMul_raw (l := 50 * ((s.1.2.2 + 1) * L))
      (by dsimp only; linarith only [hIn, hMulIn, hMulOut, hLleRL, hL1])) ?_
    have hdist : (s.1.2.2 + 1) ^ 2 * (10 ^ 10 * M2 + 3 * 10 ^ 20 * L ^ 2) =
        2 * ((s.1.2.2 + 1) ^ 2 * (10 ^ 9 * M2 + 12 * 10 ^ 19 * L ^ 2)) +
          (s.1.2.2 + 1) ^ 2 * (8 * 10 ^ 9 * M2) + 6 * 10 ^ 19 * ((s.1.2.2 + 1) ^ 2 * L ^ 2) := by ring
    have hnn2 : 0 ≤ (s.1.2.2 + 1) ^ 2 * (8 * 10 ^ 9 * M2) := Nat.zero_le _
    linarith only [hL1, hL2, hRLsq, hLsq1, hdist, hnn2]
  · have hms0 : 0 ≤ mulSpace M W := Nat.zero_le _
    have hENR_s : (TM2Spec.fst nat3Enc (pairBitEnc polyEnc polyEnc)).spaceOf s ≤ 90 * L := by
      simp only [tm2Spec_fst_spaceOf]; omega
    have hAB_s : (TM2Spec.snd nat3Enc (pairBitEnc polyEnc polyEnc)).spaceOf s ≤ 90 * L := by
      simp only [tm2Spec_snd_spaceOf]; omega
    have hNR_s : (TM2Spec.comp (TM2Spec.fst nat3Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.snd natEnc nat2Enc)).spaceOf s ≤ 200 * L := by
      have hs : (TM2Spec.snd natEnc nat2Enc).spaceOf s.1 ≤ 40 * L := by simp only [tm2Spec_snd_spaceOf]; omega
      exact comp_s_flat _ _ s hENR_s hs (l := 44 * L) (s := 200 * L) (by dsimp only [L] at hIn hENR' hNR ⊢; omega) (by omega) (by omega)
    have hBase_s : (TM2Spec.comp (TM2Spec.snd nat3Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.snd polyEnc polyEnc)).spaceOf s ≤ 200 * L := by
      have hs : (TM2Spec.snd polyEnc polyEnc).spaceOf s.2 ≤ 15 * L := by simp only [tm2Spec_snd_spaceOf]; omega
      exact comp_s_flat _ _ s hAB_s hs (l := 34 * L) (s := 200 * L) (by dsimp only [L] at hIn hAB ⊢; omega) (by omega) (by omega)
    have hBB_s := pair_s_flat _ _ s hBase_s hBase_s (l := 30 * L) (s := 400 * L)
      (by dsimp only [L] at hIn ⊢; omega) (by omega) (by omega)
    have hPair_s := pair_s_flat _ _ s hNR_s hBB_s (l := 38 * L) (s := 650 * L) (by omega) (by omega) (by omega)
    have hMul_raw : (tmPolyMulModCyclic M).spaceOf (s.1.2, (s.2.2, s.2.2)) ≤ mulSpace M W + 8000000 * ((s.1.2.2 + 1) * L) := by
      have h := (tmPolyMulModCyclic_cost M (s.1.2, (s.2.2, s.2.2))).2
      dsimp only at h
      have hle : (natEnc s.1.2.1).length + (natEnc s.1.2.2).length + (polyEnc s.2.2).length + (polyEnc s.2.2).length + 1 ≤ 2 * L := by
        dsimp only [L]; omega
      have hmul := Nat.mul_le_mul_left (s.1.2.2 + 1) hle
      have h2 : (s.1.2.2 + 1) * (2 * L) = 2 * ((s.1.2.2 + 1) * L) := by ring
      linarith only [h, hSmono, hmul, h2]
    exact comp_s_flat _ (tmPolyMulModCyclic M) s hPair_s hMul_raw (l := 50 * ((s.1.2.2 + 1) * L))
      (s := mulSpace M W + 8500000 * ((s.1.2.2 + 1) * L))
      (by dsimp only; linarith only [hIn, hMulIn, hMulOut, hLleRL, hL1])
      (by linarith only [hms0, hLleRL, hRL0]) (by linarith only [hms0, hRL0])

attribute [irreducible] tmPolyPowBase'

private noncomputable def tmPolyPowStep (M : MulSpec) :
    TM2Spec polyPowStateEnc (sumBitEnc polyPowStateEnc polyEnc) polyPowStepFn :=
  let pENR := TM2Spec.fst nat3Enc (pairBitEnc polyEnc polyEnc)
  let pAB := TM2Spec.snd nat3Enc (pairBitEnc polyEnc polyEnc)
  let pE := TM2Spec.comp pENR (TM2Spec.fst natEnc nat2Enc)
  let pNR := TM2Spec.comp pENR (TM2Spec.snd natEnc nat2Enc)
  let pAcc := TM2Spec.comp pAB (TM2Spec.fst polyEnc polyEnc)
  let mE0 := TM2Spec.comp pE tmNatIsZero
  let mRet := TM2Spec.comp pAcc (tmInr polyPowStateEnc polyEnc)
  let mHalf := TM2Spec.comp pE tmNatShiftR1
  let mNext := TM2Spec.comp
    (TM2Spec.pair (TM2Spec.pair mHalf pNR) (TM2Spec.pair (tmPolyPowAcc' M) (tmPolyPowBase' M)))
    (tmInl polyPowStateEnc polyEnc)
  let m := TM2Spec.cond mE0 mRet mNext
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmPolyPowStep_cost (M : MulSpec) (s : PolyPowState) :
    let L := (natEnc s.1.1).length + (natEnc s.1.2.1).length + (natEnc s.1.2.2).length +
      (polyEnc s.2.1).length + (polyEnc s.2.2).length + 1
    let W := 2 * max (maxNatEncLen s.2.1) (maxNatEncLen s.2.2)
    let M2 := mulTimeBound M W
    (tmPolyPowStep M).timeOf s ≤ (s.1.2.2 + 1) ^ 2 * (10 ^ 12 * M2 + 10 ^ 22 * L ^ 2) ∧
    (tmPolyPowStep M).spaceOf s ≤ mulSpace M W + 10 ^ 7 * ((s.1.2.2 + 1) * L) := by
  intro L W M2
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hL2 : L ≤ L ^ 2 := by nlinarith only [hL1]
  have hposR : 1 ≤ s.1.2.2 + 1 := Nat.succ_pos _
  have hRsq : 1 ≤ (s.1.2.2 + 1) ^ 2 := by nlinarith only [hposR]
  have hRL0 : 0 ≤ (s.1.2.2 + 1) * L := Nat.zero_le _
  have hLleRL : L ≤ (s.1.2.2 + 1) * L := by
    have := Nat.mul_le_mul_right L hposR; rwa [Nat.one_mul] at this
  have hRLsq : (s.1.2.2 + 1) * L ≤ (s.1.2.2 + 1) ^ 2 * L ^ 2 :=
    Nat.mul_le_mul (by nlinarith only [hposR]) hL2
  have hLsq1 : L ^ 2 ≤ (s.1.2.2 + 1) ^ 2 * L ^ 2 := by
    have := Nat.mul_le_mul_right (L ^ 2) hRsq; rwa [Nat.one_mul] at this
  have hENR : (nat3Enc s.1).length ≤ 10 * L := by simp only [nat3Enc_length, L]; omega
  have hENR' : (pairBitEnc natEnc nat2Enc s.1).length ≤ 10 * L := hENR
  have hNR : (nat2Enc s.1.2).length ≤ 4 * L := by simp only [nat2Enc_length, L]; omega
  have hAB : (pairBitEnc polyEnc polyEnc s.2).length ≤ 4 * L := by simp only [pairBitEnc_length, L]; omega
  have hIn : (pairBitEnc nat3Enc (pairBitEnc polyEnc polyEnc) s).length ≤ 26 * L := by
    simp only [pairBitEnc_length]; omega
  have hIn' : (polyPowStateEnc s).length ≤ 26 * L := hIn
  have hHalfL : (natEnc (s.1.1 / 2)).length ≤ (natEnc s.1.1).length := natEnc_length_div_le s.1.1 2
  let acc' := if decide (s.1.1 % 2 = 1) then polyMulList s.1.2.1 s.1.2.2 s.2.1 s.2.2 else s.2.1
  let base' := polyMulList s.1.2.1 s.1.2.2 s.2.2 s.2.2
  have hAcc'L : (polyEnc acc').length ≤ 4 * ((s.1.2.2 + 1) * L) := by
    dsimp only [acc']
    split_ifs
    · have h1 := polyMulList_polyEnc_le s.1.2.1 s.1.2.2 s.2.1 s.2.2
      have h2 : s.1.2.2 * (2 * (natEnc s.1.2.1).length + 2) ≤ (s.1.2.2 + 1) * (4 * L) :=
        Nat.mul_le_mul (Nat.le_succ _) (by dsimp only [L]; omega)
      have h3 : (s.1.2.2 + 1) * (4 * L) = 4 * ((s.1.2.2 + 1) * L) := by ring
      linarith only [h1, h2, h3]
    · have : (polyEnc s.2.1).length ≤ L := by dsimp only [L]; omega
      linarith only [this, hLleRL]
  have hBase'L : (polyEnc base').length ≤ 4 * ((s.1.2.2 + 1) * L) := by
    have h1 := polyMulList_polyEnc_le s.1.2.1 s.1.2.2 s.2.2 s.2.2
    have h2 : s.1.2.2 * (2 * (natEnc s.1.2.1).length + 2) ≤ (s.1.2.2 + 1) * (4 * L) :=
      Nat.mul_le_mul (Nat.le_succ _) (by dsimp only [L]; omega)
    have h3 : (s.1.2.2 + 1) * (4 * L) = 4 * ((s.1.2.2 + 1) * L) := by ring
    linarith only [h1, h2, h3]
  have hAB'L : (pairBitEnc polyEnc polyEnc (acc', base')).length ≤ 14 * ((s.1.2.2 + 1) * L) := by
    simp only [pairBitEnc_length]; linarith only [hAcc'L, hBase'L, hLleRL, hL1]
  have hENR'L : (nat3Enc (s.1.1 / 2, s.1.2)).length ≤ 10 * L := by
    simp only [nat3Enc_length, L] at hHalfL ⊢; omega
  have hNextL : (polyPowStateEnc ((s.1.1 / 2, s.1.2), (acc', base'))).length ≤ 36 * ((s.1.2.2 + 1) * L) := by
    dsimp only [polyPowStateEnc]; rw [pairBitEnc_length]
    linarith only [hENR'L, hAB'L, hLleRL, hL1]
  have hOutL : (sumBitEnc polyPowStateEnc polyEnc (polyPowStepFn s)).length ≤ 38 * ((s.1.2.2 + 1) * L) := by
    unfold polyPowStepFn
    by_cases h0 : s.1.1 = 0
    · simp only [h0, decide_true, ↓reduceIte, sumBitEnc, List.length_cons]
      have : (polyEnc s.2.1).length ≤ L := by dsimp only [L]; omega
      linarith only [this, hLleRL, hL1]
    · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, sumBitEnc, List.length_cons]
      change (polyPowStateEnc ((s.1.1 / 2, s.1.2), (acc', base'))).length + 1 ≤ 38 * ((s.1.2.2 + 1) * L)
      linarith only [hNextL, hLleRL, hL1]
  have hAccCost := tmPolyPowAcc'_cost M s
  have hBaseCost := tmPolyPowBase'_cost M s
  have hLeq : (natEnc s.1.1).length + (natEnc s.1.2.1).length + (natEnc s.1.2.2).length +
      (polyEnc s.2.1).length + (polyEnc s.2.2).length + 1 = L := rfl
  have hWeq : 2 * max (maxNatEncLen s.2.1) (maxNatEncLen s.2.2) = W := rfl
  dsimp only at hAccCost hBaseCost
  rw [hLeq, hWeq] at hAccCost hBaseCost
  dsimp only [tmPolyPowStep, TM2Spec.weaken]
  constructor
  · have hENR_t : (TM2Spec.fst nat3Enc (pairBitEnc polyEnc polyEnc)).timeOf s ≤ 140 * L := by
      simp only [tm2Spec_fst_timeOf]; omega
    have hAB_t : (TM2Spec.snd nat3Enc (pairBitEnc polyEnc polyEnc)).timeOf s ≤ 140 * L := by
      simp only [tm2Spec_snd_timeOf]; omega
    have hE_t : (TM2Spec.comp (TM2Spec.fst nat3Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.fst natEnc nat2Enc)).timeOf s ≤ 1600 * L := by
      have hf : (TM2Spec.fst natEnc nat2Enc).timeOf s.1 ≤ 60 * L := by simp only [tm2Spec_fst_timeOf]; omega
      refine le_trans (comp_t _ _ s hENR_t hf (l := 40 * L) (by dsimp only [L] at hIn hENR' ⊢; omega)) ?_; omega
    have hNR_t : (TM2Spec.comp (TM2Spec.fst nat3Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.snd natEnc nat2Enc)).timeOf s ≤ 1600 * L := by
      have hs : (TM2Spec.snd natEnc nat2Enc).timeOf s.1 ≤ 60 * L := by simp only [tm2Spec_snd_timeOf]; omega
      refine le_trans (comp_t _ _ s hENR_t hs (l := 44 * L) (by dsimp only [L] at hIn hENR' hNR ⊢; omega)) ?_; omega
    have hAcc_t : (TM2Spec.comp (TM2Spec.snd nat3Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.fst polyEnc polyEnc)).timeOf s ≤ 1400 * L := by
      have hf : (TM2Spec.fst polyEnc polyEnc).timeOf s.2 ≤ 20 * L := by simp only [tm2Spec_fst_timeOf]; omega
      refine le_trans (comp_t _ _ s hAB_t hf (l := 34 * L) (by dsimp only [L] at hIn hAB ⊢; omega)) ?_; omega
    have hE0_t := le_trans (comp_t _ tmNatIsZero s hE_t
      (by have h := (tmNatIsZero_cost s.1.1).1; dsimp only [L] at h ⊢; omega : tmNatIsZero.timeOf s.1.1 ≤ 600 * L)
      (l := 30 * L) (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L] at hIn ⊢; omega)) (by omega : _ ≤ 6000 * L)
    have hRet_t := le_trans (comp_t _ (tmInr polyPowStateEnc polyEnc) s hAcc_t (tmInr_timeOf_le polyPowStateEnc polyEnc _)
      (l := 30 * L) (by simp only [sumBitEnc, List.length_cons]; dsimp only [L] at hIn' ⊢; omega)) (by dsimp only [L]; omega : _ ≤ 4000 * L)
    have hHalf_t := le_trans (comp_t _ tmNatShiftR1 s hE_t
      (by have h := tmNatShiftR1_timeOf_le s.1.1; dsimp only [L] at h ⊢; omega : tmNatShiftR1.timeOf s.1.1 ≤ 12 * L)
      (l := 30 * L) (by dsimp only [L] at hIn hHalfL ⊢; omega)) (by omega : _ ≤ 4000 * L)
    have hENRnew_t := pair_t _ _ s hHalf_t hNR_t (l := 34 * L) (by dsimp only [L] at hIn hHalfL hNR ⊢; omega)
    have hABnew_t := pair_t (tmPolyPowAcc' M) (tmPolyPowBase' M) s hAccCost.1 hBaseCost.1 (l := 36 * ((s.1.2.2 + 1) * L))
      (by dsimp only [acc', base'] at hAcc'L hBase'L; linarith only [hIn', hAcc'L, hBase'L, hLleRL, hL1])
    have hAll_t := pair_t _ _ s hENRnew_t hABnew_t (l := 52 * ((s.1.2.2 + 1) * L))
      (by dsimp only [acc', base'] at hAB'L; linarith only [hIn', hENR'L, hAB'L, hLleRL, hL1])
    have hNext_t := comp_t _ (tmInl polyPowStateEnc polyEnc) s hAll_t (tmInl_timeOf_le polyPowStateEnc polyEnc _)
      (l := 100 * ((s.1.2.2 + 1) * L))
      (by simp only [sumBitEnc, List.length_cons]; dsimp only [acc', base'] at hNextL; linarith only [hIn', hNextL, hLleRL, hL1])
    have hNext_t' : (TM2Spec.comp
        (TM2Spec.pair (TM2Spec.pair (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst nat3Enc (pairBitEnc polyEnc polyEnc))
          (TM2Spec.fst natEnc nat2Enc)) tmNatShiftR1)
          (TM2Spec.comp (TM2Spec.fst nat3Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.snd natEnc nat2Enc)))
          (TM2Spec.pair (tmPolyPowAcc' M) (tmPolyPowBase' M)))
        (tmInl polyPowStateEnc polyEnc)).timeOf s ≤ (s.1.2.2 + 1) ^ 2 * (3 * 10 ^ 11 * M2 + 45 * 10 ^ 20 * L ^ 2) := by
      dsimp only [acc', base'] at hNextL
      have hdist : (s.1.2.2 + 1) ^ 2 * (3 * 10 ^ 11 * M2 + 45 * 10 ^ 20 * L ^ 2) =
          8 * ((s.1.2.2 + 1) ^ 2 * (10 ^ 10 * M2 + 2 * 10 ^ 20 * L ^ 2)) +
            8 * ((s.1.2.2 + 1) ^ 2 * (10 ^ 10 * M2 + 3 * 10 ^ 20 * L ^ 2)) +
              (s.1.2.2 + 1) ^ 2 * (14 * 10 ^ 10 * M2) + 5 * 10 ^ 20 * ((s.1.2.2 + 1) ^ 2 * L ^ 2) := by ring
      have hnn2 : 0 ≤ (s.1.2.2 + 1) ^ 2 * (14 * 10 ^ 10 * M2) := Nat.zero_le _
      linarith only [hNext_t, hNextL, hL1, hL2, hRLsq, hLsq1, hdist, hnn2]
    refine le_trans (cond_t _ _ _ s hE0_t (t1 := (s.1.2.2 + 1) ^ 2 * (3 * 10 ^ 11 * M2 + 45 * 10 ^ 20 * L ^ 2))
      (by split_ifs
          · have hdist : (s.1.2.2 + 1) ^ 2 * (3 * 10 ^ 11 * M2 + 45 * 10 ^ 20 * L ^ 2) =
                (s.1.2.2 + 1) ^ 2 * (3 * 10 ^ 11 * M2) + 45 * 10 ^ 20 * ((s.1.2.2 + 1) ^ 2 * L ^ 2) := by ring
            have hnn2 : 0 ≤ (s.1.2.2 + 1) ^ 2 * (3 * 10 ^ 11 * M2) := Nat.zero_le _
            linarith only [hRet_t, hL1, hL2, hLsq1, hdist, hnn2]
          · exact hNext_t')
      (l := 66 * ((s.1.2.2 + 1) * L))
      (by change (polyPowStateEnc s).length + (sumBitEnc polyPowStateEnc polyEnc (polyPowStepFn s)).length + 1 ≤ 66 * ((s.1.2.2 + 1) * L)
          linarith only [hIn', hOutL, hLleRL, hL1])) ?_
    have hdist : (s.1.2.2 + 1) ^ 2 * (10 ^ 12 * M2 + 10 ^ 22 * L ^ 2) =
        2 * ((s.1.2.2 + 1) ^ 2 * (3 * 10 ^ 11 * M2 + 45 * 10 ^ 20 * L ^ 2)) +
          (s.1.2.2 + 1) ^ 2 * (4 * 10 ^ 11 * M2) + 10 ^ 21 * ((s.1.2.2 + 1) ^ 2 * L ^ 2) := by ring
    have hnn2 : 0 ≤ (s.1.2.2 + 1) ^ 2 * (4 * 10 ^ 11 * M2) := Nat.zero_le _
    linarith only [hL1, hL2, hRLsq, hLsq1, hdist, hnn2]
  · have hms0 : 0 ≤ mulSpace M W := Nat.zero_le _
    have hENR_s : (TM2Spec.fst nat3Enc (pairBitEnc polyEnc polyEnc)).spaceOf s ≤ 90 * L := by
      simp only [tm2Spec_fst_spaceOf]; omega
    have hAB_s : (TM2Spec.snd nat3Enc (pairBitEnc polyEnc polyEnc)).spaceOf s ≤ 90 * L := by
      simp only [tm2Spec_snd_spaceOf]; omega
    have hE_s : (TM2Spec.comp (TM2Spec.fst nat3Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.fst natEnc nat2Enc)).spaceOf s ≤ 200 * L := by
      have hf : (TM2Spec.fst natEnc nat2Enc).spaceOf s.1 ≤ 40 * L := by simp only [tm2Spec_fst_spaceOf]; omega
      exact comp_s_flat _ _ s hENR_s hf (l := 40 * L) (s := 200 * L) (by dsimp only [L] at hIn hENR' ⊢; omega) (by omega) (by omega)
    have hNR_s : (TM2Spec.comp (TM2Spec.fst nat3Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.snd natEnc nat2Enc)).spaceOf s ≤ 200 * L := by
      have hs : (TM2Spec.snd natEnc nat2Enc).spaceOf s.1 ≤ 40 * L := by simp only [tm2Spec_snd_spaceOf]; omega
      exact comp_s_flat _ _ s hENR_s hs (l := 44 * L) (s := 200 * L) (by dsimp only [L] at hIn hENR' hNR ⊢; omega) (by omega) (by omega)
    have hAcc_s : (TM2Spec.comp (TM2Spec.snd nat3Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.fst polyEnc polyEnc)).spaceOf s ≤ 200 * L := by
      have hf : (TM2Spec.fst polyEnc polyEnc).spaceOf s.2 ≤ 15 * L := by simp only [tm2Spec_fst_spaceOf]; omega
      exact comp_s_flat _ _ s hAB_s hf (l := 34 * L) (s := 200 * L) (by dsimp only [L] at hIn hAB ⊢; omega) (by omega) (by omega)
    have hE0_s := comp_s_flat _ tmNatIsZero s hE_s
      (by have h := (tmNatIsZero_cost s.1.1).2; dsimp only [L] at h ⊢; omega : tmNatIsZero.spaceOf s.1.1 ≤ 60 * L)
      (l := 30 * L) (s := 350 * L)
      (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L] at hIn ⊢; omega) (by omega) (by omega)
    have hRet_s := comp_s_flat _ (tmInr polyPowStateEnc polyEnc) s hAcc_s (tmInr_spaceOf_le polyPowStateEnc polyEnc _)
      (l := 30 * L) (s := 350 * L)
      (by simp only [sumBitEnc, List.length_cons]; dsimp only [L] at hIn' ⊢; omega) (by omega) (by dsimp only [L]; omega)
    have hHalf_s := comp_s_flat _ tmNatShiftR1 s hE_s
      (by have h := tmNatShiftR1_spaceOf_le s.1.1; dsimp only [L] at h ⊢; omega : tmNatShiftR1.spaceOf s.1.1 ≤ 10 * L)
      (l := 30 * L) (s := 350 * L) (by dsimp only [L] at hIn hHalfL ⊢; omega) (by omega) (by omega)
    have hENRnew_s := pair_s_flat _ _ s hHalf_s hNR_s (l := 34 * L) (s := 600 * L)
      (by dsimp only [L] at hIn hHalfL hNR ⊢; omega) (by omega) (by omega)
    have hABnew_s := pair_s_flat (tmPolyPowAcc' M) (tmPolyPowBase' M) s hAccCost.2 hBaseCost.2
      (l := 36 * ((s.1.2.2 + 1) * L)) (s := mulSpace M W + 8700000 * ((s.1.2.2 + 1) * L))
      (by dsimp only [acc', base'] at hAcc'L hBase'L; linarith only [hIn', hAcc'L, hBase'L, hLleRL, hL1])
      (by linarith only [hms0, hRL0]) (by linarith only [hms0, hRL0])
    have hAll_s := pair_s_flat _ _ s hENRnew_s hABnew_s
      (l := 52 * ((s.1.2.2 + 1) * L)) (s := mulSpace M W + 9000000 * ((s.1.2.2 + 1) * L))
      (by dsimp only [acc', base'] at hAB'L; linarith only [hIn', hENR'L, hAB'L, hLleRL, hL1])
      (by linarith only [hms0, hLleRL, hRL0]) (by linarith only [hms0, hRL0])
    have hNext_s := comp_s_flat _ (tmInl polyPowStateEnc polyEnc) s hAll_s (tmInl_spaceOf_le polyPowStateEnc polyEnc _)
      (l := 100 * ((s.1.2.2 + 1) * L)) (s := mulSpace M W + 9500000 * ((s.1.2.2 + 1) * L))
      (by simp only [sumBitEnc, List.length_cons]; dsimp only [acc', base'] at hNextL; linarith only [hIn', hNextL, hLleRL, hL1])
      (by linarith only [hms0, hRL0]) (by dsimp only [acc', base'] at hNextL; linarith only [hms0, hNextL, hLleRL, hRL0, hL1])
    exact cond_s_flat _ _ _ s hE0_s (sb := mulSpace M W + 9500000 * ((s.1.2.2 + 1) * L))
      (by split_ifs
          · linarith only [hRet_s, hms0, hLleRL, hRL0]
          · exact hNext_s)
      (l := 66 * ((s.1.2.2 + 1) * L)) (s := mulSpace M W + 10 ^ 7 * ((s.1.2.2 + 1) * L))
      (by change (polyPowStateEnc s).length + (sumBitEnc polyPowStateEnc polyEnc (polyPowStepFn s)).length + 1 ≤ 66 * ((s.1.2.2 + 1) * L)
          linarith only [hIn', hOutL, hLleRL, hL1])
      (by linarith only [hms0, hLleRL, hRL0]) (by linarith only [hms0, hRL0])

attribute [irreducible] tmPolyPowStep

private noncomputable def tmPolyPowLoop (M : MulSpec) :
    TM2Spec polyPowStateEnc polyEnc (fun s => polyPowAux s.1.2.1 s.1.2.2 s.2.1 s.2.2 s.1.1) :=
  let B_of : PolyPowState → ℕ := fun s =>
    max (natEnc s.1.2.1).length (max (maxNatEncLen s.2.1) (maxNatEncLen s.2.2))
  let P_of : PolyPowState → ℕ := fun s =>
    max (s.1.2.2 * (2 * (natEnc s.1.2.1).length + 2)) (max (polyEnc s.2.1).length (polyEnc s.2.2).length)
  let L_of : PolyPowState → ℕ := fun s =>
    (natEnc s.1.1).length + (natEnc s.1.2.1).length + (natEnc s.1.2.2).length + 2 * P_of s + 1
  tmLoopBounded (fun s => polyPowAux s.1.2.1 s.1.2.2 s.2.1 s.2.2 s.1.1)
    (tmPolyPowStep M)
    (fun s => ((natEnc s.1.1).length + 1) * ((s.1.2.2 + 1) ^ 2 * (3 * 10 ^ 12 * mulTimeBound M (2 * B_of s) + 3 * 10 ^ 22 * L_of s ^ 2)))
    (fun s => mulSpace M (2 * B_of s) + 2 * 10 ^ 7 * ((s.1.2.2 + 1) * L_of s))
    (fun s0 => by
      let B0 := B_of s0
      let P0 := P_of s0
      let L0 := L_of s0
      let M2 := mulTimeBound M (2 * B0)
      have hL01 : 1 ≤ L0 := by dsimp only [L0, L_of]; omega
      have hL02 : L0 ≤ L0 ^ 2 := by nlinarith only [hL01]
      have hposR : 1 ≤ s0.1.2.2 + 1 := Nat.succ_pos _
      have hRsq : 1 ≤ (s0.1.2.2 + 1) ^ 2 := by nlinarith only [hposR]
      have hRL0 : 0 ≤ (s0.1.2.2 + 1) * L0 := Nat.zero_le _
      have hLleRL : L0 ≤ (s0.1.2.2 + 1) * L0 := by
        have := Nat.mul_le_mul_right L0 hposR; rwa [Nat.one_mul] at this
      have hLsq1 : L0 ^ 2 ≤ (s0.1.2.2 + 1) ^ 2 * L0 ^ 2 := by
        have := Nat.mul_le_mul_right (L0 ^ 2) hRsq; rwa [Nat.one_mul] at this
      let I : PolyPowState → Prop := fun y =>
        y.1.2 = s0.1.2 ∧ (natEnc y.1.1).length ≤ (natEnc s0.1.1).length ∧
          maxNatEncLen y.2.1 ≤ B0 ∧ maxNatEncLen y.2.2 ≤ B0 ∧
          (polyEnc y.2.1).length ≤ P0 ∧ (polyEnc y.2.2).length ≤ P0
      let Φ : PolyPowState → ℕ := fun y => (natEnc y.1.1).length
      refine loopTrace_of_measure I Φ
        (fun y => polyPowAux y.1.2.1 y.1.2.2 y.2.1 y.2.2 y.1.1)
        ((s0.1.2.2 + 1) ^ 2 * (3 * 10 ^ 12 * M2 + 3 * 10 ^ 22 * L0 ^ 2))
        (mulSpace M (2 * B0) + 2 * 10 ^ 7 * ((s0.1.2.2 + 1) * L0))
        (fun y hy => by
          rcases hy with ⟨hynr, hyeL, hyb1, hyb2, hyp1, hyp2⟩
          have hc := tmPolyPowStep_cost M y
          dsimp only at hc
          have hLle : (natEnc y.1.1).length + (natEnc y.1.2.1).length + (natEnc y.1.2.2).length +
              (polyEnc y.2.1).length + (polyEnc y.2.2).length + 1 ≤ L0 := by
            rw [hynr]; dsimp only [L0, L_of]; omega
          have hLsq : ((natEnc y.1.1).length + (natEnc y.1.2.1).length + (natEnc y.1.2.2).length +
              (polyEnc y.2.1).length + (polyEnc y.2.2).length + 1) ^ 2 ≤ L0 ^ 2 := by nlinarith only [hLle]
          have hWle : 2 * max (maxNatEncLen y.2.1) (maxNatEncLen y.2.2) ≤ 2 * B0 := by
            have := max_le hyb1 hyb2; omega
          have hMmono : mulTimeBound M (2 * max (maxNatEncLen y.2.1) (maxNatEncLen y.2.2)) ≤ M2 :=
            mulTimeBound_mono M hWle
          have hSmono : mulSpace M (2 * max (maxNatEncLen y.2.1) (maxNatEncLen y.2.2)) ≤ mulSpace M (2 * B0) :=
            Nat.mul_le_mul_right _ hMmono
          have hInL : (polyPowStateEnc y).length ≤ 26 * L0 := by
            dsimp only [polyPowStateEnc]; simp only [pairBitEnc_length]
            rw [hynr]; dsimp only [L0, L_of]; omega
          have hMulP1 : (polyEnc (polyMulList y.1.2.1 y.1.2.2 y.2.1 y.2.2)).length ≤ P0 := by
            have h := polyMulList_polyEnc_le y.1.2.1 y.1.2.2 y.2.1 y.2.2
            rw [hynr]; rw [hynr] at h; exact le_trans h (le_max_left _ _)
          have hMulP2 : (polyEnc (polyMulList y.1.2.1 y.1.2.2 y.2.2 y.2.2)).length ≤ P0 := by
            have h := polyMulList_polyEnc_le y.1.2.1 y.1.2.2 y.2.2 y.2.2
            rw [hynr]; rw [hynr] at h; exact le_trans h (le_max_left _ _)
          have hOutL : (match polyPowStepFn y with
              | .inl y' => (polyPowStateEnc y').length | .inr b => (polyEnc b).length) ≤ 26 * L0 := by
            unfold polyPowStepFn
            by_cases he0 : y.1.1 = 0
            · simp only [he0, decide_true, ↓reduceIte]; dsimp only [L0, L_of]; omega
            · simp only [he0, decide_false, Bool.false_eq_true, ↓reduceIte]
              have hdivL : (natEnc (y.1.1 / 2)).length ≤ (natEnc s0.1.1).length :=
                le_trans (natEnc_length_div_le y.1.1 2) hyeL
              have haccL : (polyEnc (if decide (y.1.1 % 2 = 1) then polyMulList y.1.2.1 y.1.2.2 y.2.1 y.2.2 else y.2.1)).length ≤ P0 := by
                split_ifs
                · exact hMulP1
                · exact hyp1
              change (polyPowStateEnc ((y.1.1 / 2, y.1.2),
                (if decide (y.1.1 % 2 = 1) then polyMulList y.1.2.1 y.1.2.2 y.2.1 y.2.2 else y.2.1,
                  polyMulList y.1.2.1 y.1.2.2 y.2.2 y.2.2))).length ≤ 26 * L0
              simp only [pairBitEnc_length]
              rw [hynr] at haccL hMulP2 ⊢; dsimp only [L0, L_of]; omega
          have hms0 : 0 ≤ mulSpace M (2 * B0) := Nat.zero_le _
          have hnn : 0 ≤ M2 := Nat.zero_le _
          refine ⟨?_, ?_, ?_⟩
          · have h1 : 2 * (tmPolyPowStep M).timeOf y ≤
                (s0.1.2.2 + 1) ^ 2 * (2 * 10 ^ 12 * M2 + 2 * 10 ^ 22 * L0 ^ 2) := by
              have hc1 : (tmPolyPowStep M).timeOf y ≤ (s0.1.2.2 + 1) ^ 2 * (10 ^ 12 * M2 + 10 ^ 22 * L0 ^ 2) := by
                rw [hynr] at hc hLsq
                exact le_trans hc.1 (Nat.mul_le_mul_left _ (by linarith only [hMmono, hLsq]))
              have hdist : (s0.1.2.2 + 1) ^ 2 * (2 * 10 ^ 12 * M2 + 2 * 10 ^ 22 * L0 ^ 2) =
                  2 * ((s0.1.2.2 + 1) ^ 2 * (10 ^ 12 * M2 + 10 ^ 22 * L0 ^ 2)) := by ring
              linarith only [hc1, hdist]
            have hdist : (s0.1.2.2 + 1) ^ 2 * (3 * 10 ^ 12 * M2 + 3 * 10 ^ 22 * L0 ^ 2) =
                (s0.1.2.2 + 1) ^ 2 * (2 * 10 ^ 12 * M2 + 2 * 10 ^ 22 * L0 ^ 2) +
                  (s0.1.2.2 + 1) ^ 2 * (10 ^ 12 * M2) + 10 ^ 22 * ((s0.1.2.2 + 1) ^ 2 * L0 ^ 2) := by ring
            have hnn2 : 0 ≤ (s0.1.2.2 + 1) ^ 2 * (10 ^ 12 * M2) := Nat.zero_le _
            cases hs : polyPowStepFn y <;> rw [hs] at hOutL <;>
              linarith only [h1, hInL, hOutL, hL01, hL02, hLsq1, hdist, hnn2]
          · have hs1 : (tmPolyPowStep M).spaceOf y ≤ mulSpace M (2 * B0) + 2 * 10 ^ 7 * ((s0.1.2.2 + 1) * L0) := by
              rw [hynr] at hc hLle
              have hmul := Nat.mul_le_mul_left (s0.1.2.2 + 1) hLle
              linarith only [hc.2, hSmono, hmul, hRL0]
            cases hs : polyPowStepFn y <;> rw [hs] at hOutL <;>
              exact max_le hs1 (max_le (by linarith only [hInL, hms0, hLleRL, hRL0])
                (by linarith only [hOutL, hms0, hLleRL, hRL0]))
          · unfold polyPowStepFn
            by_cases he0 : y.1.1 = 0
            · simp only [he0, decide_true, ↓reduceIte]; rw [polyPowAux]; simp
            · simp only [he0, decide_false, Bool.false_eq_true, ↓reduceIte]
              have hdiv_lt : (natEnc (y.1.1 / 2)).length < (natEnc y.1.1).length := natEnc_length_div2_lt he0
              have hb1 : maxNatEncLen (if decide (y.1.1 % 2 = 1) then polyMulList y.1.2.1 y.1.2.2 y.2.1 y.2.2 else y.2.1) ≤ B0 := by
                split_ifs
                · have h := polyMulList_maxNatEncLen y.1.2.1 y.1.2.2 y.2.1 y.2.2
                  rw [hynr]; rw [hynr] at h; exact le_trans h (le_max_left _ _)
                · exact hyb1
              have hb2 : maxNatEncLen (polyMulList y.1.2.1 y.1.2.2 y.2.2 y.2.2) ≤ B0 := by
                have h := polyMulList_maxNatEncLen y.1.2.1 y.1.2.2 y.2.2 y.2.2
                rw [hynr]; rw [hynr] at h; exact le_trans h (le_max_left _ _)
              have hp1' : (polyEnc (if decide (y.1.1 % 2 = 1) then polyMulList y.1.2.1 y.1.2.2 y.2.1 y.2.2 else y.2.1)).length ≤ P0 := by
                split_ifs
                · exact hMulP1
                · exact hyp1
              refine ⟨⟨hynr, le_trans (le_of_lt hdiv_lt) hyeL, hb1, hb2, hp1', hMulP2⟩, ?_, hdiv_lt⟩
              symm; rw [polyPowAux]; simp [he0])
        s0 ⟨rfl, le_rfl, le_trans (le_max_left _ _) (le_max_right _ _), le_trans (le_max_right _ _) (le_max_right _ _),
          le_trans (le_max_left _ _) (le_max_right _ _), le_trans (le_max_right _ _) (le_max_right _ _)⟩)

attribute [irreducible] tmPolyPowLoop

private noncomputable def tmPolyPowModCyclic (M : MulSpec) :
    TM2Spec nat4Enc polyEnc (fun x => polyPowList x.1.1 x.1.2 x.2.1 x.2.2) :=
  let pNR := TM2Spec.fst nat2Enc nat2Enc
  let pN := tmProj4_1
  let pA := tmProj4_3
  let pE := tmProj4_4
  let mN0 := TM2Spec.comp pN tmNatIsZero
  let mEmpty := TM2Spec.const nat4Enc polyEnc []
  let mAcc0 := TM2Spec.comp
    (TM2Spec.pair pNR (TM2Spec.const nat4Enc nat2Enc (0, 0))) tmPolyXExpPlusC
  let mBase0 := TM2Spec.comp
    (TM2Spec.pair pNR (TM2Spec.pair pA (TM2Spec.const nat4Enc natEnc 1))) tmPolyXExpPlusC
  let mInit := TM2Spec.pair (TM2Spec.pair pE pNR) (TM2Spec.pair mAcc0 mBase0)
  let mRun := TM2Spec.comp mInit (tmPolyPowLoop M)
  let m := TM2Spec.cond mN0 mEmpty mRun
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma polyPowAux_length {n r : ℕ} {acc base : List ℕ} (hacc : acc.length = r) (hbase : base.length = r) (e : ℕ) :
    (polyPowAux n r acc base e).length = r := by
  induction e using Nat.strong_induction_on generalizing acc base with
  | h e ih =>
    rw [polyPowAux]
    by_cases he : e = 0
    · simp [he, hacc]
    · simp only [he, ↓reduceDIte]
      refine ih (e / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero he) (by decide)) ?_ (polyMulList_length _ _ _ _)
      split_ifs
      · exact polyMulList_length _ _ _ _
      · exact hacc

private lemma polyPowAux_lt {n r : ℕ} (hn : n ≠ 0) {acc base : List ℕ}
    (hacc : ∀ c ∈ acc, c < n) (hbase : ∀ c ∈ base, c < n) (e : ℕ) :
    ∀ c ∈ polyPowAux n r acc base e, c < n := by
  induction e using Nat.strong_induction_on generalizing acc base with
  | h e ih =>
    rw [polyPowAux]
    by_cases he : e = 0
    · simp [he]; exact hacc
    · simp only [he, ↓reduceDIte]
      refine ih (e / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero he) (by decide)) ?_ (fun _ hc => polyMulList_lt hn hc)
      split_ifs
      · exact fun _ hc => polyMulList_lt hn hc
      · exact hacc

private lemma polyPowList_length {n r a e : ℕ} (hn : n ≠ 0) : (polyPowList n r a e).length = r := by
  simp only [polyPowList, hn, decide_false, Bool.false_eq_true, ↓reduceIte]
  exact polyPowAux_length (polyXExpPlusCList_length _ _ _ _) (polyXExpPlusCList_length _ _ _ _) e

private lemma polyPowList_lt {n r a e c : ℕ} (hn : n ≠ 0) (hc : c ∈ polyPowList n r a e) : c < n := by
  simp only [polyPowList, hn, decide_false, Bool.false_eq_true, ↓reduceIte] at hc
  exact polyPowAux_lt hn (fun _ h => polyXExpPlusCList_lt hn h) (fun _ h => polyXExpPlusCList_lt hn h) e c hc

private lemma polyPowList_polyEnc_le (n r a e : ℕ) :
    (polyEnc (polyPowList n r a e)).length ≤ r * (2 * (natEnc n).length + 2) := by
  by_cases hn : n = 0
  · simp [polyPowList, hn, polyEnc, listBitEnc]
  · have h1 := polyEnc_length_le (xs := polyPowList n r a e) (W := (natEnc n).length)
      (fun _ hc => natEnc_length_mono (Nat.le_of_lt (polyPowList_lt hn hc)))
    rwa [polyPowList_length hn] at h1

private lemma tmPolyPowModCyclic_cost (M : MulSpec) (x : (ℕ × ℕ) × (ℕ × ℕ)) :
    let L := (natEnc x.1.1).length + (natEnc x.1.2).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
    let M2 := mulTimeBound M (2 * (natEnc x.1.1).length)
    (tmPolyPowModCyclic M).timeOf x ≤ ((natEnc x.2.2).length + 1) * (x.1.2 + 1) ^ 4 * (10 ^ 14 * M2 + 10 ^ 26 * L ^ 2) ∧
    (tmPolyPowModCyclic M).spaceOf x ≤ mulSpace M (2 * (natEnc x.1.1).length) + 10 ^ 9 * ((x.1.2 + 1) ^ 2 * L) := by
  intro L M2
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hL2 : L ≤ L ^ 2 := by nlinarith only [hL1]
  have hposE : 1 ≤ (natEnc x.2.2).length + 1 := Nat.succ_pos _
  have hposR : 1 ≤ x.1.2 + 1 := Nat.succ_pos _
  have hRle2 : x.1.2 + 1 ≤ (x.1.2 + 1) ^ 2 := by nlinarith only [hposR]
  have hR2le4 : (x.1.2 + 1) ^ 2 ≤ (x.1.2 + 1) ^ 4 := by
    have h1 : 1 ≤ (x.1.2 + 1) ^ 2 := by nlinarith only [hposR]
    nlinarith only [h1]
  have hR4pos : 1 ≤ (x.1.2 + 1) ^ 4 := by nlinarith only [hRle2, hR2le4, hposR]
  have hER4pos : 1 ≤ ((natEnc x.2.2).length + 1) * (x.1.2 + 1) ^ 4 := Nat.mul_le_mul hposE hR4pos
  have hRL0 : 0 ≤ (x.1.2 + 1) * L := Nat.zero_le _
  have hR2L0 : 0 ≤ (x.1.2 + 1) ^ 2 * L := Nat.zero_le _
  have hLleRL : L ≤ (x.1.2 + 1) * L := by have := Nat.mul_le_mul_right L hposR; rwa [Nat.one_mul] at this
  have hRLleR2L : (x.1.2 + 1) * L ≤ (x.1.2 + 1) ^ 2 * L := Nat.mul_le_mul_right L hRle2
  have hLleR2L : L ≤ (x.1.2 + 1) ^ 2 * L := le_trans hLleRL hRLleR2L
  have hR2LleER4L2 : (x.1.2 + 1) ^ 2 * L ≤ ((natEnc x.2.2).length + 1) * (x.1.2 + 1) ^ 4 * L ^ 2 := by
    have h1 : (x.1.2 + 1) ^ 2 * L ≤ (x.1.2 + 1) ^ 4 * L ^ 2 := Nat.mul_le_mul hR2le4 hL2
    have h2 : 1 * ((x.1.2 + 1) ^ 4 * L ^ 2) ≤ ((natEnc x.2.2).length + 1) * ((x.1.2 + 1) ^ 4 * L ^ 2) :=
      Nat.mul_le_mul_right _ hposE
    have h3 : ((natEnc x.2.2).length + 1) * ((x.1.2 + 1) ^ 4 * L ^ 2) =
        ((natEnc x.2.2).length + 1) * (x.1.2 + 1) ^ 4 * L ^ 2 := by ring
    linarith only [h1, h2, h3]
  have hRLleER4L2 : (x.1.2 + 1) * L ≤ ((natEnc x.2.2).length + 1) * (x.1.2 + 1) ^ 4 * L ^ 2 :=
    le_trans hRLleR2L hR2LleER4L2
  have hL2leER4L2 : L ^ 2 ≤ ((natEnc x.2.2).length + 1) * (x.1.2 + 1) ^ 4 * L ^ 2 := by
    have := Nat.mul_le_mul_right (L ^ 2) hER4pos; rwa [Nat.one_mul] at this
  have hp4 := tmProj4_cost x
  have hLeq : (natEnc x.1.1).length + (natEnc x.1.2).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1 = L := rfl
  dsimp only at hp4; rw [hLeq] at hp4
  have hIn : (nat4Enc x).length ≤ 14 * L := by simp only [nat4Enc_length, L]; omega
  have hIn' : (pairBitEnc nat2Enc nat2Enc x).length ≤ 14 * L := hIn
  have hNR : (nat2Enc x.1).length ≤ 4 * L := by simp only [nat2Enc_length, L]; omega
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hOutAll : (polyEnc (polyPowList x.1.1 x.1.2 x.2.1 x.2.2)).length ≤ 4 * ((x.1.2 + 1) * L) := by
    have h1 := polyPowList_polyEnc_le x.1.1 x.1.2 x.2.1 x.2.2
    have h2 : x.1.2 * (2 * (natEnc x.1.1).length + 2) ≤ (x.1.2 + 1) * (4 * L) :=
      Nat.mul_le_mul (Nat.le_succ _) (by dsimp only [L]; omega)
    have h3 : (x.1.2 + 1) * (4 * L) = 4 * ((x.1.2 + 1) * L) := by ring
    linarith only [h1, h2, h3]
  have hacc0_le_any : (polyEnc (polyXExpPlusCList x.1.1 x.1.2 0 0)).length ≤ 4 * ((x.1.2 + 1) * L) := by
    have hmem : ∀ c ∈ polyXExpPlusCList x.1.1 x.1.2 0 0, (natEnc c).length ≤ 1 := by
      intro c hc; rcases List.mem_map.mp hc with ⟨j, _, rfl⟩
      unfold polyXExpPlusCCoeff
      have hle : ((if decide (j = 0) then 0 else 0) + (if decide (j = 0 % x.1.2) then 1 else 0)) % x.1.1 ≤ 1 := by
        refine le_trans (Nat.mod_le _ _) ?_; split_ifs <;> omega
      exact le_trans (natEnc_length_mono hle) (le_of_eq h1L)
    have h1 := polyEnc_length_le hmem
    rw [polyXExpPlusCList_length] at h1
    have h2 : x.1.2 * (2 * 1 + 2) ≤ (x.1.2 + 1) * (4 * L) := Nat.mul_le_mul (Nat.le_succ _) (by omega)
    have h3 : (x.1.2 + 1) * (4 * L) = 4 * ((x.1.2 + 1) * L) := by ring
    linarith only [h1, h2, h3]
  have hbase0_le_any : (polyEnc (polyXExpPlusCList x.1.1 x.1.2 x.2.1 1)).length ≤ 4 * ((x.1.2 + 1) * L) := by
    have hmem : ∀ c ∈ polyXExpPlusCList x.1.1 x.1.2 x.2.1 1, (natEnc c).length ≤ L := by
      intro c hc; rcases List.mem_map.mp hc with ⟨j, _, rfl⟩
      unfold polyXExpPlusCCoeff
      have hle : ((if decide (j = 0) then x.2.1 else 0) + (if decide (j = 1 % x.1.2) then 1 else 0)) % x.1.1 ≤ x.2.1 + 1 := by
        refine le_trans (Nat.mod_le _ _) ?_; split_ifs <;> omega
      exact le_trans (natEnc_length_mono hle) (le_trans (natEnc_length_succ_le _) (by dsimp only [L]; omega))
    have h1 := polyEnc_length_le hmem
    rw [polyXExpPlusCList_length] at h1
    have h2 : x.1.2 * (2 * L + 2) ≤ (x.1.2 + 1) * (4 * L) := Nat.mul_le_mul (Nat.le_succ _) (by omega)
    have h3 : (x.1.2 + 1) * (4 * L) = 4 * ((x.1.2 + 1) * L) := by ring
    linarith only [h1, h2, h3]
  let acc0 := polyXExpPlusCList x.1.1 x.1.2 0 0
  let base0 := polyXExpPlusCList x.1.1 x.1.2 x.2.1 1
  let s0 : PolyPowState := ((x.2.2, x.1), (acc0, base0))
  have hS0L : (polyPowStateEnc s0).length ≤ 36 * ((x.1.2 + 1) * L) := by
    dsimp only [polyPowStateEnc, s0, acc0, base0]
    simp only [pairBitEnc_length]
    have h1 : 2 * (2 * (natEnc x.2.2).length + 2 + (2 * (natEnc x.1.1).length + 2 + (natEnc x.1.2).length)) + 2 ≤ 20 * L := by
      dsimp only [L]; omega
    linarith only [h1, hacc0_le_any, hbase0_le_any, hLleRL, hL1]
  dsimp only [tmPolyPowModCyclic, TM2Spec.weaken]
  constructor
  · have hN0_t := le_trans (comp_t _ tmNatIsZero x hp4.1
      (by have h := (tmNatIsZero_cost x.1.1).1; dsimp only [L] at h ⊢; omega : tmNatIsZero.timeOf x.1.1 ≤ 600 * L)
      (l := 18 * L) (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L] at hIn ⊢; omega)) (by omega : _ ≤ 2500 * L)
    have hEmpty_t : (TM2Spec.const nat4Enc polyEnc []).timeOf x ≤ 60 * L := by
      simp only [tm2Spec_const_timeOf]; omega
    have hNR_t : (TM2Spec.fst nat2Enc nat2Enc).timeOf x ≤ 80 * L := by
      simp only [tm2Spec_fst_timeOf, nat2Enc_length, L]; omega
    have hC00_t : (TM2Spec.const nat4Enc nat2Enc (0, 0)).timeOf x ≤ 60 * L := by
      simp only [tm2Spec_const_timeOf]; omega
    have hAccIn_t := pair_t _ _ x hNR_t hC00_t (l := 22 * L)
      (by simp only [nat2Enc_length, natEnc_length_zero]; omega)
    have hAcc0_raw : tmPolyXExpPlusC.timeOf (x.1, (0, 0)) ≤ (x.1.2 + 1) ^ 2 * (10 ^ 14 * L ^ 2) := by
      have h := (tmPolyXExpPlusC_cost (x.1, (0, 0))).1
      dsimp only at h
      have hle : (natEnc x.1.1).length + (natEnc x.1.2).length + (natEnc 0).length + (natEnc 0).length + 1 ≤ L := by
        simp only [natEnc_length_zero, L]; omega
      have hsq : ((natEnc x.1.1).length + (natEnc x.1.2).length + (natEnc 0).length + (natEnc 0).length + 1) ^ 2 ≤ L ^ 2 := by
        nlinarith only [hle]
      exact le_trans h (Nat.mul_le_mul_left _ (by linarith only [hsq]))
    have hAcc0_t := comp_t _ tmPolyXExpPlusC x hAccIn_t hAcc0_raw (l := 32 * ((x.1.2 + 1) * L))
      (by have h1 : (nat4Enc (x.1, (0, 0))).length ≤ 10 * L := by simp only [nat4Enc_length, natEnc_length_zero, L]; omega
          linarith only [hIn, h1, hacc0_le_any, hLleRL, hL1])
    have hC1_t : (TM2Spec.const nat4Enc natEnc 1).timeOf x ≤ 60 * L := by
      simp only [tm2Spec_const_timeOf]; omega
    have hA1_t := pair_t tmProj4_3 _ x hp4.2.2.2.2.1 hC1_t (l := 18 * L) (by dsimp only [L] at hIn ⊢; omega)
    have hBaseIn_t := pair_t _ _ x hNR_t hA1_t (l := 24 * L)
      (by simp only [pairBitEnc_length, h1L]; dsimp only [L] at hIn hNR ⊢; omega)
    have hBase0_raw : tmPolyXExpPlusC.timeOf (x.1, (x.2.1, 1)) ≤ (x.1.2 + 1) ^ 2 * (4 * 10 ^ 14 * L ^ 2) := by
      have h := (tmPolyXExpPlusC_cost (x.1, (x.2.1, 1))).1
      dsimp only at h
      have hle : (natEnc x.1.1).length + (natEnc x.1.2).length + (natEnc x.2.1).length + (natEnc 1).length + 1 ≤ 2 * L := by
        rw [h1L]; dsimp only [L]; omega
      have hsq : ((natEnc x.1.1).length + (natEnc x.1.2).length + (natEnc x.2.1).length + (natEnc 1).length + 1) ^ 2 ≤ 4 * L ^ 2 := by
        nlinarith only [hle]
      exact le_trans h (Nat.mul_le_mul_left _ (by linarith only [hsq]))
    have hBase0_t := comp_t _ tmPolyXExpPlusC x hBaseIn_t hBase0_raw (l := 36 * ((x.1.2 + 1) * L))
      (by have h1 : (nat4Enc (x.1, (x.2.1, 1))).length ≤ 14 * L := by simp only [nat4Enc_length, h1L, L]; omega
          linarith only [hIn, h1, hbase0_le_any, hLleRL, hL1])
    have hENR_t := pair_t tmProj4_4 _ x hp4.2.2.2.2.2.2.1 hNR_t (l := 20 * L) (by dsimp only [L] at hIn hNR ⊢; omega)
    have hAB0_t := pair_t _ _ x hAcc0_t hBase0_t (l := 26 * ((x.1.2 + 1) * L))
      (by linarith only [hIn, hacc0_le_any, hbase0_le_any, hLleRL, hL1])
    have hInit_t := pair_t _ _ x hENR_t hAB0_t (l := 40 * ((x.1.2 + 1) * L))
      (by have h1 : (nat3Enc (x.2.2, x.1)).length ≤ 10 * L := by simp only [nat3Enc_length, L]; omega
          have h2 : (pairBitEnc polyEnc polyEnc (acc0, base0)).length ≤ 14 * ((x.1.2 + 1) * L) := by
            simp only [pairBitEnc_length]; dsimp only [acc0, base0]; linarith only [hacc0_le_any, hbase0_le_any, hLleRL, hL1]
          linarith only [hIn, h1, h2, hLleRL, hL1])
    refine le_trans (cond_t _ _ _ x hN0_t
      (t1 := ((natEnc x.2.2).length + 1) * (x.1.2 + 1) ^ 4 * (10 ^ 13 * M2 + 10 ^ 25 * L ^ 2))
      (by
        split_ifs with hn0
        · have hdist : ((natEnc x.2.2).length + 1) * (x.1.2 + 1) ^ 4 * (10 ^ 13 * M2 + 10 ^ 25 * L ^ 2) =
              ((natEnc x.2.2).length + 1) * (x.1.2 + 1) ^ 4 * (10 ^ 13 * M2) +
                10 ^ 25 * (((natEnc x.2.2).length + 1) * (x.1.2 + 1) ^ 4 * L ^ 2) := by ring
          have hnn : 0 ≤ ((natEnc x.2.2).length + 1) * (x.1.2 + 1) ^ 4 * (10 ^ 13 * M2) := Nat.zero_le _
          linarith only [hEmpty_t, hL1, hL2, hL2leER4L2, hdist, hnn]
        · have hne : x.1.1 ≠ 0 := by simpa [decide_eq_true_eq] using hn0
          have hB0 : max (natEnc x.1.1).length (max (maxNatEncLen acc0) (maxNatEncLen base0)) = (natEnc x.1.1).length :=
            max_eq_left (max_le (polyXExpPlusCList_maxNatEncLen hne) (polyXExpPlusCList_maxNatEncLen hne))
          have hP0 : max (x.1.2 * (2 * (natEnc x.1.1).length + 2)) (max (polyEnc acc0).length (polyEnc base0).length) ≤
              4 * ((x.1.2 + 1) * L) := by
            refine max_le ?_ (max_le hacc0_le_any hbase0_le_any)
            have h1 : x.1.2 * (2 * (natEnc x.1.1).length + 2) ≤ (x.1.2 + 1) * (4 * L) :=
              Nat.mul_le_mul (Nat.le_succ _) (by dsimp only [L]; omega)
            have h2 : (x.1.2 + 1) * (4 * L) = 4 * ((x.1.2 + 1) * L) := by ring
            linarith only [h1, h2]
          have hL0 : (natEnc x.2.2).length + (natEnc x.1.1).length + (natEnc x.1.2).length +
              2 * max (x.1.2 * (2 * (natEnc x.1.1).length + 2)) (max (polyEnc acc0).length (polyEnc base0).length) + 1 ≤
              10 * ((x.1.2 + 1) * L) := by
            have h1 : (natEnc x.2.2).length + (natEnc x.1.1).length + (natEnc x.1.2).length + 1 ≤ L := by dsimp only [L]; omega
            linarith only [h1, hP0, hLleRL]
          have hL0sq : ((natEnc x.2.2).length + (natEnc x.1.1).length + (natEnc x.1.2).length +
              2 * max (x.1.2 * (2 * (natEnc x.1.1).length + 2)) (max (polyEnc acc0).length (polyEnc base0).length) + 1) ^ 2 ≤
              100 * ((x.1.2 + 1) ^ 2 * L ^ 2) := by
            have h1 : (10 * ((x.1.2 + 1) * L)) ^ 2 = 100 * ((x.1.2 + 1) ^ 2 * L ^ 2) := by ring
            have h2 := Nat.pow_le_pow_left hL0 2
            linarith only [h1, h2]
          have hOutRun : (polyEnc (polyPowAux x.1.1 x.1.2 acc0 base0 x.2.2)).length ≤ 4 * ((x.1.2 + 1) * L) := by
            have heq : polyPowAux x.1.1 x.1.2 acc0 base0 x.2.2 = polyPowList x.1.1 x.1.2 x.2.1 x.2.2 := by
              simp [polyPowList, hne, acc0, base0]
            rw [heq]; exact hOutAll
          have hLoop_t : (tmPolyPowLoop M).timeOf s0 ≤
              ((natEnc x.2.2).length + 1) * (x.1.2 + 1) ^ 4 * (4 * 10 ^ 12 * M2 + 4 * 10 ^ 24 * L ^ 2) := by
            unfold tmPolyPowLoop
            rw [tmLoopBounded_timeOf]
            dsimp only [s0]
            rw [hB0]
            have hinner : (x.1.2 + 1) ^ 2 * (3 * 10 ^ 12 * M2 + 3 * 10 ^ 22 *
                ((natEnc x.2.2).length + (natEnc x.1.1).length + (natEnc x.1.2).length +
                  2 * max (x.1.2 * (2 * (natEnc x.1.1).length + 2)) (max (polyEnc acc0).length (polyEnc base0).length) + 1) ^ 2) ≤
                (x.1.2 + 1) ^ 4 * (3 * 10 ^ 12 * M2 + 3 * 10 ^ 24 * L ^ 2) := by
              have h1 : (x.1.2 + 1) ^ 2 * (3 * 10 ^ 12 * M2 + 3 * 10 ^ 22 *
                  ((natEnc x.2.2).length + (natEnc x.1.1).length + (natEnc x.1.2).length +
                    2 * max (x.1.2 * (2 * (natEnc x.1.1).length + 2)) (max (polyEnc acc0).length (polyEnc base0).length) + 1) ^ 2) ≤
                  (x.1.2 + 1) ^ 2 * (3 * 10 ^ 12 * M2 + 3 * 10 ^ 24 * ((x.1.2 + 1) ^ 2 * L ^ 2)) :=
                Nat.mul_le_mul_left _ (by linarith only [hL0sq])
              have h2 : (x.1.2 + 1) ^ 2 * (3 * 10 ^ 12 * M2) ≤ (x.1.2 + 1) ^ 4 * (3 * 10 ^ 12 * M2) :=
                Nat.mul_le_mul_right _ hR2le4
              have h3 : (x.1.2 + 1) ^ 2 * (3 * 10 ^ 12 * M2 + 3 * 10 ^ 24 * ((x.1.2 + 1) ^ 2 * L ^ 2)) =
                  (x.1.2 + 1) ^ 2 * (3 * 10 ^ 12 * M2) + (x.1.2 + 1) ^ 4 * (3 * 10 ^ 24 * L ^ 2) := by ring
              have h4 : (x.1.2 + 1) ^ 4 * (3 * 10 ^ 12 * M2 + 3 * 10 ^ 24 * L ^ 2) =
                  (x.1.2 + 1) ^ 4 * (3 * 10 ^ 12 * M2) + (x.1.2 + 1) ^ 4 * (3 * 10 ^ 24 * L ^ 2) := by ring
              linarith only [h1, h2, h3, h4]
            have hmul := Nat.mul_le_mul_left ((natEnc x.2.2).length + 1) hinner
            have hdist1 : ((natEnc x.2.2).length + 1) * ((x.1.2 + 1) ^ 4 * (3 * 10 ^ 12 * M2 + 3 * 10 ^ 24 * L ^ 2)) =
                ((natEnc x.2.2).length + 1) * (x.1.2 + 1) ^ 4 * (3 * 10 ^ 12 * M2 + 3 * 10 ^ 24 * L ^ 2) := by ring
            have hdist2 : ((natEnc x.2.2).length + 1) * (x.1.2 + 1) ^ 4 * (4 * 10 ^ 12 * M2 + 4 * 10 ^ 24 * L ^ 2) =
                ((natEnc x.2.2).length + 1) * (x.1.2 + 1) ^ 4 * (3 * 10 ^ 12 * M2 + 3 * 10 ^ 24 * L ^ 2) +
                  ((natEnc x.2.2).length + 1) * (x.1.2 + 1) ^ 4 * (10 ^ 12 * M2) +
                    10 ^ 24 * (((natEnc x.2.2).length + 1) * (x.1.2 + 1) ^ 4 * L ^ 2) := by ring
            have hnn : 0 ≤ ((natEnc x.2.2).length + 1) * (x.1.2 + 1) ^ 4 * (10 ^ 12 * M2) := Nat.zero_le _
            have hS0L' : (polyPowStateEnc ((x.2.2, x.1), (acc0, base0))).length ≤ 36 * ((x.1.2 + 1) * L) := hS0L
            linarith only [hmul, hdist1, hdist2, hnn, hS0L', hOutRun, hL1, hL2, hRLleER4L2, hL2leER4L2]
          refine le_trans (comp_t _ (tmPolyPowLoop M) x hInit_t hLoop_t (l := 56 * ((x.1.2 + 1) * L))
            (by linarith only [hIn, hS0L, hOutRun, hLleRL, hL1])) ?_
          have hR2L2le : (x.1.2 + 1) ^ 2 * (10 ^ 14 * L ^ 2) ≤ ((natEnc x.2.2).length + 1) * (x.1.2 + 1) ^ 4 * (10 ^ 14 * L ^ 2) := by
            have h1 : (x.1.2 + 1) ^ 2 * (10 ^ 14 * L ^ 2) ≤ (x.1.2 + 1) ^ 4 * (10 ^ 14 * L ^ 2) :=
              Nat.mul_le_mul_right _ hR2le4
            have h2 : 1 * ((x.1.2 + 1) ^ 4 * (10 ^ 14 * L ^ 2)) ≤ ((natEnc x.2.2).length + 1) * ((x.1.2 + 1) ^ 4 * (10 ^ 14 * L ^ 2)) :=
              Nat.mul_le_mul_right _ hposE
            have h3 : ((natEnc x.2.2).length + 1) * ((x.1.2 + 1) ^ 4 * (10 ^ 14 * L ^ 2)) =
                ((natEnc x.2.2).length + 1) * (x.1.2 + 1) ^ 4 * (10 ^ 14 * L ^ 2) := by ring
            linarith only [h1, h2, h3]
          have hR2L2le4 : (x.1.2 + 1) ^ 2 * (4 * 10 ^ 14 * L ^ 2) ≤ 4 * (((natEnc x.2.2).length + 1) * (x.1.2 + 1) ^ 4 * (10 ^ 14 * L ^ 2)) := by
            have h1 : (x.1.2 + 1) ^ 2 * (4 * 10 ^ 14 * L ^ 2) = 4 * ((x.1.2 + 1) ^ 2 * (10 ^ 14 * L ^ 2)) := by ring
            linarith only [h1, hR2L2le]
          have hdist : ((natEnc x.2.2).length + 1) * (x.1.2 + 1) ^ 4 * (10 ^ 13 * M2 + 10 ^ 25 * L ^ 2) =
              2 * (((natEnc x.2.2).length + 1) * (x.1.2 + 1) ^ 4 * (4 * 10 ^ 12 * M2 + 4 * 10 ^ 24 * L ^ 2)) +
                ((natEnc x.2.2).length + 1) * (x.1.2 + 1) ^ 4 * (2 * 10 ^ 12 * M2) +
                  2 * 10 ^ 24 * (((natEnc x.2.2).length + 1) * (x.1.2 + 1) ^ 4 * L ^ 2) := by ring
          have hdist4 : ((natEnc x.2.2).length + 1) * (x.1.2 + 1) ^ 4 * (10 ^ 14 * L ^ 2) =
              10 ^ 14 * (((natEnc x.2.2).length + 1) * (x.1.2 + 1) ^ 4 * L ^ 2) := by ring
          have hnn : 0 ≤ ((natEnc x.2.2).length + 1) * (x.1.2 + 1) ^ 4 * (2 * 10 ^ 12 * M2) := Nat.zero_le _
          linarith only [hR2L2le, hR2L2le4, hdist, hdist4, hnn, hL1, hL2, hRLleER4L2, hL2leER4L2])
      (l := 20 * ((x.1.2 + 1) * L))
      (by change (nat4Enc x).length + (polyEnc (polyPowList x.1.1 x.1.2 x.2.1 x.2.2)).length + 1 ≤ 20 * ((x.1.2 + 1) * L)
          linarith only [hIn, hOutAll, hLleRL, hL1])) ?_
    have hdist : ((natEnc x.2.2).length + 1) * (x.1.2 + 1) ^ 4 * (10 ^ 14 * M2 + 10 ^ 26 * L ^ 2) =
        2 * (((natEnc x.2.2).length + 1) * (x.1.2 + 1) ^ 4 * (10 ^ 13 * M2 + 10 ^ 25 * L ^ 2)) +
          ((natEnc x.2.2).length + 1) * (x.1.2 + 1) ^ 4 * (8 * 10 ^ 13 * M2) +
            8 * 10 ^ 25 * (((natEnc x.2.2).length + 1) * (x.1.2 + 1) ^ 4 * L ^ 2) := by ring
    have hnn : 0 ≤ ((natEnc x.2.2).length + 1) * (x.1.2 + 1) ^ 4 * (8 * 10 ^ 13 * M2) := Nat.zero_le _
    linarith only [hL1, hL2, hRLleER4L2, hL2leER4L2, hdist, hnn]
  · have hms0 : 0 ≤ mulSpace M (2 * (natEnc x.1.1).length) := Nat.zero_le _
    have hN0_s := comp_s_flat _ tmNatIsZero x hp4.2.1
      (by have h := (tmNatIsZero_cost x.1.1).2; dsimp only [L] at h ⊢; omega : tmNatIsZero.spaceOf x.1.1 ≤ 60 * L)
      (l := 18 * L) (s := 200 * L)
      (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L] at hIn ⊢; omega) (by omega) (by omega)
    have hEmpty_s : (TM2Spec.const nat4Enc polyEnc []).spaceOf x ≤ 40 * L := by
      simp only [tm2Spec_const_spaceOf]; change (nat4Enc x).length + 0 + 1 ≤ 40 * L; omega
    have hNR_s : (TM2Spec.fst nat2Enc nat2Enc).spaceOf x ≤ 50 * L := by
      simp only [tm2Spec_fst_spaceOf, nat2Enc_length, L]; omega
    have hC00_s : (TM2Spec.const nat4Enc nat2Enc (0, 0)).spaceOf x ≤ 40 * L := by
      simp only [tm2Spec_const_spaceOf, nat2Enc_length, natEnc_length_zero]; omega
    have hAccIn_s := pair_s_flat _ _ x hNR_s hC00_s (l := 22 * L) (s := 200 * L)
      (by simp only [nat2Enc_length, natEnc_length_zero]; omega) (by omega) (by omega)
    have hAcc0_raw : tmPolyXExpPlusC.spaceOf (x.1, (0, 0)) ≤ 300000 * ((x.1.2 + 1) * L) := by
      have h := (tmPolyXExpPlusC_cost (x.1, (0, 0))).2
      dsimp only at h
      have hle : (natEnc x.1.1).length + (natEnc x.1.2).length + (natEnc 0).length + (natEnc 0).length + 1 ≤ L := by
        simp only [natEnc_length_zero, L]; omega
      have hmul := Nat.mul_le_mul_left (x.1.2 + 1) (Nat.mul_le_mul_left 300000 hle)
      have hdist : (x.1.2 + 1) * (300000 * L) = 300000 * ((x.1.2 + 1) * L) := by ring
      linarith only [h, hmul, hdist]
    have hAcc0_s := comp_s_flat _ tmPolyXExpPlusC x hAccIn_s hAcc0_raw (l := 32 * ((x.1.2 + 1) * L))
      (s := 350000 * ((x.1.2 + 1) * L))
      (by have h1 : (nat4Enc (x.1, (0, 0))).length ≤ 10 * L := by simp only [nat4Enc_length, natEnc_length_zero, L]; omega
          linarith only [hIn, h1, hacc0_le_any, hLleRL, hL1])
      (by linarith only [hLleRL, hRL0]) (by linarith only [hRL0])
    have hC1_s : (TM2Spec.const nat4Enc natEnc 1).spaceOf x ≤ 40 * L := by
      simp only [tm2Spec_const_spaceOf, h1L]; omega
    have hA1_s := pair_s_flat tmProj4_3 _ x hp4.2.2.2.2.2.1 hC1_s (l := 18 * L) (s := 200 * L)
      (by dsimp only [L] at hIn ⊢; omega) (by omega) (by omega)
    have hBaseIn_s := pair_s_flat _ _ x hNR_s hA1_s (l := 24 * L) (s := 350 * L)
      (by simp only [pairBitEnc_length, h1L]; dsimp only [L] at hIn hNR ⊢; omega) (by omega) (by omega)
    have hBase0_raw : tmPolyXExpPlusC.spaceOf (x.1, (x.2.1, 1)) ≤ 600000 * ((x.1.2 + 1) * L) := by
      have h := (tmPolyXExpPlusC_cost (x.1, (x.2.1, 1))).2
      dsimp only at h
      have hle : (natEnc x.1.1).length + (natEnc x.1.2).length + (natEnc x.2.1).length + (natEnc 1).length + 1 ≤ 2 * L := by
        rw [h1L]; dsimp only [L]; omega
      have hmul := Nat.mul_le_mul_left (x.1.2 + 1) (Nat.mul_le_mul_left 300000 hle)
      have hdist : (x.1.2 + 1) * (300000 * (2 * L)) = 600000 * ((x.1.2 + 1) * L) := by ring
      linarith only [h, hmul, hdist]
    have hBase0_s := comp_s_flat _ tmPolyXExpPlusC x hBaseIn_s hBase0_raw (l := 36 * ((x.1.2 + 1) * L))
      (s := 700000 * ((x.1.2 + 1) * L))
      (by have h1 : (nat4Enc (x.1, (x.2.1, 1))).length ≤ 14 * L := by simp only [nat4Enc_length, h1L, L]; omega
          linarith only [hIn, h1, hbase0_le_any, hLleRL, hL1])
      (by linarith only [hLleRL, hRL0]) (by linarith only [hRL0])
    have hENR_s := pair_s_flat tmProj4_4 _ x hp4.2.2.2.2.2.2.2 hNR_s (l := 20 * L) (s := 200 * L)
      (by dsimp only [L] at hIn hNR ⊢; omega) (by omega) (by omega)
    have hAB0_s := pair_s_flat _ _ x hAcc0_s hBase0_s (l := 26 * ((x.1.2 + 1) * L)) (s := 800000 * ((x.1.2 + 1) * L))
      (by linarith only [hIn, hacc0_le_any, hbase0_le_any, hLleRL, hL1])
      (by linarith only [hRL0]) (by linarith only [hRL0])
    have hInit_s := pair_s_flat _ _ x hENR_s hAB0_s (l := 40 * ((x.1.2 + 1) * L)) (s := 900000 * ((x.1.2 + 1) * L))
      (by have h1 : (nat3Enc (x.2.2, x.1)).length ≤ 10 * L := by simp only [nat3Enc_length, L]; omega
          have h2 : (pairBitEnc polyEnc polyEnc (acc0, base0)).length ≤ 14 * ((x.1.2 + 1) * L) := by
            simp only [pairBitEnc_length]; dsimp only [acc0, base0]; linarith only [hacc0_le_any, hbase0_le_any, hLleRL, hL1]
          linarith only [hIn, h1, h2, hLleRL, hL1])
      (by linarith only [hLleRL, hRL0]) (by linarith only [hRL0])
    exact cond_s_flat _ _ _ x hN0_s (sb := mulSpace M (2 * (natEnc x.1.1).length) + 9 * 10 ^ 8 * ((x.1.2 + 1) ^ 2 * L))
      (by
        split_ifs with hn0
        · linarith only [hEmpty_s, hms0, hLleR2L, hR2L0]
        · have hne : x.1.1 ≠ 0 := by simpa [decide_eq_true_eq] using hn0
          have hB0 : max (natEnc x.1.1).length (max (maxNatEncLen acc0) (maxNatEncLen base0)) = (natEnc x.1.1).length :=
            max_eq_left (max_le (polyXExpPlusCList_maxNatEncLen hne) (polyXExpPlusCList_maxNatEncLen hne))
          have hP0 : max (x.1.2 * (2 * (natEnc x.1.1).length + 2)) (max (polyEnc acc0).length (polyEnc base0).length) ≤
              4 * ((x.1.2 + 1) * L) := by
            refine max_le ?_ (max_le hacc0_le_any hbase0_le_any)
            have h1 : x.1.2 * (2 * (natEnc x.1.1).length + 2) ≤ (x.1.2 + 1) * (4 * L) :=
              Nat.mul_le_mul (Nat.le_succ _) (by dsimp only [L]; omega)
            have h2 : (x.1.2 + 1) * (4 * L) = 4 * ((x.1.2 + 1) * L) := by ring
            linarith only [h1, h2]
          have hL0 : (natEnc x.2.2).length + (natEnc x.1.1).length + (natEnc x.1.2).length +
              2 * max (x.1.2 * (2 * (natEnc x.1.1).length + 2)) (max (polyEnc acc0).length (polyEnc base0).length) + 1 ≤
              10 * ((x.1.2 + 1) * L) := by
            have h1 : (natEnc x.2.2).length + (natEnc x.1.1).length + (natEnc x.1.2).length + 1 ≤ L := by dsimp only [L]; omega
            linarith only [h1, hP0, hLleRL]
          have hOutRun : (polyEnc (polyPowAux x.1.1 x.1.2 acc0 base0 x.2.2)).length ≤ 4 * ((x.1.2 + 1) * L) := by
            have heq : polyPowAux x.1.1 x.1.2 acc0 base0 x.2.2 = polyPowList x.1.1 x.1.2 x.2.1 x.2.2 := by
              simp [polyPowList, hne, acc0, base0]
            rw [heq]; exact hOutAll
          have hLoop_s : (tmPolyPowLoop M).spaceOf s0 ≤
              mulSpace M (2 * (natEnc x.1.1).length) + 5 * 10 ^ 8 * ((x.1.2 + 1) ^ 2 * L) := by
            unfold tmPolyPowLoop
            rw [tmLoopBounded_spaceOf]
            dsimp only [s0]
            rw [hB0]
            have hmul : (x.1.2 + 1) * ((natEnc x.2.2).length + (natEnc x.1.1).length + (natEnc x.1.2).length +
                2 * max (x.1.2 * (2 * (natEnc x.1.1).length + 2)) (max (polyEnc acc0).length (polyEnc base0).length) + 1) ≤
                10 * ((x.1.2 + 1) ^ 2 * L) := by
              have h1 := Nat.mul_le_mul_left (x.1.2 + 1) hL0
              have h2 : (x.1.2 + 1) * (10 * ((x.1.2 + 1) * L)) = 10 * ((x.1.2 + 1) ^ 2 * L) := by ring
              linarith only [h1, h2]
            have hS0L' : (polyPowStateEnc ((x.2.2, x.1), (acc0, base0))).length ≤ 36 * ((x.1.2 + 1) * L) := hS0L
            have hm1 : max (polyPowStateEnc ((x.2.2, x.1), (acc0, base0))).length
                (polyEnc (polyPowAux x.1.1 x.1.2 acc0 base0 x.2.2)).length ≤ 36 * ((x.1.2 + 1) ^ 2 * L) :=
              max_le (by linarith only [hS0L', hRLleR2L]) (by linarith only [hOutRun, hRLleR2L])
            have hm2 : max (mulSpace M (2 * (natEnc x.1.1).length) +
                  2 * 10 ^ 7 * ((x.1.2 + 1) * ((natEnc x.2.2).length + (natEnc x.1.1).length + (natEnc x.1.2).length +
                    2 * max (x.1.2 * (2 * (natEnc x.1.1).length + 2)) (max (polyEnc acc0).length (polyEnc base0).length) + 1)))
                (max (polyPowStateEnc ((x.2.2, x.1), (acc0, base0))).length
                  (polyEnc (polyPowAux x.1.1 x.1.2 acc0 base0 x.2.2)).length) ≤
                mulSpace M (2 * (natEnc x.1.1).length) + 3 * 10 ^ 8 * ((x.1.2 + 1) ^ 2 * L) :=
              max_le (by linarith only [hmul, hms0, hR2L0]) (by linarith only [hm1, hms0, hR2L0])
            linarith only [hm2, hS0L', hOutRun, hms0, hRLleR2L, hR2L0, hLleR2L, hL1]
          exact comp_s_flat _ (tmPolyPowLoop M) x hInit_s hLoop_s (l := 56 * ((x.1.2 + 1) * L))
            (s := mulSpace M (2 * (natEnc x.1.1).length) + 9 * 10 ^ 8 * ((x.1.2 + 1) ^ 2 * L))
            (by linarith only [hIn, hS0L, hOutRun, hLleRL, hL1])
            (by linarith only [hms0, hRLleR2L, hR2L0]) (by linarith only [hms0, hRLleR2L, hR2L0]))
      (l := 20 * ((x.1.2 + 1) * L)) (s := mulSpace M (2 * (natEnc x.1.1).length) + 10 ^ 9 * ((x.1.2 + 1) ^ 2 * L))
      (by change (nat4Enc x).length + (polyEnc (polyPowList x.1.1 x.1.2 x.2.1 x.2.2)).length + 1 ≤ 20 * ((x.1.2 + 1) * L)
          linarith only [hIn, hOutAll, hLleRL, hL1])
      (by linarith only [hms0, hLleR2L, hRLleR2L, hR2L0]) (by linarith only [hms0, hRLleR2L, hR2L0])

attribute [irreducible] tmPolyPowModCyclic

/-! ### Pure-Math Cyclic Ring Equivalence (`polyPowList` ↔ `polyPowModCyclic`) -/

private def listToCyclic (n r : ℕ) (p : List ℕ) : Fin r → ZMod n :=
  fun k => (p.getD k.val 0 : ZMod n)

private lemma listToCyclic_XExpPlusC {n r a e : ℕ} :
    listToCyclic n r (polyXExpPlusCList n r a e) = cyclicXExpPlusC n r a e := by
  ext k
  simp only [listToCyclic, polyXExpPlusCList, polyXExpPlusCCoeff, cyclicXExpPlusC]
  have hget : ((List.range r).map fun j =>
      ((if decide (j = 0) then a else 0) + (if decide (j = e % r) then 1 else 0)) % n).getD k.val 0 =
      ((if decide (k.val = 0) then a else 0) + (if decide (k.val = e % r) then 1 else 0)) % n := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range k.isLt]
    rfl
  rw [hget, ZMod.natCast_mod, Nat.cast_add]
  congr 1
  · by_cases h : k.val = 0 <;> simp [h]
  · by_cases h : k.val = e % r <;> simp [h]

private lemma listToCyclic_XExpPlusC_zero {n r : ℕ} :
    listToCyclic n r (polyXExpPlusCList n r 0 0) = cyclicOne n r := by
  rw [listToCyclic_XExpPlusC]
  ext k
  simp only [cyclicXExpPlusC, cyclicOne, Nat.zero_mod, Nat.cast_zero, ite_self, zero_add]; rfl

private lemma listToCyclic_XExpPlusC_one {n r a : ℕ} :
    listToCyclic n r (polyXExpPlusCList n r a 1) = cyclicXPlusC n r a :=
  listToCyclic_XExpPlusC

private lemma polyMulIdx_eq_mod {k r i : ℕ} (hk : k < r) (hi : i < r) :
    polyMulIdx k r i = (k + r - i) % r := by
  unfold polyMulIdx
  by_cases hik : i ≤ k
  · simp only [hik, decide_true, ↓reduceIte]
    have h1 : k + r - i = (k - i) + r := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · simp only [hik, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [Nat.mod_eq_of_lt (by omega)]

private lemma polyMulCoeffAux_cast {n r k : ℕ} {p q : List ℕ} (hn : n ≠ 0) (hk : k < r) :
    ∀ i acc, i ≤ r →
      (polyMulCoeffAux n r k p q i acc : ZMod n) =
        (acc : ZMod n) + ∑ j ∈ Finset.range i,
          (p.getD j 0 : ZMod n) * (q.getD ((k + r - j) % r) 0 : ZMod n) := by
  intro i
  induction i with
  | zero =>
    intro acc _
    rw [polyMulCoeffAux]; simp [hn]
  | succ i ih =>
    intro acc hi
    rw [polyMulCoeffAux]
    simp only [hn, ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel]
    rw [ih _ (Nat.le_of_succ_le hi), ZMod.natCast_mod, Nat.cast_add, Finset.sum_range_succ]
    simp only [polyMulTerm, ZMod.natCast_mod, Nat.cast_mul, polyMulIdx_eq_mod hk (Nat.lt_of_succ_le hi)]
    ring

private lemma listToCyclic_mul {n r : ℕ} {p q : List ℕ} (hn : n ≠ 0) :
    listToCyclic n r (polyMulList n r p q) =
      cyclicMul n r (listToCyclic n r p) (listToCyclic n r q) := by
  ext k
  simp only [listToCyclic, polyMulList, cyclicMul]
  have hget : ((List.range r).map fun j => polyMulCoeffList n r j p q).getD k.val 0 =
      polyMulCoeffList n r k.val p q := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range k.isLt]
    rfl
  rw [hget, polyMulCoeffList, polyMulCoeffAux_cast hn k.isLt r 0 le_rfl, Nat.cast_zero, zero_add]
  symm
  exact Fin.sum_univ_eq_sum_range (fun j => (p.getD j 0 : ZMod n) * (q.getD ((k.val + r - j) % r) 0 : ZMod n)) r

private lemma listToCyclic_polyPowAux {n r : ℕ} (hn : n ≠ 0) :
    ∀ e acc base (f g : Polynomial (ZMod n)),
      listToCyclic n r acc = polyToCyclic n r f →
      listToCyclic n r base = polyToCyclic n r g →
      listToCyclic n r (polyPowAux n r acc base e) = polyToCyclic n r (f * g ^ e) := by
  intro e
  induction e using Nat.strong_induction_on with
  | h e ih =>
    intro acc base f g hacc hbase
    rw [polyPowAux]
    by_cases he : e = 0
    · subst he; simp [hacc]
    · simp only [he, ↓reduceDIte]
      have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero he) (by decide)
      have hsq : listToCyclic n r (polyMulList n r base base) = polyToCyclic n r (g ^ 2) := by
        rw [listToCyclic_mul hn, hbase, ← polyToCyclic_mul, sq]
      by_cases hodd : e % 2 = 1
      · simp only [hodd, decide_true, ↓reduceIte]
        have hmul : listToCyclic n r (polyMulList n r acc base) = polyToCyclic n r (f * g) := by
          rw [listToCyclic_mul hn, hacc, hbase, ← polyToCyclic_mul]
        rw [ih (e / 2) hlt _ _ (f * g) (g ^ 2) hmul hsq]
        congr 1
        rw [mul_assoc, ← pow_mul, ← pow_succ']
        congr 2; omega
      · simp only [hodd, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [ih (e / 2) hlt _ _ f (g ^ 2) hacc hsq]
        congr 1
        rw [← pow_mul]
        congr 2; omega

private lemma listToCyclic_polyPowList {n r a e : ℕ} (hn : n ≠ 0) :
    listToCyclic n r (polyPowList n r a e) = polyPowModCyclic n r a e := by
  simp only [polyPowList, hn, decide_false, Bool.false_eq_true, ↓reduceIte]
  rw [listToCyclic_polyPowAux hn e _ _ 1 (Polynomial.X + Polynomial.C (a : ZMod n))
    (by rw [listToCyclic_XExpPlusC_zero, polyToCyclic_one])
    (by rw [listToCyclic_XExpPlusC_one, polyToCyclic_X_add_C]),
    one_mul, polyPowModCyclic_eq_polyToCyclic]

private lemma polyPowList_eq_XExpPlusC_iff {n r a : ℕ} (hn : n ≠ 0) :
    polyPowList n r a n = polyXExpPlusCList n r a n ↔
      ∀ k : Fin r, polyPowModCyclic n r a n k = cyclicXExpPlusC n r a n k := by
  constructor
  · intro h k
    rw [← listToCyclic_polyPowList hn, ← listToCyclic_XExpPlusC, h]
  · intro hall
    have hlen1 : (polyPowList n r a n).length = r := polyPowList_length hn
    have hlen2 : (polyXExpPlusCList n r a n).length = r := polyXExpPlusCList_length n r a n
    refine List.ext_getElem (by rw [hlen1, hlen2]) fun k hk1 hk2 => ?_
    have hk : k < r := by omega
    have hcast := hall ⟨k, hk⟩
    rw [← listToCyclic_polyPowList hn, ← listToCyclic_XExpPlusC] at hcast
    simp only [listToCyclic, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1,
      List.getElem?_eq_getElem hk2, Option.getD_some] at hcast
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ n).mp hcast
    have hlt1 : (polyPowList n r a n)[k] < n := polyPowList_lt hn (List.getElem_mem hk1)
    have hlt2 : (polyXExpPlusCList n r a n)[k] < n := polyXExpPlusCList_lt hn (List.getElem_mem hk2)
    rwa [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod

/-! ### AKS Polynomial Congruence Loop (`tmPolyCheck`) -/

private def polyCheckPred (p : ℕ × (ℕ × ℕ)) : Bool :=
  !decide (polyPowList p.2.1 p.2.2 p.1 p.2.1 = polyXExpPlusCList p.2.1 p.2.2 p.1 p.2.1)

private noncomputable def tmPolyCheckPred (M : MulSpec) :
    TM2Spec (pairBitEnc natEnc nat2Enc) boolBitEnc polyCheckPred :=
  let ea := pairBitEnc natEnc nat2Enc
  let pA := TM2Spec.fst natEnc nat2Enc
  let pNR := TM2Spec.snd natEnc nat2Enc
  let pN := TM2Spec.comp pNR (TM2Spec.fst natEnc natEnc)
  let mIn := TM2Spec.pair pNR (TM2Spec.pair pA pN)
  let mLhs := TM2Spec.comp mIn (tmPolyPowModCyclic M)
  let mRhs := TM2Spec.comp mIn tmPolyXExpPlusC
  let mEq := TM2Spec.comp (TM2Spec.pair mLhs mRhs) tmListEq
  let m := TM2Spec.cond mEq (TM2Spec.const ea boolBitEnc false) (TM2Spec.const ea boolBitEnc true)
  m.weaken (fun p => by unfold polyCheckPred; cases decide (polyPowList p.2.1 p.2.2 p.1 p.2.1 = polyXExpPlusCList p.2.1 p.2.2 p.1 p.2.1) <;> rfl)
    m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmPolyCheckPred_cost (M : MulSpec) (p : ℕ × (ℕ × ℕ)) :
    let L := (natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1
    let M2 := mulTimeBound M (2 * (natEnc p.2.1).length)
    (tmPolyCheckPred M).timeOf p ≤ ((natEnc p.2.1).length + 1) * (p.2.2 + 1) ^ 4 * (2 * 10 ^ 15 * M2 + 10 ^ 28 * L ^ 2) ∧
    (tmPolyCheckPred M).spaceOf p ≤ mulSpace M (2 * (natEnc p.2.1).length) + 10 ^ 10 * ((p.2.2 + 1) ^ 2 * L) := by
  intro L M2
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hL2 : L ≤ L ^ 2 := by nlinarith only [hL1]
  have hposN : 1 ≤ (natEnc p.2.1).length + 1 := Nat.succ_pos _
  have hposR : 1 ≤ p.2.2 + 1 := Nat.succ_pos _
  have hRle2 : p.2.2 + 1 ≤ (p.2.2 + 1) ^ 2 := by nlinarith only [hposR]
  have hR2le4 : (p.2.2 + 1) ^ 2 ≤ (p.2.2 + 1) ^ 4 := by
    have h1 : 1 ≤ (p.2.2 + 1) ^ 2 := by nlinarith only [hposR]
    nlinarith only [h1]
  have hNR4pos : 1 ≤ ((natEnc p.2.1).length + 1) * (p.2.2 + 1) ^ 4 :=
    Nat.mul_le_mul hposN (by nlinarith only [hposR, hRle2, hR2le4] : 1 ≤ (p.2.2 + 1) ^ 4)
  have hRL0 : 0 ≤ (p.2.2 + 1) * L := Nat.zero_le _
  have hR2L0 : 0 ≤ (p.2.2 + 1) ^ 2 * L := Nat.zero_le _
  have hLleRL : L ≤ (p.2.2 + 1) * L := by have := Nat.mul_le_mul_right L hposR; rwa [Nat.one_mul] at this
  have hRLleR2L : (p.2.2 + 1) * L ≤ (p.2.2 + 1) ^ 2 * L := Nat.mul_le_mul_right L hRle2
  have hLleR2L : L ≤ (p.2.2 + 1) ^ 2 * L := le_trans hLleRL hRLleR2L
  have hR2L2le : (p.2.2 + 1) ^ 2 * L ^ 2 ≤ ((natEnc p.2.1).length + 1) * (p.2.2 + 1) ^ 4 * L ^ 2 := by
    have h1 : (p.2.2 + 1) ^ 2 * L ^ 2 ≤ (p.2.2 + 1) ^ 4 * L ^ 2 := Nat.mul_le_mul_right _ hR2le4
    have h2 : 1 * ((p.2.2 + 1) ^ 4 * L ^ 2) ≤ ((natEnc p.2.1).length + 1) * ((p.2.2 + 1) ^ 4 * L ^ 2) :=
      Nat.mul_le_mul_right _ hposN
    have h3 : ((natEnc p.2.1).length + 1) * ((p.2.2 + 1) ^ 4 * L ^ 2) =
        ((natEnc p.2.1).length + 1) * (p.2.2 + 1) ^ 4 * L ^ 2 := by ring
    linarith only [h1, h2, h3]
  have hRLleNR4L2 : (p.2.2 + 1) * L ≤ ((natEnc p.2.1).length + 1) * (p.2.2 + 1) ^ 4 * L ^ 2 :=
    le_trans (Nat.mul_le_mul hRle2 hL2) hR2L2le
  have hL2leNR4L2 : L ^ 2 ≤ ((natEnc p.2.1).length + 1) * (p.2.2 + 1) ^ 4 * L ^ 2 := by
    have := Nat.mul_le_mul_right (L ^ 2) hNR4pos; rwa [Nat.one_mul] at this
  have hNR : (nat2Enc p.2).length ≤ 4 * L := by simp only [nat2Enc_length, L]; omega
  have hNR' : (pairBitEnc natEnc natEnc p.2).length ≤ 4 * L := hNR
  have hIn : (pairBitEnc natEnc nat2Enc p).length ≤ 10 * L := by simp only [pairBitEnc_length, L]; omega
  have hInExp : 2 * (natEnc p.1).length + 2 + (2 * (natEnc p.2.1).length + 2 + (natEnc p.2.2).length) ≤ 10 * L := by
    dsimp only [L]; omega
  have hMIn : (nat4Enc (p.2, (p.1, p.2.1))).length ≤ 16 * L := by simp only [nat4Enc_length, L]; omega
  have hLhsL : (polyEnc (polyPowList p.2.1 p.2.2 p.1 p.2.1)).length ≤ 4 * ((p.2.2 + 1) * L) := by
    have h1 := polyPowList_polyEnc_le p.2.1 p.2.2 p.1 p.2.1
    have h2 : p.2.2 * (2 * (natEnc p.2.1).length + 2) ≤ (p.2.2 + 1) * (4 * L) :=
      Nat.mul_le_mul (Nat.le_succ _) (by dsimp only [L]; omega)
    have h3 : (p.2.2 + 1) * (4 * L) = 4 * ((p.2.2 + 1) * L) := by ring
    linarith only [h1, h2, h3]
  have hRhsL : (polyEnc (polyXExpPlusCList p.2.1 p.2.2 p.1 p.2.1)).length ≤ 4 * ((p.2.2 + 1) * L) := by
    have hmem : ∀ c ∈ polyXExpPlusCList p.2.1 p.2.2 p.1 p.2.1, (natEnc c).length ≤ L := by
      intro c hc; rcases List.mem_map.mp hc with ⟨j, _, rfl⟩
      unfold polyXExpPlusCCoeff
      have hle : ((if decide (j = 0) then p.1 else 0) + (if decide (j = p.2.1 % p.2.2) then 1 else 0)) % p.2.1 ≤ p.1 + 1 := by
        refine le_trans (Nat.mod_le _ _) ?_; split_ifs <;> omega
      exact le_trans (natEnc_length_mono hle) (le_trans (natEnc_length_succ_le _) (by dsimp only [L]; omega))
    have h1 := polyEnc_length_le hmem
    rw [polyXExpPlusCList_length] at h1
    have h2 : p.2.2 * (2 * L + 2) ≤ (p.2.2 + 1) * (4 * L) := Nat.mul_le_mul (Nat.le_succ _) (by omega)
    have h3 : (p.2.2 + 1) * (4 * L) = 4 * ((p.2.2 + 1) * L) := by ring
    linarith only [h1, h2, h3]
  have hL4 : (natEnc p.2.1).length + (natEnc p.2.2).length + (natEnc p.1).length + (natEnc p.2.1).length + 1 ≤ 2 * L := by
    dsimp only [L]; omega
  have hL4sq : ((natEnc p.2.1).length + (natEnc p.2.2).length + (natEnc p.1).length + (natEnc p.2.1).length + 1) ^ 2 ≤ 4 * L ^ 2 := by
    nlinarith only [hL4]
  dsimp only [tmPolyCheckPred, TM2Spec.weaken]
  constructor
  · have hA_t : (TM2Spec.fst natEnc nat2Enc).timeOf p ≤ 60 * L := by simp only [tm2Spec_fst_timeOf]; omega
    have hNR_t : (TM2Spec.snd natEnc nat2Enc).timeOf p ≤ 60 * L := by simp only [tm2Spec_snd_timeOf]; omega
    have hN_t : (TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc)).timeOf p ≤ 600 * L := by
      have hf : (TM2Spec.fst natEnc natEnc).timeOf p.2 ≤ 20 * L := by simp only [tm2Spec_fst_timeOf]; omega
      refine le_trans (comp_t _ _ p hNR_t hf (l := 18 * L) (by dsimp only [L] at hIn hNR' ⊢; omega)) ?_; omega
    have hAN_t := pair_t _ _ p hA_t hN_t (l := 16 * L) (by dsimp only [L] at hIn ⊢; omega)
    have hIn_t := pair_t _ _ p hNR_t hAN_t (l := 20 * L) (by simp only [pairBitEnc_length]; dsimp only [L] at hIn hNR ⊢; omega)
    have hLhs_raw : (tmPolyPowModCyclic M).timeOf (p.2, (p.1, p.2.1)) ≤
        ((natEnc p.2.1).length + 1) * (p.2.2 + 1) ^ 4 * (10 ^ 14 * M2 + 4 * 10 ^ 26 * L ^ 2) := by
      have h := (tmPolyPowModCyclic_cost M (p.2, (p.1, p.2.1))).1
      dsimp only at h
      exact le_trans h (Nat.mul_le_mul_left _ (by linarith only [hL4sq]))
    have hLhs_t := comp_t _ (tmPolyPowModCyclic M) p hIn_t hLhs_raw (l := 32 * ((p.2.2 + 1) * L))
      (by linarith only [hIn, hMIn, hLhsL, hLleRL, hL1])
    have hRhs_raw : tmPolyXExpPlusC.timeOf (p.2, (p.1, p.2.1)) ≤ (p.2.2 + 1) ^ 2 * (4 * 10 ^ 14 * L ^ 2) := by
      have h := (tmPolyXExpPlusC_cost (p.2, (p.1, p.2.1))).1
      dsimp only at h
      exact le_trans h (Nat.mul_le_mul_left _ (by linarith only [hL4sq]))
    have hRhs_t := comp_t _ tmPolyXExpPlusC p hIn_t hRhs_raw (l := 32 * ((p.2.2 + 1) * L))
      (by linarith only [hIn, hMIn, hRhsL, hLleRL, hL1])
    have hLR_t := pair_t _ _ p hLhs_t hRhs_t (l := 20 * ((p.2.2 + 1) * L))
      (by linarith only [hIn, hLhsL, hRhsL, hLleRL, hL1])
    have heq_raw : tmListEq.timeOf (polyPowList p.2.1 p.2.2 p.1 p.2.1, polyXExpPlusCList p.2.1 p.2.2 p.1 p.2.1) ≤
        (p.2.2 + 1) ^ 2 * (4 * 10 ^ 6 * L) := by
      have h := (tmListEq_cost (polyPowList p.2.1 p.2.2 p.1 p.2.1, polyXExpPlusCList p.2.1 p.2.2 p.1 p.2.1)).1
      dsimp only at h
      have hlen : (polyPowList p.2.1 p.2.2 p.1 p.2.1).length ≤ p.2.2 := by
        by_cases hn0 : p.2.1 = 0
        · simp [polyPowList, hn0]
        · rw [polyPowList_length hn0]
      have hsum : (polyEnc (polyPowList p.2.1 p.2.2 p.1 p.2.1)).length +
          (polyEnc (polyXExpPlusCList p.2.1 p.2.2 p.1 p.2.1)).length + 1 ≤ 9 * ((p.2.2 + 1) * L) := by
        linarith only [hLhsL, hRhsL, hLleRL, hL1]
      have h1 := Nat.mul_le_mul (Nat.add_le_add_right hlen 1) (Nat.mul_le_mul_left 402000 hsum)
      have h2 : (p.2.2 + 1) * (402000 * (9 * ((p.2.2 + 1) * L))) = 3618000 * ((p.2.2 + 1) ^ 2 * L) := by ring
      have h3 : (p.2.2 + 1) ^ 2 * (4 * 10 ^ 6 * L) = 4000000 * ((p.2.2 + 1) ^ 2 * L) := by ring
      linarith only [h, h1, h2, h3, hR2L0]
    have hEq_t := comp_t _ tmListEq p hLR_t heq_raw (l := 26 * ((p.2.2 + 1) * L))
      (by simp only [pairBitEnc_length, boolBitEnc, List.length_singleton]; linarith only [hInExp, hLhsL, hRhsL, hLleRL, hL1])
    have hCF : (TM2Spec.const (pairBitEnc natEnc nat2Enc) boolBitEnc false).timeOf p ≤ 40 * L := by
      simp only [tm2Spec_const_timeOf]; omega
    have hCT : (TM2Spec.const (pairBitEnc natEnc nat2Enc) boolBitEnc true).timeOf p ≤ 40 * L := by
      simp only [tm2Spec_const_timeOf]; omega
    refine le_trans (cond_t _ _ _ p hEq_t (t1 := 40 * L) (by split_ifs <;> assumption) (l := 14 * L)
      (by simp only [boolBitEnc, List.length_singleton]; omega)) ?_
    have hR2Lle : (p.2.2 + 1) ^ 2 * (4 * 10 ^ 6 * L) ≤ 4 * 10 ^ 6 * (((natEnc p.2.1).length + 1) * (p.2.2 + 1) ^ 4 * L ^ 2) := by
      have h1 : (p.2.2 + 1) ^ 2 * (4 * 10 ^ 6 * L) ≤ 4 * 10 ^ 6 * ((p.2.2 + 1) ^ 2 * L ^ 2) := by
        have ha : (p.2.2 + 1) ^ 2 * (4 * 10 ^ 6 * L) = 4 * 10 ^ 6 * ((p.2.2 + 1) ^ 2 * L) := by ring
        have hb := Nat.mul_le_mul_left ((p.2.2 + 1) ^ 2) hL2
        linarith only [ha, hb]
      linarith only [h1, hR2L2le]
    have hR2L2le4 : (p.2.2 + 1) ^ 2 * (4 * 10 ^ 14 * L ^ 2) ≤ 4 * 10 ^ 14 * (((natEnc p.2.1).length + 1) * (p.2.2 + 1) ^ 4 * L ^ 2) := by
      have h1 : (p.2.2 + 1) ^ 2 * (4 * 10 ^ 14 * L ^ 2) = 4 * 10 ^ 14 * ((p.2.2 + 1) ^ 2 * L ^ 2) := by ring
      linarith only [h1, hR2L2le]
    have hdist : ((natEnc p.2.1).length + 1) * (p.2.2 + 1) ^ 4 * (2 * 10 ^ 15 * M2 + 10 ^ 28 * L ^ 2) =
        16 * (((natEnc p.2.1).length + 1) * (p.2.2 + 1) ^ 4 * (10 ^ 14 * M2 + 4 * 10 ^ 26 * L ^ 2)) +
          ((natEnc p.2.1).length + 1) * (p.2.2 + 1) ^ 4 * (4 * 10 ^ 14 * M2) +
            36 * 10 ^ 26 * (((natEnc p.2.1).length + 1) * (p.2.2 + 1) ^ 4 * L ^ 2) := by ring
    have hnn : 0 ≤ ((natEnc p.2.1).length + 1) * (p.2.2 + 1) ^ 4 * (4 * 10 ^ 14 * M2) := Nat.zero_le _
    linarith only [hR2Lle, hR2L2le4, hdist, hnn, hL1, hL2, hRLleNR4L2, hL2leNR4L2]
  · have hms0 : 0 ≤ mulSpace M (2 * (natEnc p.2.1).length) := Nat.zero_le _
    have hA_s : (TM2Spec.fst natEnc nat2Enc).spaceOf p ≤ 40 * L := by simp only [tm2Spec_fst_spaceOf]; omega
    have hNR_s : (TM2Spec.snd natEnc nat2Enc).spaceOf p ≤ 40 * L := by simp only [tm2Spec_snd_spaceOf]; omega
    have hN_s : (TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc)).spaceOf p ≤ 120 * L := by
      have hf : (TM2Spec.fst natEnc natEnc).spaceOf p.2 ≤ 15 * L := by simp only [tm2Spec_fst_spaceOf]; omega
      exact comp_s_flat _ _ p hNR_s hf (l := 18 * L) (s := 120 * L) (by dsimp only [L] at hIn hNR' ⊢; omega) (by omega) (by omega)
    have hAN_s := pair_s_flat _ _ p hA_s hN_s (l := 16 * L) (s := 200 * L) (by dsimp only [L] at hIn ⊢; omega) (by omega) (by omega)
    have hIn_s := pair_s_flat _ _ p hNR_s hAN_s (l := 20 * L) (s := 300 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L] at hIn hNR ⊢; omega) (by omega) (by omega)
    have hLhs_raw : (tmPolyPowModCyclic M).spaceOf (p.2, (p.1, p.2.1)) ≤
        mulSpace M (2 * (natEnc p.2.1).length) + 2 * 10 ^ 9 * ((p.2.2 + 1) ^ 2 * L) := by
      have h := (tmPolyPowModCyclic_cost M (p.2, (p.1, p.2.1))).2
      dsimp only at h
      have hmul := Nat.mul_le_mul_left ((p.2.2 + 1) ^ 2) hL4
      have h2 : (p.2.2 + 1) ^ 2 * (2 * L) = 2 * ((p.2.2 + 1) ^ 2 * L) := by ring
      linarith only [h, hmul, h2]
    have hLhs_s := comp_s_flat _ (tmPolyPowModCyclic M) p hIn_s hLhs_raw (l := 32 * ((p.2.2 + 1) * L))
      (s := mulSpace M (2 * (natEnc p.2.1).length) + 3 * 10 ^ 9 * ((p.2.2 + 1) ^ 2 * L))
      (by linarith only [hIn, hMIn, hLhsL, hLleRL, hL1])
      (by linarith only [hms0, hLleR2L, hRLleR2L, hR2L0]) (by linarith only [hms0, hRLleR2L, hR2L0])
    have hRhs_raw : tmPolyXExpPlusC.spaceOf (p.2, (p.1, p.2.1)) ≤ 600000 * ((p.2.2 + 1) * L) := by
      have h := (tmPolyXExpPlusC_cost (p.2, (p.1, p.2.1))).2
      dsimp only at h
      have hmul := Nat.mul_le_mul_left (p.2.2 + 1) (Nat.mul_le_mul_left 300000 hL4)
      have h2 : (p.2.2 + 1) * (300000 * (2 * L)) = 600000 * ((p.2.2 + 1) * L) := by ring
      linarith only [h, hmul, h2]
    have hRhs_s := comp_s_flat _ tmPolyXExpPlusC p hIn_s hRhs_raw (l := 32 * ((p.2.2 + 1) * L))
      (s := 700000 * ((p.2.2 + 1) * L))
      (by linarith only [hIn, hMIn, hRhsL, hLleRL, hL1])
      (by linarith only [hLleRL, hRL0]) (by linarith only [hRL0])
    have hLR_s := pair_s_flat _ _ p hLhs_s hRhs_s (l := 20 * ((p.2.2 + 1) * L))
      (s := mulSpace M (2 * (natEnc p.2.1).length) + 4 * 10 ^ 9 * ((p.2.2 + 1) ^ 2 * L))
      (by linarith only [hIn, hLhsL, hRhsL, hLleRL, hL1])
      (by linarith only [hms0, hRLleR2L, hR2L0]) (by linarith only [hms0, hRLleR2L, hR2L0])
    have heq_raw : tmListEq.spaceOf (polyPowList p.2.1 p.2.2 p.1 p.2.1, polyXExpPlusCList p.2.1 p.2.2 p.1 p.2.1) ≤
        15000 * ((p.2.2 + 1) * L) := by
      have h := (tmListEq_cost (polyPowList p.2.1 p.2.2 p.1 p.2.1, polyXExpPlusCList p.2.1 p.2.2 p.1 p.2.1)).2
      dsimp only at h
      linarith only [h, hLhsL, hRhsL, hLleRL, hL1, hRL0]
    have hEq_s := comp_s_flat _ tmListEq p hLR_s heq_raw (l := 26 * ((p.2.2 + 1) * L))
      (s := mulSpace M (2 * (natEnc p.2.1).length) + 5 * 10 ^ 9 * ((p.2.2 + 1) ^ 2 * L))
      (by simp only [pairBitEnc_length, boolBitEnc, List.length_singleton]; linarith only [hInExp, hLhsL, hRhsL, hLleRL, hL1])
      (by linarith only [hms0, hRLleR2L, hR2L0]) (by linarith only [hms0, hRLleR2L, hR2L0])
    have hCF : (TM2Spec.const (pairBitEnc natEnc nat2Enc) boolBitEnc false).spaceOf p ≤ 30 * L := by
      simp only [tm2Spec_const_spaceOf, boolBitEnc, List.length_singleton]; omega
    have hCT : (TM2Spec.const (pairBitEnc natEnc nat2Enc) boolBitEnc true).spaceOf p ≤ 30 * L := by
      simp only [tm2Spec_const_spaceOf, boolBitEnc, List.length_singleton]; omega
    exact cond_s_flat _ _ _ p hEq_s (sb := 30 * L) (by split_ifs <;> assumption)
      (l := 14 * L) (s := mulSpace M (2 * (natEnc p.2.1).length) + 10 ^ 10 * ((p.2.2 + 1) ^ 2 * L))
      (by simp only [boolBitEnc, List.length_singleton]; omega)
      (by linarith only [hms0, hLleR2L, hR2L0]) (by linarith only [hms0, hLleR2L, hR2L0])

attribute [irreducible] tmPolyCheckPred

private noncomputable def tmPolyCheckSearch (M : MulSpec) :
    TM2Spec (pairBitEnc nat2Enc nat2Enc) natEnc (fun x => findFirstFn polyCheckPred x.1.1 x.1.2 x.2) :=
  tmFindFirst (tmPolyCheckPred M)
    (fun p =>
      let L := (natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1
      ((natEnc p.2.1).length + 1) * (p.2.2 + 1) ^ 4 * (2 * 10 ^ 15 * mulTimeBound M (2 * (natEnc p.2.1).length) + 10 ^ 28 * L ^ 2))
    (fun p =>
      let L := (natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1
      mulSpace M (2 * (natEnc p.2.1).length) + 10 ^ 10 * ((p.2.2 + 1) ^ 2 * L))
    (fun j hi ctx hle => by
      have hjL : (natEnc j).length ≤ (natEnc hi).length := natEnc_length_mono hle
      have h := (tmPolyCheckPred_cost M (j, ctx)).1
      dsimp only at h ⊢
      have hLle : (natEnc j).length + (natEnc ctx.1).length + (natEnc ctx.2).length + 1 ≤
          (natEnc hi).length + (natEnc ctx.1).length + (natEnc ctx.2).length + 1 := by omega
      have hsq := Nat.pow_le_pow_left hLle 2
      exact le_trans h (Nat.mul_le_mul_left _ (by linarith only [hsq])))
    (fun j hi ctx hle => by
      have hjL : (natEnc j).length ≤ (natEnc hi).length := natEnc_length_mono hle
      have h := (tmPolyCheckPred_cost M (j, ctx)).2
      dsimp only at h ⊢
      have hLle : (natEnc j).length + (natEnc ctx.1).length + (natEnc ctx.2).length + 1 ≤
          (natEnc hi).length + (natEnc ctx.1).length + (natEnc ctx.2).length + 1 := by omega
      have hmul := Nat.mul_le_mul_left ((ctx.2 + 1) ^ 2) hLle
      linarith only [h, hmul])

private lemma tmPolyCheckSearch_cost (M : MulSpec) (x : (ℕ × ℕ) × (ℕ × ℕ)) :
    let L := (natEnc x.1.1).length + (natEnc x.1.2).length + (nat2Enc x.2).length + 1
    let Lhi := (natEnc x.1.2).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
    (tmPolyCheckSearch M).timeOf x ≤
      (x.1.2 + 1 - x.1.1 + 1) *
        (16 * (((natEnc x.2.1).length + 1) * (x.2.2 + 1) ^ 4 *
          (2 * 10 ^ 15 * mulTimeBound M (2 * (natEnc x.2.1).length) + 10 ^ 28 * Lhi ^ 2)) + 1100000 * L) ∧
    (tmPolyCheckSearch M).spaceOf x ≤
      mulSpace M (2 * (natEnc x.2.1).length) + 10 ^ 10 * ((x.2.2 + 1) ^ 2 * Lhi) + 5000 * L :=
  tmFindFirst_cost (tmPolyCheckPred M) _ _ _ _ x

attribute [irreducible] tmPolyCheckSearch

private def polyCheckExec (n r lim : ℕ) : Bool :=
  decide (findFirstFn polyCheckPred 1 lim (n, r) = 0)

private lemma polyCheckExec_eq_true_iff {n r lim : ℕ} (hn : n ≠ 0) :
    polyCheckExec n r lim = true ↔
      ∀ a, 1 ≤ a → a ≤ lim → ∀ k : Fin r, polyPowModCyclic n r a n k = cyclicXExpPlusC n r a n k := by
  unfold polyCheckExec
  rw [decide_eq_true_eq, findFirstFn_eq_zero_iff (by omega : 1 ≤ 1)]
  constructor
  · intro hall a h1 h2
    have hfa := hall a h1 h2
    simp only [polyCheckPred, Bool.not_eq_false', decide_eq_true_eq] at hfa
    exact (polyPowList_eq_XExpPlusC_iff hn).mp hfa
  · intro hall a h1 h2
    simp only [polyCheckPred, Bool.not_eq_false', decide_eq_true_eq]
    exact (polyPowList_eq_XExpPlusC_iff hn).mpr (hall a h1 h2)

private noncomputable def tmPolyCheck (M : MulSpec) :
    TM2Spec nat3Enc boolBitEnc (fun x => polyCheckExec x.1 x.2.1 x.2.2) :=
  let mIn := TM2Spec.pair
    (TM2Spec.pair (TM2Spec.const nat3Enc natEnc 1) tmProj3_3)
    (TM2Spec.pair tmProj3_1 tmProj3_2)
  let m := TM2Spec.comp (TM2Spec.comp mIn (tmPolyCheckSearch M)) tmNatIsZero
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmPolyCheck_cost (M : MulSpec) (x : ℕ × (ℕ × ℕ)) :
    let L := (natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
    let M2 := mulTimeBound M (2 * (natEnc x.1).length)
    (tmPolyCheck M).timeOf x ≤
      (x.2.2 + 1) * ((natEnc x.1).length + 1) * (x.2.1 + 1) ^ 4 * (2 * 10 ^ 17 * M2 + 10 ^ 30 * L ^ 2) ∧
    (tmPolyCheck M).spaceOf x ≤ mulSpace M (2 * (natEnc x.1).length) + 2 * 10 ^ 10 * ((x.2.1 + 1) ^ 2 * L) := by
  intro L M2
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hL2 : L ≤ L ^ 2 := by nlinarith only [hL1]
  have hposLim : 1 ≤ x.2.2 + 1 := Nat.succ_pos _
  have hposN : 1 ≤ (natEnc x.1).length + 1 := Nat.succ_pos _
  have hposR : 1 ≤ x.2.1 + 1 := Nat.succ_pos _
  have hRle2 : x.2.1 + 1 ≤ (x.2.1 + 1) ^ 2 := by nlinarith only [hposR]
  have hR4pos : 1 ≤ (x.2.1 + 1) ^ 4 := by
    have h1 : 1 ≤ (x.2.1 + 1) ^ 2 := by nlinarith only [hposR]
    nlinarith only [h1]
  have hR2L0 : 0 ≤ (x.2.1 + 1) ^ 2 * L := Nat.zero_le _
  have hLleR2L : L ≤ (x.2.1 + 1) ^ 2 * L := by
    have := Nat.mul_le_mul_right L (by nlinarith only [hposR] : 1 ≤ (x.2.1 + 1) ^ 2); rwa [Nat.one_mul] at this
  have hBigPos : 1 ≤ (x.2.2 + 1) * ((natEnc x.1).length + 1) * (x.2.1 + 1) ^ 4 :=
    Nat.mul_le_mul (Nat.mul_le_mul hposLim hposN) hR4pos
  have hL2leBig : L ^ 2 ≤ (x.2.2 + 1) * ((natEnc x.1).length + 1) * (x.2.1 + 1) ^ 4 * L ^ 2 := by
    have := Nat.mul_le_mul_right (L ^ 2) hBigPos; rwa [Nat.one_mul] at this
  have hIn : (nat3Enc x).length ≤ 10 * L := by simp only [nat3Enc_length, L]; omega
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hp3 := tmProj3_cost x
  have hLeq : (natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1 = L := rfl
  dsimp only at hp3; rw [hLeq] at hp3
  have hOutL : (natEnc (findFirstFn polyCheckPred 1 x.2.2 (x.1, x.2.1))).length ≤ L :=
    le_trans (natEnc_length_mono (findFirstFn_le _ _ _ _)) (by dsimp only [L]; omega)
  have hSIn : (pairBitEnc nat2Enc nat2Enc ((1, x.2.2), (x.1, x.2.1))).length ≤ 16 * L := by
    simp only [pairBitEnc_length, h1L, L]; omega
  have hWle : (natEnc 1).length + (natEnc x.2.2).length + (nat2Enc (x.1, x.2.1)).length + 1 ≤ 6 * L := by
    rw [h1L]; simp only [nat2Enc_length, L]; omega
  have hLperm : (natEnc x.2.2).length + (natEnc x.1).length + (natEnc x.2.1).length + 1 = L := by
    dsimp only [L]; omega
  dsimp only [tmPolyCheck, TM2Spec.weaken]
  constructor
  · have hC1 : (TM2Spec.const nat3Enc natEnc 1).timeOf x ≤ 45 * L := by simp only [tm2Spec_const_timeOf]; omega
    have hP1 := pair_t _ tmProj3_3 x hC1 hp3.2.2.2.2.1 (l := 16 * L) (by dsimp only [L] at hIn ⊢; omega)
    have hP2 := pair_t tmProj3_1 tmProj3_2 x hp3.1 hp3.2.2.1 (l := 16 * L) (by dsimp only [L] at hIn ⊢; omega)
    have hIn_t := pair_t _ _ x hP1 hP2 (l := 24 * L) (by simp only [pairBitEnc_length, h1L]; dsimp only [L] at hIn ⊢; omega)
    have hSrch_raw : (tmPolyCheckSearch M).timeOf ((1, x.2.2), (x.1, x.2.1)) ≤
        (x.2.2 + 1) * ((natEnc x.1).length + 1) * (x.2.1 + 1) ^ 4 * (4 * 10 ^ 16 * M2 + 2 * 10 ^ 29 * L ^ 2) := by
      have h := (tmPolyCheckSearch_cost M ((1, x.2.2), (x.1, x.2.1))).1
      dsimp only at h
      rw [hLperm] at h
      have hsub : x.2.2 + 1 - 1 + 1 = x.2.2 + 1 := by omega
      rw [hsub] at h
      have hWmul : 1100000 * ((natEnc 1).length + (natEnc x.2.2).length + (nat2Enc (x.1, x.2.1)).length + 1) ≤
          7000000 * (((natEnc x.1).length + 1) * (x.2.1 + 1) ^ 4 * L ^ 2) := by
        have h1 : 1100000 * ((natEnc 1).length + (natEnc x.2.2).length + (nat2Enc (x.1, x.2.1)).length + 1) ≤ 7000000 * L ^ 2 := by
          linarith only [hWle, hL2]
        have h2 : L ^ 2 ≤ ((natEnc x.1).length + 1) * (x.2.1 + 1) ^ 4 * L ^ 2 := by
          have := Nat.mul_le_mul_right (L ^ 2) (Nat.mul_le_mul hposN hR4pos); rwa [Nat.one_mul] at this
        linarith only [h1, h2]
      have hinner : 16 * (((natEnc x.1).length + 1) * (x.2.1 + 1) ^ 4 * (2 * 10 ^ 15 * M2 + 10 ^ 28 * L ^ 2)) +
          1100000 * ((natEnc 1).length + (natEnc x.2.2).length + (nat2Enc (x.1, x.2.1)).length + 1) ≤
          ((natEnc x.1).length + 1) * (x.2.1 + 1) ^ 4 * (4 * 10 ^ 16 * M2 + 2 * 10 ^ 29 * L ^ 2) := by
        have hdist : ((natEnc x.1).length + 1) * (x.2.1 + 1) ^ 4 * (4 * 10 ^ 16 * M2 + 2 * 10 ^ 29 * L ^ 2) =
            16 * (((natEnc x.1).length + 1) * (x.2.1 + 1) ^ 4 * (2 * 10 ^ 15 * M2 + 10 ^ 28 * L ^ 2)) +
              ((natEnc x.1).length + 1) * (x.2.1 + 1) ^ 4 * (8 * 10 ^ 15 * M2) +
                4 * 10 ^ 28 * (((natEnc x.1).length + 1) * (x.2.1 + 1) ^ 4 * L ^ 2) := by ring
        have hnn : 0 ≤ ((natEnc x.1).length + 1) * (x.2.1 + 1) ^ 4 * (8 * 10 ^ 15 * M2) := Nat.zero_le _
        have hN4L20 : 0 ≤ ((natEnc x.1).length + 1) * (x.2.1 + 1) ^ 4 * L ^ 2 := Nat.zero_le _
        linarith only [hWmul, hdist, hnn, hN4L20]
      have hmul := Nat.mul_le_mul_left (x.2.2 + 1) hinner
      have hdist1 : (x.2.2 + 1) * (((natEnc x.1).length + 1) * (x.2.1 + 1) ^ 4 * (4 * 10 ^ 16 * M2 + 2 * 10 ^ 29 * L ^ 2)) =
          (x.2.2 + 1) * ((natEnc x.1).length + 1) * (x.2.1 + 1) ^ 4 * (4 * 10 ^ 16 * M2 + 2 * 10 ^ 29 * L ^ 2) := by ring
      linarith only [h, hmul, hdist1]
    have hSrch_t := comp_t _ (tmPolyCheckSearch M) x hIn_t hSrch_raw (l := 30 * L) (by linarith only [hIn, hSIn, hOutL, hL1])
    have hz_t : tmNatIsZero.timeOf (findFirstFn polyCheckPred 1 x.2.2 (x.1, x.2.1)) ≤ 1200 * L := by
      have h := (tmNatIsZero_cost (findFirstFn polyCheckPred 1 x.2.2 (x.1, x.2.1))).1; omega
    refine le_trans (comp_t _ tmNatIsZero x hSrch_t hz_t (l := 16 * L)
      (by simp only [boolBitEnc, List.length_singleton]; omega)) ?_
    have hdist : (x.2.2 + 1) * ((natEnc x.1).length + 1) * (x.2.1 + 1) ^ 4 * (2 * 10 ^ 17 * M2 + 10 ^ 30 * L ^ 2) =
        4 * ((x.2.2 + 1) * ((natEnc x.1).length + 1) * (x.2.1 + 1) ^ 4 * (4 * 10 ^ 16 * M2 + 2 * 10 ^ 29 * L ^ 2)) +
          (x.2.2 + 1) * ((natEnc x.1).length + 1) * (x.2.1 + 1) ^ 4 * (4 * 10 ^ 16 * M2) +
            2 * 10 ^ 29 * ((x.2.2 + 1) * ((natEnc x.1).length + 1) * (x.2.1 + 1) ^ 4 * L ^ 2) := by ring
    have hnn : 0 ≤ (x.2.2 + 1) * ((natEnc x.1).length + 1) * (x.2.1 + 1) ^ 4 * (4 * 10 ^ 16 * M2) := Nat.zero_le _
    linarith only [hdist, hnn, hL1, hL2, hL2leBig]
  · have hms0 : 0 ≤ mulSpace M (2 * (natEnc x.1).length) := Nat.zero_le _
    have hC1 : (TM2Spec.const nat3Enc natEnc 1).spaceOf x ≤ 30 * L := by
      simp only [tm2Spec_const_spaceOf, h1L]; omega
    have hP1 := pair_s_flat _ tmProj3_3 x hC1 hp3.2.2.2.2.2 (l := 16 * L) (s := 150 * L)
      (by dsimp only [L] at hIn ⊢; omega) (by omega) (by omega)
    have hP2 := pair_s_flat tmProj3_1 tmProj3_2 x hp3.2.1 hp3.2.2.2.1 (l := 16 * L) (s := 150 * L)
      (by dsimp only [L] at hIn ⊢; omega) (by omega) (by omega)
    have hIn_s := pair_s_flat _ _ x hP1 hP2 (l := 24 * L) (s := 300 * L)
      (by simp only [pairBitEnc_length, h1L]; dsimp only [L] at hIn ⊢; omega) (by omega) (by omega)
    have hSrch_raw : (tmPolyCheckSearch M).spaceOf ((1, x.2.2), (x.1, x.2.1)) ≤
        mulSpace M (2 * (natEnc x.1).length) + 15 * 10 ^ 9 * ((x.2.1 + 1) ^ 2 * L) := by
      have h := (tmPolyCheckSearch_cost M ((1, x.2.2), (x.1, x.2.1))).2
      dsimp only at h
      rw [hLperm] at h
      linarith only [h, hWle, hLleR2L, hR2L0, hms0]
    have hSrch_s := comp_s_flat _ (tmPolyCheckSearch M) x hIn_s hSrch_raw (l := 30 * L)
      (s := mulSpace M (2 * (natEnc x.1).length) + 18 * 10 ^ 9 * ((x.2.1 + 1) ^ 2 * L))
      (by linarith only [hIn, hSIn, hOutL, hL1])
      (by linarith only [hms0, hLleR2L, hR2L0]) (by linarith only [hms0, hLleR2L, hR2L0])
    have hz_s : tmNatIsZero.spaceOf (findFirstFn polyCheckPred 1 x.2.2 (x.1, x.2.1)) ≤ 120 * L := by
      have h := (tmNatIsZero_cost (findFirstFn polyCheckPred 1 x.2.2 (x.1, x.2.1))).2; omega
    exact comp_s_flat _ tmNatIsZero x hSrch_s hz_s (l := 16 * L)
      (s := mulSpace M (2 * (natEnc x.1).length) + 2 * 10 ^ 10 * ((x.2.1 + 1) ^ 2 * L))
      (by simp only [boolBitEnc, List.length_singleton]; omega)
      (by linarith only [hms0, hLleR2L, hR2L0]) (by linarith only [hms0, hLleR2L, hR2L0])

attribute [irreducible] tmPolyCheck

end CyclicPolyMachines

/-! ## Section 4: Top-Level AKS Deterministic Primality Machine (`tmAksIsPrime`) -/

section AKSTopLevel

private lemma rMaxCapped_le_poly (n : ℕ) :
    rMaxCapped n ≤ 3 * ((natEnc n).length + 1) ^ 5 := by
  let L := (natEnc n).length + 1
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hL5 : 1 ≤ L ^ 5 := Nat.one_le_pow 5 L hL1
  have hlog : Nat.log 2 n + 1 ≤ L := by
    have := natLog2_eq_natEnc_length_sub_one n; dsimp only [L]; omega
  have hb5 : b5Capped n ≤ L ^ 5 := by
    rw [b5Capped_eq_min_pow]
    exact le_trans (min_le_left _ _) (Nat.pow_le_pow_left hlog 5)
  unfold rMaxCapped
  change min (max 3 (b5Capped n + 1)) (n + 1) ≤ 3 * L ^ 5
  refine le_trans (min_le_left _ _) (max_le ?_ ?_)
  · omega
  · omega

private lemma sqrt_mul_log_le {n r : ℕ} (hr : r ≤ 3 * ((natEnc n).length + 1) ^ 5) :
    Nat.sqrt r * (Nat.log 2 n + 1) ≤ 2 * ((natEnc n).length + 1) ^ 4 := by
  let L := (natEnc n).length + 1
  have hr' : r ≤ 3 * L ^ 5 := hr
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hL5le6 : L ^ 5 ≤ L ^ 6 := Nat.pow_le_pow_right hL1 (by decide)
  have hlt : r < (2 * L ^ 3 + 1) ^ 2 := by
    have hexp : (2 * L ^ 3 + 1) ^ 2 = 4 * L ^ 6 + 4 * L ^ 3 + 1 := by ring
    have hnn : 0 ≤ 4 * L ^ 3 := Nat.zero_le _
    linarith only [hr', hL5le6, hexp, hnn]
  have hsq : Nat.sqrt r ≤ 2 * L ^ 3 := by
    by_contra hgt; push Not at hgt
    have h1 : (2 * L ^ 3 + 1) ^ 2 ≤ (Nat.sqrt r) ^ 2 := Nat.pow_le_pow_left hgt 2
    have h2 : (Nat.sqrt r) ^ 2 ≤ r := by rw [sq]; exact Nat.sqrt_le r
    omega
  have hlog : Nat.log 2 n + 1 ≤ L := by
    have := natLog2_eq_natEnc_length_sub_one n; dsimp only [L]; omega
  have hmul := Nat.mul_le_mul hsq hlog
  have hring : 2 * L ^ 3 * L = 2 * L ^ 4 := by ring
  change Nat.sqrt r * (Nat.log 2 n + 1) ≤ 2 * L ^ 4
  linarith only [hmul, hring]

private def aksPolyBranch (nr : ℕ × ℕ) : Bool :=
  if decide (nr.2 = 0) then false
  else if noSmallFactorExec nr.2 nr.1 then
    polyCheckExec nr.1 nr.2 (Nat.sqrt nr.2 * (Nat.log 2 nr.1 + 1))
  else false

private def aksLargeBranch (n : ℕ) : Bool :=
  if isPerfectPower n then false
  else aksPolyBranch (n, findRExec (rMaxCapped n) (b2Capped n) n)

private def aksExec (n : ℕ) : Bool :=
  if decide (n ≤ 1) then false
  else if decide (n = 2) then true
  else if decide (n ≤ rMaxCapped n) then noSmallFactorExec (n - 1) n
  else aksLargeBranch n

private lemma aksExec_eq_decide_prime (n : ℕ) : aksExec n = decide n.Prime := by
  unfold aksExec
  by_cases h1 : n ≤ 1
  · simp only [h1, decide_true, ↓reduceIte]
    have hnp : ¬ n.Prime := by intro hp; have := hp.two_le; omega
    simp [hnp]
  · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : n = 2
    · subst h2; simp [Nat.prime_two]
    · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hsmall : n ≤ rMaxCapped n
      · simp only [hsmall, decide_true, ↓reduceIte]
        apply Bool.eq_iff_iff.mpr
        rw [noSmallFactorExec_eq_true_iff, decide_eq_true_eq]
        constructor
        · intro hall
          by_contra hnp
          have hmf_p : n.minFac.Prime := Nat.minFac_prime (by omega)
          have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
          have hmf_lt : n.minFac < n := by
            have hle := Nat.le_of_dvd (by omega) hmf_dvd
            rcases lt_or_eq_of_le hle with hlt | heq
            · exact hlt
            · exact absurd (heq ▸ hmf_p) hnp
          have hgcd := hall n.minFac hmf_p.two_le (by omega)
          rw [Nat.gcd_eq_left hmf_dvd] at hgcd
          have := hmf_p.two_le; omega
        · intro hp a ha1 ha2
          have hdvd : Nat.gcd a n ∣ n := Nat.gcd_dvd_right a n
          rcases hp.eq_one_or_self_of_dvd _ hdvd with h | h
          · exact h
          · have := Nat.gcd_le_left n (by omega : 0 < a); omega
      · simp only [hsmall, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hlt_rmax : rMaxCapped n < n := by omega
        obtain ⟨hrMax, hb2, hn4⟩ := rMaxCapped_lt_spec hlt_rmax
        have hfindR : findRExec (rMaxCapped n) (b2Capped n) n = (findR n).getD 0 := by
          rw [hrMax, hb2, findRExec_eq_findR]
        apply Bool.eq_iff_iff.mpr
        rw [decide_eq_true_eq]
        constructor
        · intro hlarge
          apply (aksCheck_iff_prime n).mp
          unfold aksLargeBranch aksPolyBranch at hlarge
          dsimp only at hlarge
          rw [hfindR] at hlarge
          cases hpp : isPerfectPower n with
          | true => simp [hpp] at hlarge
          | false =>
            simp only [hpp, Bool.false_eq_true, ↓reduceIte] at hlarge
            cases hfr : findR n with
            | none => simp [hfr] at hlarge
            | some r =>
              simp only [hfr, Option.getD_some] at hlarge
              have hr_spec := findR_eq_some_spec hfr
              have hr0 : r ≠ 0 := by omega
              simp only [hr0, decide_false, Bool.false_eq_true, ↓reduceIte] at hlarge
              cases hnsf : noSmallFactorExec r n with
              | false => simp [hnsf] at hlarge
              | true =>
                simp only [hnsf, ↓reduceIte] at hlarge
                have hgcd_all := (noSmallFactorExec_eq_true_iff r n).mp hnsf
                have hpoly_all := (polyCheckExec_eq_true_iff (by omega : n ≠ 0)).mp hlarge
                unfold aksCheck
                simp only [h1, h2, hpp, Bool.false_eq_true, ↓reduceIte, hfr]
                have hr_lt_n : r < n := lt_of_le_of_lt hr_spec.2.1 (hrMax ▸ hlt_rmax)
                have hstep3 : ((List.range (min r (n - 1) + 1)).any fun a =>
                    decide (2 ≤ a ∧ 1 < Nat.gcd a n ∧ Nat.gcd a n < n)) = false := by
                  rw [Bool.eq_false_iff]
                  intro hany
                  simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq] at hany
                  obtain ⟨a, ha_lt, ha2, hg1, _⟩ := hany
                  have ha_le : a ≤ r := by omega
                  have := hgcd_all a ha2 ha_le
                  omega
                have hnr : ¬ n ≤ r := by omega
                simp only [hstep3, Bool.false_eq_true, hnr, ↓reduceIte, List.all_eq_true, List.mem_range, decide_eq_true_eq]
                intro a ha_lt
                by_cases ha0 : a = 0
                · exact Or.inl ha0
                · refine Or.inr (hpoly_all a (by omega) ?_)
                  have htot : Nat.sqrt (Nat.totient r) ≤ Nat.sqrt r := Nat.sqrt_le_sqrt (Nat.totient_le r)
                  have hlog : Nat.log2 n = Nat.log 2 n := natLog2_eq_log_two n
                  have hlim : Nat.sqrt (Nat.totient r) * (Nat.log2 n + 1) ≤ Nat.sqrt r * (Nat.log 2 n + 1) := by
                    rw [hlog]; exact Nat.mul_le_mul_right _ htot
                  omega
        · intro hp
          unfold aksLargeBranch aksPolyBranch
          dsimp only
          rw [hfindR]
          have hnotpp : isPerfectPower n = false := by
            rw [Bool.eq_false_iff]
            intro hpp
            obtain ⟨a, ha2, b, hb2, hab⟩ := (isPerfectPower_eq_true_iff hp.two_le).mp hpp
            have hadvd : a ∣ n := hab ▸ dvd_pow_self a (by omega)
            rcases hp.eq_one_or_self_of_dvd a hadvd with h | h
            · omega
            · subst h
              have : a ^ 1 < a ^ b := Nat.pow_lt_pow_right hp.one_lt (by omega)
              rw [pow_one] at this; omega
          simp only [hnotpp, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨r, hfr⟩ := Option.isSome_iff_exists.mp (findR_isSome_of_prime hp)
          rw [hfr]; simp only [Option.getD_some]
          have hr_spec := findR_eq_some_spec hfr
          have hr0 : r ≠ 0 := by omega
          have hr_lt_n : r < n := lt_of_le_of_lt hr_spec.2.1 (hrMax ▸ hlt_rmax)
          simp only [hr0, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hnsf : noSmallFactorExec r n = true := by
            rw [noSmallFactorExec_eq_true_iff]
            intro a ha2 har
            have hdvd : Nat.gcd a n ∣ n := Nat.gcd_dvd_right a n
            rcases hp.eq_one_or_self_of_dvd _ hdvd with h | h
            · exact h
            · have := Nat.gcd_le_left n (by omega : 0 < a); omega
          simp only [hnsf, ↓reduceIte]
          rw [polyCheckExec_eq_true_iff (by omega : n ≠ 0)]
          intro a _ _ k
          have _ : Fact (Nat.Prime n) := ⟨hp⟩
          have heq : polyPowModCyclic n r a n = cyclicXExpPlusC n r a n := by
            rw [polyPowModCyclic_eq_polyToCyclic, ← polyToCyclic_X_pow_add_C]
            congr 1
            rw [add_pow_char, ← Polynomial.C_pow, ZMod.pow_card]
          exact congrFun heq k

private noncomputable def tmAksPolyBranch (M : MulSpec) :
    TM2Spec nat2Enc boolBitEnc aksPolyBranch :=
  let pN := TM2Spec.fst natEnc natEnc
  let pR := TM2Spec.snd natEnc natEnc
  let mR0 := TM2Spec.comp pR tmNatIsZero
  let mNSF := TM2Spec.comp (TM2Spec.pair pR pN) tmNoSmallFactor
  let mSqrt := TM2Spec.comp pR tmNatISqrt
  let mLog1 := TM2Spec.comp (TM2Spec.comp pN tmNatLog2) tmNatSucc
  let mLim := TM2Spec.comp (TM2Spec.pair mSqrt mLog1) (tmNatMul M)
  let mPoly := TM2Spec.comp (TM2Spec.pair pN (TM2Spec.pair pR mLim)) (tmPolyCheck M)
  let mF := TM2Spec.const nat2Enc boolBitEnc false
  let m := TM2Spec.cond mR0 mF (TM2Spec.cond mNSF mPoly mF)
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmAksPolyBranch_cost (M : MulSpec) (nr : ℕ × ℕ)
    (hr_lt : nr.2 < nr.1) (hr_le : nr.2 ≤ 3 * ((natEnc nr.1).length + 1) ^ 5) :
    let L := (natEnc nr.1).length + 1
    let M2 := mulTimeBound M (2 * L)
    (tmAksPolyBranch M).timeOf nr ≤ 3 * 10 ^ 35 * L ^ 27 * (M2 + 1) ∧
    (tmAksPolyBranch M).spaceOf nr ≤ mulSpace M (2 * L) + 3 * 10 ^ 12 * L ^ 11 := by
  intro L M2
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hL2 : L ≤ L ^ 2 := by nlinarith only [hL1]
  have hLpow : ∀ a b, a ≤ b → L ^ a ≤ L ^ b := fun a b hab => Nat.pow_le_pow_right hL1 hab
  have hrLen : (natEnc nr.2).length ≤ (natEnc nr.1).length := natEnc_length_mono (Nat.le_of_lt hr_lt)
  have hIn : (nat2Enc nr).length ≤ 4 * L := by simp only [nat2Enc_length, L]; omega
  have hIn' : (pairBitEnc natEnc natEnc nr).length ≤ 4 * L := hIn
  have hSqrtL : (natEnc (Nat.sqrt nr.2)).length ≤ L :=
    le_trans (natEnc_length_mono (Nat.sqrt_le_self nr.2)) (by dsimp only [L]; omega)
  have hLogL : (natEnc (Nat.log 2 nr.1)).length ≤ L :=
    le_trans (natEnc_length_mono (Nat.log_le_self 2 nr.1)) (by dsimp only [L]; omega)
  have hLog1L : (natEnc (Nat.log 2 nr.1 + 1)).length ≤ L :=
    le_trans (natEnc_length_succ_le _) (by
      have h := natEnc_length_mono (Nat.log_le_self 2 nr.1)
      dsimp only [L]; omega)
  have hLimLen : (natEnc (Nat.sqrt nr.2 * (Nat.log 2 nr.1 + 1))).length ≤ 2 * L :=
    le_trans (natEnc_length_mul_le _ _) (by omega)
  have hLimVal : Nat.sqrt nr.2 * (Nat.log 2 nr.1 + 1) ≤ 2 * L ^ 4 := sqrt_mul_log_le hr_le
  have hLim1 : Nat.sqrt nr.2 * (Nat.log 2 nr.1 + 1) + 1 ≤ 3 * L ^ 4 := by
    have := hLpow 0 4 (by decide); simp only [pow_zero] at this; omega
  have hr_le' : nr.2 ≤ 3 * L ^ 5 := hr_le
  have hR1 : nr.2 + 1 ≤ 4 * L ^ 5 := by
    have := hLpow 0 5 (by decide); simp only [pow_zero] at this; omega
  have hMulW : (natEnc (Nat.sqrt nr.2)).length + (natEnc (Nat.log 2 nr.1 + 1)).length ≤ 2 * L := by omega
  have hMt : M.time ((natEnc (Nat.sqrt nr.2)).length + (natEnc (Nat.log 2 nr.1 + 1)).length) ≤ M2 :=
    le_mulTimeBound M hMulW
  have hMs : M.time ((natEnc (Nat.sqrt nr.2)).length + (natEnc (Nat.log 2 nr.1 + 1)).length) * maxPushCount M.tm ≤
      mulSpace M (2 * L) := Nat.mul_le_mul_right _ hMt
  have hM2n : mulTimeBound M (2 * (natEnc nr.1).length) ≤ M2 := mulTimeBound_mono M (by dsimp only [L]; omega)
  have hS2n : mulSpace M (2 * (natEnc nr.1).length) ≤ mulSpace M (2 * L) := Nat.mul_le_mul_right _ hM2n
  dsimp only [tmAksPolyBranch, TM2Spec.weaken]
  constructor
  · have hN_t : (TM2Spec.fst natEnc natEnc).timeOf nr ≤ 30 * L := by simp only [tm2Spec_fst_timeOf, L]; omega
    have hR_t : (TM2Spec.snd natEnc natEnc).timeOf nr ≤ 30 * L := by simp only [tm2Spec_snd_timeOf, L]; omega
    have hR0_t := le_trans (comp_t _ tmNatIsZero nr hR_t
      (by have h := (tmNatIsZero_cost nr.2).1; dsimp only [L] at h ⊢; omega : tmNatIsZero.timeOf nr.2 ≤ 600 * L)
      (l := 8 * L) (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L] at hIn' ⊢; omega)) (by omega : _ ≤ 2000 * L)
    have hRN_t := pair_t _ _ nr hR_t hN_t (l := 8 * L) (by dsimp only [L] at hIn' ⊢; omega)
    have hNSF_raw : tmNoSmallFactor.timeOf (nr.2, nr.1) ≤ 4 * 10 ^ 15 * L ^ 8 := by
      have h := (tmNoSmallFactor_cost (nr.2, nr.1)).1
      dsimp only at h
      have hle : (natEnc nr.2).length + (natEnc nr.1).length + 1 ≤ 2 * L := by dsimp only [L]; omega
      have hcube : ((natEnc nr.2).length + (natEnc nr.1).length + 1) ^ 3 ≤ 8 * L ^ 3 := by
        have h1 := Nat.pow_le_pow_left hle 3
        have h2 : (2 * L) ^ 3 = 8 * L ^ 3 := by ring
        linarith only [h1, h2]
      have hmul := Nat.mul_le_mul hR1 (Nat.mul_le_mul_left (10 ^ 14) hcube)
      have hring : 4 * L ^ 5 * (10 ^ 14 * (8 * L ^ 3)) = 32 * 10 ^ 14 * L ^ 8 := by ring
      have hL8 : 0 ≤ L ^ 8 := Nat.zero_le _
      linarith only [h, hmul, hring, hL8]
    have hNSF_t := comp_t _ tmNoSmallFactor nr hRN_t hNSF_raw (l := 12 * L)
      (by simp only [pairBitEnc_length, boolBitEnc, List.length_singleton]; dsimp only [L] at hIn' ⊢; omega)
    have hSqrt_raw : tmNatISqrt.timeOf nr.2 ≤ 3 * 10 ^ 8 * L ^ 2 := by
      have h := tmNatISqrt_timeOf_le nr.2
      have hle : (natEnc nr.2).length + 1 ≤ L := by dsimp only [L]; omega
      have hsq : ((natEnc nr.2).length + 1) ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left hle 2
      linarith only [h, hsq, hL1, hL2]
    have hSqrt_t := comp_t _ tmNatISqrt nr hR_t hSqrt_raw (l := 8 * L) (by dsimp only [L] at hIn' hSqrtL ⊢; omega)
    have hLog_raw : tmNatLog2.timeOf nr.1 ≤ 400 * L := by
      have h := tmNatLog2_timeOf_le nr.1; dsimp only [L] at h ⊢; omega
    have hLog_t := le_trans (comp_t _ tmNatLog2 nr hN_t hLog_raw (l := 8 * L)
      (by dsimp only [L] at hIn' hLogL ⊢; omega)) (by omega : _ ≤ 1200 * L)
    have hLog1_t := le_trans (comp_t _ tmNatSucc nr hLog_t
      (by have h := (tmNatSucc_cost (Nat.log 2 nr.1)).1; omega : tmNatSucc.timeOf (Nat.log 2 nr.1) ≤ 1300 * L)
      (l := 8 * L) (by dsimp only [L] at hIn' hLogL hLog1L ⊢; omega)) (by omega : _ ≤ 6000 * L)
    have hSL_t := pair_t _ _ nr hSqrt_t hLog1_t (l := 8 * L) (by dsimp only [L] at hIn' hSqrtL hLog1L ⊢; omega)
    have hMul_raw : (tmNatMul M).timeOf (Nat.sqrt nr.2, Nat.log 2 nr.1 + 1) ≤ 2 * M2 + 150 * L := by
      have h := tmNatMul_timeOf_le M (Nat.sqrt nr.2, Nat.log 2 nr.1 + 1)
      dsimp only at h; linarith only [h, hMt, hMulW, hL1]
    have hLim_t := comp_t _ (tmNatMul M) nr hSL_t hMul_raw (l := 12 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L] at hIn' hSqrtL hLog1L hLimLen ⊢; omega)
    have hRLim_t := pair_t _ _ nr hR_t hLim_t (l := 10 * L) (by dsimp only [L] at hIn' hLimLen ⊢; omega)
    have hPIn_t := pair_t _ _ nr hN_t hRLim_t (l := 14 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L] at hIn' hLimLen ⊢; omega)
    have hPoly_raw : (tmPolyCheck M).timeOf (nr.1, (nr.2, Nat.sqrt nr.2 * (Nat.log 2 nr.1 + 1))) ≤
        2 * 10 ^ 34 * L ^ 27 * (M2 + 1) := by
      have h := (tmPolyCheck_cost M (nr.1, (nr.2, Nat.sqrt nr.2 * (Nat.log 2 nr.1 + 1)))).1
      dsimp only at h
      have hLp : (natEnc nr.1).length + (natEnc nr.2).length +
          (natEnc (Nat.sqrt nr.2 * (Nat.log 2 nr.1 + 1))).length + 1 ≤ 4 * L := by dsimp only [L]; omega
      have hLpsq : ((natEnc nr.1).length + (natEnc nr.2).length +
          (natEnc (Nat.sqrt nr.2 * (Nat.log 2 nr.1 + 1))).length + 1) ^ 2 ≤ 16 * L ^ 2 := by
        have h1 := Nat.pow_le_pow_left hLp 2
        have h2 : (4 * L) ^ 2 = 16 * L ^ 2 := by ring
        linarith only [h1, h2]
      have hR4 : (nr.2 + 1) ^ 4 ≤ 256 * L ^ 20 := by
        have h1 := Nat.pow_le_pow_left hR1 4
        have h2 : (4 * L ^ 5) ^ 4 = 256 * L ^ 20 := by ring
        linarith only [h1, h2]
      have hPref : (Nat.sqrt nr.2 * (Nat.log 2 nr.1 + 1) + 1) * ((natEnc nr.1).length + 1) * (nr.2 + 1) ^ 4 ≤
          768 * L ^ 25 := by
        have hLeq : (natEnc nr.1).length + 1 = L := rfl
        rw [hLeq]
        have h1 := Nat.mul_le_mul (Nat.mul_le_mul hLim1 (le_refl L)) hR4
        have h2 : 3 * L ^ 4 * L * (256 * L ^ 20) = 768 * L ^ 25 := by ring
        linarith only [h1, h2]
      have hInner : 2 * 10 ^ 17 * mulTimeBound M (2 * (natEnc nr.1).length) +
          10 ^ 30 * ((natEnc nr.1).length + (natEnc nr.2).length +
            (natEnc (Nat.sqrt nr.2 * (Nat.log 2 nr.1 + 1))).length + 1) ^ 2 ≤
          16 * 10 ^ 30 * L ^ 2 * (M2 + 1) := by
        have hM2le : M2 ≤ L ^ 2 * M2 := by
          have := Nat.mul_le_mul_right M2 (hLpow 0 2 (by decide))
          simpa only [pow_zero, Nat.one_mul] using this
        have hring : 16 * 10 ^ 30 * L ^ 2 * (M2 + 1) = 16 * 10 ^ 30 * (L ^ 2 * M2) + 16 * 10 ^ 30 * L ^ 2 := by ring
        have hnn : 0 ≤ L ^ 2 * M2 := Nat.zero_le _
        linarith only [hM2n, hLpsq, hM2le, hring, hnn]
      have hprod := Nat.mul_le_mul hPref hInner
      have hring : 768 * L ^ 25 * (16 * 10 ^ 30 * L ^ 2 * (M2 + 1)) = 12288 * 10 ^ 30 * L ^ 27 * (M2 + 1) := by ring
      have hnn : 0 ≤ L ^ 27 * (M2 + 1) := Nat.zero_le _
      have hring2 : 2 * 10 ^ 34 * L ^ 27 * (M2 + 1) = 20000 * 10 ^ 30 * (L ^ 27 * (M2 + 1)) := by ring
      have hring3 : 12288 * 10 ^ 30 * L ^ 27 * (M2 + 1) = 12288 * 10 ^ 30 * (L ^ 27 * (M2 + 1)) := by ring
      linarith only [h, hprod, hring, hring2, hring3, hnn]
    have hPoly_t := comp_t _ (tmPolyCheck M) nr hPIn_t hPoly_raw (l := 20 * L)
      (by simp only [nat3Enc_length, boolBitEnc, List.length_singleton]; dsimp only [L] at hIn' hLimLen ⊢; omega)
    have hF_t : (TM2Spec.const nat2Enc boolBitEnc false).timeOf nr ≤ 20 * L := by
      simp only [tm2Spec_const_timeOf]; omega
    have hL27 : ∀ k, k ≤ 27 → L ^ k ≤ L ^ 27 * (M2 + 1) := fun k hk => by
      have h1 := hLpow k 27 hk
      have h2 : L ^ 27 * 1 ≤ L ^ 27 * (M2 + 1) := Nat.mul_le_mul_left _ (Nat.succ_pos _)
      linarith only [h1, h2]
    have hL1_27 : L ≤ L ^ 27 * (M2 + 1) := by simpa only [pow_one] using hL27 1 (by decide)
    have hL2_27 : L ^ 2 ≤ L ^ 27 * (M2 + 1) := hL27 2 (by decide)
    have hL8_27 : L ^ 8 ≤ L ^ 27 * (M2 + 1) := hL27 8 (by decide)
    have hM2_27 : M2 ≤ L ^ 27 * (M2 + 1) := by
      have h1 : 1 * M2 ≤ L ^ 27 * M2 := Nat.mul_le_mul_right M2 (hLpow 0 27 (by decide))
      have h2 : L ^ 27 * M2 ≤ L ^ 27 * (M2 + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
      linarith only [h1, h2]
    have hPoly_t' : (TM2Spec.comp
        (TM2Spec.pair (TM2Spec.fst natEnc natEnc) (TM2Spec.pair (TM2Spec.snd natEnc natEnc)
          (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.snd natEnc natEnc) tmNatISqrt)
            (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst natEnc natEnc) tmNatLog2) tmNatSucc)) (tmNatMul M))))
        (tmPolyCheck M)).timeOf nr ≤ 5 * 10 ^ 34 * L ^ 27 * (M2 + 1) := by
      have hring1 : 2 * 10 ^ 34 * L ^ 27 * (M2 + 1) = 2 * 10 ^ 34 * (L ^ 27 * (M2 + 1)) := by ring
      have hring2 : 5 * 10 ^ 34 * L ^ 27 * (M2 + 1) = 5 * 10 ^ 34 * (L ^ 27 * (M2 + 1)) := by ring
      linarith only [hPoly_t, hL1_27, hL2_27, hM2_27, hring1, hring2]
    have hInner_t := cond_t _ _ _ nr hNSF_t (t1 := 5 * 10 ^ 34 * L ^ 27 * (M2 + 1))
      (by split_ifs
          · exact hPoly_t'
          · have hring : 5 * 10 ^ 34 * L ^ 27 * (M2 + 1) = 5 * 10 ^ 34 * (L ^ 27 * (M2 + 1)) := by ring
            linarith only [hF_t, hL1_27, hring])
      (l := 8 * L) (by simp only [boolBitEnc, List.length_singleton]; omega)
    refine le_trans (cond_t _ _ _ nr hR0_t (t1 := 12 * 10 ^ 34 * L ^ 27 * (M2 + 1))
      (by split_ifs
          · have hring : 12 * 10 ^ 34 * L ^ 27 * (M2 + 1) = 12 * 10 ^ 34 * (L ^ 27 * (M2 + 1)) := by ring
            linarith only [hF_t, hL1_27, hring]
          · have hring1 : 5 * 10 ^ 34 * L ^ 27 * (M2 + 1) = 5 * 10 ^ 34 * (L ^ 27 * (M2 + 1)) := by ring
            have hring2 : 12 * 10 ^ 34 * L ^ 27 * (M2 + 1) = 12 * 10 ^ 34 * (L ^ 27 * (M2 + 1)) := by ring
            linarith only [hInner_t, hL1_27, hL8_27, hring1, hring2])
      (l := 8 * L) (by simp only [boolBitEnc, List.length_singleton]; omega)) ?_
    have hring1 : 12 * 10 ^ 34 * L ^ 27 * (M2 + 1) = 12 * 10 ^ 34 * (L ^ 27 * (M2 + 1)) := by ring
    have hring2 : 3 * 10 ^ 35 * L ^ 27 * (M2 + 1) = 30 * 10 ^ 34 * (L ^ 27 * (M2 + 1)) := by ring
    linarith only [hL1_27, hring1, hring2]
  · have hms0 : 0 ≤ mulSpace M (2 * L) := Nat.zero_le _
    have hL1_11 : L ≤ L ^ 11 := by simpa only [pow_one] using hLpow 1 11 (by decide)
    have hL11_0 : 0 ≤ L ^ 11 := Nat.zero_le _
    have hN_s : (TM2Spec.fst natEnc natEnc).spaceOf nr ≤ 20 * L := by simp only [tm2Spec_fst_spaceOf, L]; omega
    have hR_s : (TM2Spec.snd natEnc natEnc).spaceOf nr ≤ 20 * L := by simp only [tm2Spec_snd_spaceOf, L]; omega
    have hR0_s := comp_s_flat _ tmNatIsZero nr hR_s
      (by have h := (tmNatIsZero_cost nr.2).2; dsimp only [L] at h ⊢; omega : tmNatIsZero.spaceOf nr.2 ≤ 60 * L)
      (l := 8 * L) (s := 120 * L)
      (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L] at hIn' ⊢; omega) (by omega) (by omega)
    have hRN_s := pair_s_flat _ _ nr hR_s hN_s (l := 8 * L) (s := 100 * L)
      (by dsimp only [L] at hIn' ⊢; omega) (by omega) (by omega)
    have hNSF_raw : tmNoSmallFactor.spaceOf (nr.2, nr.1) ≤ 400000 * L := by
      have h := (tmNoSmallFactor_cost (nr.2, nr.1)).2; dsimp only [L] at h ⊢; omega
    have hNSF_s := comp_s_flat _ tmNoSmallFactor nr hRN_s hNSF_raw (l := 12 * L) (s := 410000 * L)
      (by simp only [pairBitEnc_length, boolBitEnc, List.length_singleton]; dsimp only [L] at hIn' ⊢; omega) (by omega) (by omega)
    have hSqrt_raw : tmNatISqrt.spaceOf nr.2 ≤ 24000 * L := by
      have h := tmNatISqrt_spaceOf_le nr.2; dsimp only [L] at h ⊢; omega
    have hSqrt_s := comp_s_flat _ tmNatISqrt nr hR_s hSqrt_raw (l := 8 * L) (s := 25000 * L)
      (by dsimp only [L] at hIn' hSqrtL ⊢; omega) (by omega) (by omega)
    have hLog_raw : tmNatLog2.spaceOf nr.1 ≤ 100 * L := by
      have h := tmNatLog2_spaceOf_le nr.1; dsimp only [L] at h ⊢; omega
    have hLog_s := comp_s_flat _ tmNatLog2 nr hN_s hLog_raw (l := 8 * L) (s := 150 * L)
      (by dsimp only [L] at hIn' hLogL ⊢; omega) (by omega) (by omega)
    have hLog1_s := comp_s_flat _ tmNatSucc nr hLog_s
      (by have h := (tmNatSucc_cost (Nat.log 2 nr.1)).2; omega : tmNatSucc.spaceOf (Nat.log 2 nr.1) ≤ 160 * L)
      (l := 8 * L) (s := 300 * L) (by dsimp only [L] at hIn' hLogL hLog1L ⊢; omega) (by omega) (by omega)
    have hSL_s := pair_s_flat _ _ nr hSqrt_s hLog1_s (l := 8 * L) (s := 26000 * L)
      (by dsimp only [L] at hIn' hSqrtL hLog1L ⊢; omega) (by omega) (by omega)
    have hMul_raw : (tmNatMul M).spaceOf (Nat.sqrt nr.2, Nat.log 2 nr.1 + 1) ≤ mulSpace M (2 * L) + 60 * L := by
      have h := tmNatMul_spaceOf_le M (Nat.sqrt nr.2, Nat.log 2 nr.1 + 1)
      dsimp only at h; linarith only [h, hMs, hMulW, hL1]
    have hLim_s := comp_s_flat _ (tmNatMul M) nr hSL_s hMul_raw (l := 12 * L) (s := mulSpace M (2 * L) + 30000 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L] at hIn' hSqrtL hLog1L hLimLen ⊢; omega)
      (by linarith only [hms0, hL1]) (by linarith only [hms0, hL1])
    have hRLim_s := pair_s_flat _ _ nr hR_s hLim_s (l := 10 * L) (s := mulSpace M (2 * L) + 35000 * L)
      (by dsimp only [L] at hIn' hLimLen ⊢; omega) (by linarith only [hms0, hL1]) (by linarith only [hms0, hL1])
    have hPIn_s := pair_s_flat _ _ nr hN_s hRLim_s (l := 14 * L) (s := mulSpace M (2 * L) + 40000 * L)
      (by simp only [pairBitEnc_length]; dsimp only [L] at hIn' hLimLen ⊢; omega)
      (by linarith only [hms0, hL1]) (by linarith only [hms0, hL1])
    have hPoly_raw : (tmPolyCheck M).spaceOf (nr.1, (nr.2, Nat.sqrt nr.2 * (Nat.log 2 nr.1 + 1))) ≤
        mulSpace M (2 * L) + 2 * 10 ^ 12 * L ^ 11 := by
      have h := (tmPolyCheck_cost M (nr.1, (nr.2, Nat.sqrt nr.2 * (Nat.log 2 nr.1 + 1)))).2
      dsimp only at h
      have hLp : (natEnc nr.1).length + (natEnc nr.2).length +
          (natEnc (Nat.sqrt nr.2 * (Nat.log 2 nr.1 + 1))).length + 1 ≤ 4 * L := by dsimp only [L]; omega
      have hR2 : (nr.2 + 1) ^ 2 ≤ 16 * L ^ 10 := by
        have h1 := Nat.pow_le_pow_left hR1 2
        have h2 : (4 * L ^ 5) ^ 2 = 16 * L ^ 10 := by ring
        linarith only [h1, h2]
      have hmul := Nat.mul_le_mul hR2 hLp
      have hring : 16 * L ^ 10 * (4 * L) = 64 * L ^ 11 := by ring
      linarith only [h, hS2n, hmul, hring, hL11_0]
    have hPoly_s := comp_s_flat _ (tmPolyCheck M) nr hPIn_s hPoly_raw (l := 20 * L)
      (s := mulSpace M (2 * L) + 22 * 10 ^ 11 * L ^ 11)
      (by simp only [nat3Enc_length, boolBitEnc, List.length_singleton]; dsimp only [L] at hIn' hLimLen ⊢; omega)
      (by linarith only [hms0, hL1_11, hL11_0]) (by linarith only [hms0, hL1_11, hL11_0])
    have hF_s : (TM2Spec.const nat2Enc boolBitEnc false).spaceOf nr ≤ 10 * L := by
      simp only [tm2Spec_const_spaceOf, boolBitEnc, List.length_singleton]; omega
    have hInner_s := cond_s_flat _ _ _ nr hNSF_s (sb := mulSpace M (2 * L) + 22 * 10 ^ 11 * L ^ 11)
      (by split_ifs
          · exact hPoly_s
          · linarith only [hF_s, hms0, hL1_11, hL11_0])
      (l := 8 * L) (s := mulSpace M (2 * L) + 25 * 10 ^ 11 * L ^ 11)
      (by simp only [boolBitEnc, List.length_singleton]; omega)
      (by linarith only [hms0, hL1_11, hL11_0]) (by linarith only [hms0, hL1_11, hL11_0])
    exact cond_s_flat _ _ _ nr hR0_s (sb := mulSpace M (2 * L) + 25 * 10 ^ 11 * L ^ 11)
      (by split_ifs
          · linarith only [hF_s, hms0, hL1_11, hL11_0]
          · exact hInner_s)
      (l := 8 * L) (s := mulSpace M (2 * L) + 3 * 10 ^ 12 * L ^ 11)
      (by simp only [boolBitEnc, List.length_singleton]; omega)
      (by linarith only [hms0, hL1_11, hL11_0]) (by linarith only [hms0, hL1_11, hL11_0])

attribute [irreducible] tmAksPolyBranch

private noncomputable def tmAksLargeBranch (M : MulSpec) :
    TM2Spec natEnc boolBitEnc aksLargeBranch :=
  let mFind := TM2Spec.comp
    (TM2Spec.pair (tmRMaxCapped M) (TM2Spec.pair (tmB2Capped M) (TM2Spec.id natEnc)))
    (tmFindR M)
  let mPoly := TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) mFind) (tmAksPolyBranch M)
  let m := TM2Spec.cond (tmIsPerfectPower M) (TM2Spec.const natEnc boolBitEnc false) mPoly
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmAksLargeBranch_cost (M : MulSpec) (n : ℕ) (hlt : rMaxCapped n < n) :
    let L := (natEnc n).length + 1
    let M2 := mulTimeBound M (2 * L)
    (tmAksLargeBranch M).timeOf n ≤ 2 * 10 ^ 36 * L ^ 27 * (M2 + 1) ∧
    (tmAksLargeBranch M).spaceOf n ≤ 2 * mulSpace M (2 * L) + 4 * 10 ^ 12 * L ^ 11 := by
  intro L M2
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hLpow : ∀ a b, a ≤ b → L ^ a ≤ L ^ b := fun a b hab => Nat.pow_le_pow_right hL1 hab
  have hL1_11 : L ≤ L ^ 11 := by simpa only [pow_one] using hLpow 1 11 (by decide)
  have hL11_0 : 0 ≤ L ^ 11 := Nat.zero_le _
  have hRMaxPoly : rMaxCapped n ≤ 3 * L ^ 5 := rMaxCapped_le_poly n
  have hRMax1 : rMaxCapped n + 1 ≤ 4 * L ^ 5 := by
    have := hLpow 0 5 (by decide); simp only [pow_zero] at this; omega
  have hb2_le : b2Capped n ≤ L ^ 2 := by
    have ⟨_, hb2, _⟩ := rMaxCapped_lt_spec hlt
    rw [hb2]
    have hlog : Nat.log 2 n + 1 ≤ L := by have := natLog2_eq_natEnc_length_sub_one n; dsimp only [L]; omega
    exact Nat.pow_le_pow_left hlog 2
  have hb2_1 : b2Capped n + 1 ≤ 2 * L ^ 2 := by
    have := hLpow 0 2 (by decide); simp only [pow_zero] at this; omega
  have hb2_lt : b2Capped n < n := by
    have ⟨hrM, hb2, _⟩ := rMaxCapped_lt_spec hlt
    have h25 : (Nat.log 2 n + 1) ^ 2 ≤ (Nat.log 2 n + 1) ^ 5 :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
    have : (Nat.log 2 n + 1) ^ 5 ≤ rSearchBound n := by
      unfold rSearchBound; rw [natLog2_eq_log_two]; exact le_trans (Nat.le_succ _) (le_max_right _ _)
    omega
  have hrMaxL : (natEnc (rMaxCapped n)).length ≤ (natEnc n).length := natEnc_length_mono (Nat.le_of_lt hlt)
  have hb2L : (natEnc (b2Capped n)).length ≤ (natEnc n).length := natEnc_length_mono (Nat.le_of_lt hb2_lt)
  let r := findRExec (rMaxCapped n) (b2Capped n) n
  have hr_le_rmax : r ≤ rMaxCapped n := findFirstFn_le _ _ _ _
  have hr_lt : r < n := lt_of_le_of_lt hr_le_rmax hlt
  have hr_poly : r ≤ 3 * L ^ 5 := le_trans hr_le_rmax hRMaxPoly
  have hrL : (natEnc (findRExec (rMaxCapped n) (b2Capped n) n)).length ≤ (natEnc n).length :=
    natEnc_length_mono (Nat.le_of_lt hr_lt)
  have hM2r : mulTimeBound M (2 * (natEnc (rMaxCapped n)).length) ≤ M2 :=
    mulTimeBound_mono M (by dsimp only [L]; omega)
  have hS2r : mulSpace M (2 * (natEnc (rMaxCapped n)).length) ≤ mulSpace M (2 * L) :=
    Nat.mul_le_mul_right _ hM2r
  have hLeq : (natEnc n).length + 1 = L := rfl
  have hPP := tmIsPerfectPower_cost M n
  have hRM := tmRMaxCapped_cost M n
  have hB2 := tmB2Capped_cost M n
  have hPB := tmAksPolyBranch_cost M (n, r) hr_lt hr_poly
  dsimp only at hPP hRM hB2 hPB
  rw [hLeq] at hPP hRM hB2 hPB
  dsimp only [tmAksLargeBranch, TM2Spec.weaken]
  constructor
  · have hId_t : (TM2Spec.id natEnc).timeOf n ≤ 10 * L := by simp only [tm2Spec_id_timeOf, L]; omega
    have hB2N_t := pair_t _ _ n hB2.1 hId_t (l := 4 * L) (by dsimp only [L]; omega)
    have hFIn_t := pair_t _ _ n hRM.1 hB2N_t (l := 8 * L) (by simp only [pairBitEnc_length, L]; omega)
    have hFind_raw : (tmFindR M).timeOf (rMaxCapped n, (b2Capped n, n)) ≤ 3 * 10 ^ 23 * L ^ 10 * (M2 + 1) := by
      have h := (tmFindR_cost M (rMaxCapped n, (b2Capped n, n))).1
      dsimp only at h
      have hLf : (natEnc (rMaxCapped n)).length + (natEnc (b2Capped n)).length + (natEnc n).length + 1 ≤ 3 * L := by
        dsimp only [L]; omega
      have hLf3 : ((natEnc (rMaxCapped n)).length + (natEnc (b2Capped n)).length + (natEnc n).length + 1) ^ 3 ≤ 27 * L ^ 3 := by
        have h1 := Nat.pow_le_pow_left hLf 3
        have h2 : (3 * L) ^ 3 = 27 * L ^ 3 := by ring
        linarith only [h1, h2]
      have h1 : 10 ^ 11 * ((natEnc (rMaxCapped n)).length + (natEnc (b2Capped n)).length + (natEnc n).length + 1) *
          mulTimeBound M (2 * (natEnc (rMaxCapped n)).length) ≤ 3 * 10 ^ 11 * (L ^ 3 * M2) := by
        have ha := Nat.mul_le_mul (Nat.mul_le_mul_left (10 ^ 11) hLf) hM2r
        have hb : L ≤ L ^ 3 := by simpa only [pow_one] using hLpow 1 3 (by decide)
        have hc := Nat.mul_le_mul_right M2 hb
        have hd : 10 ^ 11 * (3 * L) * M2 = 3 * 10 ^ 11 * (L * M2) := by ring
        linarith only [ha, hc, hd]
      have h2 : 10 ^ 11 * ((natEnc (rMaxCapped n)).length + (natEnc (b2Capped n)).length + (natEnc n).length + 1) *
            mulTimeBound M (2 * (natEnc (rMaxCapped n)).length) +
          10 ^ 21 * ((natEnc (rMaxCapped n)).length + (natEnc (b2Capped n)).length + (natEnc n).length + 1) ^ 3 ≤
          27 * 10 ^ 21 * L ^ 3 * (M2 + 1) := by
        have hring : 27 * 10 ^ 21 * L ^ 3 * (M2 + 1) = 27 * 10 ^ 21 * (L ^ 3 * M2) + 27 * 10 ^ 21 * L ^ 3 := by ring
        have hnn : 0 ≤ L ^ 3 * M2 := Nat.zero_le _
        linarith only [h1, hLf3, hring, hnn]
      have hprod := Nat.mul_le_mul (Nat.mul_le_mul hRMax1 hb2_1) h2
      have hring1 : 4 * L ^ 5 * (2 * L ^ 2) * (27 * 10 ^ 21 * L ^ 3 * (M2 + 1)) = 216 * 10 ^ 21 * (L ^ 10 * (M2 + 1)) := by ring
      have hring2 : 3 * 10 ^ 23 * L ^ 10 * (M2 + 1) = 300 * 10 ^ 21 * (L ^ 10 * (M2 + 1)) := by ring
      have hnn : 0 ≤ L ^ 10 * (M2 + 1) := Nat.zero_le _
      linarith only [h, hprod, hring1, hring2, hnn]
    have hFind_t := comp_t _ (tmFindR M) n hFIn_t hFind_raw (l := 14 * L)
      (by simp only [nat3Enc_length, L]; omega)
    have hNR_t := pair_t _ _ n hId_t hFind_t (l := 4 * L) (by dsimp only [L]; omega)
    have hPoly_t := comp_t _ (tmAksPolyBranch M) n hNR_t hPB.1 (l := 8 * L)
      (by simp only [nat2Enc_length, boolBitEnc, List.length_singleton, L]; omega)
    have hF_t : (TM2Spec.const natEnc boolBitEnc false).timeOf n ≤ 10 * L := by
      simp only [tm2Spec_const_timeOf, L]; omega
    have hL27 : ∀ k, k ≤ 27 → L ^ k ≤ L ^ 27 * (M2 + 1) := fun k hk => by
      have h1 := hLpow k 27 hk
      have h2 : L ^ 27 * 1 ≤ L ^ 27 * (M2 + 1) := Nat.mul_le_mul_left _ (Nat.succ_pos _)
      linarith only [h1, h2]
    have hL1_27 : L ≤ L ^ 27 * (M2 + 1) := by simpa only [pow_one] using hL27 1 (by decide)
    have hL4_27 : L ^ 4 * (M2 + 1) ≤ L ^ 27 * (M2 + 1) := Nat.mul_le_mul_right _ (hLpow 4 27 (by decide))
    have hL10_27 : L ^ 10 * (M2 + 1) ≤ L ^ 27 * (M2 + 1) := Nat.mul_le_mul_right _ (hLpow 10 27 (by decide))
    have hM2_27 : M2 ≤ L ^ 27 * (M2 + 1) := by
      have h1 : 1 * M2 ≤ L ^ 27 * M2 := Nat.mul_le_mul_right M2 (hLpow 0 27 (by decide))
      have h2 : L ^ 27 * M2 ≤ L ^ 27 * (M2 + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
      linarith only [h1, h2]
    have hPoly_t' : (TM2Spec.comp
        (TM2Spec.pair (TM2Spec.id natEnc)
          (TM2Spec.comp (TM2Spec.pair (tmRMaxCapped M) (TM2Spec.pair (tmB2Capped M) (TM2Spec.id natEnc))) (tmFindR M)))
        (tmAksPolyBranch M)).timeOf n ≤ 7 * 10 ^ 35 * L ^ 27 * (M2 + 1) := by
      have hr1 : 3 * 10 ^ 35 * L ^ 27 * (M2 + 1) = 3 * 10 ^ 35 * (L ^ 27 * (M2 + 1)) := by ring
      have hr2 : 7 * 10 ^ 35 * L ^ 27 * (M2 + 1) = 7 * 10 ^ 35 * (L ^ 27 * (M2 + 1)) := by ring
      have hr3 : 3 * 10 ^ 23 * L ^ 10 * (M2 + 1) = 3 * 10 ^ 23 * (L ^ 10 * (M2 + 1)) := by ring
      linarith only [hPoly_t, hL1_27, hL10_27, hM2_27, hr1, hr2, hr3]
    refine le_trans (cond_t _ _ _ n hPP.1 (t1 := 7 * 10 ^ 35 * L ^ 27 * (M2 + 1))
      (by split_ifs
          · have hr : 7 * 10 ^ 35 * L ^ 27 * (M2 + 1) = 7 * 10 ^ 35 * (L ^ 27 * (M2 + 1)) := by ring
            linarith only [hF_t, hL1_27, hr]
          · exact hPoly_t')
      (l := 4 * L) (by simp only [boolBitEnc, List.length_singleton, L]; omega)) ?_
    have hr1 : 5 * 10 ^ 16 * L ^ 4 * (M2 + 1) = 5 * 10 ^ 16 * (L ^ 4 * (M2 + 1)) := by ring
    have hr2 : 7 * 10 ^ 35 * L ^ 27 * (M2 + 1) = 7 * 10 ^ 35 * (L ^ 27 * (M2 + 1)) := by ring
    have hr3 : 2 * 10 ^ 36 * L ^ 27 * (M2 + 1) = 20 * 10 ^ 35 * (L ^ 27 * (M2 + 1)) := by ring
    linarith only [hL1_27, hL4_27, hr1, hr2, hr3]
  · have hms0 : 0 ≤ mulSpace M (2 * L) := Nat.zero_le _
    have hId_s : (TM2Spec.id natEnc).spaceOf n ≤ 5 * L := by simp only [tm2Spec_id_spaceOf, L]; omega
    have hB2N_s := pair_s_flat _ _ n hB2.2 hId_s (l := 4 * L) (s := mulSpace M (2 * L) + 4000 * L)
      (by dsimp only [L]; omega) (by linarith only [hms0, hL1]) (by linarith only [hms0, hL1])
    have hFIn_s := pair_s_flat _ _ n hRM.2 hB2N_s (l := 8 * L) (s := mulSpace M (2 * L) + 8000 * L)
      (by simp only [pairBitEnc_length, L]; omega) (by linarith only [hms0, hL1]) (by linarith only [hms0, hL1])
    have hFind_raw : (tmFindR M).spaceOf (rMaxCapped n, (b2Capped n, n)) ≤ 2 * mulSpace M (2 * L) + 10 ^ 7 * L := by
      have h := (tmFindR_cost M (rMaxCapped n, (b2Capped n, n))).2
      dsimp only at h
      have hLf : (natEnc (rMaxCapped n)).length + (natEnc (b2Capped n)).length + (natEnc n).length + 1 ≤ 3 * L := by
        dsimp only [L]; omega
      linarith only [h, hS2r, hLf]
    have hFind_s := comp_s_flat _ (tmFindR M) n hFIn_s hFind_raw (l := 14 * L) (s := 2 * mulSpace M (2 * L) + 11 * 10 ^ 6 * L)
      (by simp only [nat3Enc_length, L]; omega)
      (by linarith only [hms0, hL1]) (by linarith only [hms0, hL1])
    have hNR_s := pair_s_flat _ _ n hId_s hFind_s (l := 4 * L) (s := 2 * mulSpace M (2 * L) + 12 * 10 ^ 6 * L)
      (by dsimp only [L]; omega) (by linarith only [hms0, hL1]) (by linarith only [hms0, hL1])
    have hPoly_s := comp_s_flat _ (tmAksPolyBranch M) n hNR_s hPB.2 (l := 8 * L)
      (s := 2 * mulSpace M (2 * L) + 35 * 10 ^ 11 * L ^ 11)
      (by simp only [nat2Enc_length, boolBitEnc, List.length_singleton, L]; omega)
      (by linarith only [hms0, hL1_11, hL11_0]) (by linarith only [hms0, hL1_11, hL11_0])
    have hF_s : (TM2Spec.const natEnc boolBitEnc false).spaceOf n ≤ 5 * L := by
      simp only [tm2Spec_const_spaceOf, boolBitEnc, List.length_singleton, L]; omega
    exact cond_s_flat _ _ _ n hPP.2 (sb := 2 * mulSpace M (2 * L) + 35 * 10 ^ 11 * L ^ 11)
      (by split_ifs
          · linarith only [hF_s, hms0, hL1_11, hL11_0]
          · exact hPoly_s)
      (l := 4 * L) (s := 2 * mulSpace M (2 * L) + 4 * 10 ^ 12 * L ^ 11)
      (by simp only [boolBitEnc, List.length_singleton, L]; omega)
      (by linarith only [hms0, hL1_11, hL11_0]) (by linarith only [hms0, hL1_11, hL11_0])

attribute [irreducible] tmAksLargeBranch

private noncomputable def tmAksExec (M : MulSpec) :
    TM2Spec natEnc boolBitEnc aksExec :=
  let mLe1 := TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1)) tmNatLe
  let mEq2 := tmNatEqConst 2
  let mSmallTest := TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (tmRMaxCapped M)) tmNatLe
  let mSmall := TM2Spec.comp (TM2Spec.pair tmNatPred (TM2Spec.id natEnc)) tmNoSmallFactor
  let m := TM2Spec.cond mLe1 (TM2Spec.const natEnc boolBitEnc false)
    (TM2Spec.cond mEq2 (TM2Spec.const natEnc boolBitEnc true)
      (TM2Spec.cond mSmallTest mSmall (tmAksLargeBranch M)))
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmAksExec_cost (M : MulSpec) (n : ℕ) :
    let L := (natEnc n).length + 1
    let M2 := mulTimeBound M (2 * L)
    (tmAksExec M).timeOf n ≤ 2 * 10 ^ 37 * L ^ 27 * (M2 + 1) ∧
    (tmAksExec M).spaceOf n ≤ 2 * mulSpace M (2 * L) + 5 * 10 ^ 12 * L ^ 11 := by
  intro L M2
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hLpow : ∀ a b, a ≤ b → L ^ a ≤ L ^ b := fun a b hab => Nat.pow_le_pow_right hL1 hab
  have hL1_11 : L ≤ L ^ 11 := by simpa only [pow_one] using hLpow 1 11 (by decide)
  have hL11_0 : 0 ≤ L ^ 11 := Nat.zero_le _
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hRML : (natEnc (rMaxCapped n)).length ≤ L :=
    le_trans (natEnc_length_mono (rMaxCapped_le_succ n)) (le_trans (natEnc_length_succ_le n) (by dsimp only [L]; omega))
  have hPredL : (natEnc (n - 1)).length ≤ (natEnc n).length := natEnc_length_sub_le n 1
  have hLeq : (natEnc n).length + 1 = L := rfl
  have hRM := tmRMaxCapped_cost M n
  have hEq2 := tmNatEqConst_cost 2 n
  have hPred := tmNatPred_cost n
  dsimp only at hRM hEq2 hPred
  rw [hLeq] at hRM hPred
  dsimp only [tmAksExec, TM2Spec.weaken]
  constructor
  · have hL27 : ∀ k, k ≤ 27 → L ^ k ≤ L ^ 27 * (M2 + 1) := fun k hk => by
      have h1 := hLpow k 27 hk
      have h2 : L ^ 27 * 1 ≤ L ^ 27 * (M2 + 1) := Nat.mul_le_mul_left _ (Nat.succ_pos _)
      linarith only [h1, h2]
    have hL1_27 : L ≤ L ^ 27 * (M2 + 1) := by simpa only [pow_one] using hL27 1 (by decide)
    have hL8_27 : L ^ 8 ≤ L ^ 27 * (M2 + 1) := hL27 8 (by decide)
    have hM2_27 : M2 ≤ L ^ 27 * (M2 + 1) := by
      have h1 : 1 * M2 ≤ L ^ 27 * M2 := Nat.mul_le_mul_right M2 (hLpow 0 27 (by decide))
      have h2 : L ^ 27 * M2 ≤ L ^ 27 * (M2 + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
      linarith only [h1, h2]
    have hId_t : (TM2Spec.id natEnc).timeOf n ≤ 10 * L := by simp only [tm2Spec_id_timeOf, L]; omega
    have hC1_t : (TM2Spec.const natEnc natEnc 1).timeOf n ≤ 10 * L := by simp only [tm2Spec_const_timeOf, L]; omega
    have hN1_t := pair_t _ _ n hId_t hC1_t (l := 4 * L) (by dsimp only [L]; omega)
    have hLe1_t := le_trans (comp_t _ tmNatLe n hN1_t
      (by have h := tmNatLe_timeOf_le (n, 1); dsimp only at h; rw [h1L] at h; dsimp only [L]; omega : tmNatLe.timeOf (n, 1) ≤ 200 * L)
      (l := 6 * L) (by simp only [pairBitEnc_length, h1L, boolBitEnc, List.length_singleton, L]; omega)) (by omega : _ ≤ 1000 * L)
    have hEq2_t : (tmNatEqConst 2).timeOf n ≤ 1700 * L := by
      have h2L : (natEnc 2).length = 2 := by decide
      rw [h2L] at hEq2; dsimp only [L] at hEq2 ⊢; omega
    have hNRM_t := pair_t _ _ n hId_t hRM.1 (l := 4 * L) (by dsimp only [L]; omega)
    have hSmT_t := comp_t _ tmNatLe n hNRM_t
      (by have h := tmNatLe_timeOf_le (n, rMaxCapped n); dsimp only at h; dsimp only [L] at hRML ⊢; omega : tmNatLe.timeOf (n, rMaxCapped n) ≤ 200 * L)
      (l := 8 * L) (by simp only [pairBitEnc_length, boolBitEnc, List.length_singleton, L]; omega)
    have hPN_t := pair_t _ _ n hPred.1 hId_t (l := 4 * L) (by dsimp only [L]; omega)
    have hBr3_t := cond_t _ _ _ n hSmT_t (t1 := 2 * 10 ^ 36 * L ^ 27 * (M2 + 1))
      (by
        split_ifs with hsm
        · have hle_rm : n ≤ rMaxCapped n := by simpa [decide_eq_true_eq] using hsm
          have h1 : n - 1 + 1 ≤ 4 * L ^ 5 := by
            have hle_p : rMaxCapped n ≤ 3 * L ^ 5 := rMaxCapped_le_poly n
            have h05 := hLpow 0 5 (by decide); simp only [pow_zero] at h05
            omega
          have hNSF_raw : tmNoSmallFactor.timeOf (n - 1, n) ≤ 4 * 10 ^ 15 * L ^ 8 := by
            have h := (tmNoSmallFactor_cost (n - 1, n)).1
            dsimp only at h
            have hle : (natEnc (n - 1)).length + (natEnc n).length + 1 ≤ 2 * L := by dsimp only [L]; omega
            have hcube : ((natEnc (n - 1)).length + (natEnc n).length + 1) ^ 3 ≤ 8 * L ^ 3 := by
              have ha := Nat.pow_le_pow_left hle 3
              have hb : (2 * L) ^ 3 = 8 * L ^ 3 := by ring
              linarith only [ha, hb]
            have hmul := Nat.mul_le_mul h1 (Nat.mul_le_mul_left (10 ^ 14) hcube)
            have hring : 4 * L ^ 5 * (10 ^ 14 * (8 * L ^ 3)) = 32 * 10 ^ 14 * L ^ 8 := by ring
            have hL8 : 0 ≤ L ^ 8 := Nat.zero_le _
            linarith only [h, hmul, hring, hL8]
          refine le_trans (comp_t _ tmNoSmallFactor n hPN_t hNSF_raw (l := 8 * L)
            (by simp only [pairBitEnc_length, boolBitEnc, List.length_singleton, L]; omega)) ?_
          have hr : 2 * 10 ^ 36 * L ^ 27 * (M2 + 1) = 2 * 10 ^ 36 * (L ^ 27 * (M2 + 1)) := by ring
          linarith only [hL1_27, hL8_27, hr]
        · have hlt : rMaxCapped n < n := by
            have : ¬ n ≤ rMaxCapped n := by simpa [decide_eq_true_eq] using hsm
            omega
          exact (tmAksLargeBranch_cost M n hlt).1)
      (l := 4 * L) (by simp only [boolBitEnc, List.length_singleton, L]; omega)
    have hCT_t : (TM2Spec.const natEnc boolBitEnc true).timeOf n ≤ 10 * L := by simp only [tm2Spec_const_timeOf, L]; omega
    have hCF_t : (TM2Spec.const natEnc boolBitEnc false).timeOf n ≤ 10 * L := by simp only [tm2Spec_const_timeOf, L]; omega
    have hBr2_t := cond_t _ _ _ n hEq2_t (t1 := 45 * 10 ^ 35 * L ^ 27 * (M2 + 1))
      (by split_ifs
          · have hr : 45 * 10 ^ 35 * L ^ 27 * (M2 + 1) = 45 * 10 ^ 35 * (L ^ 27 * (M2 + 1)) := by ring
            linarith only [hCT_t, hL1_27, hr]
          · refine le_trans hBr3_t ?_
            have hr1 : 2 * 10 ^ 36 * L ^ 27 * (M2 + 1) = 20 * 10 ^ 35 * (L ^ 27 * (M2 + 1)) := by ring
            have hr2 : 45 * 10 ^ 35 * L ^ 27 * (M2 + 1) = 45 * 10 ^ 35 * (L ^ 27 * (M2 + 1)) := by ring
            linarith only [hL1_27, hM2_27, hr1, hr2])
      (l := 4 * L) (by simp only [boolBitEnc, List.length_singleton, L]; omega)
    refine le_trans (cond_t _ _ _ n hLe1_t (t1 := 95 * 10 ^ 35 * L ^ 27 * (M2 + 1))
      (by split_ifs
          · have hr : 95 * 10 ^ 35 * L ^ 27 * (M2 + 1) = 95 * 10 ^ 35 * (L ^ 27 * (M2 + 1)) := by ring
            linarith only [hCF_t, hL1_27, hr]
          · refine le_trans hBr2_t ?_
            have hr1 : 45 * 10 ^ 35 * L ^ 27 * (M2 + 1) = 45 * 10 ^ 35 * (L ^ 27 * (M2 + 1)) := by ring
            have hr2 : 95 * 10 ^ 35 * L ^ 27 * (M2 + 1) = 95 * 10 ^ 35 * (L ^ 27 * (M2 + 1)) := by ring
            linarith only [hL1_27, hr1, hr2])
      (l := 4 * L) (by simp only [boolBitEnc, List.length_singleton, L]; omega)) ?_
    have hr1 : 95 * 10 ^ 35 * L ^ 27 * (M2 + 1) = 95 * 10 ^ 35 * (L ^ 27 * (M2 + 1)) := by ring
    have hr2 : 2 * 10 ^ 37 * L ^ 27 * (M2 + 1) = 200 * 10 ^ 35 * (L ^ 27 * (M2 + 1)) := by ring
    linarith only [hL1_27, hr1, hr2]
  · have hms0 : 0 ≤ mulSpace M (2 * L) := Nat.zero_le _
    have hId_s : (TM2Spec.id natEnc).spaceOf n ≤ 5 * L := by simp only [tm2Spec_id_spaceOf, L]; omega
    have hC1_s : (TM2Spec.const natEnc natEnc 1).spaceOf n ≤ 5 * L := by simp only [tm2Spec_const_spaceOf, h1L, L]; omega
    have hN1_s := pair_s_flat _ _ n hId_s hC1_s (l := 4 * L) (s := 30 * L) (by dsimp only [L]; omega) (by omega) (by omega)
    have hLe1_s := comp_s_flat _ tmNatLe n hN1_s
      (by have h := tmNatLe_spaceOf_le (n, 1); dsimp only at h; rw [h1L] at h; dsimp only [L]; omega : tmNatLe.spaceOf (n, 1) ≤ 40 * L)
      (l := 6 * L) (s := 60 * L) (by simp only [pairBitEnc_length, h1L, boolBitEnc, List.length_singleton, L]; omega) (by omega) (by omega)
    have hEq2_s : (tmNatEqConst 2).spaceOf n ≤ 200 * L := by
      have h2L : (natEnc 2).length = 2 := by decide
      rw [h2L] at hEq2; dsimp only [L] at hEq2 ⊢; omega
    have hNRM_s := pair_s_flat _ _ n hId_s hRM.2 (l := 4 * L) (s := mulSpace M (2 * L) + 8000 * L)
      (by dsimp only [L]; omega) (by linarith only [hms0, hL1]) (by linarith only [hms0, hL1])
    have hSmT_s := comp_s_flat _ tmNatLe n hNRM_s
      (by have h := tmNatLe_spaceOf_le (n, rMaxCapped n); dsimp only at h; dsimp only [L] at hRML ⊢; omega : tmNatLe.spaceOf (n, rMaxCapped n) ≤ 40 * L)
      (l := 8 * L) (s := mulSpace M (2 * L) + 9000 * L)
      (by simp only [pairBitEnc_length, boolBitEnc, List.length_singleton, L]; omega)
      (by linarith only [hms0, hL1]) (by linarith only [hms0, hL1])
    have hPN_s := pair_s_flat _ _ n hPred.2 hId_s (l := 4 * L) (s := 200 * L) (by dsimp only [L]; omega) (by omega) (by omega)
    have hBr3_s := cond_s_flat _ _ _ n hSmT_s (sb := 2 * mulSpace M (2 * L) + 4 * 10 ^ 12 * L ^ 11)
      (by
        split_ifs with hsm
        · have hNSF_raw : tmNoSmallFactor.spaceOf (n - 1, n) ≤ 400000 * L := by
            have h := (tmNoSmallFactor_cost (n - 1, n)).2; dsimp only [L] at h ⊢; omega
          exact comp_s_flat _ tmNoSmallFactor n hPN_s hNSF_raw (l := 8 * L)
            (s := 2 * mulSpace M (2 * L) + 4 * 10 ^ 12 * L ^ 11)
            (by simp only [pairBitEnc_length, boolBitEnc, List.length_singleton, L]; omega)
            (by linarith only [hms0, hL1_11, hL11_0]) (by linarith only [hms0, hL1_11, hL11_0])
        · have hlt : rMaxCapped n < n := by
            have : ¬ n ≤ rMaxCapped n := by simpa [decide_eq_true_eq] using hsm
            omega
          exact (tmAksLargeBranch_cost M n hlt).2)
      (l := 4 * L) (s := 2 * mulSpace M (2 * L) + 43 * 10 ^ 11 * L ^ 11)
      (by simp only [boolBitEnc, List.length_singleton, L]; omega)
      (by linarith only [hms0, hL1_11, hL11_0]) (by linarith only [hms0, hL1_11, hL11_0])
    have hCT_s : (TM2Spec.const natEnc boolBitEnc true).spaceOf n ≤ 5 * L := by
      simp only [tm2Spec_const_spaceOf, boolBitEnc, List.length_singleton, L]; omega
    have hCF_s : (TM2Spec.const natEnc boolBitEnc false).spaceOf n ≤ 5 * L := by
      simp only [tm2Spec_const_spaceOf, boolBitEnc, List.length_singleton, L]; omega
    have hBr2_s := cond_s_flat _ _ _ n hEq2_s (sb := 2 * mulSpace M (2 * L) + 43 * 10 ^ 11 * L ^ 11)
      (by split_ifs
          · linarith only [hCT_s, hms0, hL1_11, hL11_0]
          · exact hBr3_s)
      (l := 4 * L) (s := 2 * mulSpace M (2 * L) + 46 * 10 ^ 11 * L ^ 11)
      (by simp only [boolBitEnc, List.length_singleton, L]; omega)
      (by linarith only [hms0, hL1_11, hL11_0]) (by linarith only [hms0, hL1_11, hL11_0])
    exact cond_s_flat _ _ _ n hLe1_s (sb := 2 * mulSpace M (2 * L) + 46 * 10 ^ 11 * L ^ 11)
      (by split_ifs
          · linarith only [hCF_s, hms0, hL1_11, hL11_0]
          · exact hBr2_s)
      (l := 4 * L) (s := 2 * mulSpace M (2 * L) + 5 * 10 ^ 12 * L ^ 11)
      (by simp only [boolBitEnc, List.length_singleton, L]; omega)
      (by linarith only [hms0, hL1_11, hL11_0]) (by linarith only [hms0, hL1_11, hL11_0])

attribute [irreducible] tmAksExec

/-- Deterministic multi-tape Turing machine implementing the AKS (2004) primality test
in polynomial time and space in `(natEnc n).length + 1` (i.e., `(\log n)^{O(1)}`),
parameterized by an arbitrary multiplication oracle `M`. -/
noncomputable def tmAksIsPrime
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec natEnc boolBitEnc (fun n => decide n.Prime) :=
  (tmAksExec M).weaken aksExec_eq_decide_prime
    (tmAksExec M).timeOf (tmAksExec M).spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

/-- Explicit polylogarithmic time bound for `tmAksIsPrime M`. -/
theorem tmAksIsPrime_timeOf_le
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) (n : ℕ) :
    (tmAksIsPrime M).timeOf n ≤
      10 ^ 38 * ((natEnc n).length + 1) ^ 27 *
        (mulTimeBound M (2 * ((natEnc n).length + 1)) + 1) := by
  have h := (tmAksExec_cost M n).1
  dsimp only [tmAksIsPrime, TM2Spec.weaken]
  have hnn : 0 ≤ ((natEnc n).length + 1) ^ 27 * (mulTimeBound M (2 * ((natEnc n).length + 1)) + 1) := Nat.zero_le _
  have hr1 : 2 * 10 ^ 37 * ((natEnc n).length + 1) ^ 27 * (mulTimeBound M (2 * ((natEnc n).length + 1)) + 1) =
      2 * 10 ^ 37 * (((natEnc n).length + 1) ^ 27 * (mulTimeBound M (2 * ((natEnc n).length + 1)) + 1)) := by ring
  have hr2 : 10 ^ 38 * ((natEnc n).length + 1) ^ 27 * (mulTimeBound M (2 * ((natEnc n).length + 1)) + 1) =
      10 ^ 38 * (((natEnc n).length + 1) ^ 27 * (mulTimeBound M (2 * ((natEnc n).length + 1)) + 1)) := by ring
  linarith only [h, hnn, hr1, hr2]

/-- Explicit polylogarithmic space bound for `tmAksIsPrime M`. -/
theorem tmAksIsPrime_spaceOf_le
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) (n : ℕ) :
    (tmAksIsPrime M).spaceOf n ≤
      10 ^ 38 * ((natEnc n).length + 1) ^ 27 +
        10 ^ 38 * mulTimeBound M (2 * ((natEnc n).length + 1)) * maxPushCount M.tm := by
  have h := (tmAksExec_cost M n).2
  dsimp only [tmAksIsPrime, TM2Spec.weaken, mulSpace] at h ⊢
  have hL1 : 1 ≤ (natEnc n).length + 1 := Nat.succ_pos _
  have hpow : ((natEnc n).length + 1) ^ 11 ≤ ((natEnc n).length + 1) ^ 27 :=
    Nat.pow_le_pow_right hL1 (by decide)
  have hms0 : 0 ≤ mulTimeBound M (2 * ((natEnc n).length + 1)) * maxPushCount M.tm := Nat.zero_le _
  have hring : 10 ^ 38 * mulTimeBound M (2 * ((natEnc n).length + 1)) * maxPushCount M.tm =
      10 ^ 38 * (mulTimeBound M (2 * ((natEnc n).length + 1)) * maxPushCount M.tm) := by ring
  linarith only [h, hpow, hms0, hring]

end AKSTopLevel

end PrimeDirichletTM2.TM2.PrimalityTesting
