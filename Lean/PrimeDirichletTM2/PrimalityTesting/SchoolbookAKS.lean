import PrimeDirichletTM2.PrimalityTesting.AKSMachine
import PrimeDirichletTM2.StackMachine.StrictInputOutput

/-!
# Unconditional Polynomial-Time `FinTM2` AKS Primality Test via Schoolbook Multiplication

Eliminates the external multiplication oracle parameter from `tmAksIsPrime` by constructing a
self-contained schoolbook shift-and-add binary multiplier on `FinTM2`:

1. `tmSchoolbookMulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2)`:
   built via `tmLoopBounded` on state `(acc, (a, b))` in `O((|a| + |b| + 1)^2)` time and
   `O(|a| + |b| + 1)` space.
2. `tmProdToPairBit : TM2Spec pairEnc nat2Enc _root_.id`:
   linear-time, linear-space adapter from `pairEnc` (`Bool ⊕ Bool`) to `nat2Enc`.
3. `schoolbookMulTM2 : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)`:
   explicit quadratic-time `FinTM2` multiplier obtained via `TM2Spec.toTM2ComputableInTimeSpace`.
4. `tmAksIsPrimeUncond : TM2Spec natEnc boolBitEnc (fun n => decide n.Prime)`:
   unconditional deterministic `FinTM2` AKS primality test with explicit polynomial time and space
   bounds in `(natEnc n).length + 1`.
-/

open Turing Computability StateTransition PrimeDirichletTM2.Model PrimeDirichletTM2.TM2
open PrimeDirichletTM2.TM2.StackProg PrimeDirichletTM2.TM2.TapeSubroutines

namespace PrimeDirichletTM2.TM2.PrimalityTesting

/-! ## Section 1: Pure Schoolbook Shift-and-Add Specification -/

/-- Pure shift-and-add multiplication loop on `(acc, (a, b))` computing `a * b + acc`. -/
def schoolbookLoopFn (acc a b : ℕ) : ℕ :=
  if b = 0 then acc
  else schoolbookLoopFn (if b % 2 = 1 then acc + a else acc) (2 * a) (b / 2)
termination_by b
decreasing_by omega

lemma schoolbookLoopFn_eq (acc a b : ℕ) :
    schoolbookLoopFn acc a b = a * b + acc := by
  induction b using Nat.strong_induction_on generalizing acc a with
  | h b ih =>
    rw [schoolbookLoopFn]
    by_cases hb : b = 0
    · simp [hb]
    · simp only [hb, ↓reduceIte]
      rw [ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb) (by decide))]
      have hdiv : 2 * (b / 2) + b % 2 = b := Nat.div_add_mod b 2
      rcases Nat.mod_two_eq_zero_or_one b with h0 | h1
      · simp only [h0, zero_ne_one, ↓reduceIte]
        have hb2 : b = 2 * (b / 2) := by omega
        calc 2 * a * (b / 2) + acc = a * (2 * (b / 2)) + acc := by ring
          _ = a * b + acc := by rw [← hb2]
      · simp only [h1, ↓reduceIte]
        have hb2 : b = 2 * (b / 2) + 1 := by omega
        calc 2 * a * (b / 2) + (acc + a) = a * (2 * (b / 2) + 1) + acc := by ring
          _ = a * b + acc := by rw [← hb2]

private def schoolbookStepFn (x : ℕ × (ℕ × ℕ)) : (ℕ × (ℕ × ℕ)) ⊕ ℕ :=
  if decide (x.2.2 = 0) then .inr x.1
  else .inl (if decide (x.2.2 % 2 = 1) then x.1 + x.2.1 else x.1, (2 * x.2.1, x.2.2 / 2))

/-! ## Section 2: `TM2Spec` Combinator Cost Helpers & Schoolbook Multiplier -/

private lemma sb_nat2Enc_length (p : ℕ × ℕ) :
    (nat2Enc p).length = 2 * (natEnc p.1).length + 2 + (natEnc p.2).length :=
  pairBitEnc_length natEnc natEnc p

private lemma sb_nat3Enc_length (p : ℕ × (ℕ × ℕ)) :
    (nat3Enc p).length =
      2 * (natEnc p.1).length + 2 * (natEnc p.2.1).length + (natEnc p.2.2).length + 4 := by
  simp only [nat3Enc, nat2Enc, pairBitEnc_length]; omega

private lemma sb_comp_t {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec eb ec g) (a : α)
    {t₁ t₂ l : ℕ} (h₁ : M₁.timeOf a ≤ t₁) (h₂ : M₂.timeOf (f a) ≤ t₂)
    (hl : (ea a).length + (eb (f a)).length + (ec (g (f a))).length + 1 ≤ l) :
    (TM2Spec.comp M₁ M₂).timeOf a ≤ 2 * t₁ + 2 * t₂ + 18 * l := by
  rw [tm2Spec_comp_timeOf]; omega

private lemma sb_comp_s {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec eb ec g) (a : α)
    {s₁ s₂ l : ℕ} (h₁ : M₁.spaceOf a ≤ s₁) (h₂ : M₂.spaceOf (f a) ≤ s₂)
    (hl : (ea a).length + (eb (f a)).length + (ec (g (f a))).length + 1 ≤ l) :
    (TM2Spec.comp M₁ M₂).spaceOf a ≤ s₁ + s₂ + 2 * l := by
  have := tm2Spec_comp_spaceOf_le M₁ M₂ a; omega

private lemma sb_pair_t {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ} (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec ea ec g) (a : α)
    {t₁ t₂ l : ℕ} (h₁ : M₁.timeOf a ≤ t₁) (h₂ : M₂.timeOf a ≤ t₂)
    (hl : (ea a).length + (eb (f a)).length + (ec (g a)).length + 1 ≤ l) :
    (TM2Spec.pair M₁ M₂).timeOf a ≤ 2 * t₁ + 2 * t₂ + 22 * l := by
  rw [tm2Spec_pair_timeOf]; omega

private lemma sb_pair_s {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ} (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec ea ec g) (a : α)
    {s₁ s₂ l : ℕ} (h₁ : M₁.spaceOf a ≤ s₁) (h₂ : M₂.spaceOf a ≤ s₂)
    (hl : (ea a).length + (eb (f a)).length + (ec (g a)).length + 1 ≤ l) :
    (TM2Spec.pair M₁ M₂).spaceOf a ≤ s₁ + s₂ + 3 * l := by
  have := tm2Spec_pair_spaceOf_le M₁ M₂ a; omega

private lemma sb_cond_t {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {p : α → Bool} {f g : α → β}
    (M_test : TM2Spec ea boolBitEnc p) (M_t : TM2Spec ea eb f) (M_f : TM2Spec ea eb g) (a : α)
    {t0 t1 l : ℕ} (h0 : M_test.timeOf a ≤ t0)
    (h1 : (if p a then M_t.timeOf a else M_f.timeOf a) ≤ t1)
    (hl : (ea a).length + (eb (if p a then f a else g a)).length + 1 ≤ l) :
    (TM2Spec.cond M_test M_t M_f).timeOf a ≤ 2 * t0 + 2 * t1 + 20 * l := by
  rw [tm2Spec_cond_timeOf]; omega

private lemma sb_cond_s {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {p : α → Bool} {f g : α → β}
    (M_test : TM2Spec ea boolBitEnc p) (M_t : TM2Spec ea eb f) (M_f : TM2Spec ea eb g) (a : α)
    {s0 s1 l : ℕ} (h0 : M_test.spaceOf a ≤ s0)
    (h1 : (if p a then M_t.spaceOf a else M_f.spaceOf a) ≤ s1)
    (hl : (ea a).length + (eb (if p a then f a else g a)).length + 1 ≤ l) :
    (TM2Spec.cond M_test M_t M_f).spaceOf a ≤ s0 + s1 + 3 * l := by
  have := tm2Spec_cond_spaceOf_le M_test M_t M_f a; omega

private noncomputable def sbProj1 : TM2Spec nat3Enc natEnc (fun x => x.1) :=
  TM2Spec.fst natEnc nat2Enc

private noncomputable def sbProj2 : TM2Spec nat3Enc natEnc (fun x => x.2.1) :=
  TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc)

private noncomputable def sbProj3 : TM2Spec nat3Enc natEnc (fun x => x.2.2) :=
  TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc)

private lemma sbProj_cost (x : ℕ × (ℕ × ℕ)) :
    let L := (natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
    sbProj1.timeOf x ≤ 25 * L ∧ sbProj1.spaceOf x ≤ 15 * L ∧
    sbProj2.timeOf x ≤ 260 * L ∧ sbProj2.spaceOf x ≤ 50 * L ∧
    sbProj3.timeOf x ≤ 260 * L ∧ sbProj3.spaceOf x ≤ 50 * L := by
  intro L
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [sbProj1, tm2Spec_fst_timeOf, sb_nat2Enc_length, L]; omega
  · simp only [sbProj1, tm2Spec_fst_spaceOf, sb_nat2Enc_length, L]; omega
  · dsimp only [sbProj2]
    refine le_trans (sb_comp_t (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc) x le_rfl le_rfl (l := 10 * L)
      (by simp only [sb_nat3Enc_length, sb_nat2Enc_length, L]; omega)) ?_
    simp only [tm2Spec_snd_timeOf, tm2Spec_fst_timeOf, sb_nat2Enc_length, L]; omega
  · dsimp only [sbProj2]
    refine le_trans (sb_comp_s (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc) x le_rfl le_rfl (l := 10 * L)
      (by simp only [sb_nat3Enc_length, sb_nat2Enc_length, L]; omega)) ?_
    simp only [tm2Spec_snd_spaceOf, tm2Spec_fst_spaceOf, sb_nat2Enc_length, L]; omega
  · dsimp only [sbProj3]
    refine le_trans (sb_comp_t (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc) x le_rfl le_rfl (l := 10 * L)
      (by simp only [sb_nat3Enc_length, sb_nat2Enc_length, L]; omega)) ?_
    simp only [tm2Spec_snd_timeOf, sb_nat2Enc_length, L]; omega
  · dsimp only [sbProj3]
    refine le_trans (sb_comp_s (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc) x le_rfl le_rfl (l := 10 * L)
      (by simp only [sb_nat3Enc_length, sb_nat2Enc_length, L]; omega)) ?_
    simp only [tm2Spec_snd_spaceOf, sb_nat2Enc_length, L]; omega

private noncomputable def sbIsZero : TM2Spec natEnc boolBitEnc (fun n => decide (n = 0)) :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 0)) tmNatEq

private lemma sbIsZero_cost (n : ℕ) :
    sbIsZero.timeOf n ≤ 500 * ((natEnc n).length + 1) ∧
    sbIsZero.spaceOf n ≤ 60 * ((natEnc n).length + 1) := by
  set L := (natEnc n).length + 1
  dsimp only [sbIsZero]
  constructor
  · have hp := sb_pair_t (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 0) n le_rfl le_rfl (l := 3 * L)
      (by simp only [natEnc_length_zero, L]; omega)
    refine le_trans (sb_comp_t _ tmNatEq n hp (tmNatEq_timeOf_le (n, 0)) (l := 6 * L)
      (by simp only [pairBitEnc_length, natEnc_length_zero, boolBitEnc, List.length_singleton, L]; omega)) ?_
    simp only [tm2Spec_id_timeOf, tm2Spec_const_timeOf, natEnc_length_zero, L]; omega
  · have hp := sb_pair_s (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 0) n le_rfl le_rfl (l := 3 * L)
      (by simp only [natEnc_length_zero, L]; omega)
    refine le_trans (sb_comp_s _ tmNatEq n hp (tmNatEq_spaceOf_le (n, 0)) (l := 6 * L)
      (by simp only [pairBitEnc_length, natEnc_length_zero, boolBitEnc, List.length_singleton, L]; omega)) ?_
    simp only [tm2Spec_id_spaceOf, tm2Spec_const_spaceOf, natEnc_length_zero, L]; omega

private noncomputable def tmSchoolbookStep :
    TM2Spec nat3Enc (sumBitEnc nat3Enc natEnc) schoolbookStepFn :=
  let mTestZero := TM2Spec.comp sbProj3 sbIsZero
  let mDone := TM2Spec.comp sbProj1 (tmInr nat3Enc natEnc)
  let mOdd := TM2Spec.comp sbProj3 tmNatMod2
  let mAdd := TM2Spec.comp (TM2Spec.pair sbProj1 sbProj2) tmNatAdd
  let mNewAcc := TM2Spec.cond mOdd mAdd sbProj1
  let mNewA := TM2Spec.comp sbProj2 tmNatShiftL1
  let mNewB := TM2Spec.comp sbProj3 tmNatShiftR1
  let mNext := TM2Spec.comp (TM2Spec.pair mNewAcc (TM2Spec.pair mNewA mNewB)) (tmInl nat3Enc natEnc)
  let mRaw := TM2Spec.cond mTestZero mDone mNext
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmSchoolbookStep_cost (x : ℕ × (ℕ × ℕ)) :
    let L := (natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
    tmSchoolbookStep.timeOf x ≤ 100000 * L ∧
    tmSchoolbookStep.spaceOf x ≤ 1500 * L := by
  intro L
  have hp := sbProj_cost x
  dsimp only at hp
  change sbProj1.timeOf x ≤ 25 * L ∧ sbProj1.spaceOf x ≤ 15 * L ∧
    sbProj2.timeOf x ≤ 260 * L ∧ sbProj2.spaceOf x ≤ 50 * L ∧
    sbProj3.timeOf x ≤ 260 * L ∧ sbProj3.spaceOf x ≤ 50 * L at hp
  have haddL : (natEnc (x.1 + x.2.1)).length ≤ L := by
    have := natEnc_length_add_le x.1 x.2.1; dsimp only [L]; omega
  have haccL : (natEnc (if decide (x.2.2 % 2 = 1) then x.1 + x.2.1 else x.1)).length ≤ L := by
    split_ifs <;> dsimp only [L] at haddL ⊢ <;> omega
  have h2aL : (natEnc (2 * x.2.1)).length ≤ L := by
    have := natEnc_length_two_mul_le x.2.1; dsimp only [L]; omega
  have hb2L : (natEnc (x.2.2 / 2)).length ≤ L := by
    have := natEnc_length_div_le x.2.2 2; dsimp only [L]; omega
  have hInL : (nat3Enc x).length ≤ 6 * L := by simp only [sb_nat3Enc_length, L]; omega
  have hNextL : (nat3Enc (if decide (x.2.2 % 2 = 1) then x.1 + x.2.1 else x.1, (2 * x.2.1, x.2.2 / 2))).length ≤ 9 * L := by
    simp only [sb_nat3Enc_length]; dsimp only [L] at haccL h2aL hb2L ⊢; omega
  have hOutL : (sumBitEnc nat3Enc natEnc (if decide (x.2.2 = 0) then .inr x.1
      else .inl (if decide (x.2.2 % 2 = 1) then x.1 + x.2.1 else x.1, (2 * x.2.1, x.2.2 / 2)))).length ≤ 10 * L := by
    by_cases hb : x.2.2 = 0
    · simp only [hb, decide_true, ↓reduceIte, sumBitEnc, List.length_cons, L]; omega
    · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte, sumBitEnc, List.length_cons]
      dsimp only [L] at hNextL ⊢; omega
  dsimp only [tmSchoolbookStep, TM2Spec.weaken]
  constructor
  · have hTestZ := sb_comp_t sbProj3 sbIsZero x hp.2.2.2.2.1 (t₂ := 500 * L)
      (le_trans (sbIsZero_cost x.2.2).1 (by dsimp only [L]; omega))
      (l := 10 * L) (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L] at hInL ⊢; omega)
    have hDone := sb_comp_t sbProj1 (tmInr nat3Enc natEnc) x hp.1 (tmInr_timeOf_le nat3Enc natEnc x.1)
      (l := 10 * L) (by simp only [sumBitEnc, List.length_cons, L] at hInL ⊢; omega)
    have hOdd := sb_comp_t sbProj3 tmNatMod2 x hp.2.2.2.2.1 (tmNatMod2_timeOf_le x.2.2)
      (l := 10 * L) (by simp only [boolBitEnc, List.length_singleton, L] at hInL ⊢; omega)
    have hPair12 := sb_pair_t sbProj1 sbProj2 x hp.1 hp.2.2.1
      (l := 10 * L) (by dsimp only [L] at hInL ⊢; omega)
    have hAdd := sb_comp_t _ tmNatAdd x hPair12 (tmNatAdd_timeOf_le (x.1, x.2.1))
      (l := 12 * L) (by simp only [sb_nat2Enc_length, L] at hInL haddL ⊢; omega)
    have hNewAcc := sb_cond_t (TM2Spec.comp sbProj3 tmNatMod2)
      (TM2Spec.comp (TM2Spec.pair sbProj1 sbProj2) tmNatAdd) sbProj1 x hOdd (t1 := 2500 * L)
      (by split_ifs <;> dsimp only [L] at hAdd hp ⊢ <;> omega)
      (l := 8 * L) (by dsimp only [L] at hInL haccL ⊢; omega)
    have hNewA := sb_comp_t sbProj2 tmNatShiftL1 x hp.2.2.1 (tmNatShiftL1_timeOf_le x.2.1)
      (l := 10 * L) (by dsimp only [L] at hInL h2aL ⊢; omega)
    have hNewB := sb_comp_t sbProj3 tmNatShiftR1 x hp.2.2.2.2.1 (tmNatShiftR1_timeOf_le x.2.2)
      (l := 10 * L) (by dsimp only [L] at hInL hb2L ⊢; omega)
    have hPairAB := sb_pair_t _ _ x hNewA hNewB
      (l := 10 * L) (by dsimp only [L] at hInL h2aL hb2L ⊢; omega)
    have hPairAll := sb_pair_t _ _ x hNewAcc hPairAB
      (l := 14 * L) (by simp only [sb_nat2Enc_length]; dsimp only [L] at hInL haccL h2aL hb2L ⊢; omega)
    have hNext := sb_comp_t _ (tmInl nat3Enc natEnc) x hPairAll (tmInl_timeOf_le nat3Enc natEnc _)
      (l := 26 * L) (by simp only [sumBitEnc, List.length_cons]; dsimp only [L] at hInL hNextL ⊢; omega)
    dsimp only at hNext
    refine le_trans (sb_cond_t _ _ _ x hTestZ (t1 := 45000 * L)
      (by split_ifs; exact le_trans hDone (by dsimp only [L]; omega); exact le_trans hNext (by dsimp only [L] at hNextL ⊢; omega))
      (l := 17 * L) (by dsimp only [L] at hInL hOutL ⊢; omega)) ?_
    dsimp only [L] at hTestZ ⊢; omega
  · have hTestZ := sb_comp_s sbProj3 sbIsZero x hp.2.2.2.2.2 (s₂ := 60 * L)
      (le_trans (sbIsZero_cost x.2.2).2 (by dsimp only [L]; omega))
      (l := 10 * L) (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L] at hInL ⊢; omega)
    have hDone := sb_comp_s sbProj1 (tmInr nat3Enc natEnc) x hp.2.1 (tmInr_spaceOf_le nat3Enc natEnc x.1)
      (l := 10 * L) (by simp only [sumBitEnc, List.length_cons, L] at hInL ⊢; omega)
    have hOdd := sb_comp_s sbProj3 tmNatMod2 x hp.2.2.2.2.2 (tmNatMod2_spaceOf_le x.2.2)
      (l := 10 * L) (by simp only [boolBitEnc, List.length_singleton, L] at hInL ⊢; omega)
    have hPair12 := sb_pair_s sbProj1 sbProj2 x hp.2.1 hp.2.2.2.1
      (l := 10 * L) (by dsimp only [L] at hInL ⊢; omega)
    have hAdd := sb_comp_s _ tmNatAdd x hPair12 (tmNatAdd_spaceOf_le (x.1, x.2.1))
      (l := 12 * L) (by simp only [sb_nat2Enc_length, L] at hInL haddL ⊢; omega)
    have hNewAcc := sb_cond_s (TM2Spec.comp sbProj3 tmNatMod2)
      (TM2Spec.comp (TM2Spec.pair sbProj1 sbProj2) tmNatAdd) sbProj1 x hOdd (s1 := 200 * L)
      (by split_ifs <;> dsimp only [L] at hAdd hp ⊢ <;> omega)
      (l := 8 * L) (by dsimp only [L] at hInL haccL ⊢; omega)
    have hNewA := sb_comp_s sbProj2 tmNatShiftL1 x hp.2.2.2.1 (tmNatShiftL1_spaceOf_le x.2.1)
      (l := 10 * L) (by dsimp only [L] at hInL h2aL ⊢; omega)
    have hNewB := sb_comp_s sbProj3 tmNatShiftR1 x hp.2.2.2.2.2 (tmNatShiftR1_spaceOf_le x.2.2)
      (l := 10 * L) (by dsimp only [L] at hInL hb2L ⊢; omega)
    have hPairAB := sb_pair_s _ _ x hNewA hNewB
      (l := 10 * L) (by dsimp only [L] at hInL h2aL hb2L ⊢; omega)
    have hPairAll := sb_pair_s _ _ x hNewAcc hPairAB
      (l := 14 * L) (by simp only [sb_nat2Enc_length]; dsimp only [L] at hInL haccL h2aL hb2L ⊢; omega)
    have hNext := sb_comp_s _ (tmInl nat3Enc natEnc) x hPairAll (tmInl_spaceOf_le nat3Enc natEnc _)
      (l := 26 * L) (by simp only [sumBitEnc, List.length_cons]; dsimp only [L] at hInL hNextL ⊢; omega)
    refine le_trans (sb_cond_s _ _ _ x hTestZ (s1 := 1200 * L)
      (by split_ifs; exact le_trans hDone (by dsimp only [L]; omega); exact le_trans hNext (by dsimp only [L] at hNextL ⊢; omega))
      (l := 17 * L) (by dsimp only [L] at hInL hOutL ⊢; omega)) ?_
    dsimp only [L] at hTestZ ⊢; omega

private noncomputable def tmSchoolbookLoop :
    TM2Spec nat3Enc natEnc (fun x => schoolbookLoopFn x.1 x.2.1 x.2.2) :=
  let W : ℕ × (ℕ × ℕ) → ℕ := fun x =>
    2 * ((natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length) + 2
  tmLoopBounded (fun x => schoolbookLoopFn x.1 x.2.1 x.2.2) tmSchoolbookStep
    (fun x => ((natEnc x.2.2).length + 1) * (210000 * W x))
    (fun x => 1600 * W x)
    (fun x0 => by
      set W0 := W x0
      let B0 := (natEnc x0.1).length + (natEnc x0.2.1).length + (natEnc x0.2.2).length
      let I : ℕ × (ℕ × ℕ) → Prop := fun y =>
        y.2.1 * y.2.2 + y.1 = x0.2.1 * x0.2.2 + x0.1 ∧
        (natEnc y.2.1).length + (natEnc y.2.2).length ≤ B0
      let Φ : ℕ × (ℕ × ℕ) → ℕ := fun y => (natEnc y.2.2).length
      refine loopTrace_of_measure I Φ (fun y => schoolbookLoopFn y.1 y.2.1 y.2.2)
        (210000 * W0) (1600 * W0)
        (fun y hy => by
          rcases hy with ⟨hinv, hlenAB⟩
          have hy1_le : y.1 ≤ x0.2.1 * x0.2.2 + x0.1 := by omega
          have hfinL : (natEnc (x0.2.1 * x0.2.2 + x0.1)).length ≤ B0 + 1 := by
            have h1 := natEnc_length_add_le (x0.2.1 * x0.2.2) x0.1
            have h2 := natEnc_length_mul_le x0.2.1 x0.2.2
            dsimp only [B0]; omega
          have hy1L : (natEnc y.1).length ≤ B0 + 1 :=
            le_trans (natEnc_length_mono hy1_le) hfinL
          have hyL : (natEnc y.1).length + (natEnc y.2.1).length + (natEnc y.2.2).length + 1 ≤ W0 := by
            dsimp only [W0, W, B0] at hlenAB hy1L ⊢; omega
          have hW1 : 1 ≤ W0 := by dsimp only [W0, W]; omega
          have hst := tmSchoolbookStep_cost y
          dsimp only at hst
          have hInL : (nat3Enc y).length ≤ 6 * W0 := by
            simp only [sb_nat3Enc_length]; omega
          have hOutL : (match schoolbookStepFn y with
              | .inl y' => (nat3Enc y').length | .inr b => (natEnc b).length) ≤ 10 * W0 := by
            dsimp only [schoolbookStepFn]
            by_cases hb : y.2.2 = 0
            · simp only [hb, decide_true, ↓reduceIte]; omega
            · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte]
              change (nat3Enc _).length ≤ 10 * W0
              rw [sb_nat3Enc_length]
              have h1 := natEnc_length_add_le y.1 y.2.1
              have h2 := natEnc_length_two_mul_le y.2.1
              have h3 := natEnc_length_div_le y.2.2 2
              have h1' : (natEnc (y.1 + y.2.1)).length ≤ W0 := by omega
              have h2' : (natEnc (2 * y.2.1)).length ≤ W0 := by omega
              have h3' : (natEnc (y.2.2 / 2)).length ≤ W0 := by omega
              by_cases hodd : y.2.2 % 2 = 1
              · simp only [hodd, decide_true, ↓reduceIte]; omega
              · simp only [hodd, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
          refine ⟨?_, ?_, ?_⟩
          · cases hs : schoolbookStepFn y <;> rw [hs] at hOutL <;> dsimp only at hOutL ⊢ <;> omega
          · cases hs : schoolbookStepFn y <;> rw [hs] at hOutL <;> dsimp only at hOutL ⊢ <;> omega
          · dsimp only [schoolbookStepFn]
            by_cases hb : y.2.2 = 0
            · simp only [hb, decide_true, ↓reduceIte]
              rw [schoolbookLoopFn]; simp
            · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte]
              have hdiv_lt : (natEnc (y.2.2 / 2)).length < (natEnc y.2.2).length := by
                have hlen := congrArg List.length (natEnc_cons_div_mod hb)
                simp only [List.length_cons] at hlen; omega
              have h2a_le : (natEnc (2 * y.2.1)).length ≤ (natEnc y.2.1).length + 1 :=
                natEnc_length_two_mul_le y.2.1
              have hstep_inv : 2 * y.2.1 * (y.2.2 / 2) +
                  (if decide (y.2.2 % 2 = 1) then y.1 + y.2.1 else y.1) = y.2.1 * y.2.2 + y.1 := by
                rcases Nat.mod_two_eq_zero_or_one y.2.2 with h0 | h1
                · simp only [h0, zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte]
                  have hb2 : y.2.2 = 2 * (y.2.2 / 2) := by omega
                  calc 2 * y.2.1 * (y.2.2 / 2) + y.1 = y.2.1 * (2 * (y.2.2 / 2)) + y.1 := by ring
                    _ = y.2.1 * y.2.2 + y.1 := by rw [← hb2]
                · simp only [h1, decide_true, ↓reduceIte]
                  have hb2 : y.2.2 = 2 * (y.2.2 / 2) + 1 := by omega
                  calc 2 * y.2.1 * (y.2.2 / 2) + (y.1 + y.2.1) = y.2.1 * (2 * (y.2.2 / 2) + 1) + y.1 := by ring
                    _ = y.2.1 * y.2.2 + y.1 := by rw [← hb2]
              refine ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, ?_, hdiv_lt⟩
              rw [schoolbookLoopFn_eq, schoolbookLoopFn_eq, hstep_inv])
        x0 ⟨rfl, by dsimp only [B0]; omega⟩)

/-- Self-contained schoolbook binary multiplier `TM2Spec nat2Enc natEnc (fun p => p.1 * p.2)`
running in `O((|a| + |b| + 1)^2)` time and `O(|a| + |b| + 1)` space. -/
noncomputable def tmSchoolbookMulSpec :
    TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2) :=
  let mRaw := TM2Spec.comp
    (TM2Spec.pair (TM2Spec.const nat2Enc natEnc 0) (TM2Spec.id nat2Enc))
    tmSchoolbookLoop
  mRaw.weaken (fun p => by simp [schoolbookLoopFn_eq]) mRaw.timeOf mRaw.spaceOf
    (fun _ => le_rfl) (fun _ => le_rfl)

theorem tmSchoolbookMulSpec_timeOf_le (p : ℕ × ℕ) :
    tmSchoolbookMulSpec.timeOf p ≤ 10 ^ 6 * ((natEnc p.1).length + (natEnc p.2).length + 1) ^ 2 := by
  set L := (natEnc p.1).length + (natEnc p.2).length + 1
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hLsq : L ≤ L ^ 2 := by nlinarith only [hL1]
  have hmulL : (natEnc (p.1 * p.2)).length ≤ L := by
    have := natEnc_length_mul_le p.1 p.2; dsimp only [L]; omega
  have hInL : (nat2Enc p).length ≤ 3 * L := by simp only [sb_nat2Enc_length, L]; omega
  have hInitL : (nat3Enc (0, p)).length ≤ 4 * L := by
    simp only [sb_nat3Enc_length, natEnc_length_zero, L]; omega
  dsimp only [tmSchoolbookMulSpec, TM2Spec.weaken]
  have hp := sb_pair_t (TM2Spec.const nat2Enc natEnc 0) (TM2Spec.id nat2Enc) p le_rfl le_rfl
    (l := 7 * L) (by simp only [natEnc_length_zero, L] at hInL ⊢; omega)
  have hp' : (TM2Spec.pair (TM2Spec.const nat2Enc natEnc 0) (TM2Spec.id nat2Enc)).timeOf p ≤ 300 * L := by
    simp only [tm2Spec_const_timeOf, tm2Spec_id_timeOf] at hp; dsimp only [L] at hInL hp ⊢; omega
  have hLoop : tmSchoolbookLoop.timeOf (0, p) ≤ 450000 * L ^ 2 := by
    dsimp only [tmSchoolbookLoop]
    rw [tmLoopBounded_timeOf]
    simp only [natEnc_length_zero, zero_add, schoolbookLoopFn_eq, add_zero]
    have hW : 2 * ((natEnc p.1).length + (natEnc p.2).length) + 2 ≤ 2 * L := by dsimp only [L]; omega
    have hb : (natEnc p.2).length + 1 ≤ L := by dsimp only [L]; omega
    have hmul : ((natEnc p.2).length + 1) * (210000 * (2 * ((natEnc p.1).length + (natEnc p.2).length) + 2)) ≤
        420000 * L ^ 2 := by
      have h1 := Nat.mul_le_mul hb (Nat.mul_le_mul_left 210000 hW)
      have h2 : L * (210000 * (2 * L)) = 420000 * L ^ 2 := by ring
      omega
    linarith only [hmul, hInitL, hmulL, hL1, hLsq]
  refine le_trans (sb_comp_t _ tmSchoolbookLoop p hp' hLoop (l := 9 * L)
    (by simp only [schoolbookLoopFn_eq, add_zero]; dsimp only [L] at hInL hInitL hmulL ⊢; omega)) ?_
  linarith only [hL1, hLsq]

theorem tmSchoolbookMulSpec_spaceOf_le (p : ℕ × ℕ) :
    tmSchoolbookMulSpec.spaceOf p ≤ 5000 * ((natEnc p.1).length + (natEnc p.2).length + 1) := by
  set L := (natEnc p.1).length + (natEnc p.2).length + 1
  have hmulL : (natEnc (p.1 * p.2)).length ≤ L := by
    have := natEnc_length_mul_le p.1 p.2; dsimp only [L]; omega
  have hInL : (nat2Enc p).length ≤ 3 * L := by simp only [sb_nat2Enc_length, L]; omega
  have hInitL : (nat3Enc (0, p)).length ≤ 4 * L := by
    simp only [sb_nat3Enc_length, natEnc_length_zero, L]; omega
  dsimp only [tmSchoolbookMulSpec, TM2Spec.weaken]
  have hp := sb_pair_s (TM2Spec.const nat2Enc natEnc 0) (TM2Spec.id nat2Enc) p le_rfl le_rfl
    (l := 7 * L) (by simp only [natEnc_length_zero, L] at hInL ⊢; omega)
  have hp' : (TM2Spec.pair (TM2Spec.const nat2Enc natEnc 0) (TM2Spec.id nat2Enc)).spaceOf p ≤ 60 * L := by
    simp only [tm2Spec_const_spaceOf, tm2Spec_id_spaceOf, natEnc_length_zero] at hp
    dsimp only [L] at hInL hp ⊢; omega
  have hLoop : tmSchoolbookLoop.spaceOf (0, p) ≤ 3500 * L := by
    dsimp only [tmSchoolbookLoop]
    rw [tmLoopBounded_spaceOf]
    simp only [natEnc_length_zero, zero_add, schoolbookLoopFn_eq, add_zero]
    dsimp only [L] at hInitL hmulL ⊢; omega
  refine le_trans (sb_comp_s _ tmSchoolbookLoop p hp' hLoop (l := 9 * L)
    (by simp only [schoolbookLoopFn_eq, add_zero]; dsimp only [L] at hInL hInitL hmulL ⊢; omega)) ?_
  omega

/-! ## Section 3: Linear-Time Adapter `pairEnc → nat2Enc` & `schoolbookMulTM2` -/

private inductive UnprodK | kIn | kA | kB | kOut deriving DecidableEq
private instance : Fintype UnprodK where
  elems := {.kIn, .kA, .kB, .kOut}
  complete x := by cases x <;> simp

@[reducible] private def unprodΓ : UnprodK → Type
  | .kIn => Bool ⊕ Bool
  | .kA => Bool
  | .kB => Bool
  | .kOut => Bool

private abbrev Unprodσ := Option (Bool ⊕ Bool) × Option Bool

private def unprodSlBool : Slot Unprodσ Bool where
  get v := v.2
  set v o := (v.1, o)
  get_set _ _ := rfl
  set_set _ _ _ := rfl

private lemma unprod_storeWorkSpace (st : Store unprodΓ Unprodσ) :
    storeWorkSpace UnprodK.kIn UnprodK.kOut st =
      (st.stk UnprodK.kA).length + (st.stk UnprodK.kB).length := by
  have hfilt : (Finset.univ.filter (fun k : UnprodK => k ≠ UnprodK.kIn ∧ k ≠ UnprodK.kOut)) =
      {.kA, .kB} := by
    ext k; cases k <;> simp
  unfold storeWorkSpace
  rw [hfilt, Finset.sum_insert (by decide), Finset.sum_singleton]

private def unprodSplitStep : Action unprodΓ Unprodσ :=
  .branch (fun v => match v.1 with | some (.inl _) => true | _ => false)
    (.push .kA (fun v => match v.1 with | some (.inl b) => b | _ => false)
      (.pop .kIn (fun v o => (o, v.2)) .done))
    (.push .kB (fun v => match v.1 with | some (.inr b) => b | _ => false)
      (.pop .kIn (fun v o => (o, v.2)) .done))

private lemma unprodSplitStep_noPush : unprodSplitStep.noPush .kIn :=
  ⟨⟨by decide, trivial⟩, ⟨by decide, trivial⟩⟩

private lemma unprodSplitStep_noPop : unprodSplitStep.noPop .kOut :=
  ⟨⟨by decide, trivial⟩, ⟨by decide, trivial⟩⟩

private lemma unprodSplitLoop_spec (body : Unit → Prog Unit unprodΓ Unprodσ) (B : ℕ) :
    ∀ (xs : List (Bool ⊕ Bool)) (aAcc bAcc : List Bool) (held : Option (Bool ⊕ Bool)),
      (match held with | none => xs = [] | some _ => True) →
      xs.length + (if held.isSome then 1 else 0) + aAcc.length + bAcc.length ≤ B →
      RunsWithin UnprodK.kIn UnprodK.kOut body
        (.loop (fun v => v.1.isSome) (.act unprodSplitStep))
        ⟨(held, none), fun k => match k with | .kIn => xs | .kA => aAcc | .kB => bAcc | .kOut => []⟩
        (2 * (xs.length + if held.isSome then 1 else 0) + 1) 0 B
        ⟨(none, none), fun k => match k with
          | .kIn => []
          | .kA => ((match held with | some x => x :: xs | none => xs).filterMap
              (fun z : Bool ⊕ Bool => match z with | Sum.inl b => some b | Sum.inr _ => none)).reverse ++ aAcc
          | .kB => ((match held with | some x => x :: xs | none => xs).filterMap
              (fun z : Bool ⊕ Bool => match z with | Sum.inl _ => none | Sum.inr b => some b)).reverse ++ bAcc
          | .kOut => []⟩ := by
  intro xs
  induction xs with
  | nil =>
    intro aAcc bAcc held _ hB
    cases held with
    | none =>
      exact (RunsWithin.loop_false rfl).mono (by simp) le_rfl
        (by rw [unprod_storeWorkSpace]; simp at hB ⊢; omega)
    | some z =>
      cases z with
      | inl b =>
        let stIn : Store unprodΓ Unprodσ :=
          ⟨(some (.inl b), none), fun k => match k with | .kIn => [] | .kA => aAcc | .kB => bAcc | .kOut => []⟩
        let stOut : Store unprodΓ Unprodσ :=
          ⟨(none, none), fun k => match k with | .kIn => [] | .kA => b :: aAcc | .kB => bAcc | .kOut => []⟩
        have hrun : unprodSplitStep.run stIn = stOut := by
          dsimp only [unprodSplitStep, Action.run, stIn]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [Function.update]
        have r1 : RunsWithin UnprodK.kIn UnprodK.kOut body (.act unprodSplitStep) stIn 1 0 B stOut := by
          rw [← hrun]; exact RunsWithin.act_le _ stIn
            (by rw [unprod_storeWorkSpace]; simp [stIn] at hB ⊢; omega)
            (by rw [hrun, unprod_storeWorkSpace]; simp [stOut] at hB ⊢; omega)
        have r2 : RunsWithin UnprodK.kIn UnprodK.kOut body (.loop (fun v => v.1.isSome) (.act unprodSplitStep))
            stOut 1 0 B stOut :=
          (RunsWithin.loop_false rfl).mono le_rfl le_rfl (by rw [unprod_storeWorkSpace]; simp [stOut] at hB ⊢; omega)
        simpa [stIn, stOut] using (RunsWithin.loop_true (f := fun v => v.1.isSome) rfl r1 r2).mono
          (by simp) (by simp) (by simp)
      | inr b =>
        let stIn : Store unprodΓ Unprodσ :=
          ⟨(some (.inr b), none), fun k => match k with | .kIn => [] | .kA => aAcc | .kB => bAcc | .kOut => []⟩
        let stOut : Store unprodΓ Unprodσ :=
          ⟨(none, none), fun k => match k with | .kIn => [] | .kA => aAcc | .kB => b :: bAcc | .kOut => []⟩
        have hrun : unprodSplitStep.run stIn = stOut := by
          dsimp only [unprodSplitStep, Action.run, stIn]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [Function.update]
        have r1 : RunsWithin UnprodK.kIn UnprodK.kOut body (.act unprodSplitStep) stIn 1 0 B stOut := by
          rw [← hrun]; exact RunsWithin.act_le _ stIn
            (by rw [unprod_storeWorkSpace]; simp [stIn] at hB ⊢; omega)
            (by rw [hrun, unprod_storeWorkSpace]; simp [stOut] at hB ⊢; omega)
        have r2 : RunsWithin UnprodK.kIn UnprodK.kOut body (.loop (fun v => v.1.isSome) (.act unprodSplitStep))
            stOut 1 0 B stOut :=
          (RunsWithin.loop_false rfl).mono le_rfl le_rfl (by rw [unprod_storeWorkSpace]; simp [stOut] at hB ⊢; omega)
        simpa [stIn, stOut] using (RunsWithin.loop_true (f := fun v => v.1.isSome) rfl r1 r2).mono
          (by simp) (by simp) (by simp)
  | cons y ys ih =>
    intro aAcc bAcc held hne hB
    cases held with
    | none => cases hne
    | some z =>
      cases z with
      | inl b =>
        let stIn : Store unprodΓ Unprodσ :=
          ⟨(some (.inl b), none), fun k => match k with | .kIn => y :: ys | .kA => aAcc | .kB => bAcc | .kOut => []⟩
        let stNext : Store unprodΓ Unprodσ :=
          ⟨(some y, none), fun k => match k with | .kIn => ys | .kA => b :: aAcc | .kB => bAcc | .kOut => []⟩
        have hrun : unprodSplitStep.run stIn = stNext := by
          dsimp only [unprodSplitStep, Action.run, stIn]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [Function.update]
        have r1 : RunsWithin UnprodK.kIn UnprodK.kOut body (.act unprodSplitStep) stIn 1 0 B stNext := by
          rw [← hrun]; exact RunsWithin.act_le _ stIn
            (by rw [unprod_storeWorkSpace]; simp [stIn] at hB ⊢; omega)
            (by rw [hrun, unprod_storeWorkSpace]; simp [stNext] at hB ⊢; omega)
        have rRest := ih (b :: aAcc) bAcc (some y) trivial (by simp at hB ⊢; omega)
        simpa [stIn, List.filterMap_cons, List.reverse_cons, List.append_assoc] using
          (RunsWithin.loop_true (f := fun v => v.1.isSome) rfl r1 rRest).mono
            (by simp; omega) (by simp) (by simp)
      | inr b =>
        let stIn : Store unprodΓ Unprodσ :=
          ⟨(some (.inr b), none), fun k => match k with | .kIn => y :: ys | .kA => aAcc | .kB => bAcc | .kOut => []⟩
        let stNext : Store unprodΓ Unprodσ :=
          ⟨(some y, none), fun k => match k with | .kIn => ys | .kA => aAcc | .kB => b :: bAcc | .kOut => []⟩
        have hrun : unprodSplitStep.run stIn = stNext := by
          dsimp only [unprodSplitStep, Action.run, stIn]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [Function.update]
        have r1 : RunsWithin UnprodK.kIn UnprodK.kOut body (.act unprodSplitStep) stIn 1 0 B stNext := by
          rw [← hrun]; exact RunsWithin.act_le _ stIn
            (by rw [unprod_storeWorkSpace]; simp [stIn] at hB ⊢; omega)
            (by rw [hrun, unprod_storeWorkSpace]; simp [stNext] at hB ⊢; omega)
        have rRest := ih aAcc (b :: bAcc) (some y) trivial (by simp at hB ⊢; omega)
        simpa [stIn, List.filterMap_cons, List.reverse_cons, List.append_assoc] using
          (RunsWithin.loop_true (f := fun v => v.1.isSome) rfl r1 rRest).mono
            (by simp; omega) (by simp) (by simp)

/-- Linear-time adapter `TM2Spec pairEnc nat2Enc _root_.id`. -/
noncomputable def tmProdToPairBit : TM2Spec pairEnc nat2Enc _root_.id := by
  let pushSepAct : Action unprodΓ Unprodσ :=
    .push .kOut (fun _ => false) (.push .kOut (fun _ => true) .done)
  let prog : Prog Unit unprodΓ Unprodσ :=
    .seq (.act (.pop .kIn (fun v o => (o, v.2)) .done))
    (.seq (.loop (fun v => v.1.isSome) (.act unprodSplitStep))
    (.seq (transferMapStackProg UnprodK.kB UnprodK.kOut _root_.id unprodSlBool)
    (.seq (.act pushSepAct)
          (doublePrependProg UnprodK.kA UnprodK.kOut rfl rfl unprodSlBool))))
  refine TM2Spec.of_stackProg (K := UnprodK) (Γ := unprodΓ) (σ := Unprodσ) (P := Unit)
    pairEnc nat2Enc _root_.id .kIn .kOut (none, none) (Equiv.refl (Bool ⊕ Bool)) (Equiv.refl Bool)
    (fun _ => prog) ()
    (fun _ => ⟨trivial, ⟨unprodSplitStep_noPush,
      ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
      ⟨⟨by decide, ⟨by decide, trivial⟩⟩,
       doublePrependProg_noPush _ _ _ (by decide) rfl rfl _⟩⟩⟩⟩)
    (fun _ => ⟨⟨by decide, trivial⟩, ⟨unprodSplitStep_noPop,
      ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
      ⟨trivial,
       doublePrependProg_noPop _ _ _ (by decide) rfl rfl _⟩⟩⟩⟩)
    (fun p => 4 * (natEnc p.1).length + 4 * (natEnc p.2).length + 7)
    0
    (fun p => (natEnc p.1).length + (natEnc p.2).length)
    (fun p => ?_)
  set la := natEnc p.1; set lb := natEnc p.2
  set lin : List (Bool ⊕ Bool) := la.map Sum.inl ++ lb.map Sum.inr
  have hlin_eq : pairEnc p = lin := rfl
  have hlin_len : lin.length = la.length + lb.length := by simp [lin]
  have hfiltA : lin.filterMap (fun z : Bool ⊕ Bool => match z with | Sum.inl b => some b | Sum.inr _ => none) = la := by
    dsimp only [lin]
    rw [List.filterMap_append, List.filterMap_map, List.filterMap_map]
    have h1 : la.filterMap (fun x => some x) = la := by induction la <;> simp [*]
    have h2 : lb.filterMap (fun _ => (none : Option Bool)) = [] := by induction lb <;> simp [*]
    simp [h1, h2]
  have hfiltB : lin.filterMap (fun z : Bool ⊕ Bool => match z with | Sum.inl _ => none | Sum.inr b => some b) = lb := by
    dsimp only [lin]
    rw [List.filterMap_append, List.filterMap_map, List.filterMap_map]
    have h1 : la.filterMap (fun _ => (none : Option Bool)) = [] := by induction la <;> simp [*]
    have h2 : lb.filterMap (fun x => some x) = lb := by induction lb <;> simp [*]
    simp [h1, h2]
  let s0 : Store unprodΓ Unprodσ :=
    ⟨(none, none), fun k => match k with | .kIn => lin | _ => []⟩
  let s1 : Store unprodΓ Unprodσ :=
    ⟨(lin.head?, none), fun k => match k with | .kIn => lin.tail | _ => []⟩
  let s2 : Store unprodΓ Unprodσ :=
    ⟨(none, none), fun k => match k with | .kA => la.reverse | .kB => lb.reverse | _ => []⟩
  let s3 : Store unprodΓ Unprodσ :=
    ⟨(none, none), fun k => match k with | .kA => la.reverse | .kOut => lb | _ => []⟩
  let s4 : Store unprodΓ Unprodσ :=
    ⟨(none, none), fun k => match k with | .kA => la.reverse | .kOut => [true, false] ++ lb | _ => []⟩
  let s5 : Store unprodΓ Unprodσ :=
    ⟨(none, none), fun k => match k with | .kOut => doubleBits la ++ [true, false] ++ lb | _ => []⟩
  have hs0 : initStore UnprodK.kIn ((none, none) : Unprodσ) ((pairEnc p).map (Equiv.refl (Bool ⊕ Bool))) = s0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [hlin_eq]
  have hs5 : s5 = haltStore UnprodK.kOut ((none, none) : Unprodσ) ((nat2Enc p).map (Equiv.refl Bool)) := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [nat2Enc, pairBitEnc, la, lb]
  have r0 : RunsWithin UnprodK.kIn UnprodK.kOut (fun _ => prog)
      (.act (.pop .kIn (fun v o => (o, v.2)) .done)) s0 1 0 (la.length + lb.length) s1 := by
    have hrun : (Action.pop (Γ := unprodΓ) (σ := Unprodσ) .kIn (fun v o => (o, v.2)) .done).run s0 = s1 := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [s0, Function.update]
    rw [← hrun]; exact RunsWithin.act_le _ s0
      (by rw [unprod_storeWorkSpace]; simp [s0])
      (by rw [hrun, unprod_storeWorkSpace]; simp [s1])
  have r1 : RunsWithin UnprodK.kIn UnprodK.kOut (fun _ => prog)
      (.loop (fun v => v.1.isSome) (.act unprodSplitStep))
      s1 (2 * (la.length + lb.length) + 1) 0 (la.length + lb.length) s2 := by
    cases hlin_c : lin with
    | nil =>
      have hra := unprodSplitLoop_spec (fun _ => prog) (la.length + lb.length) [] [] [] none rfl (by simp)
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.length_nil, add_zero,
        List.filterMap_nil, List.reverse_nil, List.nil_append] at hra
      have hs1' : s1 = ⟨(none, none), fun k => match k with | .kIn => [] | .kA => [] | .kB => [] | .kOut => []⟩ := by
        refine (Store.mk.injEq ..).mpr ⟨by simp [hlin_c], ?_⟩
        funext k; cases k <;> simp [hlin_c]
      have hs2' : s2 = ⟨(none, none), fun k => match k with | .kIn => [] | .kA => [] | .kB => [] | .kOut => []⟩ := by
        rw [hlin_c] at hfiltA hfiltB
        have hla : la = [] := by simpa using hfiltA.symm
        have hlb : lb = [] := by simpa using hfiltB.symm
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [hla, hlb]
      rw [hs1', hs2']
      exact hra.mono (by omega) le_rfl le_rfl
    | cons x xs =>
      have hlen_xs : xs.length + 1 = la.length + lb.length := by
        rw [← hlin_len, hlin_c]; simp
      have hra := unprodSplitLoop_spec (fun _ => prog) (la.length + lb.length) xs [] [] (some x) trivial
        (by simp; omega)
      dsimp only at hra
      rw [← hlin_c, hfiltA, hfiltB] at hra
      have hs1' : s1 = ⟨(some x, none), fun k => match k with | .kIn => xs | .kA => [] | .kB => [] | .kOut => []⟩ := by
        refine (Store.mk.injEq ..).mpr ⟨by simp [hlin_c], ?_⟩
        funext k; cases k <;> simp [hlin_c]
      have hs2' : s2 = ⟨(none, none), fun k => match k with
          | .kIn => [] | .kA => la.reverse ++ [] | .kB => lb.reverse ++ [] | .kOut => []⟩ := by
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp
      rw [hs1', hs2']
      exact hra.mono (by simp; omega) le_rfl le_rfl
  have r2 : RunsWithin UnprodK.kIn UnprodK.kOut (fun _ => prog)
      (transferMapStackProg UnprodK.kB UnprodK.kOut _root_.id unprodSlBool)
      s2 (2 * lb.length + 2) 0 (la.length + lb.length) s3 := by
    have hr := transferMapStackProg_spec (k₀ := UnprodK.kIn) (k₁ := UnprodK.kOut) (body := fun _ => prog)
      UnprodK.kB UnprodK.kOut (by decide) _root_.id unprodSlBool s2
    have hws2 : storeWorkSpace UnprodK.kIn UnprodK.kOut s2 = la.length + lb.length := by
      rw [unprod_storeWorkSpace]; simp [s2]
    have hlen2 : (s2.stk UnprodK.kB).length = lb.length := by simp [s2]
    simp only [or_true, ↓reduceIte, add_zero, hws2, hlen2] at hr
    refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s2, Function.update]
  have r3 : RunsWithin UnprodK.kIn UnprodK.kOut (fun _ => prog)
      (.act pushSepAct) s3 1 0 (la.length + lb.length) s4 := by
    have hrun : pushSepAct.run s3 = s4 := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [s3, Function.update]
    rw [← hrun]; exact RunsWithin.act_le _ s3
      (by rw [unprod_storeWorkSpace]; simp [s3])
      (by rw [hrun, unprod_storeWorkSpace]; simp [s4])
  have r4 : RunsWithin UnprodK.kIn UnprodK.kOut (fun _ => prog)
      (doublePrependProg UnprodK.kA UnprodK.kOut rfl rfl unprodSlBool)
      s4 (2 * la.length + 2) 0 (la.length + lb.length) s5 := by
    have hcastA : (cast (Eq.symm (rfl : unprodΓ UnprodK.kA = Bool))) = _root_.id := funext fun _ => rfl
    have hcastO : (cast (Eq.symm (rfl : unprodΓ UnprodK.kOut = Bool))) = _root_.id := funext fun _ => rfl
    have hr := doublePrependProg_spec (k₀ := UnprodK.kIn) (k₁ := UnprodK.kOut) (body := fun _ => prog)
      UnprodK.kA UnprodK.kOut (by decide) rfl rfl unprodSlBool s4 la (by simp [s4, hcastA])
    have hws4 : storeWorkSpace UnprodK.kIn UnprodK.kOut s4 = la.length := by
      rw [unprod_storeWorkSpace]; simp [s4]
    simp only [or_true, ↓reduceIte, add_zero, hws4] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s4, Function.update, hcastO, List.append_assoc]
  dsimp only [_root_.id]
  rw [hs0, ← hs5]
  exact (r0.seq (r1.seq (r2.seq (r3.seq r4)))).mono (by omega) (by simp) (by simp)

/-- Composed schoolbook multiplier over `pairEnc`, upgraded to `TM2ComputableInTimeSpace`. -/
noncomputable def schoolbookMulTimeSpace :
    TM2ComputableInTimeSpace pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2) :=
  let mComp : TM2Spec pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2) :=
    TM2Spec.comp tmProdToPairBit tmSchoolbookMulSpec
  mComp.toTM2ComputableInTimeSpace
    (fun n => 3 * 10 ^ 6 * (n + 1) ^ 2)
    (fun n => 6000 * (n + 1))
    (fun p => by
      have hprod : (pairEnc p).length = (natEnc p.1).length + (natEnc p.2).length := by
        simp [pairEnc, encodingProd, natEnc]
      set L := (natEnc p.1).length + (natEnc p.2).length + 1
      have hL1 : 1 ≤ L := by dsimp only [L]; omega
      have hLsq : L ≤ L ^ 2 := by nlinarith only [hL1]
      have hmulL : (natEnc (p.1 * p.2)).length ≤ L := by
        have := natEnc_length_mul_le p.1 p.2; dsimp only [L]; omega
      have hcomp := tm2Spec_comp_timeOf tmProdToPairBit tmSchoolbookMulSpec p
      have h1 : tmProdToPairBit.timeOf p = 4 * (natEnc p.1).length + 4 * (natEnc p.2).length + 9 := rfl
      have h2 := tmSchoolbookMulSpec_timeOf_le p
      dsimp only [mComp]
      rw [hcomp, hprod]
      simp only [_root_.id, sb_nat2Enc_length] at h1 h2 ⊢
      have hL_eq : (natEnc p.1).length + (natEnc p.2).length + 1 = L := rfl
      rw [hL_eq]
      dsimp only [L] at h1 h2 hmulL hL1 hLsq ⊢
      omega)
    (fun p => by
      have hprod : (pairEnc p).length = (natEnc p.1).length + (natEnc p.2).length := by
        simp [pairEnc, encodingProd, natEnc]
      set L := (natEnc p.1).length + (natEnc p.2).length + 1
      have hmulL : (natEnc (p.1 * p.2)).length ≤ L := by
        have := natEnc_length_mul_le p.1 p.2; dsimp only [L]; omega
      have hcomp := tm2Spec_comp_spaceOf_le tmProdToPairBit tmSchoolbookMulSpec p
      have h1 : tmProdToPairBit.spaceOf p ≤ 6 * L := by
        change (natEnc p.1).length + (natEnc p.2).length + 0 + 1 +
          (pairEnc p).length + (nat2Enc p).length ≤ _
        rw [hprod, sb_nat2Enc_length]; dsimp only [L]; omega
      have h2 := tmSchoolbookMulSpec_spaceOf_le p
      dsimp only [mComp]
      rw [hprod]
      simp only [_root_.id, sb_nat2Enc_length] at hcomp h1 h2 ⊢
      dsimp only [L] at hcomp h1 h2 hmulL ⊢
      omega)

/-- Explicit quadratic-time schoolbook binary multiplier `FinTM2` (`time n = 3 * 10^6 * (n + 1)^2`). -/
noncomputable def schoolbookMulTM2 :
    TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2) :=
  schoolbookMulTimeSpace.toTM2ComputableInTime

theorem schoolbookMulTM2_time_eq (n : ℕ) :
    schoolbookMulTM2.time n = 3 * 10 ^ 6 * (n + 1) ^ 2 := rfl

theorem schoolbookMulTM2_mulTimeBound_le (k : ℕ) :
    mulTimeBound schoolbookMulTM2 k ≤ 3 * 10 ^ 6 * (k + 1) ^ 2 := by
  unfold mulTimeBound
  refine Finset.sup_le fun m hm => ?_
  have hmk : m ≤ k := by simpa [Finset.mem_range] using hm
  rw [schoolbookMulTM2_time_eq]
  have hsq : (m + 1) ^ 2 ≤ (k + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  exact Nat.mul_le_mul_left _ hsq

/-! ## Section 4: Unconditional Deterministic `FinTM2` AKS Primality Machine -/

/-- Unconditional deterministic `FinTM2` AKS primality test instantiated with `schoolbookMulTM2`. -/
noncomputable def tmAksIsPrimeUncond :
    TM2Spec natEnc boolBitEnc (fun n => decide n.Prime) :=
  tmAksIsPrime schoolbookMulTM2

/-- Explicit polynomial time bound `O(L^29)` for `tmAksIsPrimeUncond`. -/
theorem tmAksIsPrimeUncond_timeOf_le (n : ℕ) :
    tmAksIsPrimeUncond.timeOf n ≤ 3 * 10 ^ 45 * ((natEnc n).length + 1) ^ 29 := by
  set L := (natEnc n).length + 1
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hLsq : 1 ≤ L ^ 2 := one_le_pow₀ hL1
  have hbase := tmAksIsPrime_timeOf_le schoolbookMulTM2 n
  have hmul := schoolbookMulTM2_mulTimeBound_le (2 * L)
  have h2L : (2 * L + 1) ^ 2 ≤ 9 * L ^ 2 := by nlinarith only [hL1]
  have hm1 : mulTimeBound schoolbookMulTM2 (2 * L) + 1 ≤ 3 * 10 ^ 7 * L ^ 2 := by
    nlinarith only [hmul, h2L, hLsq]
  have hprod := Nat.mul_le_mul_left (10 ^ 38 * L ^ 27) hm1
  have hring : 10 ^ 38 * L ^ 27 * (3 * 10 ^ 7 * L ^ 2) = 3 * 10 ^ 45 * L ^ 29 := by ring
  exact le_trans hbase (le_trans hprod (le_of_eq hring))

/-- Explicit polynomial space bound `O(L^27)` for `tmAksIsPrimeUncond`. -/
theorem tmAksIsPrimeUncond_spaceOf_le (n : ℕ) :
    tmAksIsPrimeUncond.spaceOf n ≤
      (10 ^ 38 + 3 * 10 ^ 45 * maxPushCount schoolbookMulTM2.tm) * ((natEnc n).length + 1) ^ 27 := by
  set L := (natEnc n).length + 1
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hbase := tmAksIsPrime_spaceOf_le schoolbookMulTM2 n
  have hmul := schoolbookMulTM2_mulTimeBound_le (2 * L)
  have h2L : (2 * L + 1) ^ 2 ≤ 9 * L ^ 2 := by nlinarith only [hL1]
  have hpow : L ^ 2 ≤ L ^ 27 := Nat.pow_le_pow_right hL1 (by decide)
  have hm : mulTimeBound schoolbookMulTM2 (2 * L) ≤ 3 * 10 ^ 7 * L ^ 27 := by
    have : mulTimeBound schoolbookMulTM2 (2 * L) ≤ 27 * 10 ^ 6 * L ^ 2 := by
      nlinarith only [hmul, h2L]
    have hL27 : 0 ≤ L ^ 27 := Nat.zero_le _
    nlinarith only [this, hpow, hL27]
  have hterm : 10 ^ 38 * mulTimeBound schoolbookMulTM2 (2 * L) * maxPushCount schoolbookMulTM2.tm ≤
      3 * 10 ^ 45 * maxPushCount schoolbookMulTM2.tm * L ^ 27 := by
    have h1 := Nat.mul_le_mul_right (maxPushCount schoolbookMulTM2.tm)
      (Nat.mul_le_mul_left (10 ^ 38) hm)
    have h2 : 10 ^ 38 * (3 * 10 ^ 7 * L ^ 27) * maxPushCount schoolbookMulTM2.tm =
        3 * 10 ^ 45 * maxPushCount schoolbookMulTM2.tm * L ^ 27 := by ring
    linarith only [h1, h2]
  have hring : (10 ^ 38 + 3 * 10 ^ 45 * maxPushCount schoolbookMulTM2.tm) * L ^ 27 =
      10 ^ 38 * L ^ 27 + 3 * 10 ^ 45 * maxPushCount schoolbookMulTM2.tm * L ^ 27 := by ring
  dsimp only [tmAksIsPrimeUncond]
  change (tmAksIsPrime schoolbookMulTM2).spaceOf n ≤
      10 ^ 38 * L ^ 27 + 10 ^ 38 * mulTimeBound schoolbookMulTM2 (2 * L) * maxPushCount schoolbookMulTM2.tm at hbase
  linarith only [hbase, hterm, hring]

/-- Existential polynomial time and space certificate for `tmAksIsPrimeUncond`. -/
theorem tmAksIsPrimeUncond_poly_time_space :
    ∃ C d, ∀ n,
      tmAksIsPrimeUncond.timeOf n ≤ C * ((natEnc n).length + 1) ^ d ∧
      tmAksIsPrimeUncond.spaceOf n ≤ C * ((natEnc n).length + 1) ^ d := by
  refine ⟨10 ^ 38 + 3 * 10 ^ 45 * (maxPushCount schoolbookMulTM2.tm + 1), 29, fun n => ?_⟩
  set L := (natEnc n).length + 1
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hpow : L ^ 27 ≤ L ^ 29 := Nat.pow_le_pow_right hL1 (by decide)
  have ht := tmAksIsPrimeUncond_timeOf_le n
  have hs := tmAksIsPrimeUncond_spaceOf_le n
  have hC1 : 3 * 10 ^ 45 ≤ 10 ^ 38 + 3 * 10 ^ 45 * (maxPushCount schoolbookMulTM2.tm + 1) := by
    nlinarith only [Nat.zero_le (maxPushCount schoolbookMulTM2.tm)]
  have hC2 : 10 ^ 38 + 3 * 10 ^ 45 * maxPushCount schoolbookMulTM2.tm ≤
      10 ^ 38 + 3 * 10 ^ 45 * (maxPushCount schoolbookMulTM2.tm + 1) := by
    nlinarith only [Nat.zero_le (maxPushCount schoolbookMulTM2.tm)]
  exact ⟨le_trans ht (Nat.mul_le_mul_right _ hC1),
    le_trans hs (le_trans (Nat.mul_le_mul_left _ hpow) (Nat.mul_le_mul_right _ hC2))⟩

end PrimeDirichletTM2.TM2.PrimalityTesting
