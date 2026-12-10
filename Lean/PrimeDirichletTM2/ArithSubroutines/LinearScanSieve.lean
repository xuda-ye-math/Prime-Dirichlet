import PrimeDirichletTM2.ArithSubroutines.LinearScanMark
import PrimeDirichletTM2.ArithSubroutines.Alg2Horizon
import PrimeDirichletTM2.NumberTheory.GRHArithmetic

/-!
# Linear-Scan Segmented Sieve for Paper Algorithm 2 (`LinearScanSieve`)

Implements Paper Algorithm 2's base sieve (`tmBaseSieveLinear`), segmented sieve
(`tmSegmentSieveLinear`), and total prime-generation bounds (`Paper/main.tex` lines 221–234, 285–296).
`tmFirstMultPaper` and `tmNextUnmarkedAux` are defined in `Alg2Horizon.lean` in the same namespace.
-/

open Turing Computability StateTransition PrimeDirichletTM2.Model PrimeDirichletTM2.TM2
open PrimeDirichletTM2.TM2.StackProg PrimeDirichletTM2.TM2.TapeSubroutines
open PrimeDirichletTM2.NumberTheory

namespace PrimeDirichletTM2.TM2.ArithSubroutines

/-! ## Section 1: Compact Combinator Helpers -/

private lemma lss_nat2_len (p : ℕ × ℕ) :
    (nat2Enc p).length = 2 * (natEnc p.1).length + 2 + (natEnc p.2).length := pairBitEnc_length natEnc natEnc p

private lemma lss_nat4_len (p : (ℕ × ℕ) × (ℕ × ℕ)) :
    (nat4Enc p).length = 4 * (natEnc p.1.1).length + 2 * (natEnc p.1.2).length + 2 * (natEnc p.2.1).length + (natEnc p.2.2).length + 8 := by
  simp only [nat4Enc, nat2Enc, pairBitEnc_length]; omega

private lemma lss_comp_ts {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec eb ec g) (a : α)
    {t₁ t₂ s₁ s₂ : ℕ} (h₁ : M₁.timeOf a ≤ t₁ ∧ M₁.spaceOf a ≤ s₁) (h₂ : M₂.timeOf (f a) ≤ t₂ ∧ M₂.spaceOf (f a) ≤ s₂) :
    (TM2Spec.comp M₁ M₂).timeOf a ≤ 2 * t₁ + 2 * t₂ + 4 * (ea a).length + 4 * (eb (f a)).length + 4 * (ec (g (f a))).length + 18 ∧
    (TM2Spec.comp M₁ M₂).spaceOf a ≤ s₁ + s₂ + 2 * (ea a).length + (eb (f a)).length + 2 * (ec (g (f a))).length + 1 :=
  ⟨by have := tm2Spec_comp_timeOf M₁ M₂ a; omega, by have := tm2Spec_comp_spaceOf_le M₁ M₂ a; omega⟩

private lemma lss_pair_ts {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ} (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec ea ec g) (a : α)
    {t₁ t₂ s₁ s₂ : ℕ} (h₁ : M₁.timeOf a ≤ t₁ ∧ M₁.spaceOf a ≤ s₁) (h₂ : M₂.timeOf a ≤ t₂ ∧ M₂.spaceOf a ≤ s₂) :
    (TM2Spec.pair M₁ M₂).timeOf a ≤ 2 * t₁ + 2 * t₂ + 6 * (ea a).length + 4 * (eb (f a)).length + 4 * (ec (g a)).length + 22 ∧
    (TM2Spec.pair M₁ M₂).spaceOf a ≤ s₁ + s₂ + 3 * (ea a).length + 3 * (eb (f a)).length + 2 * (ec (g a)).length + 3 :=
  ⟨by have := tm2Spec_pair_timeOf M₁ M₂ a; omega, by have := tm2Spec_pair_spaceOf_le M₁ M₂ a; omega⟩

private lemma lss_cond_ts {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {p : α → Bool} {f g : α → β}
    (Mt : TM2Spec ea boolBitEnc p) (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec ea eb g) (a : α)
    {tT sT tB sB : ℕ} (hT : Mt.timeOf a ≤ tT ∧ Mt.spaceOf a ≤ sT)
    (hB : (if p a then M₁.timeOf a else M₂.timeOf a) ≤ tB ∧ (if p a then M₁.spaceOf a else M₂.spaceOf a) ≤ sB) :
    (TM2Spec.cond Mt M₁ M₂).timeOf a ≤ 2 * tT + 2 * tB + 6 * (ea a).length + 4 * (eb (if p a then f a else g a)).length + 20 ∧
    (TM2Spec.cond Mt M₁ M₂).spaceOf a ≤ sT + sB + 3 * (ea a).length + 2 * (eb (if p a then f a else g a)).length + 1 :=
  ⟨by have := tm2Spec_cond_timeOf Mt M₁ M₂ a; omega, by have := tm2Spec_cond_spaceOf_le Mt M₁ M₂ a; omega⟩

/-! ## Section 2: Linear-Scan Base Sieve (`baseSieveMaskLinear`, `tmBaseSieveLinear`) -/

private noncomputable def lssP4_1 : TM2Spec nat4Enc natEnc (fun x => x.1.1) := TM2Spec.comp (TM2Spec.fst nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc)
private noncomputable def lssP4_2 : TM2Spec nat4Enc natEnc (fun x => x.1.2) := TM2Spec.comp (TM2Spec.fst nat2Enc nat2Enc) (TM2Spec.snd natEnc natEnc)
private noncomputable def lssP4_3 : TM2Spec nat4Enc natEnc (fun x => x.2.1) := TM2Spec.comp (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc)
private noncomputable def lssP4_4 : TM2Spec nat4Enc natEnc (fun x => x.2.2) := TM2Spec.comp (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.snd natEnc natEnc)

private lemma lssP4_cost (x : (ℕ × ℕ) × (ℕ × ℕ)) {B : ℕ}
    (h1 : (natEnc x.1.1).length ≤ B) (h2 : (natEnc x.1.2).length ≤ B)
    (h3 : (natEnc x.2.1).length ≤ B) (h4 : (natEnc x.2.2).length ≤ B) (hB : 1 ≤ B) :
    (lssP4_1.timeOf x ≤ 300 * B ∧ lssP4_1.spaceOf x ≤ 100 * B) ∧ (lssP4_2.timeOf x ≤ 300 * B ∧ lssP4_2.spaceOf x ≤ 100 * B) ∧
    (lssP4_3.timeOf x ≤ 300 * B ∧ lssP4_3.spaceOf x ≤ 100 * B) ∧ (lssP4_4.timeOf x ≤ 300 * B ∧ lssP4_4.spaceOf x ≤ 100 * B) := by
  have g1 := lss_comp_ts (TM2Spec.fst nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc) x ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
  have g2 := lss_comp_ts (TM2Spec.fst nat2Enc nat2Enc) (TM2Spec.snd natEnc natEnc) x ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
  have g3 := lss_comp_ts (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc) x ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
  have g4 := lss_comp_ts (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.snd natEnc natEnc) x ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
  simp only [tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf, tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf, lss_nat4_len, lss_nat2_len] at g1 g2 g3 g4
  exact ⟨⟨le_trans g1.1 (by omega), le_trans g1.2 (by omega)⟩, ⟨le_trans g2.1 (by omega), le_trans g2.2 (by omega)⟩,
         ⟨le_trans g3.1 (by omega), le_trans g3.2 (by omega)⟩, ⟨le_trans g4.1 (by omega), le_trans g4.2 (by omega)⟩⟩

/-- One step of the linear-scan base sieve on `((p, mask), (S, limit))`. -/
def baseSieveStep (x : (ℕ × ℕ) × (ℕ × ℕ)) : ((ℕ × ℕ) × (ℕ × ℕ)) ⊕ ℕ :=
  if decide (x.2.2 < x.1.1) || decide (x.1.1 = 0) then .inr x.1.2
  else
    let mask' := markStrideMask x.1.2 (x.2.1 + 1) (x.1.1 * x.1.1) x.1.1
    .inl ((nextUnmarkedAux mask' (x.1.1 + 1) (x.2.2 - x.1.1), mask'), (x.2.1, x.2.2))

private def baseSieveAux : ℕ → ((ℕ × ℕ) × (ℕ × ℕ)) → ℕ
  | 0, x => x.1.2
  | fuel + 1, x => match baseSieveStep x with | .inr m => m | .inl x' => baseSieveAux fuel x'

def baseSieveLoopLinear (x : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ := baseSieveAux (x.2.2 + 2 - x.1.1) x
def baseSieveMaskLinear (S : ℕ) : ℕ := baseSieveLoopLinear ((2, 3), (S, Nat.sqrt S))

private lemma baseSieveAux_of_gt (f : ℕ) (x : (ℕ × ℕ) × (ℕ × ℕ)) (h : x.2.2 < x.1.1) :
    baseSieveAux f x = x.1.2 := by
  cases f with | zero => rfl | succ f => unfold baseSieveAux baseSieveStep; simp [h]

private lemma baseSieveAux_indep (f₁ f₂ : ℕ) (x : (ℕ × ℕ) × (ℕ × ℕ))
    (h1 : x.2.2 + 2 - x.1.1 ≤ f₁) (h2 : x.2.2 + 2 - x.1.1 ≤ f₂) :
    baseSieveAux f₁ x = baseSieveAux f₂ x := by
  induction f₁ generalizing f₂ x with
  | zero => rw [baseSieveAux_of_gt 0 x (by omega), baseSieveAux_of_gt f₂ x (by omega)]
  | succ f₁ ih =>
    cases f₂ with
    | zero => rw [baseSieveAux_of_gt (f₁ + 1) x (by omega), baseSieveAux_of_gt 0 x (by omega)]
    | succ f₂ =>
      unfold baseSieveAux; cases hs : baseSieveStep x with
      | inr _ => rfl
      | inl x' =>
        unfold baseSieveStep at hs; split_ifs at hs with hc; cases hs
        have hge := nextUnmarkedAux_ge (markStrideMask x.1.2 (x.2.1 + 1) (x.1.1 * x.1.1) x.1.1) (x.1.1 + 1) (x.2.2 - x.1.1)
        have hle : x.1.1 ≤ x.2.2 := by by_contra h; simp [show x.2.2 < x.1.1 by omega] at hc
        exact ih f₂ _ (by dsimp only; omega) (by dsimp only; omega)

private lemma baseSieveLoopLinear_step (x : (ℕ × ℕ) × (ℕ × ℕ)) :
    match baseSieveStep x with | .inr m => m = baseSieveLoopLinear x | .inl x' => baseSieveLoopLinear x' = baseSieveLoopLinear x := by
  cases hs : baseSieveStep x with
  | inr m =>
    unfold baseSieveLoopLinear
    by_cases h : x.1.1 ≤ x.2.2 + 1
    · rw [show x.2.2 + 2 - x.1.1 = (x.2.2 + 1 - x.1.1) + 1 by omega, baseSieveAux, hs]
    · unfold baseSieveStep at hs; simp [show x.2.2 < x.1.1 by omega] at hs
      rw [show x.2.2 + 2 - x.1.1 = 0 by omega, baseSieveAux, hs]
  | inl x' =>
    have hs0 := hs; unfold baseSieveStep at hs; split_ifs at hs with hc; cases hs
    have hge := nextUnmarkedAux_ge (markStrideMask x.1.2 (x.2.1 + 1) (x.1.1 * x.1.1) x.1.1) (x.1.1 + 1) (x.2.2 - x.1.1)
    have hle : x.1.1 ≤ x.2.2 := by by_contra h; simp [show x.2.2 < x.1.1 by omega] at hc
    unfold baseSieveLoopLinear
    conv_rhs => rw [show x.2.2 + 2 - x.1.1 = (x.2.2 + 1 - x.1.1) + 1 by omega, baseSieveAux, hs0]
    exact baseSieveAux_indep _ _ _ le_rfl (by dsimp only; omega)

private def BaseInv (S p mask : ℕ) : Prop :=
  2 ≤ p ∧ p ≤ Nat.sqrt S + 1 ∧ (natEnc mask).length ≤ S + 1 ∧
  (∀ n ≤ S, mask.testBit n = true ↔ n < 2 ∨ ∃ q, 2 ≤ q ∧ q < p ∧ q.Prime ∧ q * q ≤ n ∧ q ∣ n) ∧
  (p ≤ Nat.sqrt S → mask.testBit p = false)

private lemma baseInv_prime {S p mask : ℕ} (hinv : BaseInv S p mask) (hp : p ≤ Nat.sqrt S) : p.Prime := by
  have hbit := hinv.2.2.2.2 hp; by_contra hnp
  have hmf := Nat.minFac_prime (by have := hinv.1; omega : p ≠ 1)
  have hsq : p.minFac * p.minFac ≤ p := by rw [← sq]; exact Nat.minFac_sq_le_self (by have := hinv.1; omega) hnp
  have ht := (hinv.2.2.2.1 p (le_trans hp (Nat.sqrt_le_self S))).mpr (Or.inr ⟨p.minFac, hmf.two_le, by nlinarith [hmf.two_le], hmf, hsq, Nat.minFac_dvd p⟩)
  rw [hbit] at ht; cases ht

private lemma baseInv_step {S p mask : ℕ} (hinv : BaseInv S p mask) (hp : p ≤ Nat.sqrt S) :
    let mask' := markStrideMask mask (S + 1) (p * p) p
    let p' := nextUnmarkedAux mask' (p + 1) (Nat.sqrt S - p)
    BaseInv S p' mask' ∧ p < p' := by
  intro mask' p'; have hpP := baseInv_prime hinv hp; have hp1 : 1 ≤ p := by have := hinv.1; omega
  have hlen' : (natEnc mask').length ≤ S + 1 := le_trans (natEnc_length_markStrideMask_le _ _ _ _) (max_le hinv.2.2.1 le_rfl)
  have hmask' : ∀ n ≤ S, mask'.testBit n = true ↔ n < 2 ∨ ∃ q, 2 ≤ q ∧ q ≤ p ∧ q.Prime ∧ q * q ≤ n ∧ q ∣ n := by
    intro n hn; rw [markStrideMask_testBit hp1 n]
    by_cases hhit : p * p ≤ n ∧ (n - p * p) % p = 0
    · simp only [show n < S + 1 by omega, hhit.1, hhit.2, and_self, ↓reduceIte, true_iff]
      right; refine ⟨p, hpP.two_le, le_rfl, hpP, hhit.1, ?_⟩
      have := Nat.dvd_add (Nat.dvd_of_mod_eq_zero hhit.2) (dvd_mul_right p p); rwa [Nat.sub_add_cancel hhit.1] at this
    · have hcond : ¬ (n < S + 1 ∧ p * p ≤ n ∧ (n - p * p) % p = 0) := fun h => hhit ⟨h.2.1, h.2.2⟩
      simp only [hcond, ↓reduceIte, hinv.2.2.2.1 n hn]
      constructor
      · rintro (h | ⟨q, hq2, hqp, hqP, hqsq, hqd⟩); exact Or.inl h; exact Or.inr ⟨q, hq2, le_of_lt hqp, hqP, hqsq, hqd⟩
      · rintro (h | ⟨q, hq2, hqp, hqP, hqsq, hqd⟩)
        · exact Or.inl h
        · rcases eq_or_lt_of_le hqp with rfl | hlt
          · exfalso; exact hhit ⟨hqsq, Nat.mod_eq_zero_of_dvd (Nat.dvd_sub hqd (dvd_mul_right q q))⟩
          · exact Or.inr ⟨q, hq2, hlt, hqP, hqsq, hqd⟩
  have hp'ge := nextUnmarkedAux_ge mask' (p + 1) (Nat.sqrt S - p)
  have hp'le : p' ≤ Nat.sqrt S + 1 := by have := nextUnmarkedAux_le mask' (p + 1) (Nat.sqrt S - p); omega
  refine ⟨⟨by omega, hp'le, hlen', ?_, fun hle => nextUnmarkedAux_unmarked_of_lt mask' (p + 1) (Nat.sqrt S - p) (by omega)⟩, by omega⟩
  intro n hn; rw [hmask' n hn]; constructor
  · rintro (h | ⟨q, hq2, hqp, hqP, hqsq, hqd⟩); exact Or.inl h; exact Or.inr ⟨q, hq2, by omega, hqP, hqsq, hqd⟩
  · rintro (h | ⟨q, hq2, hqp, hqP, hqsq, hqd⟩); exact Or.inl h
    by_cases hle : q ≤ p
    · exact Or.inr ⟨q, hq2, hle, hqP, hqsq, hqd⟩
    · exfalso; have hmt := nextUnmarkedAux_marked_lt mask' (p + 1) (Nat.sqrt S - p) q (by omega) hqp
      rcases (hmask' q (le_trans (by nlinarith) hn)).mp hmt with h2 | ⟨r, _, _, hrP, _, hrd⟩
      · omega
      · rcases hqP.eq_one_or_self_of_dvd r hrd with rfl | rfl <;> nlinarith [hrP.two_le]

private lemma baseInv_init {S : ℕ} (hS : 2 ≤ S) : BaseInv S 2 3 := by
  have h3 : (natEnc 3).length = 2 := by decide
  have hsq1 : 1 ≤ Nat.sqrt S := Nat.le_sqrt.mpr (by omega)
  refine ⟨le_rfl, by omega, by omega, ?_, fun _ => by decide⟩
  intro n _; constructor
  · intro hb; left; by_contra hge
    have hlt : 3 < 2 ^ n := lt_of_lt_of_le (by decide : 3 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow hlt] at hb; cases hb
  · rintro (h2 | ⟨q, hq2, hqlt, _⟩)
    · interval_cases n <;> decide
    · omega

private lemma baseSieveAux_of_inv {S p mask fuel : ℕ} (hinv : BaseInv S p mask) (hf : Nat.sqrt S + 2 - p ≤ fuel) :
    (natEnc (baseSieveAux fuel ((p, mask), (S, Nat.sqrt S)))).length ≤ S + 1 ∧
    ∀ n ≤ S, (baseSieveAux fuel ((p, mask), (S, Nat.sqrt S))).testBit n = false ↔ 2 ≤ n ∧ n.Prime := by
  induction fuel generalizing p mask with
  | zero => have := hinv.2.1; omega
  | succ fuel ih =>
    unfold baseSieveAux baseSieveStep
    by_cases hp : Nat.sqrt S < p
    · simp only [hp, decide_true, Bool.true_or, ↓reduceIte]
      refine ⟨hinv.2.2.1, fun n hn => ?_⟩
      rw [Bool.eq_false_iff, ne_eq, hinv.2.2.2.1 n hn]; push Not; constructor
      · rintro ⟨hn2, hno⟩; refine ⟨hn2, ?_⟩; by_contra hnp
        have hmf := Nat.minFac_prime (by omega : n ≠ 1)
        have hsq : n.minFac * n.minFac ≤ n := by rw [← sq]; exact Nat.minFac_sq_le_self (by omega) hnp
        exact hno n.minFac hmf.two_le (by have := Nat.le_sqrt.mpr (le_trans hsq hn); omega) hmf hsq (Nat.minFac_dvd n)
      · rintro ⟨hn2, hnP⟩; refine ⟨hn2, fun q _ _ hqP _ hqd => ?_⟩
        rcases hnP.eq_one_or_self_of_dvd q hqd with rfl | rfl <;> nlinarith [hqP.two_le]
    · have hp0 : p ≠ 0 := by have := hinv.1; omega
      simp only [hp, decide_false, hp0, Bool.false_or]
      have ⟨hinv', _⟩ := baseInv_step hinv (by omega); exact ih hinv' (by omega)

/-- **Exact primality of `baseSieveMaskLinear`**: for all `S ≥ 2`, bit `p ≤ S` is `false` iff `2 ≤ p ∧ p.Prime`. -/
theorem baseSieveMaskLinear_correct {S : ℕ} (hS : 2 ≤ S) :
    (natEnc (baseSieveMaskLinear S)).length ≤ S + 1 ∧
    ∀ p ≤ S, (baseSieveMaskLinear S).testBit p = false ↔ 2 ≤ p ∧ p.Prime :=
  baseSieveAux_of_inv (baseInv_init hS) le_rfl

private noncomputable def bsStop : TM2Spec nat4Enc boolBitEnc (fun x => if decide (x.2.2 < x.1.1) then true else decide (x.1.1 = 0)) :=
  TM2Spec.cond (TM2Spec.comp (TM2Spec.pair lssP4_4 lssP4_1) tmNatLt) (TM2Spec.const nat4Enc boolBitEnc true)
    (TM2Spec.comp (TM2Spec.pair lssP4_1 (TM2Spec.const nat4Enc natEnc 0)) tmNatEq)
private noncomputable def bsMask' : TM2Spec nat4Enc natEnc (fun x => markStrideMask x.1.2 (x.2.1 + 1) (x.1.1 * x.1.1) x.1.1) :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.pair lssP4_2 (TM2Spec.comp (TM2Spec.pair lssP4_3 (TM2Spec.const nat4Enc natEnc 1)) tmNatAdd))
    (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair lssP4_1 lssP4_1) tmSmallMul) lssP4_1)) tmMarkStride
private noncomputable def bsP' : TM2Spec nat4Enc natEnc (fun x => nextUnmarkedAux (markStrideMask x.1.2 (x.2.1 + 1) (x.1.1 * x.1.1) x.1.1) (x.1.1 + 1) (x.2.2 - x.1.1)) :=
  TM2Spec.comp (TM2Spec.pair bsMask' (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair lssP4_1 (TM2Spec.const nat4Enc natEnc 1)) tmNatAdd)
    (TM2Spec.comp (TM2Spec.pair lssP4_4 lssP4_1) tmNatSub))) tmNextUnmarkedAux
private noncomputable def bsNext : TM2Spec nat4Enc (sumBitEnc nat4Enc natEnc) (fun x =>
    .inl ((nextUnmarkedAux (markStrideMask x.1.2 (x.2.1 + 1) (x.1.1 * x.1.1) x.1.1) (x.1.1 + 1) (x.2.2 - x.1.1),
      markStrideMask x.1.2 (x.2.1 + 1) (x.1.1 * x.1.1) x.1.1), x.2)) :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.pair bsP' bsMask') (TM2Spec.snd nat2Enc nat2Enc)) (tmInl nat4Enc natEnc)
private noncomputable def bsDone : TM2Spec nat4Enc (sumBitEnc nat4Enc natEnc) (fun x => .inr x.1.2) :=
  TM2Spec.comp lssP4_2 (tmInr nat4Enc natEnc)

private noncomputable def baseStepTM : TM2Spec nat4Enc (sumBitEnc nat4Enc natEnc) baseSieveStep :=
  (TM2Spec.cond bsStop bsDone bsNext).weaken (fun x => by unfold baseSieveStep; cases h : decide (x.2.2 < x.1.1) <;> simp)
    (TM2Spec.cond bsStop bsDone bsNext).timeOf (TM2Spec.cond bsStop bsDone bsNext).spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma baseStepTM_cost (x : (ℕ × ℕ) × (ℕ × ℕ)) {B : ℕ}
    (hPL : (natEnc x.1.1).length ≤ B) (hM : (natEnc x.1.2).length ≤ B)
    (hS : x.2.1 + 1 ≤ B) (hL : x.2.2 + 1 ≤ B) :
    baseStepTM.timeOf x ≤ 400000000000 * B ∧ baseStepTM.spaceOf x ≤ 5000000 * B := by
  have hB1 : 1 ≤ B := by omega
  have hSL : (natEnc x.2.1).length ≤ B := le_trans (natEnc_length_le_self _) (by omega)
  have hLL : (natEnc x.2.2).length ≤ B := le_trans (natEnc_length_le_self _) (by omega)
  have hxL : (nat4Enc x).length ≤ 17 * B := by rw [lss_nat4_len]; omega
  rcases lssP4_cost x hPL hM hSL hLL hB1 with ⟨hPt, hMt, hSt, hLt⟩
  have hStop : bsStop.timeOf x ≤ 60000 * B ∧ bsStop.spaceOf x ≤ 10000 * B := by
    have h1 := lss_comp_ts (TM2Spec.pair lssP4_4 lssP4_1) tmNatLt x (lss_pair_ts lssP4_4 lssP4_1 x hLt hPt) ⟨tmNatLt_timeOf_le _, tmNatLt_spaceOf_le _⟩
    have h2 := lss_comp_ts (TM2Spec.pair lssP4_1 (TM2Spec.const nat4Enc natEnc 0)) tmNatEq x
      (lss_pair_ts lssP4_1 (TM2Spec.const nat4Enc natEnc 0) x hPt ⟨le_rfl, le_rfl⟩) ⟨tmNatEq_timeOf_le _, tmNatEq_spaceOf_le _⟩
    simp only [tm2Spec_const_timeOf, tm2Spec_const_spaceOf, lss_nat2_len, natEnc_length_zero, boolBitEnc, List.length_cons, List.length_nil] at h1 h2
    have hB2 : (if decide (x.2.2 < x.1.1) then (TM2Spec.const nat4Enc boolBitEnc true).timeOf x else (TM2Spec.comp (TM2Spec.pair lssP4_1 (TM2Spec.const nat4Enc natEnc 0)) tmNatEq).timeOf x) ≤ 10000 * B ∧
        (if decide (x.2.2 < x.1.1) then (TM2Spec.const nat4Enc boolBitEnc true).spaceOf x else (TM2Spec.comp (TM2Spec.pair lssP4_1 (TM2Spec.const nat4Enc natEnc 0)) tmNatEq).spaceOf x) ≤ 2000 * B := by
      constructor <;> split_ifs
      · simp only [tm2Spec_const_timeOf]; omega
      · exact le_trans h2.1 (by omega)
      · simp only [tm2Spec_const_spaceOf, boolBitEnc, List.length_cons, List.length_nil]; omega
      · exact le_trans h2.2 (by omega)
    have hc := lss_cond_ts (TM2Spec.comp (TM2Spec.pair lssP4_4 lssP4_1) tmNatLt) (TM2Spec.const nat4Enc boolBitEnc true)
      (TM2Spec.comp (TM2Spec.pair lssP4_1 (TM2Spec.const nat4Enc natEnc 0)) tmNatEq) x h1 hB2
    simp only [boolBitEnc, List.length_cons, List.length_nil] at hc
    exact ⟨le_trans hc.1 (by omega), le_trans hc.2 (by omega)⟩
  have hStop_val : (if decide (x.2.2 < x.1.1) then true else decide (x.1.1 = 0)) = (decide (x.2.2 < x.1.1) || decide (x.1.1 = 0)) := by
    cases decide (x.2.2 < x.1.1) <;> rfl
  have hOutLen : (sumBitEnc nat4Enc natEnc (if (if decide (x.2.2 < x.1.1) then true else decide (x.1.1 = 0)) then .inr x.1.2
      else .inl ((nextUnmarkedAux (markStrideMask x.1.2 (x.2.1 + 1) (x.1.1 * x.1.1) x.1.1) (x.1.1 + 1) (x.2.2 - x.1.1),
        markStrideMask x.1.2 (x.2.1 + 1) (x.1.1 * x.1.1) x.1.1), x.2))).length ≤ 18 * B := by
    rw [hStop_val]; split_ifs with hs
    · simp only [sumBitEnc, List.length_cons]; omega
    · simp only [sumBitEnc, List.length_cons, lss_nat4_len]
      have hple : x.1.1 ≤ x.2.2 := by by_contra h; simp [show x.2.2 < x.1.1 by omega] at hs
      have hm' : (natEnc (markStrideMask x.1.2 (x.2.1 + 1) (x.1.1 * x.1.1) x.1.1)).length ≤ B := le_trans (natEnc_length_markStrideMask_le _ _ _ _) (max_le hM hS)
      have hp' : (natEnc (nextUnmarkedAux (markStrideMask x.1.2 (x.2.1 + 1) (x.1.1 * x.1.1) x.1.1) (x.1.1 + 1) (x.2.2 - x.1.1))).length ≤ B :=
        le_trans (natEnc_length_mono (nextUnmarkedAux_le _ _ _)) (le_trans (natEnc_length_le_self _) (by omega))
      omega
  have hBranch : (if (if decide (x.2.2 < x.1.1) then true else decide (x.1.1 = 0)) then bsDone.timeOf x else bsNext.timeOf x) ≤ 180000000000 * B ∧
      (if (if decide (x.2.2 < x.1.1) then true else decide (x.1.1 = 0)) then bsDone.spaceOf x else bsNext.spaceOf x) ≤ 4000000 * B := by
    rw [hStop_val]; split_ifs with hs
    · have hd := lss_comp_ts lssP4_2 (tmInr nat4Enc natEnc) x hMt ⟨tmInr_timeOf_le _ _ _, tmInr_spaceOf_le _ _ _⟩
      simp only [sumBitEnc, List.length_cons] at hd; exact ⟨le_trans hd.1 (by omega), le_trans hd.2 (by omega)⟩
    · have hp1 : 1 ≤ x.1.1 := by by_contra h; simp [show x.1.1 = 0 by omega] at hs
      have hple : x.1.1 ≤ x.2.2 := by by_contra h; simp [show x.2.2 < x.1.1 by omega] at hs
      have hS1L : (natEnc (x.2.1 + 1)).length ≤ B := le_trans (natEnc_length_le_self _) hS
      have hP1L : (natEnc (x.1.1 + 1)).length ≤ B := le_trans (natEnc_length_le_self _) (by omega)
      have hRemL : (natEnc (x.2.2 - x.1.1)).length ≤ B := le_trans (natEnc_length_le_self _) (by omega)
      have hPsqL : (natEnc (x.1.1 * x.1.1)).length ≤ 2 * B := le_trans (natEnc_length_mul_le _ _) (by omega)
      have hm'L : (natEnc (markStrideMask x.1.2 (x.2.1 + 1) (x.1.1 * x.1.1) x.1.1)).length ≤ B := le_trans (natEnc_length_markStrideMask_le _ _ _ _) (max_le hM hS)
      have hp'L : (natEnc (nextUnmarkedAux (markStrideMask x.1.2 (x.2.1 + 1) (x.1.1 * x.1.1) x.1.1) (x.1.1 + 1) (x.2.2 - x.1.1))).length ≤ B :=
        le_trans (natEnc_length_mono (nextUnmarkedAux_le _ _ _)) (le_trans (natEnc_length_le_self _) (by omega))
      have hS1 : (TM2Spec.comp (TM2Spec.pair lssP4_3 (TM2Spec.const nat4Enc natEnc 1)) tmNatAdd).timeOf x ≤ 6000 * B ∧
          (TM2Spec.comp (TM2Spec.pair lssP4_3 (TM2Spec.const nat4Enc natEnc 1)) tmNatAdd).spaceOf x ≤ 2000 * B := by
        have h := lss_comp_ts (TM2Spec.pair lssP4_3 (TM2Spec.const nat4Enc natEnc 1)) tmNatAdd x (lss_pair_ts lssP4_3 _ x hSt ⟨le_rfl, le_rfl⟩) ⟨tmNatAdd_timeOf_le _, tmNatAdd_spaceOf_le _⟩
        simp only [tm2Spec_const_timeOf, tm2Spec_const_spaceOf, lss_nat2_len, natEnc_length_one] at h; exact ⟨le_trans h.1 (by omega), le_trans h.2 (by omega)⟩
      have hPsq : (TM2Spec.comp (TM2Spec.pair lssP4_1 lssP4_1) tmSmallMul).timeOf x ≤ 300000000 * B ∧
          (TM2Spec.comp (TM2Spec.pair lssP4_1 lssP4_1) tmSmallMul).spaceOf x ≤ 60000 * B := by
        have hsq := natEnc_length_add_one_sq_le hp1
        have hsq2 : ((natEnc x.1.1).length + (natEnc x.1.1).length + 1) ^ 2 ≤ 64 * B :=
          calc ((natEnc x.1.1).length + (natEnc x.1.1).length + 1) ^ 2 ≤ (2 * ((natEnc x.1.1).length + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
            _ = 4 * ((natEnc x.1.1).length + 1) ^ 2 := by ring
            _ ≤ 64 * B := by omega
        have hm0 := tmSmallMul_cost (x.1.1, x.1.1)
        have hm : tmSmallMul.timeOf (x.1.1, x.1.1) ≤ 130000000 * B ∧ tmSmallMul.spaceOf (x.1.1, x.1.1) ≤ 48000 * B := ⟨le_trans hm0.1 (by dsimp only; omega), le_trans hm0.2 (by dsimp only; omega)⟩
        have h := lss_comp_ts (TM2Spec.pair lssP4_1 lssP4_1) tmSmallMul x (lss_pair_ts lssP4_1 lssP4_1 x hPt hPt) hm
        simp only [lss_nat2_len] at h; exact ⟨le_trans h.1 (by omega), le_trans h.2 (by omega)⟩
      have hMS : tmMarkStride.timeOf ((x.1.2, x.2.1 + 1), (x.1.1 * x.1.1, x.1.1)) ≤ 1000000 * B ∧
          tmMarkStride.spaceOf ((x.1.2, x.2.1 + 1), (x.1.1 * x.1.1, x.1.1)) ≤ 100000 * B := by
        have hc := tmMarkStride_cost (mask := x.1.2) (len := x.2.1 + 1) (offset := x.1.1 * x.1.1) hp1
        have hlogp : Nat.log 2 x.1.1 + 1 ≤ x.1.1 := by have := natEnc_length_eq_log2_add_one (by omega : x.1.1 ≠ 0); have := natEnc_length_le_self x.1.1; omega
        have hdiv : ((x.2.1 + 1) / x.1.1) * (Nat.log 2 x.1.1 + 1) ≤ x.2.1 + 1 := le_trans (Nat.mul_le_mul_left _ hlogp) (Nat.div_mul_le_self _ _)
        have hprod : ((x.2.1 + 1) / x.1.1 + 1) * (Nat.log 2 x.1.1 + 1) ≤ 2 * B := by
          have : ((x.2.1 + 1) / x.1.1 + 1) * (Nat.log 2 x.1.1 + 1) = ((x.2.1 + 1) / x.1.1) * (Nat.log 2 x.1.1 + 1) + (Nat.log 2 x.1.1 + 1) := by ring
          omega
        exact ⟨le_trans hc.1 (by omega), le_trans hc.2 (by omega)⟩
      have hMask' : bsMask'.timeOf x ≤ 3000000000 * B ∧ bsMask'.spaceOf x ≤ 500000 * B := by
        have h := lss_comp_ts _ tmMarkStride x (lss_pair_ts _ _ x (lss_pair_ts lssP4_2 _ x hMt hS1) (lss_pair_ts _ lssP4_1 x hPsq hPt)) hMS
        simp only [pairBitEnc_length] at h; exact ⟨le_trans h.1 (by omega), le_trans h.2 (by omega)⟩
      have hP1 : (TM2Spec.comp (TM2Spec.pair lssP4_1 (TM2Spec.const nat4Enc natEnc 1)) tmNatAdd).timeOf x ≤ 6000 * B ∧
          (TM2Spec.comp (TM2Spec.pair lssP4_1 (TM2Spec.const nat4Enc natEnc 1)) tmNatAdd).spaceOf x ≤ 2000 * B := by
        have h := lss_comp_ts (TM2Spec.pair lssP4_1 (TM2Spec.const nat4Enc natEnc 1)) tmNatAdd x (lss_pair_ts lssP4_1 _ x hPt ⟨le_rfl, le_rfl⟩) ⟨tmNatAdd_timeOf_le _, tmNatAdd_spaceOf_le _⟩
        simp only [tm2Spec_const_timeOf, tm2Spec_const_spaceOf, lss_nat2_len, natEnc_length_one] at h; exact ⟨le_trans h.1 (by omega), le_trans h.2 (by omega)⟩
      have hRem : (TM2Spec.comp (TM2Spec.pair lssP4_4 lssP4_1) tmNatSub).timeOf x ≤ 6000 * B ∧
          (TM2Spec.comp (TM2Spec.pair lssP4_4 lssP4_1) tmNatSub).spaceOf x ≤ 2000 * B := by
        have h := lss_comp_ts (TM2Spec.pair lssP4_4 lssP4_1) tmNatSub x (lss_pair_ts lssP4_4 lssP4_1 x hLt hPt) ⟨tmNatSub_timeOf_le _, tmNatSub_spaceOf_le _⟩
        simp only [lss_nat2_len] at h; exact ⟨le_trans h.1 (by omega), le_trans h.2 (by omega)⟩
      have hP' : bsP'.timeOf x ≤ 15000000000 * B ∧ bsP'.spaceOf x ≤ 1000000 * B := by
        have hnu0 := tmNextUnmarkedAux_cost (markStrideMask x.1.2 (x.2.1 + 1) (x.1.1 * x.1.1) x.1.1, (x.1.1 + 1, x.2.2 - x.1.1))
        have hnu : tmNextUnmarkedAux.timeOf (markStrideMask x.1.2 (x.2.1 + 1) (x.1.1 * x.1.1) x.1.1, (x.1.1 + 1, x.2.2 - x.1.1)) ≤ 30000 * B ∧
            tmNextUnmarkedAux.spaceOf (markStrideMask x.1.2 (x.2.1 + 1) (x.1.1 * x.1.1) x.1.1, (x.1.1 + 1, x.2.2 - x.1.1)) ≤ 3000 * B := ⟨le_trans hnu0.1 (by dsimp only; omega), le_trans hnu0.2 (by dsimp only; omega)⟩
        have h := lss_comp_ts _ tmNextUnmarkedAux x (lss_pair_ts bsMask' _ x hMask' (lss_pair_ts _ _ x hP1 hRem)) hnu
        simp only [pairBitEnc_length] at h; exact ⟨le_trans h.1 (by omega), le_trans h.2 (by omega)⟩
      have hN := lss_comp_ts _ (tmInl nat4Enc natEnc) x (lss_pair_ts _ (TM2Spec.snd nat2Enc nat2Enc) x (lss_pair_ts bsP' bsMask' x hP' hMask') ⟨le_rfl, le_rfl⟩) ⟨tmInl_timeOf_le _ _ _, tmInl_spaceOf_le _ _ _⟩
      simp only [tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf, sumBitEnc, List.length_cons, pairBitEnc_length] at hN; exact ⟨le_trans hN.1 (by omega), le_trans hN.2 (by omega)⟩
  have hfin := lss_cond_ts bsStop bsDone bsNext x hStop hBranch
  dsimp only [baseStepTM, TM2Spec.weaken]; exact ⟨le_trans hfin.1 (by omega), le_trans hfin.2 (by omega)⟩

attribute [irreducible] baseStepTM

private noncomputable def baseLoopTM : TM2Spec nat4Enc natEnc baseSieveLoopLinear :=
  let Bfn : ((ℕ × ℕ) × (ℕ × ℕ)) → ℕ := fun x => max (natEnc x.1.2).length (x.2.1 + 1) + (natEnc x.1.1).length + x.2.2 + 2
  let Tfn : ((ℕ × ℕ) × (ℕ × ℕ)) → ℕ := fun x =>
    if x.1.1 = 2 ∧ x.1.2 = 3 ∧ x.2.2 = Nat.sqrt x.2.1 then (primeCount (Nat.sqrt x.2.1) + 1) * (900000000000 * (4 * (x.2.1 + 1)))
    else (x.2.2 + 2 - x.1.1 + 1) * (900000000000 * Bfn x)
  let Sfn : ((ℕ × ℕ) × (ℕ × ℕ)) → ℕ := fun x =>
    if x.1.1 = 2 ∧ x.1.2 = 3 ∧ x.2.2 = Nat.sqrt x.2.1 then 6000000 * (4 * (x.2.1 + 1)) else 6000000 * Bfn x
  tmLoopBounded baseSieveLoopLinear baseStepTM Tfn Sfn (fun a => by
    by_cases hinit : a.1.1 = 2 ∧ a.1.2 = 3 ∧ a.2.2 = Nat.sqrt a.2.1
    · rcases a with ⟨⟨p0, m0⟩, ⟨S, lim⟩⟩; dsimp only at hinit; rcases hinit with ⟨rfl, rfl, rfl⟩
      simp only [Tfn, Sfn, and_self, ↓reduceIte]
      by_cases hS2 : 2 ≤ S
      · refine loopTrace_of_measure_le (I := fun x => x.2.1 = S ∧ x.2.2 = Nat.sqrt S ∧ BaseInv S x.1.1 x.1.2)
          (Φ := fun x => ((Finset.Icc x.1.1 (Nat.sqrt S)).filter Nat.Prime).card)
          baseSieveLoopLinear (primeCount (Nat.sqrt S) + 1) (900000000000 * (4 * (S + 1))) (6000000 * (4 * (S + 1))) ?_
          ((2, 3), (S, Nat.sqrt S)) ⟨rfl, rfl, baseInv_init hS2⟩ (by simp only [primeCount]; omega)
        rintro ⟨⟨p, m⟩, ⟨S', lim'⟩⟩ ⟨hS', hlim', hinv⟩; dsimp only at hS' hlim' hinv; subst S'; subst lim'
        have hsqle := Nat.sqrt_le_self S
        have hPL : (natEnc p).length ≤ 4 * (S + 1) := le_trans (natEnc_length_le_self p) (by have := hinv.2.1; omega)
        have hbc := baseStepTM_cost ((p, m), (S, Nat.sqrt S)) (B := 4 * (S + 1)) hPL (le_trans hinv.2.2.1 (by omega)) (by dsimp only; omega) (by dsimp only; omega)
        have hxL : (nat4Enc ((p, m), (S, Nat.sqrt S))).length ≤ 17 * (4 * (S + 1)) := by
          rw [lss_nat4_len]; dsimp only; have := natEnc_length_le_self S; have := natEnc_length_le_self (Nat.sqrt S); have := hinv.2.2.1; omega
        have hstep := baseSieveLoopLinear_step ((p, m), (S, Nat.sqrt S))
        cases hs : baseSieveStep ((p, m), (S, Nat.sqrt S)) with
        | inr out =>
          rw [hs] at hstep; unfold baseSieveStep at hs; split_ifs at hs; cases hs; dsimp only
          exact ⟨by have := hinv.2.2.1; omega, by have := hinv.2.2.1; omega, hstep⟩
        | inl x' =>
          rw [hs] at hstep; unfold baseSieveStep at hs; split_ifs at hs with hc; cases hs; dsimp only
          have hple : p ≤ Nat.sqrt S := by by_contra h; simp [show Nat.sqrt S < p by omega] at hc
          have ⟨hinv', hlt⟩ := baseInv_step hinv hple; have hpP := baseInv_prime hinv hple
          have hx'L : (nat4Enc ((nextUnmarkedAux (markStrideMask m (S + 1) (p * p) p) (p + 1) (Nat.sqrt S - p), markStrideMask m (S + 1) (p * p) p), (S, Nat.sqrt S))).length ≤ 17 * (4 * (S + 1)) := by
            rw [lss_nat4_len]; dsimp only; have := natEnc_length_le_self (nextUnmarkedAux (markStrideMask m (S + 1) (p * p) p) (p + 1) (Nat.sqrt S - p))
            have := natEnc_length_le_self S; have := natEnc_length_le_self (Nat.sqrt S); have := hinv'.2.1; have := hinv'.2.2.1; omega
          have hcard : ((Finset.Icc (nextUnmarkedAux (markStrideMask m (S + 1) (p * p) p) (p + 1) (Nat.sqrt S - p)) (Nat.sqrt S)).filter Nat.Prime).card <
              ((Finset.Icc p (Nat.sqrt S)).filter Nat.Prime).card := by
            apply Finset.card_lt_card; rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun q hq => by simp only [Finset.mem_filter, Finset.mem_Icc] at hq ⊢; exact ⟨⟨by omega, hq.1.2⟩, hq.2⟩, fun heq => ?_⟩
            have hpMem : p ∈ (Finset.Icc p (Nat.sqrt S)).filter Nat.Prime := by simp [hple, hpP]
            rw [← heq] at hpMem; simp only [Finset.mem_filter, Finset.mem_Icc] at hpMem; omega
          exact ⟨by omega, by omega, ⟨rfl, rfl, hinv'⟩, hstep, hcard⟩
      · have hsq1 : Nat.sqrt S ≤ 1 := by interval_cases S <;> norm_num
        have hs : baseSieveStep ((2, 3), (S, Nat.sqrt S)) = .inr 3 := by unfold baseSieveStep; simp [show Nat.sqrt S < 2 by omega]
        have hfin : baseSieveLoopLinear ((2, 3), (S, Nat.sqrt S)) = 3 := by have := baseSieveLoopLinear_step ((2, 3), (S, Nat.sqrt S)); rw [hs] at this; exact this.symm
        have h3 : (natEnc 3).length = 2 := by decide
        have h2 : (natEnc 2).length = 2 := by decide
        have hbc := baseStepTM_cost ((2, 3), (S, Nat.sqrt S)) (B := 4 * (S + 1)) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
        have hxL : (nat4Enc ((2, 3), (S, Nat.sqrt S))).length ≤ 17 * (4 * (S + 1)) := by rw [lss_nat4_len]; dsimp only; have := natEnc_length_le_self S; have := natEnc_length_le_self (Nat.sqrt S); omega
        refine ⟨_, _, ?_, ?_, by rw [hfin]; exact LoopTrace.done hs⟩
        · simp only [hs, h3]; have := Nat.mul_le_mul_right (900000000000 * (4 * (S + 1))) (by omega : 1 ≤ primeCount (Nat.sqrt S) + 1); omega
        · simp only [hs, h3]; omega
    · simp only [Tfn, Sfn, hinit, ↓reduceIte]
      set B := Bfn a; have hB1 : 1 ≤ B := by dsimp only [B, Bfn]; omega
      have hS1B : a.2.1 + 1 ≤ B := by dsimp only [B, Bfn]; omega
      have hL1B : a.2.2 + 1 ≤ B := by dsimp only [B, Bfn]; omega
      refine loopTrace_of_measure_le (I := fun x => x.2.1 = a.2.1 ∧ x.2.2 = a.2.2 ∧ (natEnc x.1.2).length ≤ B ∧ (natEnc x.1.1).length ≤ B)
        (Φ := fun x => x.2.2 + 2 - x.1.1) baseSieveLoopLinear (a.2.2 + 2 - a.1.1 + 1) (900000000000 * B) (6000000 * B) ?_
        a ⟨rfl, rfl, by dsimp only [B, Bfn]; omega, by dsimp only [B, Bfn]; omega⟩ le_rfl
      rintro ⟨⟨p, m⟩, ⟨S', lim'⟩⟩ ⟨hS', hlim', hmB, hpB⟩; dsimp only at hS' hlim' hmB hpB; subst S'; subst lim'
      have hbc := baseStepTM_cost ((p, m), (a.2.1, a.2.2)) (B := B) hpB hmB hS1B hL1B
      have hxL : (nat4Enc ((p, m), (a.2.1, a.2.2))).length ≤ 17 * B := by rw [lss_nat4_len]; dsimp only; have := natEnc_length_le_self a.2.1; have := natEnc_length_le_self a.2.2; omega
      have hstep := baseSieveLoopLinear_step ((p, m), (a.2.1, a.2.2))
      cases hs : baseSieveStep ((p, m), (a.2.1, a.2.2)) with
      | inr out => rw [hs] at hstep; unfold baseSieveStep at hs; split_ifs at hs; cases hs; dsimp only; exact ⟨by omega, by omega, hstep⟩
      | inl x' =>
        rw [hs] at hstep; unfold baseSieveStep at hs; split_ifs at hs with hc; cases hs; dsimp only
        have hple : p ≤ a.2.2 := by by_contra h; simp [show a.2.2 < p by omega] at hc
        let m' := markStrideMask m (a.2.1 + 1) (p * p) p
        have hge := nextUnmarkedAux_ge m' (p + 1) (a.2.2 - p); have hle := nextUnmarkedAux_le m' (p + 1) (a.2.2 - p)
        have hm'L : (natEnc m').length ≤ B := le_trans (natEnc_length_markStrideMask_le _ _ _ _) (max_le hmB hS1B)
        have hp'L : (natEnc (nextUnmarkedAux m' (p + 1) (a.2.2 - p))).length ≤ B := le_trans (natEnc_length_le_self _) (by omega)
        have hx'L : (nat4Enc ((nextUnmarkedAux m' (p + 1) (a.2.2 - p), m'), (a.2.1, a.2.2))).length ≤ 17 * B := by rw [lss_nat4_len]; dsimp only; have := natEnc_length_le_self a.2.1; have := natEnc_length_le_self a.2.2; omega
        dsimp only [m'] at hge hle hm'L hp'L hx'L; exact ⟨by omega, by omega, ⟨rfl, rfl, hm'L, hp'L⟩, hstep, by omega⟩)

private lemma baseLoopTM_init_ts (S : ℕ) :
    baseLoopTM.timeOf ((2, 3), (S, Nat.sqrt S)) =
      4 * (nat4Enc ((2, 3), (S, Nat.sqrt S))).length + (primeCount (Nat.sqrt S) + 1) * (900000000000 * (4 * (S + 1))) +
      4 * (natEnc (baseSieveMaskLinear S)).length + 14 ∧
    baseLoopTM.spaceOf ((2, 3), (S, Nat.sqrt S)) =
      max (6000000 * (4 * (S + 1))) (max (nat4Enc ((2, 3), (S, Nat.sqrt S))).length (natEnc (baseSieveMaskLinear S)).length) + 1 +
      (nat4Enc ((2, 3), (S, Nat.sqrt S))).length + (natEnc (baseSieveMaskLinear S)).length := by
  constructor
  · rw [baseLoopTM, tmLoopBounded_timeOf]; simp only [and_self, ↓reduceIte]; rfl
  · rw [baseLoopTM, tmLoopBounded_spaceOf]; simp only [and_self, ↓reduceIte]; rfl

attribute [irreducible] baseLoopTM

private noncomputable def baseInitTM : TM2Spec natEnc nat4Enc (fun S => ((2, 3), (S, Nat.sqrt S))) :=
  TM2Spec.pair (TM2Spec.pair (TM2Spec.const natEnc natEnc 2) (TM2Spec.const natEnc natEnc 3))
    (TM2Spec.pair (TM2Spec.id natEnc) tmNatISqrt)

/-- **Compiled linear-scan base sieve `tmBaseSieveLinear : S ↦ baseSieveMaskLinear S`**. -/
noncomputable def tmBaseSieveLinear : TM2Spec natEnc natEnc baseSieveMaskLinear :=
  (TM2Spec.comp baseInitTM baseLoopTM).weaken (fun _ => rfl)
    (TM2Spec.comp baseInitTM baseLoopTM).timeOf (TM2Spec.comp baseInitTM baseLoopTM).spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

theorem tmBaseSieveLinear_cost (S : ℕ) :
    tmBaseSieveLinear.timeOf S ≤ 10 ^ 13 * (primeCount (Nat.sqrt S) + 1) * (S + 1) ∧
    tmBaseSieveLinear.spaceOf S ≤ 3 * 10 ^ 7 * (S + 1) := by
  have hSL := natEnc_length_le_self S; have hsq := Nat.sqrt_le_self S; have hsqL := natEnc_length_le_self (Nat.sqrt S)
  have h2l : (natEnc 2).length = 2 := by decide
  have h3l : (natEnc 3).length = 2 := by decide
  have hInit : baseInitTM.timeOf S ≤ 20000000000 * (S + 1) ∧ baseInitTM.spaceOf S ≤ 100000 * (S + 1) := by
    have hsq_sq : ((natEnc S).length + 1) ^ 2 ≤ 16 * (S + 1) :=
      le_trans (Nat.pow_le_pow_left (Nat.add_le_add_right (natEnc_length_mono (Nat.le_succ S)) 1) 2) (natEnc_length_add_one_sq_le (by omega))
    have hisqrt : tmNatISqrt.timeOf S ≤ 150000000 * (16 * (S + 1)) + 150000000 ∧ tmNatISqrt.spaceOf S ≤ 40000 * (S + 1) := by
      have ht := tmNatISqrt_timeOf_le S; have hs := tmNatISqrt_spaceOf_le S; exact ⟨by nlinarith, by omega⟩
    have hc23 := lss_pair_ts (TM2Spec.const natEnc natEnc 2) (TM2Spec.const natEnc natEnc 3) S ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
    have hp := lss_pair_ts (TM2Spec.id natEnc) tmNatISqrt S ⟨le_rfl, le_rfl⟩ hisqrt
    have hfull := lss_pair_ts _ _ S hc23 hp
    simp only [tm2Spec_const_timeOf, tm2Spec_const_spaceOf, tm2Spec_id_timeOf, tm2Spec_id_spaceOf, pairBitEnc_length, h2l, h3l] at hc23 hp hfull
    exact ⟨le_trans hfull.1 (by omega), le_trans hfull.2 (by omega)⟩
  have hOutL : (natEnc (baseSieveMaskLinear S)).length ≤ S + 3 := by
    by_cases hS2 : 2 ≤ S
    · exact le_trans (baseSieveMaskLinear_correct hS2).1 (by omega)
    · have h3m : baseSieveMaskLinear S = 3 := by
        unfold baseSieveMaskLinear baseSieveLoopLinear
        exact baseSieveAux_of_gt _ _ (by dsimp only; interval_cases S <;> norm_num)
      rw [h3m, h3l]; omega
  have h4L : (nat4Enc ((2, 3), (S, Nat.sqrt S))).length ≤ 4 * (S + 1) + 20 := by
    rw [lss_nat4_len]; dsimp only; omega
  set P := (primeCount (Nat.sqrt S) + 1) * (S + 1)
  have hge1 : S + 1 ≤ P := by simp only [P]; exact Nat.le_mul_of_pos_left (S + 1) (Nat.succ_pos _)
  have hLoop : baseLoopTM.timeOf ((2, 3), (S, Nat.sqrt S)) ≤ 4000000000000 * P ∧
      baseLoopTM.spaceOf ((2, 3), (S, Nat.sqrt S)) ≤ 25000000 * (S + 1) := by
    rcases baseLoopTM_init_ts S with ⟨ht, hs⟩
    have hmul : (primeCount (Nat.sqrt S) + 1) * (900000000000 * (4 * (S + 1))) = 3600000000000 * P := by dsimp only [P]; ring
    have h4L' : 4 * (nat4Enc ((2, 3), (S, Nat.sqrt S))).length + 4 * (natEnc (baseSieveMaskLinear S)).length + 14 ≤ 400000000000 * P := by
      have hlin : 4 * (nat4Enc ((2, 3), (S, Nat.sqrt S))).length + 4 * (natEnc (baseSieveMaskLinear S)).length + 14 ≤ 200 * (S + 1) := by linarith
      exact le_trans hlin (le_trans (Nat.mul_le_mul_right (S + 1) (by norm_num : 200 ≤ 400000000000)) (Nat.mul_le_mul_left _ hge1))
    constructor
    · rw [ht, hmul]; linarith
    · rw [hs]
      have hmax : max (6000000 * (4 * (S + 1))) (max (nat4Enc ((2, 3), (S, Nat.sqrt S))).length (natEnc (baseSieveMaskLinear S)).length) ≤ 24000000 * (S + 1) :=
        max_le (by linarith) (max_le (by linarith) (by linarith))
      linarith
  have hComp := lss_comp_ts baseInitTM baseLoopTM S hInit hLoop
  have hgoal : 10 ^ 13 * (primeCount (Nat.sqrt S) + 1) * (S + 1) = 10000000000000 * P := by dsimp only [P]; ring
  have hgs : 3 * 10 ^ 7 * (S + 1) = 30000000 * (S + 1) := by ring
  rw [hgoal, hgs]; dsimp only [tmBaseSieveLinear, TM2Spec.weaken]
  have hOutL' : (natEnc (baseSieveLoopLinear ((2, 3), (S, Nat.sqrt S)))).length ≤ S + 3 := hOutL
  exact ⟨le_trans hComp.1 (by dsimp only [baseInitTM] at *; linarith),
         le_trans hComp.2 (by dsimp only [baseInitTM] at *; linarith)⟩

/-- **Paper Algorithm 2 base-sieve bound**: `O(S^(3/2) / Real.log S)` bit time and `O(S + 1)` space. -/
theorem tmBaseSieveLinear_chebyshev {S : ℕ} (hS : 2 ≤ S) :
    (tmBaseSieveLinear.timeOf S : ℝ) ≤ 5 * 10 ^ 14 * ((S : ℝ) ^ ((3 : ℝ) / 2) / Real.log (S : ℝ)) ∧
    tmBaseSieveLinear.spaceOf S ≤ 3 * 10 ^ 7 * (S + 1) := by
  have hc := tmBaseSieveLinear_cost S; refine ⟨?_, hc.2⟩
  have hSpos : (0 : ℝ) < S := by exact_mod_cast (by omega : 0 < S)
  have hlogpos : 0 < Real.log (S : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < S))
  have hsqrt_eq : (S : ℝ) ^ ((3 : ℝ) / 2) = (S : ℝ) * Real.sqrt (S : ℝ) := by
    rw [show ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hSpos, Real.rpow_one, Real.sqrt_eq_rpow]
  have hpi : (primeCount (Nat.sqrt S) + 1 : ℝ) ≤ 20 * (Real.sqrt (S : ℝ) / Real.log (S : ℝ)) := by
    have hlogS_le : Real.log (S : ℝ) ≤ 2 * Real.sqrt (S : ℝ) := by
      have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hSpos); rw [Real.log_sqrt hSpos.le] at this; linarith
    have h1_le : (1 : ℝ) ≤ 2 * (Real.sqrt (S : ℝ) / Real.log (S : ℝ)) := by rw [mul_div_assoc', le_div_iff₀ hlogpos]; linarith
    by_cases hS4 : 4 ≤ S
    · have hsq2 : 2 ≤ Nat.sqrt S := Nat.le_sqrt.mpr (by omega)
      have hcb := primeCount_chebyshev_bound (Nat.sqrt S) hsq2
      have hsq_le : (Nat.sqrt S : ℝ) ≤ Real.sqrt (S : ℝ) := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) hSpos.le]; exact_mod_cast (by rw [sq]; exact Nat.sqrt_le S)
      have hS_cube : S ≤ (Nat.sqrt S) ^ 3 := by rw [pow_three]; nlinarith [Nat.lt_succ_sqrt S]
      have hlog_ge : Real.log (S : ℝ) / 3 ≤ Real.log (Nat.sqrt S : ℝ) := by
        have h := Real.log_le_log hSpos (by exact_mod_cast hS_cube : (S : ℝ) ≤ (Nat.sqrt S : ℝ) ^ (3 : ℕ))
        rw [Real.log_pow] at h; push_cast at h; linarith
      have hpc : (primeCount (Nat.sqrt S) : ℝ) ≤ 18 * (Real.sqrt (S : ℝ) / Real.log (S : ℝ)) := by
        calc (primeCount (Nat.sqrt S) : ℝ) ≤ 6 * (Nat.sqrt S : ℝ) / Real.log (Nat.sqrt S : ℝ) := hcb
          _ ≤ 6 * Real.sqrt (S : ℝ) / (Real.log (S : ℝ) / 3) := div_le_div₀ (by positivity) (by linarith) (by positivity) hlog_ge
          _ = 18 * (Real.sqrt (S : ℝ) / Real.log (S : ℝ)) := by ring
      linarith
    · have hsq1 : Nat.sqrt S = 1 := by interval_cases S <;> norm_num
      have hpc : primeCount (Nat.sqrt S) = 0 := by rw [hsq1]; simp [primeCount]
      rw [hpc, Nat.cast_zero, zero_add]; linarith
  have hcast : (tmBaseSieveLinear.timeOf S : ℝ) ≤ 10 ^ 13 * ((primeCount (Nat.sqrt S) + 1 : ℝ) * ((S : ℝ) + 1)) := by
    exact_mod_cast (by rw [← mul_assoc]; exact hc.1 : tmBaseSieveLinear.timeOf S ≤ 10 ^ 13 * ((primeCount (Nat.sqrt S) + 1) * (S + 1)))
  have hS1 : (S : ℝ) + 1 ≤ 2 * (S : ℝ) := by have : (2 : ℝ) ≤ S := (by exact_mod_cast hS); linarith
  have hnn : 0 ≤ (S : ℝ) * Real.sqrt (S : ℝ) / Real.log (S : ℝ) := by positivity
  rw [hsqrt_eq]
  have hstep : (tmBaseSieveLinear.timeOf S : ℝ) ≤ 40 * 10 ^ 13 * ((S : ℝ) * Real.sqrt (S : ℝ) / Real.log (S : ℝ)) :=
    calc (tmBaseSieveLinear.timeOf S : ℝ) ≤ 10 ^ 13 * ((primeCount (Nat.sqrt S) + 1 : ℝ) * ((S : ℝ) + 1)) := hcast
      _ ≤ 10 ^ 13 * ((20 * (Real.sqrt (S : ℝ) / Real.log (S : ℝ))) * (2 * (S : ℝ))) := by gcongr
      _ = 40 * 10 ^ 13 * ((S : ℝ) * Real.sqrt (S : ℝ) / Real.log (S : ℝ)) := by ring
  nlinarith

attribute [irreducible] tmBaseSieveLinear

/-! ## Section 3: Linear-Scan Segmented Sieve (`segSieveLinear`, `tmSegmentSieveLinear`) -/

private abbrev SegSt := ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)
private abbrev segStEnc : SegSt → List Bool := pairBitEnc nat4Enc nat2Enc

private lemma lss_segSt_len (x : SegSt) :
    (segStEnc x).length = 8 * (natEnc x.1.1.1).length + 4 * (natEnc x.1.1.2).length +
      4 * (natEnc x.1.2.1).length + 2 * (natEnc x.1.2.2).length +
      2 * (natEnc x.2.1).length + (natEnc x.2.2).length + 20 := by
  simp only [segStEnc, nat4Enc, nat2Enc, pairBitEnc_length]; omega

/-- One step of the linear-scan segmented sieve on `(((p, segMask), (L', R')), (S, baseMask))`. -/
def segSieveStep (x : SegSt) : SegSt ⊕ ℕ :=
  if decide (x.2.1 < x.1.1.1) || decide (x.1.1.1 = 0) then .inr x.1.1.2
  else
    let m0 := firstMultPaper x.1.2.1 x.1.1.1
    let seg' := if decide (m0 ≤ x.1.2.2) then markStrideMask x.1.1.2 (x.1.2.2 - x.1.2.1 + 1) (m0 - x.1.2.1) x.1.1.1 else x.1.1.2
    .inl (((nextUnmarkedAux x.2.2 (x.1.1.1 + 1) (x.2.1 - x.1.1.1), seg'), x.1.2), x.2)

private def segSieveAux : ℕ → SegSt → ℕ
  | 0, x => x.1.1.2
  | fuel + 1, x => match segSieveStep x with | .inr m => m | .inl x' => segSieveAux fuel x'

def segSieveLoopLinear (x : SegSt) : ℕ := segSieveAux (x.2.1 + 2 - x.1.1.1) x
def segSieveLinear (L' R' S baseMask : ℕ) : ℕ :=
  segSieveLoopLinear (((nextUnmarkedAux baseMask 2 (S - 1), 0), (L', R')), (S, baseMask))

private lemma segSieveAux_of_gt (f : ℕ) (x : SegSt) (h : x.2.1 < x.1.1.1) : segSieveAux f x = x.1.1.2 := by
  cases f with | zero => rfl | succ f => unfold segSieveAux segSieveStep; simp [h]

private lemma segSieveAux_indep (f₁ f₂ : ℕ) (x : SegSt) (h1 : x.2.1 + 2 - x.1.1.1 ≤ f₁) (h2 : x.2.1 + 2 - x.1.1.1 ≤ f₂) :
    segSieveAux f₁ x = segSieveAux f₂ x := by
  induction f₁ generalizing f₂ x with
  | zero => rw [segSieveAux_of_gt 0 x (by omega), segSieveAux_of_gt f₂ x (by omega)]
  | succ f₁ ih =>
    cases f₂ with
    | zero => rw [segSieveAux_of_gt (f₁ + 1) x (by omega), segSieveAux_of_gt 0 x (by omega)]
    | succ f₂ =>
      unfold segSieveAux; cases hs : segSieveStep x with
      | inr _ => rfl
      | inl x' =>
        unfold segSieveStep at hs; split_ifs at hs with hc; cases hs
        have hge := nextUnmarkedAux_ge x.2.2 (x.1.1.1 + 1) (x.2.1 - x.1.1.1)
        have hle : x.1.1.1 ≤ x.2.1 := by by_contra h; simp [show x.2.1 < x.1.1.1 by omega] at hc
        exact ih f₂ _ (by dsimp only; omega) (by dsimp only; omega)

private lemma segSieveLoopLinear_step (x : SegSt) :
    match segSieveStep x with | .inr m => m = segSieveLoopLinear x | .inl x' => segSieveLoopLinear x' = segSieveLoopLinear x := by
  cases hs : segSieveStep x with
  | inr m =>
    unfold segSieveLoopLinear
    by_cases h : x.1.1.1 ≤ x.2.1 + 1
    · rw [show x.2.1 + 2 - x.1.1.1 = (x.2.1 + 1 - x.1.1.1) + 1 by omega, segSieveAux, hs]
    · unfold segSieveStep at hs; simp [show x.2.1 < x.1.1.1 by omega] at hs
      rw [show x.2.1 + 2 - x.1.1.1 = 0 by omega, segSieveAux, hs]
  | inl x' =>
    have hs0 := hs; unfold segSieveStep at hs; split_ifs at hs with hc; cases hs
    have hge := nextUnmarkedAux_ge x.2.2 (x.1.1.1 + 1) (x.2.1 - x.1.1.1)
    have hle : x.1.1.1 ≤ x.2.1 := by by_contra h; simp [show x.2.1 < x.1.1.1 by omega] at hc
    unfold segSieveLoopLinear
    conv_rhs => rw [show x.2.1 + 2 - x.1.1.1 = (x.2.1 + 1 - x.1.1.1) + 1 by omega, segSieveAux, hs0]
    exact segSieveAux_indep _ _ _ le_rfl (by dsimp only; omega)

private def SegInv (L' R' S p seg : ℕ) : Prop :=
  2 ≤ p ∧ p ≤ S + 1 ∧ (natEnc seg).length ≤ R' - L' + 1 ∧
  (∀ i ≤ R' - L', seg.testBit i = true ↔ ∃ q, 2 ≤ q ∧ q < p ∧ q.Prime ∧ q * q ≤ L' + i ∧ q ∣ (L' + i)) ∧
  (p ≤ S → (baseSieveMaskLinear S).testBit p = false)

private lemma segInv_step {L' R' S p seg : ℕ} (hS : 2 ≤ S) (hLR : L' ≤ R') (hinv : SegInv L' R' S p seg) (hp : p ≤ S) :
    let m0 := firstMultPaper L' p
    let seg' := if decide (m0 ≤ R') then markStrideMask seg (R' - L' + 1) (m0 - L') p else seg
    let p' := nextUnmarkedAux (baseSieveMaskLinear S) (p + 1) (S - p)
    SegInv L' R' S p' seg' := by
  intro m0 seg' p'
  have hbase := (baseSieveMaskLinear_correct hS).2
  have hpP : p.Prime := ((hbase p hp).mp (hinv.2.2.2.2 hp)).2
  have hp1 : 1 ≤ p := by have := hinv.1; omega
  have hlen' : (natEnc seg').length ≤ R' - L' + 1 := by
    dsimp only [seg']; split_ifs
    · exact le_trans (natEnc_length_markStrideMask_le _ _ _ _) (max_le hinv.2.2.1 le_rfl)
    · exact hinv.2.2.1
  have hseg' : ∀ i ≤ R' - L', seg'.testBit i = true ↔ ∃ q, 2 ≤ q ∧ q ≤ p ∧ q.Prime ∧ q * q ≤ L' + i ∧ q ∣ (L' + i) := by
    intro i hi; dsimp only [seg']
    have hm0L := firstMultPaper_ge_L (L' := L') hp1
    have hm0sq := firstMultPaper_ge_sq L' p
    have hm0dvd := firstMultPaper_dvd L' p
    by_cases hmR : m0 ≤ R'
    · simp only [hmR, decide_true, ↓reduceIte]; rw [markStrideMask_testBit hp1 i]
      by_cases hhit : m0 - L' ≤ i ∧ (i - (m0 - L')) % p = 0
      · simp only [show i < R' - L' + 1 by omega, hhit.1, hhit.2, and_self, ↓reduceIte, true_iff]
        refine ⟨p, hpP.two_le, le_rfl, hpP, by omega, ?_⟩
        have hmod : (L' + i - m0) % p = 0 := by rw [show L' + i - m0 = i - (m0 - L') by omega]; exact hhit.2
        have hd := Nat.dvd_add (Nat.dvd_of_mod_eq_zero hmod) hm0dvd
        rwa [Nat.sub_add_cancel (by omega)] at hd
      · have hcond : ¬ (i < R' - L' + 1 ∧ m0 - L' ≤ i ∧ (i - (m0 - L')) % p = 0) := fun h => hhit ⟨h.2.1, h.2.2⟩
        simp only [hcond, ↓reduceIte, hinv.2.2.2.1 i hi]; constructor
        · rintro ⟨q, hq2, hqp, hqP, hqsq, hqd⟩; exact ⟨q, hq2, le_of_lt hqp, hqP, hqsq, hqd⟩
        · rintro ⟨q, hq2, hqp, hqP, hqsq, hqd⟩
          rcases eq_or_lt_of_le hqp with rfl | hlt
          · exfalso; have hle := firstMultPaper_minimal (L' := L') hp1 (by omega) hqsq hqd
            have hsub : i - (m0 - L') = (L' + i) - m0 := by dsimp only [m0] at *; omega
            exact hhit ⟨by dsimp only [m0] at *; omega, by rw [hsub]; exact Nat.mod_eq_zero_of_dvd (Nat.dvd_sub hqd hm0dvd)⟩
          · exact ⟨q, hq2, hlt, hqP, hqsq, hqd⟩
    · simp only [hmR, decide_false, Bool.false_eq_true, ↓reduceIte, hinv.2.2.2.1 i hi]; constructor
      · rintro ⟨q, hq2, hqp, hqP, hqsq, hqd⟩; exact ⟨q, hq2, le_of_lt hqp, hqP, hqsq, hqd⟩
      · rintro ⟨q, hq2, hqp, hqP, hqsq, hqd⟩
        rcases eq_or_lt_of_le hqp with rfl | hlt
        · exfalso; have := firstMultPaper_minimal (L' := L') hp1 (by omega) hqsq hqd; dsimp only [m0] at *; omega
        · exact ⟨q, hq2, hlt, hqP, hqsq, hqd⟩
  have hp'ge := nextUnmarkedAux_ge (baseSieveMaskLinear S) (p + 1) (S - p)
  have hp'le : p' ≤ S + 1 := by have := nextUnmarkedAux_le (baseSieveMaskLinear S) (p + 1) (S - p); omega
  refine ⟨by omega, hp'le, hlen', ?_, fun hle => nextUnmarkedAux_unmarked_of_lt _ (p + 1) (S - p) (by omega)⟩
  intro i hi; rw [hseg' i hi]; constructor
  · rintro ⟨q, hq2, hqp, hqP, hqsq, hqd⟩; exact ⟨q, hq2, by omega, hqP, hqsq, hqd⟩
  · rintro ⟨q, hq2, hqp, hqP, hqsq, hqd⟩
    by_cases hle : q ≤ p
    · exact ⟨q, hq2, hle, hqP, hqsq, hqd⟩
    · exfalso; have hmt := nextUnmarkedAux_marked_lt (baseSieveMaskLinear S) (p + 1) (S - p) q (by omega) hqp
      have hmf := (hbase q (by omega)).mpr ⟨hq2, hqP⟩; rw [hmf] at hmt; cases hmt

private lemma segSieveAux_of_inv {H L' R' S p seg fuel : ℕ} (hS : S = max 2 (Nat.sqrt H)) (hL2 : 2 ≤ L')
    (hLR : L' ≤ R') (hRH : R' ≤ H) (hinv : SegInv L' R' S p seg) (hf : S + 2 - p ≤ fuel) :
    (natEnc (segSieveAux fuel (((p, seg), (L', R')), (S, baseSieveMaskLinear S)))).length ≤ R' - L' + 1 ∧
    ∀ i ≤ R' - L', (segSieveAux fuel (((p, seg), (L', R')), (S, baseSieveMaskLinear S))).testBit i = false ↔ (L' + i).Prime := by
  have hS2 : 2 ≤ S := by omega
  induction fuel generalizing p seg with
  | zero => have := hinv.2.1; omega
  | succ fuel ih =>
    unfold segSieveAux segSieveStep
    by_cases hp : S < p
    · simp only [hp, decide_true, Bool.true_or, ↓reduceIte]
      refine ⟨hinv.2.2.1, fun i hi => ?_⟩
      rw [Bool.eq_false_iff, ne_eq, hinv.2.2.2.1 i hi]; push Not; constructor
      · intro hno; by_contra hnp
        have hmf := Nat.minFac_prime (by omega : L' + i ≠ 1)
        have hsq : (L' + i).minFac * (L' + i).minFac ≤ L' + i := by rw [← sq]; exact Nat.minFac_sq_le_self (by omega) hnp
        have hleS : (L' + i).minFac ≤ S := le_trans (Nat.le_sqrt.mpr (le_trans hsq (by omega : L' + i ≤ H))) (by rw [hS]; exact le_max_right _ _)
        exact hno (L' + i).minFac hmf.two_le (by omega) hmf hsq (Nat.minFac_dvd _)
      · intro hP q _ _ hqP _ hqd; rcases hP.eq_one_or_self_of_dvd q hqd with rfl | rfl <;> nlinarith [hqP.two_le]
    · have hp0 : p ≠ 0 := by have := hinv.1; omega
      simp only [hp, decide_false, hp0, Bool.false_or]
      have hinv' := segInv_step hS2 hLR hinv (by omega)
      have hge := nextUnmarkedAux_ge (baseSieveMaskLinear S) (p + 1) (S - p)
      exact ih hinv' (by omega)

/-- **Exact primality of `segSieveLinear`**: for `2 ≤ H`, `S = max 2 (Nat.sqrt H)`,
`2 ≤ L' ≤ R' ≤ H`, and `i ≤ R' - L'`, bit `i` is `false` iff `(L' + i).Prime`. -/
theorem segSieveLinear_correct {H L' R' S : ℕ} (hS : S = max 2 (Nat.sqrt H)) (hL2 : 2 ≤ L') (hLR : L' ≤ R') (hRH : R' ≤ H) :
    (natEnc (segSieveLinear L' R' S (baseSieveMaskLinear S))).length ≤ R' - L' + 1 ∧
    ∀ i ≤ R' - L', (segSieveLinear L' R' S (baseSieveMaskLinear S)).testBit i = false ↔ (L' + i).Prime := by
  have hS2 : 2 ≤ S := by omega
  have hbase := (baseSieveMaskLinear_correct hS2).2
  have hp0ge := nextUnmarkedAux_ge (baseSieveMaskLinear S) 2 (S - 1)
  have hp0le : nextUnmarkedAux (baseSieveMaskLinear S) 2 (S - 1) ≤ S + 1 := by
    have := nextUnmarkedAux_le (baseSieveMaskLinear S) 2 (S - 1); omega
  have hinv0 : SegInv L' R' S (nextUnmarkedAux (baseSieveMaskLinear S) 2 (S - 1)) 0 := by
    refine ⟨hp0ge, hp0le, by simp [natEnc_zero], ?_, fun hle => nextUnmarkedAux_unmarked_of_lt _ 2 (S - 1) (by omega)⟩
    intro i _; simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff, not_exists]
    rintro q ⟨hq2, hqlt, hqP, _, _⟩
    have hmt := nextUnmarkedAux_marked_lt (baseSieveMaskLinear S) 2 (S - 1) q hq2 hqlt
    have hmf := (hbase q (by omega)).mpr ⟨hq2, hqP⟩; rw [hmf] at hmt; cases hmt
  exact segSieveAux_of_inv hS hL2 hLR hRH hinv0 le_rfl

private noncomputable def sgP1 : TM2Spec segStEnc natEnc (fun x => x.1.1.1) := TM2Spec.comp (f := Prod.fst) (TM2Spec.fst nat4Enc nat2Enc) lssP4_1
private noncomputable def sgP2 : TM2Spec segStEnc natEnc (fun x => x.1.1.2) := TM2Spec.comp (f := Prod.fst) (TM2Spec.fst nat4Enc nat2Enc) lssP4_2
private noncomputable def sgP3 : TM2Spec segStEnc natEnc (fun x => x.1.2.1) := TM2Spec.comp (f := Prod.fst) (TM2Spec.fst nat4Enc nat2Enc) lssP4_3
private noncomputable def sgP4 : TM2Spec segStEnc natEnc (fun x => x.1.2.2) := TM2Spec.comp (f := Prod.fst) (TM2Spec.fst nat4Enc nat2Enc) lssP4_4
private noncomputable def sgP5 : TM2Spec segStEnc natEnc (fun x => x.2.1) := TM2Spec.comp (f := Prod.snd) (TM2Spec.snd nat4Enc nat2Enc) (TM2Spec.fst natEnc natEnc)
private noncomputable def sgP6 : TM2Spec segStEnc natEnc (fun x => x.2.2) := TM2Spec.comp (f := Prod.snd) (TM2Spec.snd nat4Enc nat2Enc) (TM2Spec.snd natEnc natEnc)

private lemma sgP_cost (x : SegSt) {Bs : ℕ} (h1 : (natEnc x.1.1.1).length ≤ Bs) (h2 : (natEnc x.1.1.2).length ≤ Bs)
    (h3 : (natEnc x.1.2.1).length ≤ Bs) (h4 : (natEnc x.1.2.2).length ≤ Bs) (h5 : (natEnc x.2.1).length ≤ Bs)
    (h6 : (natEnc x.2.2).length ≤ Bs) (hBs : 1 ≤ Bs) :
    (sgP1.timeOf x ≤ 1100 * Bs ∧ sgP1.spaceOf x ≤ 300 * Bs) ∧ (sgP2.timeOf x ≤ 1100 * Bs ∧ sgP2.spaceOf x ≤ 300 * Bs) ∧
    (sgP3.timeOf x ≤ 1100 * Bs ∧ sgP3.spaceOf x ≤ 300 * Bs) ∧ (sgP4.timeOf x ≤ 1100 * Bs ∧ sgP4.spaceOf x ≤ 300 * Bs) ∧
    (sgP5.timeOf x ≤ 1100 * Bs ∧ sgP5.spaceOf x ≤ 300 * Bs) ∧ (sgP6.timeOf x ≤ 1100 * Bs ∧ sgP6.spaceOf x ≤ 300 * Bs) := by
  rcases lssP4_cost x.1 h1 h2 h3 h4 hBs with ⟨p1, p2, p3, p4⟩
  have f1 := lss_comp_ts (TM2Spec.fst nat4Enc nat2Enc) lssP4_1 x ⟨le_rfl, le_rfl⟩ p1
  have f2 := lss_comp_ts (TM2Spec.fst nat4Enc nat2Enc) lssP4_2 x ⟨le_rfl, le_rfl⟩ p2
  have f3 := lss_comp_ts (TM2Spec.fst nat4Enc nat2Enc) lssP4_3 x ⟨le_rfl, le_rfl⟩ p3
  have f4 := lss_comp_ts (TM2Spec.fst nat4Enc nat2Enc) lssP4_4 x ⟨le_rfl, le_rfl⟩ p4
  have f5 := lss_comp_ts (TM2Spec.snd nat4Enc nat2Enc) (TM2Spec.fst natEnc natEnc) x ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
  have f6 := lss_comp_ts (TM2Spec.snd nat4Enc nat2Enc) (TM2Spec.snd natEnc natEnc) x ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
  simp only [tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf, tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf, pairBitEnc_length] at f1 f2 f3 f4 f5 f6
  exact ⟨⟨le_trans f1.1 (by omega), le_trans f1.2 (by omega)⟩, ⟨le_trans f2.1 (by omega), le_trans f2.2 (by omega)⟩,
         ⟨le_trans f3.1 (by omega), le_trans f3.2 (by omega)⟩, ⟨le_trans f4.1 (by omega), le_trans f4.2 (by omega)⟩,
         ⟨le_trans f5.1 (by omega), le_trans f5.2 (by omega)⟩, ⟨le_trans f6.1 (by omega), le_trans f6.2 (by omega)⟩⟩

private noncomputable def sgStop : TM2Spec segStEnc boolBitEnc (fun x => if decide (x.2.1 < x.1.1.1) then true else decide (x.1.1.1 = 0)) :=
  TM2Spec.cond (TM2Spec.comp (TM2Spec.pair sgP5 sgP1) tmNatLt) (TM2Spec.const segStEnc boolBitEnc true)
    (TM2Spec.comp (TM2Spec.pair sgP1 (TM2Spec.const segStEnc natEnc 0)) tmNatEq)
private noncomputable def sgM0 : TM2Spec segStEnc natEnc (fun x => firstMultPaper x.1.2.1 x.1.1.1) :=
  TM2Spec.comp (TM2Spec.pair sgP3 sgP1) tmFirstMultPaper
private noncomputable def sgMark : TM2Spec segStEnc natEnc (fun x => markStrideMask x.1.1.2 (x.1.2.2 - x.1.2.1 + 1) (firstMultPaper x.1.2.1 x.1.1.1 - x.1.2.1) x.1.1.1) :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.pair sgP2 (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair sgP4 sgP3) tmNatSub) (TM2Spec.const segStEnc natEnc 1)) tmNatAdd))
    (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair sgM0 sgP3) tmNatSub) sgP1)) tmMarkStride
private noncomputable def sgMask' : TM2Spec segStEnc natEnc (fun x => if decide (firstMultPaper x.1.2.1 x.1.1.1 ≤ x.1.2.2) then markStrideMask x.1.1.2 (x.1.2.2 - x.1.2.1 + 1) (firstMultPaper x.1.2.1 x.1.1.1 - x.1.2.1) x.1.1.1 else x.1.1.2) :=
  TM2Spec.cond (TM2Spec.comp (TM2Spec.pair sgM0 sgP4) tmNatLe) sgMark sgP2
private noncomputable def sgP' : TM2Spec segStEnc natEnc (fun x => nextUnmarkedAux x.2.2 (x.1.1.1 + 1) (x.2.1 - x.1.1.1)) :=
  TM2Spec.comp (TM2Spec.pair sgP6 (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair sgP1 (TM2Spec.const segStEnc natEnc 1)) tmNatAdd)
    (TM2Spec.comp (TM2Spec.pair sgP5 sgP1) tmNatSub))) tmNextUnmarkedAux
private noncomputable def sgNext : TM2Spec segStEnc (sumBitEnc segStEnc natEnc) (fun x =>
    .inl (((nextUnmarkedAux x.2.2 (x.1.1.1 + 1) (x.2.1 - x.1.1.1),
      if decide (firstMultPaper x.1.2.1 x.1.1.1 ≤ x.1.2.2) then markStrideMask x.1.1.2 (x.1.2.2 - x.1.2.1 + 1) (firstMultPaper x.1.2.1 x.1.1.1 - x.1.2.1) x.1.1.1 else x.1.1.2),
      x.1.2), x.2)) :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.pair (TM2Spec.pair sgP' sgMask') (TM2Spec.comp (TM2Spec.fst nat4Enc nat2Enc) (TM2Spec.snd nat2Enc nat2Enc)))
    (TM2Spec.snd nat4Enc nat2Enc)) (tmInl segStEnc natEnc)
private noncomputable def sgDone : TM2Spec segStEnc (sumBitEnc segStEnc natEnc) (fun x => .inr x.1.1.2) :=
  TM2Spec.comp sgP2 (tmInr segStEnc natEnc)

private noncomputable def segStepTM : TM2Spec segStEnc (sumBitEnc segStEnc natEnc) segSieveStep :=
  (TM2Spec.cond sgStop sgDone sgNext).weaken (fun x => by unfold segSieveStep; cases h : decide (x.2.1 < x.1.1.1) <;> simp)
    (TM2Spec.cond sgStop sgDone sgNext).timeOf (TM2Spec.cond sgStop sgDone sgNext).spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma sgM0_len {L' p Bs : ℕ} (hL : (natEnc L').length ≤ Bs) (hP : (natEnc p).length ≤ Bs) (hBs : 1 ≤ Bs) :
    (natEnc (firstMultPaper L' p)).length ≤ 6 * Bs := by
  unfold firstMultPaper
  have h1 : (natEnc (p * p)).length ≤ 2 * Bs := le_trans (natEnc_length_mul_le _ _) (by omega)
  have hadd : (natEnc (L' + p)).length ≤ 2 * Bs := le_trans (natEnc_length_add_le L' p) (by omega)
  have hdiv : (natEnc ((L' + p - 1) / p)).length ≤ 2 * Bs := le_trans (natEnc_length_div_le _ _) (le_trans (natEnc_length_sub_le _ _) hadd)
  have h2 : (natEnc (((L' + p - 1) / p) * p)).length ≤ 4 * Bs := le_trans (natEnc_length_mul_le _ _) (by omega)
  rcases le_or_gt (p * p) (((L' + p - 1) / p) * p) with h | h
  · rw [Nat.max_eq_right h]; omega
  · rw [Nat.max_eq_left (le_of_lt h)]; omega

private lemma sgMark_cost (x : SegSt) {Bs Bt : ℕ} (hp1 : 1 ≤ x.1.1.1) (hple : x.1.1.1 ≤ x.2.1)
    (hP : (natEnc x.1.1.1).length ≤ Bs) (hM : (natEnc x.1.1.2).length ≤ Bs) (hL : (natEnc x.1.2.1).length ≤ Bs)
    (hR : (natEnc x.1.2.2).length ≤ Bs) (hS : x.2.1 + 1 ≤ Bs) (hBM : (natEnc x.2.2).length ≤ Bs)
    (hLen : x.1.2.2 - x.1.2.1 + 1 ≤ Bs) (hBsBt : Bs ≤ Bt)
    (hM0 : sgM0.timeOf x ≤ 500000000000 * Bt ∧ sgM0.spaceOf x ≤ 4000000 * Bs) :
    sgMark.timeOf x ≤ 30000000000000 * Bt ∧ sgMark.spaceOf x ≤ 10000000 * Bs := by
  have hBs1 : 1 ≤ Bs := by omega
  have hSL : (natEnc x.2.1).length ≤ Bs := le_trans (natEnc_length_le_self _) (by omega)
  have hxL : (segStEnc x).length ≤ 41 * Bs := by rw [lss_segSt_len]; omega
  rcases sgP_cost x hP hM hL hR hSL hBM hBs1 with ⟨hp1c, hp2, hp3, hp4, _, _⟩
  have hm0L : (natEnc (firstMultPaper x.1.2.1 x.1.1.1)).length ≤ 6 * Bs := sgM0_len hL hP hBs1
  have hOffL : (natEnc (firstMultPaper x.1.2.1 x.1.1.1 - x.1.2.1)).length ≤ 6 * Bs := le_trans (natEnc_length_sub_le _ _) hm0L
  have hLenL : (natEnc (x.1.2.2 - x.1.2.1 + 1)).length ≤ Bs := le_trans (natEnc_length_le_self _) hLen
  have hSubL : (natEnc (x.1.2.2 - x.1.2.1)).length ≤ Bs := le_trans (natEnc_length_sub_le _ _) hR
  have hSub := lss_comp_ts (TM2Spec.pair sgP4 sgP3) tmNatSub x (lss_pair_ts sgP4 sgP3 x hp4 hp3) ⟨tmNatSub_timeOf_le _, tmNatSub_spaceOf_le _⟩
  have hL1 := lss_comp_ts (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair sgP4 sgP3) tmNatSub) (TM2Spec.const segStEnc natEnc 1)) tmNatAdd x
    (lss_pair_ts _ _ x hSub ⟨le_rfl, le_rfl⟩) ⟨tmNatAdd_timeOf_le _, tmNatAdd_spaceOf_le _⟩
  have hOff := lss_comp_ts (TM2Spec.pair sgM0 sgP3) tmNatSub x (lss_pair_ts sgM0 sgP3 x hM0 hp3) ⟨tmNatSub_timeOf_le _, tmNatSub_spaceOf_le _⟩
  simp only [tm2Spec_const_timeOf, tm2Spec_const_spaceOf, pairBitEnc_length, natEnc_length_one] at hSub hL1 hOff
  have hL1' : (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair sgP4 sgP3) tmNatSub) (TM2Spec.const segStEnc natEnc 1)) tmNatAdd).timeOf x ≤ 400000 * Bs ∧
      (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair sgP4 sgP3) tmNatSub) (TM2Spec.const segStEnc natEnc 1)) tmNatAdd).spaceOf x ≤ 100000 * Bs := ⟨le_trans hL1.1 (by omega), le_trans hL1.2 (by omega)⟩
  have hOff' : (TM2Spec.comp (TM2Spec.pair sgM0 sgP3) tmNatSub).timeOf x ≤ 3000000000000 * Bt ∧
      (TM2Spec.comp (TM2Spec.pair sgM0 sgP3) tmNatSub).spaceOf x ≤ 5000000 * Bs := ⟨le_trans hOff.1 (by omega), le_trans hOff.2 (by omega)⟩
  have hMS : tmMarkStride.timeOf ((x.1.1.2, x.1.2.2 - x.1.2.1 + 1), (firstMultPaper x.1.2.1 x.1.1.1 - x.1.2.1, x.1.1.1)) ≤ 2000000 * Bs ∧
      tmMarkStride.spaceOf ((x.1.1.2, x.1.2.2 - x.1.2.1 + 1), (firstMultPaper x.1.2.1 x.1.1.1 - x.1.2.1, x.1.1.1)) ≤ 200000 * Bs := by
    have hc := tmMarkStride_cost (mask := x.1.1.2) (len := x.1.2.2 - x.1.2.1 + 1) (offset := firstMultPaper x.1.2.1 x.1.1.1 - x.1.2.1) hp1
    have hlogp : Nat.log 2 x.1.1.1 + 1 ≤ x.1.1.1 := by have := natEnc_length_eq_log2_add_one (by omega : x.1.1.1 ≠ 0); have := natEnc_length_le_self x.1.1.1; omega
    have hdiv : ((x.1.2.2 - x.1.2.1 + 1) / x.1.1.1) * (Nat.log 2 x.1.1.1 + 1) ≤ x.1.2.2 - x.1.2.1 + 1 := le_trans (Nat.mul_le_mul_left _ hlogp) (Nat.div_mul_le_self _ _)
    have hprod : ((x.1.2.2 - x.1.2.1 + 1) / x.1.1.1 + 1) * (Nat.log 2 x.1.1.1 + 1) ≤ 2 * Bs := by
      have : ((x.1.2.2 - x.1.2.1 + 1) / x.1.1.1 + 1) * (Nat.log 2 x.1.1.1 + 1) = ((x.1.2.2 - x.1.2.1 + 1) / x.1.1.1) * (Nat.log 2 x.1.1.1 + 1) + (Nat.log 2 x.1.1.1 + 1) := by ring
      omega
    exact ⟨le_trans hc.1 (by omega), le_trans hc.2 (by omega)⟩
  have h := lss_comp_ts _ tmMarkStride x (lss_pair_ts _ _ x (lss_pair_ts sgP2 _ x hp2 hL1') (lss_pair_ts _ sgP1 x hOff' hp1c)) hMS
  have hmL : (natEnc (markStrideMask x.1.1.2 (x.1.2.2 - x.1.2.1 + 1) (firstMultPaper x.1.2.1 x.1.1.1 - x.1.2.1) x.1.1.1)).length ≤ Bs := le_trans (natEnc_length_markStrideMask_le _ _ _ _) (max_le hM hLen)
  simp only [pairBitEnc_length] at h; exact ⟨le_trans h.1 (by omega), le_trans h.2 (by omega)⟩

private lemma segStepTM_cost (x : SegSt) {Bs Bt : ℕ} (hP : (natEnc x.1.1.1).length ≤ Bs) (hM : (natEnc x.1.1.2).length ≤ Bs)
    (hL : (natEnc x.1.2.1).length ≤ Bs) (hR : (natEnc x.1.2.2).length ≤ Bs) (hS : x.2.1 + 1 ≤ Bs)
    (hBM : (natEnc x.2.2).length ≤ Bs) (hLen : x.1.2.2 - x.1.2.1 + 1 ≤ Bs) (hBsBt : Bs ≤ Bt)
    (hWsq : ((natEnc x.1.2.1).length + (natEnc x.1.1.1).length + 1) ^ 2 ≤ Bt) :
    segStepTM.timeOf x ≤ 3000000000000000 * Bt ∧ segStepTM.spaceOf x ≤ 40000000 * Bs := by
  have hBs1 : 1 ≤ Bs := by omega
  have hSL : (natEnc x.2.1).length ≤ Bs := le_trans (natEnc_length_le_self _) (by omega)
  have hxL : (segStEnc x).length ≤ 41 * Bs := by rw [lss_segSt_len]; omega
  rcases sgP_cost x hP hM hL hR hSL hBM hBs1 with ⟨hp1, hp2, hp3, hp4, hp5, hp6⟩
  have hStop : sgStop.timeOf x ≤ 200000 * Bs ∧ sgStop.spaceOf x ≤ 30000 * Bs := by
    have h1 := lss_comp_ts (TM2Spec.pair sgP5 sgP1) tmNatLt x (lss_pair_ts sgP5 sgP1 x hp5 hp1) ⟨tmNatLt_timeOf_le _, tmNatLt_spaceOf_le _⟩
    have h2 := lss_comp_ts (TM2Spec.pair sgP1 (TM2Spec.const segStEnc natEnc 0)) tmNatEq x (lss_pair_ts sgP1 _ x hp1 ⟨le_rfl, le_rfl⟩) ⟨tmNatEq_timeOf_le _, tmNatEq_spaceOf_le _⟩
    simp only [tm2Spec_const_timeOf, tm2Spec_const_spaceOf, pairBitEnc_length, natEnc_length_zero, boolBitEnc, List.length_cons, List.length_nil] at h1 h2
    have hB2 : (if decide (x.2.1 < x.1.1.1) then (TM2Spec.const segStEnc boolBitEnc true).timeOf x else (TM2Spec.comp (TM2Spec.pair sgP1 (TM2Spec.const segStEnc natEnc 0)) tmNatEq).timeOf x) ≤ 40000 * Bs ∧
        (if decide (x.2.1 < x.1.1.1) then (TM2Spec.const segStEnc boolBitEnc true).spaceOf x else (TM2Spec.comp (TM2Spec.pair sgP1 (TM2Spec.const segStEnc natEnc 0)) tmNatEq).spaceOf x) ≤ 6000 * Bs := by
      constructor <;> split_ifs
      · simp only [tm2Spec_const_timeOf]; omega
      · exact le_trans h2.1 (by omega)
      · simp only [tm2Spec_const_spaceOf, boolBitEnc, List.length_cons, List.length_nil]; omega
      · exact le_trans h2.2 (by omega)
    have hc := lss_cond_ts _ _ _ x h1 hB2; simp only [boolBitEnc, List.length_cons, List.length_nil] at hc
    exact ⟨le_trans hc.1 (by omega), le_trans hc.2 (by omega)⟩
  have hStop_val : (if decide (x.2.1 < x.1.1.1) then true else decide (x.1.1.1 = 0)) = (decide (x.2.1 < x.1.1.1) || decide (x.1.1.1 = 0)) := by cases decide (x.2.1 < x.1.1.1) <;> rfl
  have hSeg'L : (natEnc (if decide (firstMultPaper x.1.2.1 x.1.1.1 ≤ x.1.2.2) then markStrideMask x.1.1.2 (x.1.2.2 - x.1.2.1 + 1) (firstMultPaper x.1.2.1 x.1.1.1 - x.1.2.1) x.1.1.1 else x.1.1.2)).length ≤ Bs := by
    split_ifs
    · exact le_trans (natEnc_length_markStrideMask_le _ _ _ _) (max_le hM hLen)
    · exact hM
  have hOutLen : (sumBitEnc segStEnc natEnc (if (if decide (x.2.1 < x.1.1.1) then true else decide (x.1.1.1 = 0)) then .inr x.1.1.2
      else .inl (((nextUnmarkedAux x.2.2 (x.1.1.1 + 1) (x.2.1 - x.1.1.1),
        if decide (firstMultPaper x.1.2.1 x.1.1.1 ≤ x.1.2.2) then markStrideMask x.1.1.2 (x.1.2.2 - x.1.2.1 + 1) (firstMultPaper x.1.2.1 x.1.1.1 - x.1.2.1) x.1.1.1 else x.1.1.2),
        x.1.2), x.2))).length ≤ 42 * Bs := by
    rw [hStop_val]; cases hs : decide (x.2.1 < x.1.1.1) || decide (x.1.1.1 = 0)
    · simp only [Bool.false_eq_true, ↓reduceIte, sumBitEnc, List.length_cons, lss_segSt_len]
      have hple : x.1.1.1 ≤ x.2.1 := by by_contra h; simp [show x.2.1 < x.1.1.1 by omega] at hs
      have hp'L : (natEnc (nextUnmarkedAux x.2.2 (x.1.1.1 + 1) (x.2.1 - x.1.1.1))).length ≤ Bs :=
        le_trans (natEnc_length_mono (nextUnmarkedAux_le _ _ _)) (le_trans (natEnc_length_le_self _) (by omega))
      omega
    · simp only [↓reduceIte, sumBitEnc, List.length_cons]; omega
  have hBranch : (if (if decide (x.2.1 < x.1.1.1) then true else decide (x.1.1.1 = 0)) then sgDone.timeOf x else sgNext.timeOf x) ≤ 1200000000000000 * Bt ∧
      (if (if decide (x.2.1 < x.1.1.1) then true else decide (x.1.1.1 = 0)) then sgDone.spaceOf x else sgNext.spaceOf x) ≤ 30000000 * Bs := by
    rw [hStop_val]; split_ifs with hs
    · have hd := lss_comp_ts sgP2 (tmInr segStEnc natEnc) x hp2 ⟨tmInr_timeOf_le _ _ _, tmInr_spaceOf_le _ _ _⟩
      simp only [sumBitEnc, List.length_cons] at hd; exact ⟨le_trans hd.1 (by omega), le_trans hd.2 (by omega)⟩
    · have hp1' : 1 ≤ x.1.1.1 := by by_contra h; simp [show x.1.1.1 = 0 by omega] at hs
      have hple : x.1.1.1 ≤ x.2.1 := by by_contra h; simp [show x.2.1 < x.1.1.1 by omega] at hs
      have hm0L := sgM0_len hL hP hBs1
      have hP1L : (natEnc (x.1.1.1 + 1)).length ≤ Bs := le_trans (natEnc_length_le_self _) (by omega)
      have hRemL : (natEnc (x.2.1 - x.1.1.1)).length ≤ Bs := le_trans (natEnc_length_le_self _) (by omega)
      have hM0 : sgM0.timeOf x ≤ 500000000000 * Bt ∧ sgM0.spaceOf x ≤ 4000000 * Bs := by
        have hfm0 := tmFirstMultPaper_cost x.1.2.1 x.1.1.1
        have hfm : tmFirstMultPaper.timeOf (x.1.2.1, x.1.1.1) ≤ 200000000000 * Bt ∧ tmFirstMultPaper.spaceOf (x.1.2.1, x.1.1.1) ≤ 3000000 * Bs :=
          ⟨le_trans hfm0.1 (by have : 2 * 10 ^ 11 = 200000000000 := (by norm_num); rw [this]; exact Nat.mul_le_mul_left _ hWsq), le_trans hfm0.2 (by omega)⟩
        have h := lss_comp_ts (TM2Spec.pair sgP3 sgP1) tmFirstMultPaper x (lss_pair_ts sgP3 sgP1 x hp3 hp1) hfm
        simp only [pairBitEnc_length] at h; exact ⟨le_trans h.1 (by omega), le_trans h.2 (by omega)⟩
      have hLe : (TM2Spec.comp (TM2Spec.pair sgM0 sgP4) tmNatLe).timeOf x ≤ 3000000000000 * Bt ∧
          (TM2Spec.comp (TM2Spec.pair sgM0 sgP4) tmNatLe).spaceOf x ≤ 5000000 * Bs := by
        have h := lss_comp_ts (TM2Spec.pair sgM0 sgP4) tmNatLe x (lss_pair_ts sgM0 sgP4 x hM0 hp4) ⟨tmNatLe_timeOf_le _, tmNatLe_spaceOf_le _⟩
        simp only [pairBitEnc_length, boolBitEnc, List.length_cons, List.length_nil] at h; exact ⟨le_trans h.1 (by omega), le_trans h.2 (by omega)⟩
      have hMark := sgMark_cost x hp1' hple hP hM hL hR hS hBM hLen hBsBt hM0
      have hMask' : sgMask'.timeOf x ≤ 70000000000000 * Bt ∧ sgMask'.spaceOf x ≤ 20000000 * Bs := by
        have hB : (if decide (firstMultPaper x.1.2.1 x.1.1.1 ≤ x.1.2.2) then sgMark.timeOf x else sgP2.timeOf x) ≤ 30000000000000 * Bt ∧
            (if decide (firstMultPaper x.1.2.1 x.1.1.1 ≤ x.1.2.2) then sgMark.spaceOf x else sgP2.spaceOf x) ≤ 10000000 * Bs :=
          ⟨by split_ifs <;> omega, by split_ifs <;> omega⟩
        have h := lss_cond_ts _ sgMark sgP2 x hLe hB; dsimp only at h; exact ⟨le_trans h.1 (by omega), le_trans h.2 (by omega)⟩
      have hp'L : (natEnc (nextUnmarkedAux x.2.2 (x.1.1.1 + 1) (x.2.1 - x.1.1.1))).length ≤ Bs :=
        le_trans (natEnc_length_mono (nextUnmarkedAux_le _ _ _)) (le_trans (natEnc_length_le_self _) (by omega))
      have hP' : sgP'.timeOf x ≤ 1000000 * Bs ∧ sgP'.spaceOf x ≤ 200000 * Bs := by
        have hP1 := lss_comp_ts (TM2Spec.pair sgP1 (TM2Spec.const segStEnc natEnc 1)) tmNatAdd x (lss_pair_ts sgP1 _ x hp1 ⟨le_rfl, le_rfl⟩) ⟨tmNatAdd_timeOf_le _, tmNatAdd_spaceOf_le _⟩
        have hRm := lss_comp_ts (TM2Spec.pair sgP5 sgP1) tmNatSub x (lss_pair_ts sgP5 sgP1 x hp5 hp1) ⟨tmNatSub_timeOf_le _, tmNatSub_spaceOf_le _⟩
        simp only [tm2Spec_const_timeOf, tm2Spec_const_spaceOf, pairBitEnc_length, natEnc_length_one] at hP1 hRm
        have hnu0 := tmNextUnmarkedAux_cost (x.2.2, (x.1.1.1 + 1, x.2.1 - x.1.1.1))
        have hnu : tmNextUnmarkedAux.timeOf (x.2.2, (x.1.1.1 + 1, x.2.1 - x.1.1.1)) ≤ 30000 * Bs ∧
            tmNextUnmarkedAux.spaceOf (x.2.2, (x.1.1.1 + 1, x.2.1 - x.1.1.1)) ≤ 3000 * Bs := ⟨le_trans hnu0.1 (by dsimp only; omega), le_trans hnu0.2 (by dsimp only; omega)⟩
        have h := lss_comp_ts _ tmNextUnmarkedAux x (lss_pair_ts sgP6 _ x hp6 (lss_pair_ts _ _ x hP1 hRm)) hnu
        simp only [pairBitEnc_length] at h; exact ⟨le_trans h.1 (by omega), le_trans h.2 (by omega)⟩
      have hLR : (TM2Spec.comp (TM2Spec.fst nat4Enc nat2Enc) (TM2Spec.snd nat2Enc nat2Enc)).timeOf x ≤ 600 * Bs ∧
          (TM2Spec.comp (TM2Spec.fst nat4Enc nat2Enc) (TM2Spec.snd nat2Enc nat2Enc)).spaceOf x ≤ 200 * Bs := by
        have h := lss_comp_ts (TM2Spec.fst nat4Enc nat2Enc) (TM2Spec.snd nat2Enc nat2Enc) x ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
        simp only [tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf, tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf, pairBitEnc_length] at h
        exact ⟨le_trans h.1 (by omega), le_trans h.2 (by omega)⟩
      have hN := lss_comp_ts _ (tmInl segStEnc natEnc) x
        (lss_pair_ts _ (TM2Spec.snd nat4Enc nat2Enc) x (lss_pair_ts _ _ x (lss_pair_ts sgP' sgMask' x hP' hMask') hLR) ⟨le_rfl, le_rfl⟩) ⟨tmInl_timeOf_le _ _ _, tmInl_spaceOf_le _ _ _⟩
      simp only [tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf, sumBitEnc, List.length_cons, pairBitEnc_length] at hN
      exact ⟨le_trans hN.1 (by omega), le_trans hN.2 (by omega)⟩
  have hfin := lss_cond_ts sgStop sgDone sgNext x hStop hBranch
  dsimp only [segStepTM, TM2Spec.weaken]; exact ⟨le_trans hfin.1 (by omega), le_trans hfin.2 (by omega)⟩

attribute [irreducible] segStepTM

def segUnmarkedCnt (bm S : ℕ) : ℕ := ((Finset.Icc 2 S).filter (fun q => bm.testBit q = false)).card
private def segFastCond (x : SegSt) : Prop :=
  x.1.1.2 = 0 ∧ 2 ≤ x.2.1 ∧ x.1.1.1 = nextUnmarkedAux x.2.2 2 (x.2.1 - 1) ∧
  x.1.2.1 ≤ (x.2.1 + 1) ^ 2 ∧ x.1.2.2 ≤ (x.2.1 + 1) ^ 2 ∧ x.1.2.2 - x.1.2.1 ≤ x.2.1 ∧ (natEnc x.2.2).length ≤ x.2.1 + 1
private instance : DecidablePred segFastCond := fun x => by unfold segFastCond; infer_instance

private lemma seg_sq_enc_len {a S : ℕ} (ha : a ≤ (S + 1) ^ 2) : (natEnc a).length ≤ 2 * (natEnc (S + 1)).length := by
  have h1 : (natEnc a).length ≤ (natEnc ((S + 1) * (S + 1))).length := natEnc_length_mono (by rw [← sq]; exact ha)
  have h2 := natEnc_length_mul_le (S + 1) (S + 1); omega

private noncomputable def segLoopTM : TM2Spec segStEnc natEnc segSieveLoopLinear :=
  let BsFn : SegSt → ℕ := fun x => max (natEnc x.1.1.2).length (x.1.2.2 - x.1.2.1 + 1) + (natEnc x.1.1.1).length +
    (natEnc x.1.2.1).length + (natEnc x.1.2.2).length + (natEnc x.2.2).length + x.2.1 + 2
  let BtFn : SegSt → ℕ := fun x => BsFn x + ((natEnc x.1.2.1).length + max (natEnc x.1.1.1).length (x.2.1 + 1) + 1) ^ 2
  let Tfn : SegSt → ℕ := fun x =>
    if segFastCond x then (segUnmarkedCnt x.2.2 x.2.1 + 1) * (7000000000000000 * (144 * (x.2.1 + 1)))
    else (x.2.1 + 2 - x.1.1.1 + 1) * (7000000000000000 * BtFn x)
  let Sfn : SegSt → ℕ := fun x =>
    if segFastCond x then 50000000 * (4 * (x.2.1 + 1)) else 50000000 * BsFn x
  tmLoopBounded segSieveLoopLinear segStepTM Tfn Sfn (fun a => by
    by_cases hf : segFastCond a
    · simp only [Tfn, Sfn, hf, ↓reduceIte]
      rcases hf with ⟨hm0, hS2, hp0, hLsq, hRsq, hLen, hBML⟩
      set S := a.2.1; set bm := a.2.2; set L' := a.1.2.1; set R' := a.1.2.2
      have hSenc := natEnc_length_le_self (S + 1)
      have hLenc : (natEnc L').length ≤ 2 * (natEnc (S + 1)).length := seg_sq_enc_len hLsq
      have hRenc : (natEnc R').length ≤ 2 * (natEnc (S + 1)).length := seg_sq_enc_len hRsq
      have hsq16 := natEnc_length_add_one_sq_le (by omega : 1 ≤ S + 1)
      refine loopTrace_of_measure_le
        (I := fun x => x.1.2 = (L', R') ∧ x.2 = (S, bm) ∧ 2 ≤ x.1.1.1 ∧ x.1.1.1 ≤ S + 1 ∧
          (natEnc x.1.1.2).length ≤ S + 1 ∧ (x.1.1.1 ≤ S → bm.testBit x.1.1.1 = false))
        (Φ := fun x => ((Finset.Icc x.1.1.1 S).filter (fun q => bm.testBit q = false)).card)
        segSieveLoopLinear (segUnmarkedCnt bm S + 1) (7000000000000000 * (144 * (S + 1))) (50000000 * (4 * (S + 1))) ?_ a
        ⟨rfl, rfl, by rw [hp0]; exact nextUnmarkedAux_ge _ _ _, by rw [hp0]; have := nextUnmarkedAux_le bm 2 (S - 1); omega,
         by rw [hm0, natEnc_zero]; simp, fun hle => by rw [hp0] at hle ⊢; exact nextUnmarkedAux_unmarked_of_lt bm 2 (S - 1) (by omega)⟩
        (by rw [hp0]; simp only [segUnmarkedCnt]; have hge := nextUnmarkedAux_ge bm 2 (S - 1)
            have hsub : (Finset.Icc (nextUnmarkedAux bm 2 (S - 1)) S).filter (fun q => bm.testBit q = false) ⊆
                (Finset.Icc 2 S).filter (fun q => bm.testBit q = false) := fun q hq => by simp only [Finset.mem_filter, Finset.mem_Icc] at hq ⊢; exact ⟨⟨by omega, hq.1.2⟩, hq.2⟩
            exact Nat.add_le_add_right (Finset.card_le_card hsub) 1)
      rintro ⟨⟨⟨p, seg⟩, lr⟩, sb⟩ ⟨hlr, hsb, hp2, hple1, hsegL, hbit⟩; dsimp only at hlr hsb hp2 hple1 hsegL hbit; subst lr; subst sb
      have hPenc : (natEnc p).length ≤ (natEnc (S + 1)).length := natEnc_length_mono hple1
      have hWsq : ((natEnc L').length + (natEnc p).length + 1) ^ 2 ≤ 144 * (S + 1) :=
        calc ((natEnc L').length + (natEnc p).length + 1) ^ 2
            ≤ (3 * ((natEnc (S + 1)).length + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ = 9 * ((natEnc (S + 1)).length + 1) ^ 2 := by ring
          _ ≤ 144 * (S + 1) := by omega
      have hbc := segStepTM_cost (((p, seg), (L', R')), (S, bm)) (Bs := 4 * (S + 1)) (Bt := 144 * (S + 1))
        (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
        (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by omega) (by dsimp only; exact hWsq)
      have hxL : (segStEnc (((p, seg), (L', R')), (S, bm))).length ≤ 41 * (4 * (S + 1)) := by
        rw [lss_segSt_len]; dsimp only; have := natEnc_length_le_self S; omega
      have hstep := segSieveLoopLinear_step (((p, seg), (L', R')), (S, bm))
      cases hs : segSieveStep (((p, seg), (L', R')), (S, bm)) with
      | inr out =>
        rw [hs] at hstep; unfold segSieveStep at hs; split_ifs at hs; cases hs; dsimp only
        exact ⟨by omega, by omega, hstep⟩
      | inl x' =>
        rw [hs] at hstep; unfold segSieveStep at hs; split_ifs at hs with hc; cases hs; dsimp only
        have hple : p ≤ S := by by_contra h; simp [show S < p by omega] at hc
        have hp'ge := nextUnmarkedAux_ge bm (p + 1) (S - p); have hp'le := nextUnmarkedAux_le bm (p + 1) (S - p)
        have hseg'L : (natEnc (if decide (firstMultPaper L' p ≤ R') then markStrideMask seg (R' - L' + 1) (firstMultPaper L' p - L') p else seg)).length ≤ S + 1 := by
          split_ifs
          · exact le_trans (natEnc_length_markStrideMask_le _ _ _ _) (max_le hsegL (by omega))
          · exact hsegL
        have hx'L : (segStEnc (((nextUnmarkedAux bm (p + 1) (S - p), if decide (firstMultPaper L' p ≤ R') then markStrideMask seg (R' - L' + 1) (firstMultPaper L' p - L') p else seg), (L', R')), (S, bm))).length ≤ 41 * (4 * (S + 1)) := by
          rw [lss_segSt_len]; dsimp only; have := natEnc_length_le_self (nextUnmarkedAux bm (p + 1) (S - p)); have := natEnc_length_le_self S; omega
        have hcard : ((Finset.Icc (nextUnmarkedAux bm (p + 1) (S - p)) S).filter (fun q => bm.testBit q = false)).card <
            ((Finset.Icc p S).filter (fun q => bm.testBit q = false)).card := by
          apply Finset.card_lt_card; rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun q hq => by simp only [Finset.mem_filter, Finset.mem_Icc] at hq ⊢; exact ⟨⟨by omega, hq.1.2⟩, hq.2⟩, fun heq => ?_⟩
          have hpMem : p ∈ (Finset.Icc p S).filter (fun q => bm.testBit q = false) := by simp [hple, hbit hple]
          rw [← heq] at hpMem; simp only [Finset.mem_filter, Finset.mem_Icc] at hpMem; omega
        exact ⟨by omega, by omega, ⟨rfl, rfl, by omega, by omega, hseg'L, fun h => nextUnmarkedAux_unmarked_of_lt bm (p + 1) (S - p) (by omega)⟩, hstep, hcard⟩
    · simp only [Tfn, Sfn, hf, ↓reduceIte]
      set Bs := BsFn a; set Bt := BtFn a
      have hBsBt : Bs ≤ Bt := by dsimp only [Bs, Bt, BtFn]; omega
      have hBs1 : 1 ≤ Bs := by dsimp only [Bs, BsFn]; omega
      have hL_Bs : (natEnc a.1.2.1).length ≤ Bs := by dsimp only [Bs, BsFn]; omega
      have hR_Bs : (natEnc a.1.2.2).length ≤ Bs := by dsimp only [Bs, BsFn]; omega
      have hS_Bs : a.2.1 + 1 ≤ Bs := by dsimp only [Bs, BsFn]; omega
      have hBM_Bs : (natEnc a.2.2).length ≤ Bs := by dsimp only [Bs, BsFn]; omega
      have hLen_Bs : a.1.2.2 - a.1.2.1 + 1 ≤ Bs := by dsimp only [Bs, BsFn]; omega
      refine loopTrace_of_measure_le
        (I := fun x => x.1.2 = a.1.2 ∧ x.2 = a.2 ∧ (natEnc x.1.1.2).length ≤ Bs ∧ (natEnc x.1.1.1).length ≤ max (natEnc a.1.1.1).length (a.2.1 + 1))
        (Φ := fun x => x.2.1 + 2 - x.1.1.1) segSieveLoopLinear (a.2.1 + 2 - a.1.1.1 + 1) (7000000000000000 * Bt) (50000000 * Bs) ?_ a
        ⟨rfl, rfl, by dsimp only [Bs, BsFn]; omega, le_max_left _ _⟩ le_rfl
      rintro ⟨⟨⟨p, seg⟩, lr⟩, sb⟩ ⟨hlr, hsb, hmB, hpM⟩; dsimp only at hlr hsb hmB hpM; subst lr; subst sb
      have hpB : (natEnc p).length ≤ Bs := le_trans hpM (max_le (by dsimp only [Bs, BsFn]; omega) hS_Bs)
      have hsum : (natEnc a.1.2.1).length + (natEnc p).length + 1 ≤ (natEnc a.1.2.1).length + max (natEnc a.1.1.1).length (a.2.1 + 1) + 1 := by omega
      have hWsq : ((natEnc a.1.2.1).length + (natEnc p).length + 1) ^ 2 ≤ Bt :=
        le_trans (Nat.pow_le_pow_left hsum 2) (by dsimp only [Bt, BtFn]; omega)
      have hbc := segStepTM_cost (((p, seg), a.1.2), a.2) (Bs := Bs) (Bt := Bt) hpB hmB hL_Bs hR_Bs hS_Bs hBM_Bs hLen_Bs hBsBt hWsq
      have hxL : (segStEnc (((p, seg), a.1.2), a.2)).length ≤ 41 * Bs := by rw [lss_segSt_len]; dsimp only; have := natEnc_length_le_self a.2.1; omega
      have hstep := segSieveLoopLinear_step (((p, seg), a.1.2), a.2)
      cases hs : segSieveStep (((p, seg), a.1.2), a.2) with
      | inr out =>
        rw [hs] at hstep; unfold segSieveStep at hs; split_ifs at hs; cases hs; dsimp only
        exact ⟨by omega, by omega, hstep⟩
      | inl x' =>
        rw [hs] at hstep; unfold segSieveStep at hs; split_ifs at hs with hc; cases hs; dsimp only
        have hple : p ≤ a.2.1 := by by_contra h; simp [show a.2.1 < p by omega] at hc
        have hge := nextUnmarkedAux_ge a.2.2 (p + 1) (a.2.1 - p); have hle := nextUnmarkedAux_le a.2.2 (p + 1) (a.2.1 - p)
        have hseg'L : (natEnc (if decide (firstMultPaper a.1.2.1 p ≤ a.1.2.2) then markStrideMask seg (a.1.2.2 - a.1.2.1 + 1) (firstMultPaper a.1.2.1 p - a.1.2.1) p else seg)).length ≤ Bs := by
          split_ifs
          · exact le_trans (natEnc_length_markStrideMask_le _ _ _ _) (max_le hmB hLen_Bs)
          · exact hmB
        have hp'M : (natEnc (nextUnmarkedAux a.2.2 (p + 1) (a.2.1 - p))).length ≤ max (natEnc a.1.1.1).length (a.2.1 + 1) :=
          le_trans (natEnc_length_le_self _) (le_trans (by omega) (le_max_right _ _))
        have hp'B : (natEnc (nextUnmarkedAux a.2.2 (p + 1) (a.2.1 - p))).length ≤ Bs := le_trans (natEnc_length_le_self _) (by omega)
        have hx'L : (segStEnc (((nextUnmarkedAux a.2.2 (p + 1) (a.2.1 - p), if decide (firstMultPaper a.1.2.1 p ≤ a.1.2.2) then markStrideMask seg (a.1.2.2 - a.1.2.1 + 1) (firstMultPaper a.1.2.1 p - a.1.2.1) p else seg), a.1.2), a.2)).length ≤ 41 * Bs := by
          rw [lss_segSt_len]; dsimp only; have := natEnc_length_le_self a.2.1; omega
        exact ⟨by omega, by omega, ⟨rfl, rfl, hseg'L, hp'M⟩, hstep, by omega⟩)

private lemma segLoopTM_fast_ts (L' R' S bm : ℕ) (hS2 : 2 ≤ S) (hLsq : L' ≤ (S + 1) ^ 2) (hRsq : R' ≤ (S + 1) ^ 2)
    (hLen : R' - L' ≤ S) (hBML : (natEnc bm).length ≤ S + 1) :
    let x0 : SegSt := (((nextUnmarkedAux bm 2 (S - 1), 0), (L', R')), (S, bm))
    segLoopTM.timeOf x0 = 4 * (segStEnc x0).length + (segUnmarkedCnt bm S + 1) * (7000000000000000 * (144 * (S + 1))) +
      4 * (natEnc (segSieveLinear L' R' S bm)).length + 14 ∧
    segLoopTM.spaceOf x0 = max (50000000 * (4 * (S + 1))) (max (segStEnc x0).length (natEnc (segSieveLinear L' R' S bm)).length) + 1 +
      (segStEnc x0).length + (natEnc (segSieveLinear L' R' S bm)).length := by
  intro x0
  have hf : segFastCond x0 := ⟨rfl, hS2, rfl, hLsq, hRsq, hLen, hBML⟩
  constructor
  · rw [segLoopTM, tmLoopBounded_timeOf]; simp only [hf, ↓reduceIte]; rfl
  · rw [segLoopTM, tmLoopBounded_spaceOf]; simp only [hf, ↓reduceIte]; rfl

attribute [irreducible] segLoopTM

private noncomputable def segInitTM : TM2Spec nat4Enc segStEnc (fun x => (((nextUnmarkedAux x.2.2 2 (x.2.1 - 1), 0), x.1), x.2)) :=
  let mP0 := TM2Spec.comp (TM2Spec.pair lssP4_4 (TM2Spec.pair (TM2Spec.const nat4Enc natEnc 2)
    (TM2Spec.comp (TM2Spec.pair lssP4_3 (TM2Spec.const nat4Enc natEnc 1)) tmNatSub))) tmNextUnmarkedAux
  TM2Spec.pair (TM2Spec.pair (TM2Spec.pair mP0 (TM2Spec.const nat4Enc natEnc 0)) (TM2Spec.fst nat2Enc nat2Enc)) (TM2Spec.snd nat2Enc nat2Enc)

/-- **Compiled linear-scan segmented sieve `tmSegmentSieveLinear : ((L', R'), (S, baseMask)) ↦ segSieveLinear L' R' S baseMask`**. -/
noncomputable def tmSegmentSieveLinear : TM2Spec nat4Enc natEnc (fun x => segSieveLinear x.1.1 x.1.2 x.2.1 x.2.2) :=
  (TM2Spec.comp segInitTM segLoopTM).weaken (fun _ => rfl)
    (TM2Spec.comp segInitTM segLoopTM).timeOf (TM2Spec.comp segInitTM segLoopTM).spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

theorem tmSegmentSieveLinear_cost {L' R' S bm : ℕ} (hS2 : 2 ≤ S) (hLsq : L' ≤ (S + 1) ^ 2) (hRsq : R' ≤ (S + 1) ^ 2)
    (hLen : R' - L' ≤ S) (hBML : (natEnc bm).length ≤ S + 1) (hOutL : (natEnc (segSieveLinear L' R' S bm)).length ≤ S + 1) :
    tmSegmentSieveLinear.timeOf ((L', R'), (S, bm)) ≤ 3 * 10 ^ 18 * (segUnmarkedCnt bm S + 1) * (S + 1) ∧
    tmSegmentSieveLinear.spaceOf ((L', R'), (S, bm)) ≤ 3 * 10 ^ 8 * (S + 1) := by
  set x := ((L', R'), (S, bm)); set B := 4 * (S + 1)
  have hSenc := natEnc_length_le_self (S + 1); have hSL := natEnc_length_le_self S
  have hLenc : (natEnc L').length ≤ B := le_trans (seg_sq_enc_len hLsq) (by dsimp only [B]; omega)
  have hRenc : (natEnc R').length ≤ B := le_trans (seg_sq_enc_len hRsq) (by dsimp only [B]; omega)
  have hxL : (nat4Enc x).length ≤ 17 * B := by rw [lss_nat4_len]; dsimp only [x, B]; omega
  have hp0L : (natEnc (nextUnmarkedAux bm 2 (S - 1))).length ≤ B :=
    le_trans (natEnc_length_le_self _) (le_trans (nextUnmarkedAux_le _ _ _) (by dsimp only [B]; omega))
  have hx0L : (segStEnc (((nextUnmarkedAux bm 2 (S - 1), 0), (L', R')), (S, bm))).length ≤ 41 * B := by
    rw [lss_segSt_len]; dsimp only [B]; simp only [natEnc_length_zero]; omega
  have hInit : segInitTM.timeOf x ≤ 2000000 * B ∧ segInitTM.spaceOf x ≤ 200000 * B := by
    rcases lssP4_cost x hLenc hRenc (by dsimp only [B, x]; omega) (by dsimp only [B, x]; omega) (by dsimp only [B]; omega) with ⟨_, _, hSt, hBt⟩
    have hSm1 := lss_comp_ts (TM2Spec.pair lssP4_3 (TM2Spec.const nat4Enc natEnc 1)) tmNatSub x (lss_pair_ts lssP4_3 _ x hSt ⟨le_rfl, le_rfl⟩) ⟨tmNatSub_timeOf_le _, tmNatSub_spaceOf_le _⟩
    have h2l : (natEnc 2).length = 2 := by decide
    have hnu0 := tmNextUnmarkedAux_cost (bm, (2, S - 1))
    have hnu : tmNextUnmarkedAux.timeOf (bm, (2, S - 1)) ≤ 30000 * B ∧ tmNextUnmarkedAux.spaceOf (bm, (2, S - 1)) ≤ 2000 * B :=
      ⟨le_trans hnu0.1 (by dsimp only [B]; omega), le_trans hnu0.2 (by dsimp only [B]; have := natEnc_length_le_self (S - 1); omega)⟩
    have hP0 := lss_comp_ts _ tmNextUnmarkedAux x (lss_pair_ts lssP4_4 _ x hBt (lss_pair_ts (TM2Spec.const nat4Enc natEnc 2) _ x ⟨le_rfl, le_rfl⟩ hSm1)) hnu
    have hP00 := lss_pair_ts _ (TM2Spec.const nat4Enc natEnc 0) x hP0 ⟨le_rfl, le_rfl⟩
    have hP01 := lss_pair_ts _ (TM2Spec.fst nat2Enc nat2Enc) x hP00 ⟨le_rfl, le_rfl⟩
    have hFull := lss_pair_ts _ (TM2Spec.snd nat2Enc nat2Enc) x hP01 ⟨le_rfl, le_rfl⟩
    simp only [tm2Spec_const_timeOf, tm2Spec_const_spaceOf, tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf, tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf,
      pairBitEnc_length, natEnc_length_zero, natEnc_length_one, h2l] at hSm1 hP0 hP00 hP01 hFull
    have hSm1L := natEnc_length_le_self (S - 1)
    exact ⟨le_trans hFull.1 (by dsimp only [B, x] at *; omega), le_trans hFull.2 (by dsimp only [B, x] at *; omega)⟩
  set P := (segUnmarkedCnt bm S + 1) * (S + 1)
  have hge1 : S + 1 ≤ P := by simp only [P]; exact Nat.le_mul_of_pos_left (S + 1) (Nat.succ_pos _)
  have hLoop : segLoopTM.timeOf (((nextUnmarkedAux bm 2 (S - 1), 0), (L', R')), (S, bm)) ≤ 1100000000000000000 * P ∧
      segLoopTM.spaceOf (((nextUnmarkedAux bm 2 (S - 1), 0), (L', R')), (S, bm)) ≤ 210000000 * (S + 1) := by
    rcases segLoopTM_fast_ts L' R' S bm hS2 hLsq hRsq hLen hBML with ⟨ht, hs⟩
    have hmul : (segUnmarkedCnt bm S + 1) * (7000000000000000 * (144 * (S + 1))) = 1008000000000000000 * P := by dsimp only [P]; ring
    have hlin : 4 * (segStEnc (((nextUnmarkedAux bm 2 (S - 1), 0), (L', R')), (S, bm))).length + 4 * (natEnc (segSieveLinear L' R' S bm)).length + 14 ≤ 1000 * (S + 1) := by dsimp only [B] at hx0L; linarith
    have hsmall : 1000 * (S + 1) ≤ 92000000000000000 * P := le_trans (Nat.mul_le_mul_right (S + 1) (by norm_num : 1000 ≤ 92000000000000000)) (Nat.mul_le_mul_left _ hge1)
    refine ⟨by rw [ht, hmul]; linarith, ?_⟩
    rw [hs]; have hmax : max (50000000 * (4 * (S + 1))) (max (segStEnc (((nextUnmarkedAux bm 2 (S - 1), 0), (L', R')), (S, bm))).length (natEnc (segSieveLinear L' R' S bm)).length) ≤ 200000000 * (S + 1) :=
      max_le (by linarith) (max_le (by dsimp only [B] at hx0L; linarith) (by linarith))
    dsimp only [B] at hx0L; linarith
  have hComp := lss_comp_ts segInitTM segLoopTM x hInit hLoop
  have hgt : 3 * 10 ^ 18 * (segUnmarkedCnt bm S + 1) * (S + 1) = 3000000000000000000 * P := by dsimp only [P]; ring
  have hgs : 3 * 10 ^ 8 * (S + 1) = 300000000 * (S + 1) := by ring
  rw [hgt, hgs]; dsimp only [tmSegmentSieveLinear, TM2Spec.weaken]
  have hOutL' : (natEnc (segSieveLoopLinear (((nextUnmarkedAux bm 2 (S - 1), 0), (L', R')), (S, bm)))).length ≤ S + 1 := hOutL
  have hBdef : B = 4 * (S + 1) := rfl
  exact ⟨le_trans hComp.1 (by dsimp only [segInitTM, x] at *; linarith), le_trans hComp.2 (by dsimp only [segInitTM, x] at *; linarith)⟩

/-- **Paper Algorithm 2 per-segment complexity**: `O(S^2 / Real.log S)` bit time and strict `O(S + 1)` working space. -/
theorem tmSegmentSieveLinear_chebyshev {H L' R' S : ℕ} (hS : S = max 2 (Nat.sqrt H)) (hL2 : 2 ≤ L') (hLR : L' ≤ R')
    (hRH : R' ≤ H) (hLen : R' - L' ≤ S) :
    (tmSegmentSieveLinear.timeOf ((L', R'), (S, baseSieveMaskLinear S)) : ℝ) ≤ 5 * 10 ^ 19 * ((S : ℝ) ^ 2 / Real.log (S : ℝ)) ∧
    tmSegmentSieveLinear.spaceOf ((L', R'), (S, baseSieveMaskLinear S)) ≤ 3 * 10 ^ 8 * (S + 1) := by
  have hS2 : 2 ≤ S := by omega
  have hHsq : H ≤ (S + 1) ^ 2 := by rw [sq]; exact le_trans (le_of_lt (Nat.lt_succ_sqrt H)) (Nat.mul_le_mul (by omega) (by omega))
  have hbm := baseSieveMaskLinear_correct hS2; have hcor := segSieveLinear_correct hS hL2 hLR hRH
  have hc := tmSegmentSieveLinear_cost hS2 (le_trans (le_trans hLR hRH) hHsq) (le_trans hRH hHsq) hLen hbm.1 (le_trans hcor.1 (by omega))
  refine ⟨?_, hc.2⟩
  have hcnt : segUnmarkedCnt (baseSieveMaskLinear S) S = primeCount S := by
    unfold segUnmarkedCnt primeCount; congr 1; apply Finset.filter_congr; intro q hq
    simp only [Finset.mem_Icc] at hq; rw [hbm.2 q hq.2]; simp [hq.1]
  have hSpos : (0 : ℝ) < S := by exact_mod_cast (by omega : 0 < S)
  have hlogpos : 0 < Real.log (S : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < S))
  have h1le : (1 : ℝ) ≤ (S : ℝ) / Real.log (S : ℝ) := by rw [le_div_iff₀ hlogpos]; have := Real.log_le_sub_one_of_pos hSpos; linarith
  have hpi : (primeCount S + 1 : ℝ) ≤ 7 * ((S : ℝ) / Real.log (S : ℝ)) := by have hcb := primeCount_chebyshev_bound S hS2; rw [mul_div_assoc] at hcb; linarith
  have hcast : (tmSegmentSieveLinear.timeOf ((L', R'), (S, baseSieveMaskLinear S)) : ℝ) ≤ 3 * 10 ^ 18 * ((primeCount S + 1 : ℝ) * ((S : ℝ) + 1)) := by
    exact_mod_cast (by rw [← hcnt, ← mul_assoc]; exact hc.1 : tmSegmentSieveLinear.timeOf ((L', R'), (S, baseSieveMaskLinear S)) ≤ 3 * 10 ^ 18 * ((primeCount S + 1) * (S + 1)))
  have hS1 : (S : ℝ) + 1 ≤ 2 * (S : ℝ) := by have : (2 : ℝ) ≤ S := (by exact_mod_cast hS2); linarith
  have hnn : 0 ≤ (S : ℝ) ^ 2 / Real.log (S : ℝ) := by positivity
  have hprod := mul_le_mul hpi hS1 (by positivity) (by positivity)
  have hstep : (tmSegmentSieveLinear.timeOf ((L', R'), (S, baseSieveMaskLinear S)) : ℝ) ≤ 42 * 10 ^ 18 * ((S : ℝ) ^ 2 / Real.log (S : ℝ)) :=
    calc (tmSegmentSieveLinear.timeOf ((L', R'), (S, baseSieveMaskLinear S)) : ℝ) ≤ 3 * 10 ^ 18 * ((primeCount S + 1 : ℝ) * ((S : ℝ) + 1)) := hcast
      _ ≤ 3 * 10 ^ 18 * ((7 * ((S : ℝ) / Real.log (S : ℝ))) * (2 * (S : ℝ))) := mul_le_mul_of_nonneg_left hprod (by norm_num)
      _ = 42 * 10 ^ 18 * ((S : ℝ) ^ 2 / Real.log (S : ℝ)) := by ring
  nlinarith

attribute [irreducible] tmSegmentSieveLinear

/-- **Paper Algorithm 2 total prime-generation bound in `H`**: summing the base sieve and all
`K = ⌈(H - 1) / S⌉` segments takes `O(H^(3/2) / Real.log H)` bit time and `O(S + 1)` space. -/
theorem alg2_total_prime_gen_bound {H : ℕ} (hH : 2 ≤ H)
    (segL segR : Fin ((H - 1 + max 2 (Nat.sqrt H) - 1) / max 2 (Nat.sqrt H)) → ℕ)
    (hseg : ∀ j, 2 ≤ segL j ∧ segL j ≤ segR j ∧ segR j ≤ H ∧ segR j - segL j ≤ max 2 (Nat.sqrt H)) :
    let S := max 2 (Nat.sqrt H)
    (tmBaseSieveLinear.timeOf S : ℝ) + ∑ j, (tmSegmentSieveLinear.timeOf ((segL j, segR j), (S, baseSieveMaskLinear S)) : ℝ) ≤
      4 * 10 ^ 20 * ((H : ℝ) ^ ((3 : ℝ) / 2) / Real.log (H : ℝ)) ∧
    tmBaseSieveLinear.spaceOf S ≤ 3 * 10 ^ 8 * (S + 1) ∧
    ∀ j, tmSegmentSieveLinear.spaceOf ((segL j, segR j), (S, baseSieveMaskLinear S)) ≤ 3 * 10 ^ 8 * (S + 1) := by
  intro S; have hS2 : 2 ≤ S := le_max_left _ _; have hSH : S ≤ H := max_le hH (Nat.sqrt_le_self H)
  have hbase := tmBaseSieveLinear_chebyshev hS2
  have hsegs : ∀ j, (tmSegmentSieveLinear.timeOf ((segL j, segR j), (S, baseSieveMaskLinear S)) : ℝ) ≤ 5 * 10 ^ 19 * ((S : ℝ) ^ 2 / Real.log (S : ℝ)) ∧
      tmSegmentSieveLinear.spaceOf ((segL j, segR j), (S, baseSieveMaskLinear S)) ≤ 3 * 10 ^ 8 * (S + 1) :=
    fun j => tmSegmentSieveLinear_chebyshev rfl (hseg j).1 (hseg j).2.1 (hseg j).2.2.1 (hseg j).2.2.2
  refine ⟨?_, le_trans hbase.2 (by omega), fun j => (hsegs j).2⟩
  have hHpos : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  have hSpos : (0 : ℝ) < S := by exact_mod_cast (by omega : 0 < S)
  have hlogH : 0 < Real.log (H : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < H))
  have hlogS : 0 < Real.log (S : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < S))
  have hH32 : (H : ℝ) ^ ((3 : ℝ) / 2) = (H : ℝ) * Real.sqrt (H : ℝ) := by
    rw [show ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hHpos, Real.rpow_one, Real.sqrt_eq_rpow]
  have hKle : (((H - 1 + S - 1) / S : ℕ) : ℝ) ≤ 2 * (H : ℝ) / (S : ℝ) := by
    rw [le_div_iff₀ hSpos]; exact_mod_cast (by have := Nat.div_mul_le_self (H - 1 + S - 1) S; omega : ((H - 1 + S - 1) / S) * S ≤ 2 * H)
  have hlog_ge : Real.log (H : ℝ) / 3 ≤ Real.log (S : ℝ) := by
    by_cases h4 : 4 ≤ H
    · have hSeq : S = Nat.sqrt H := max_eq_right (Nat.le_sqrt.mpr (by omega))
      have hHcube : H ≤ S ^ 3 := by rw [hSeq, pow_three]; have := Nat.le_sqrt.mpr (by omega : 2 * 2 ≤ H); nlinarith [Nat.lt_succ_sqrt H]
      have h := Real.log_le_log hHpos (by exact_mod_cast hHcube : (H : ℝ) ≤ (S : ℝ) ^ (3 : ℕ)); rw [Real.log_pow] at h; push_cast at h; linarith
    · have hS2eq : S = 2 := by dsimp only [S]; interval_cases H <;> norm_num
      have h := Real.log_le_log hHpos (by exact_mod_cast (by omega : H ≤ 2 ^ 2) : (H : ℝ) ≤ (2 : ℝ) ^ (2 : ℕ)); rw [Real.log_pow] at h; push_cast at h; rw [hS2eq]; push_cast; linarith
  have hS2log : ((H - 1 + S - 1) / S : ℕ) * ((S : ℝ) ^ 2 / Real.log (S : ℝ)) ≤ 6 * ((H : ℝ) ^ ((3 : ℝ) / 2) / Real.log (H : ℝ)) := by
    by_cases h4 : 4 ≤ H
    · have hSeq : S = Nat.sqrt H := max_eq_right (Nat.le_sqrt.mpr (by omega))
      have hSle : (S : ℝ) ≤ Real.sqrt (H : ℝ) := by rw [hSeq, Real.le_sqrt (Nat.cast_nonneg _) hHpos.le]; exact_mod_cast (by rw [sq]; exact Nat.sqrt_le H)
      rw [hH32]; calc (((H - 1 + S - 1) / S : ℕ) : ℝ) * ((S : ℝ) ^ 2 / Real.log (S : ℝ))
          ≤ (2 * (H : ℝ) / (S : ℝ)) * ((S : ℝ) ^ 2 / Real.log (S : ℝ)) := by gcongr
        _ = 2 * (H : ℝ) * (S : ℝ) / Real.log (S : ℝ) := by field_simp
        _ ≤ 2 * (H : ℝ) * Real.sqrt (H : ℝ) / (Real.log (H : ℝ) / 3) := div_le_div₀ (by positivity) (by gcongr) (by positivity) hlog_ge
        _ = 6 * ((H : ℝ) * Real.sqrt (H : ℝ) / Real.log (H : ℝ)) := by ring
    · have hS2eq : S = 2 := by dsimp only [S]; interval_cases H <;> norm_num
      have hK1 : (H - 1 + S - 1) / S = 1 := by rw [hS2eq]; interval_cases H <;> norm_num
      rw [hK1, Nat.cast_one, one_mul, hS2eq, hH32]; push_cast
      have hsq1 : (1 : ℝ) ≤ Real.sqrt (H : ℝ) := by rw [Real.le_sqrt (by norm_num) hHpos.le]; exact_mod_cast (by omega : 1 ≤ H)
      have h2H : (2 : ℝ) ≤ H := by exact_mod_cast hH
      have hlog2pos : (0 : ℝ) < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
      have hlogH2 : Real.log (H : ℝ) ≤ 3 * Real.log (2 : ℝ) := by rw [hS2eq] at hlog_ge; push_cast at hlog_ge; linarith
      rw [← mul_div_assoc, div_le_div_iff₀ hlog2pos hlogH]; nlinarith [mul_le_mul_of_nonneg_left hsq1 hHpos.le]
  have hbase_le : (S : ℝ) ^ ((3 : ℝ) / 2) / Real.log (S : ℝ) ≤ 3 * ((H : ℝ) ^ ((3 : ℝ) / 2) / Real.log (H : ℝ)) :=
    calc (S : ℝ) ^ ((3 : ℝ) / 2) / Real.log (S : ℝ) ≤ (H : ℝ) ^ ((3 : ℝ) / 2) / (Real.log (H : ℝ) / 3) :=
          div_le_div₀ (by positivity) (Real.rpow_le_rpow hSpos.le (by exact_mod_cast hSH) (by norm_num)) (by positivity) hlog_ge
      _ = 3 * ((H : ℝ) ^ ((3 : ℝ) / 2) / Real.log (H : ℝ)) := by ring
  have hsum : ∑ j, (tmSegmentSieveLinear.timeOf ((segL j, segR j), (S, baseSieveMaskLinear S)) : ℝ) ≤
      5 * 10 ^ 19 * ((((H - 1 + S - 1) / S : ℕ) : ℝ) * ((S : ℝ) ^ 2 / Real.log (S : ℝ))) :=
    calc ∑ j, (tmSegmentSieveLinear.timeOf ((segL j, segR j), (S, baseSieveMaskLinear S)) : ℝ)
        ≤ ∑ _j : Fin ((H - 1 + S - 1) / S), (5 * 10 ^ 19 * ((S : ℝ) ^ 2 / Real.log (S : ℝ))) := Finset.sum_le_sum fun j _ => (hsegs j).1
      _ = (((H - 1 + S - 1) / S : ℕ) : ℝ) * (5 * 10 ^ 19 * ((S : ℝ) ^ 2 / Real.log (S : ℝ))) := by simp
      _ = 5 * 10 ^ 19 * ((((H - 1 + S - 1) / S : ℕ) : ℝ) * ((S : ℝ) ^ 2 / Real.log (S : ℝ))) := by ring
  have hnn : 0 ≤ (H : ℝ) ^ ((3 : ℝ) / 2) / Real.log (H : ℝ) := by positivity
  linarith [hbase.1]

/-- **Paper Algorithm 2 total prime-generation bound in `M = bitLen n`**: for `2 ≤ M` and
`2 ≤ H ≤ 2 * M ^ 2`, total prime-generation bit time is `O(M^3 / Real.log M)` and space is `O(M)`. -/
theorem alg2_total_prime_gen_M_bound {M H : ℕ} (hM : 2 ≤ M) (hH : 2 ≤ H) (hHM : H ≤ 2 * M ^ 2)
    (segL segR : Fin ((H - 1 + max 2 (Nat.sqrt H) - 1) / max 2 (Nat.sqrt H)) → ℕ)
    (hseg : ∀ j, 2 ≤ segL j ∧ segL j ≤ segR j ∧ segR j ≤ H ∧ segR j - segL j ≤ max 2 (Nat.sqrt H)) :
    let S := max 2 (Nat.sqrt H)
    (tmBaseSieveLinear.timeOf S : ℝ) + ∑ j, (tmSegmentSieveLinear.timeOf ((segL j, segR j), (S, baseSieveMaskLinear S)) : ℝ) ≤
      12 * 10 ^ 20 * ((M : ℝ) ^ 3 / Real.log (M : ℝ)) ∧
    tmBaseSieveLinear.spaceOf S ≤ 9 * 10 ^ 8 * M ∧
    ∀ j, tmSegmentSieveLinear.spaceOf ((segL j, segR j), (S, baseSieveMaskLinear S)) ≤ 9 * 10 ^ 8 * M := by
  intro S; rcases alg2_total_prime_gen_bound hH segL segR hseg with ⟨hT, hSb, hSs⟩
  have hSM : S ≤ 2 * M := max_le (by omega) (by have := Nat.sqrt_le_sqrt (show H ≤ (2 * M) * (2 * M) by nlinarith); rwa [Nat.sqrt_eq] at this)
  refine ⟨?_, le_trans hSb (by omega), fun j => le_trans (hSs j) (by omega)⟩
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hHpos : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  have hlogM : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  have hlogH : 0 < Real.log (H : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < H))
  have hH32M : (H : ℝ) ^ ((3 : ℝ) / 2) / Real.log (H : ℝ) ≤ 3 * ((M : ℝ) ^ 3 / Real.log (M : ℝ)) := by
    by_cases hle : H ≤ M
    · have hH32 : (H : ℝ) ^ ((3 : ℝ) / 2) ≤ (M : ℝ) ^ 2 :=
        calc (H : ℝ) ^ ((3 : ℝ) / 2) ≤ (M : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow hHpos.le (by exact_mod_cast hle) (by norm_num)
          _ ≤ (M : ℝ) ^ ((2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ M)) (by norm_num)
          _ = (M : ℝ) ^ 2 := Real.rpow_two (M : ℝ)
      have hlogM_le : Real.log (M : ℝ) ≤ (M : ℝ) := by have := Real.log_le_sub_one_of_pos hMpos; linarith
      have hlogH_ge : (1 : ℝ) / 2 ≤ Real.log (H : ℝ) := by
        have h2 : Real.log (2 : ℝ) ≤ Real.log (H : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hH)
        have h05 : (1 : ℝ) / 2 ≤ Real.log (2 : ℝ) := by
          rw [Real.le_log_iff_exp_le (by norm_num)]; have := Real.exp_one_lt_d9
          have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        linarith
      calc (H : ℝ) ^ ((3 : ℝ) / 2) / Real.log (H : ℝ) ≤ (M : ℝ) ^ 2 / (1 / 2) := div_le_div₀ (by positivity) hH32 (by norm_num) hlogH_ge
        _ = 2 * (M : ℝ) ^ 2 := by ring
        _ ≤ 2 * ((M : ℝ) ^ 3 / Real.log (M : ℝ)) := by rw [mul_div_assoc', le_div_iff₀ hlogM]; nlinarith [sq_nonneg (M : ℝ)]
        _ ≤ 3 * ((M : ℝ) ^ 3 / Real.log (M : ℝ)) := by have : 0 ≤ (M : ℝ) ^ 3 / Real.log (M : ℝ) := (by positivity); linarith
    · have hlog_le : Real.log (M : ℝ) ≤ Real.log (H : ℝ) := Real.log_le_log hMpos (by exact_mod_cast (by omega : M ≤ H))
      have h2r : (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ 3 := by
        have hsq : ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = 8 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show ((3 : ℝ) / 2) * (2 : ℕ) = 3 by norm_num, Real.rpow_ofNat]; norm_num
        nlinarith [Real.rpow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) ((3 : ℝ) / 2)]
      have hH32 : (H : ℝ) ^ ((3 : ℝ) / 2) ≤ 3 * (M : ℝ) ^ 3 :=
        calc (H : ℝ) ^ ((3 : ℝ) / 2) ≤ (2 * (M : ℝ) ^ 2) ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow hHpos.le (by exact_mod_cast hHM) (by norm_num)
          _ = (2 : ℝ) ^ ((3 : ℝ) / 2) * ((M : ℝ) ^ (2 : ℝ)) ^ ((3 : ℝ) / 2) := by rw [Real.mul_rpow (by norm_num) (by positivity), Real.rpow_two]
          _ = (2 : ℝ) ^ ((3 : ℝ) / 2) * (M : ℝ) ^ 3 := by rw [← Real.rpow_mul hMpos.le]; norm_num
          _ ≤ 3 * (M : ℝ) ^ 3 := by gcongr
      calc (H : ℝ) ^ ((3 : ℝ) / 2) / Real.log (H : ℝ) ≤ 3 * (M : ℝ) ^ 3 / Real.log (M : ℝ) := div_le_div₀ (by positivity) hH32 hlogM hlog_le
        _ = 3 * ((M : ℝ) ^ 3 / Real.log (M : ℝ)) := by ring
  linarith

end PrimeDirichletTM2.TM2.ArithSubroutines
