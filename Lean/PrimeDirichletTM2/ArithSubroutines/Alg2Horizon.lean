import PrimeDirichletTM2.TapeSubroutines.BinaryArithmetic
import PrimeDirichletTM2.NumberTheory.GRHArithmetic
import PrimeDirichletTM2.ArithSubroutines.LinearScanMark

/-!
# Algorithm 2 Explicit Horizon Computation (`Alg2Horizon`)

Compiled `Turing.FinTM2` (`TM2Spec`) machines matching Paper Algorithm 2 (lines 219–220 & 271–278):

1. `tmSmallMul : TM2Spec nat2Enc natEnc (fun p => p.1 * p.2)`:
   Self-contained schoolbook multiplier in $O((|a|+|b|+1)^2)$ bit time and $O(|a|+|b|+1)$ space.
2. `tmBitLen : TM2Spec natEnc natEnc Model.bitLen`:
   Computes $L = \lfloor \log_2 n \rfloor + 1$ in $O(L)$ time and $O(L)$ space.
3. `tmHorizonTilde : TM2Spec natEnc natEnc (fun n => 2 * (Model.bitLen n) ^ 2)`:
   Computes $\widetilde{H}(n) = 2 L^2 = \mathrm{H\_tilde\_explicit}(n)$ in $O(L)$ time and space.
4. `tmHorizonH : TM2Spec natEnc natEnc (fun n => min (n - 1) (2 * (Model.bitLen n) ^ 2))`:
   Computes $H(n) = \min(n - 1, 2 L^2)$ in $O(L)$ time and space.
5. `tmHorizonS : TM2Spec natEnc natEnc (fun n => max 2 (Nat.sqrt (min (n - 1) (2 * (Model.bitLen n) ^ 2))))`:
   Computes $S(n) = \max(2, \lfloor \sqrt{H(n)} \rfloor)$ in $O(L)$ time and space.
-/

open PrimeDirichletTM2.Model
open PrimeDirichletTM2.NumberTheory
open PrimeDirichletTM2.TM2
open PrimeDirichletTM2.TM2.StackProg
open PrimeDirichletTM2.TM2.TapeSubroutines

namespace PrimeDirichletTM2.TM2.ArithSubroutines

/-! ## Section 1: Compact Combinator Cost Helpers -/

private lemma ah_nat2_len (p : ℕ × ℕ) :
    (nat2Enc p).length = 2 * (natEnc p.1).length + 2 + (natEnc p.2).length :=
  pairBitEnc_length natEnc natEnc p

private lemma ah_nat3_len (p : ℕ × (ℕ × ℕ)) :
    (nat3Enc p).length =
      2 * (natEnc p.1).length + 2 * (natEnc p.2.1).length + (natEnc p.2.2).length + 4 := by
  simp only [nat3Enc, nat2Enc, pairBitEnc_length]; omega

private lemma ah_comp_ts {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec eb ec g) (a : α)
    {t₁ t₂ s₁ s₂ : ℕ} (h₁ : M₁.timeOf a ≤ t₁ ∧ M₁.spaceOf a ≤ s₁)
    (h₂ : M₂.timeOf (f a) ≤ t₂ ∧ M₂.spaceOf (f a) ≤ s₂) :
    (TM2Spec.comp M₁ M₂).timeOf a ≤
      2 * t₁ + 2 * t₂ + 4 * (ea a).length + 4 * (eb (f a)).length + 4 * (ec (g (f a))).length + 18 ∧
    (TM2Spec.comp M₁ M₂).spaceOf a ≤
      s₁ + s₂ + 2 * (ea a).length + (eb (f a)).length + 2 * (ec (g (f a))).length + 1 := by
  have ht := tm2Spec_comp_timeOf M₁ M₂ a
  have hs := tm2Spec_comp_spaceOf_le M₁ M₂ a
  exact ⟨by omega, by omega⟩

private lemma ah_pair_ts {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ} (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec ea ec g) (a : α)
    {t₁ t₂ s₁ s₂ : ℕ} (h₁ : M₁.timeOf a ≤ t₁ ∧ M₁.spaceOf a ≤ s₁)
    (h₂ : M₂.timeOf a ≤ t₂ ∧ M₂.spaceOf a ≤ s₂) :
    (TM2Spec.pair M₁ M₂).timeOf a ≤
      2 * t₁ + 2 * t₂ + 6 * (ea a).length + 4 * (eb (f a)).length + 4 * (ec (g a)).length + 22 ∧
    (TM2Spec.pair M₁ M₂).spaceOf a ≤
      s₁ + s₂ + 3 * (ea a).length + 3 * (eb (f a)).length + 2 * (ec (g a)).length + 3 := by
  have ht := tm2Spec_pair_timeOf M₁ M₂ a
  have hs := tm2Spec_pair_spaceOf_le M₁ M₂ a
  exact ⟨by omega, by omega⟩

private lemma ah_cond_ts {α β : Type}
    {ea : α → List Bool} {eb : β → List Bool} {p : α → Bool} {f g : α → β}
    (Mt : TM2Spec ea boolBitEnc p) (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec ea eb g) (a : α)
    {tT sT tB sB : ℕ} (hT : Mt.timeOf a ≤ tT ∧ Mt.spaceOf a ≤ sT)
    (hB : (if p a then M₁.timeOf a else M₂.timeOf a) ≤ tB ∧
          (if p a then M₁.spaceOf a else M₂.spaceOf a) ≤ sB) :
    (TM2Spec.cond Mt M₁ M₂).timeOf a ≤
      2 * tT + 2 * tB + 6 * (ea a).length + 4 * (eb (if p a then f a else g a)).length + 20 ∧
    (TM2Spec.cond Mt M₁ M₂).spaceOf a ≤
      sT + sB + 3 * (ea a).length + 2 * (eb (if p a then f a else g a)).length + 1 := by
  have ht := tm2Spec_cond_timeOf Mt M₁ M₂ a
  have hs := tm2Spec_cond_spaceOf_le Mt M₁ M₂ a
  exact ⟨by omega, by omega⟩

private noncomputable def ahP3_1 : TM2Spec nat3Enc natEnc (fun p => p.1) :=
  TM2Spec.fst natEnc nat2Enc
private noncomputable def ahP3_2 : TM2Spec nat3Enc natEnc (fun p => p.2.1) :=
  TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc)
private noncomputable def ahP3_3 : TM2Spec nat3Enc natEnc (fun p => p.2.2) :=
  TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc)

private lemma ahP3_cost (p : ℕ × (ℕ × ℕ)) :
    let L := (natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1
    (ahP3_1.timeOf p ≤ 8 * L + 16 ∧ ahP3_1.spaceOf p ≤ 6 * L + 8) ∧
    (ahP3_2.timeOf p ≤ 48 * L + 70 ∧ ahP3_2.spaceOf p ≤ 24 * L + 24) ∧
    (ahP3_3.timeOf p ≤ 48 * L + 70 ∧ ahP3_3.spaceOf p ≤ 24 * L + 24) := by
  intro L
  have h2 := ah_comp_ts (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc) p ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
  have h3 := ah_comp_ts (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc) p ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
  simp only [tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf, tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf,
    ah_nat3_len, ah_nat2_len] at h2 h3
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp only [ahP3_1, tm2Spec_fst_timeOf, ah_nat2_len]; dsimp only [L]; omega
  · simp only [ahP3_1, tm2Spec_fst_spaceOf, ah_nat2_len]; dsimp only [L]; omega
  · change (TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc)).timeOf p ≤ _
    dsimp only [L]; omega
  · change (TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc)).spaceOf p ≤ _
    dsimp only [L]; omega
  · change (TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc)).timeOf p ≤ _
    dsimp only [L]; omega
  · change (TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc)).spaceOf p ≤ _
    dsimp only [L]; omega

private noncomputable def ahIsZero : TM2Spec natEnc boolBitEnc (fun n => decide (n = 0)) :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 0)) tmNatEq

private lemma ahIsZero_cost (n : ℕ) :
    ahIsZero.timeOf n ≤ 80 * ((natEnc n).length + 1) + 120 ∧
    ahIsZero.spaceOf n ≤ 24 * ((natEnc n).length + 1) + 24 := by
  have hp := ah_pair_ts (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 0) n ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
  have hc := ah_comp_ts _ tmNatEq n hp ⟨tmNatEq_timeOf_le (n, 0), tmNatEq_spaceOf_le (n, 0)⟩
  simp only [tm2Spec_id_timeOf, tm2Spec_id_spaceOf, tm2Spec_const_timeOf, tm2Spec_const_spaceOf,
    ah_nat2_len, natEnc_length_zero, boolBitEnc, List.length_singleton] at hc
  exact ⟨by exact le_trans hc.1 (by omega), by exact le_trans hc.2 (by omega)⟩

/-! ## Section 2: Self-Contained Schoolbook Multiplication (`tmSmallMul`) -/

private def smallMulStepFn (x : ℕ × (ℕ × ℕ)) : (ℕ × (ℕ × ℕ)) ⊕ ℕ :=
  if decide (x.2.2 = 0) then .inr x.1
  else .inl (if decide (x.2.2 % 2 = 1) then x.1 + x.2.1 else x.1, (2 * x.2.1, x.2.2 / 2))

private noncomputable def tmSmallMulStep :
    TM2Spec nat3Enc (sumBitEnc nat3Enc natEnc) smallMulStepFn :=
  let mAcc := TM2Spec.cond (TM2Spec.comp ahP3_3 tmNatMod2)
    (TM2Spec.comp (TM2Spec.pair ahP3_1 ahP3_2) tmNatAdd) ahP3_1
  let mNext := TM2Spec.pair mAcc
    (TM2Spec.pair (TM2Spec.comp ahP3_2 tmNatShiftL1) (TM2Spec.comp ahP3_3 tmNatShiftR1))
  TM2Spec.cond (TM2Spec.comp ahP3_3 ahIsZero)
    (TM2Spec.comp ahP3_1 (tmInr nat3Enc natEnc)) (TM2Spec.comp mNext (tmInl nat3Enc natEnc))

private lemma tmSmallMulStep_cost (x : ℕ × (ℕ × ℕ)) :
    let L := (natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
    tmSmallMulStep.timeOf x ≤ 25000 * L + 65000 ∧
    tmSmallMulStep.spaceOf x ≤ 1200 * L + 1800 := by
  intro L
  have hp := ahP3_cost x
  have hAddL := natEnc_length_add_le x.1 x.2.1
  have hShL := natEnc_length_two_mul_le x.2.1
  have hShR := natEnc_length_div_le x.2.2 2
  have hT0 := ah_comp_ts ahP3_3 ahIsZero x hp.2.2 (ahIsZero_cost x.2.2)
  have hDone := ah_comp_ts ahP3_1 (tmInr nat3Enc natEnc) x hp.1
    ⟨tmInr_timeOf_le nat3Enc natEnc x.1, tmInr_spaceOf_le nat3Enc natEnc x.1⟩
  have hMod2 := ah_comp_ts ahP3_3 tmNatMod2 x hp.2.2 ⟨tmNatMod2_timeOf_le x.2.2, tmNatMod2_spaceOf_le x.2.2⟩
  have hP12 := ah_pair_ts ahP3_1 ahP3_2 x hp.1 hp.2.1
  have hAdd := ah_comp_ts _ tmNatAdd x hP12 ⟨tmNatAdd_timeOf_le (x.1, x.2.1), tmNatAdd_spaceOf_le (x.1, x.2.1)⟩
  simp only [ah_nat3_len, ah_nat2_len, sumBitEnc, boolBitEnc, List.length_cons, List.length_nil]
    at hT0 hDone hMod2 hAdd
  let mAcc := TM2Spec.cond (TM2Spec.comp ahP3_3 tmNatMod2)
    (TM2Spec.comp (TM2Spec.pair ahP3_1 ahP3_2) tmNatAdd) ahP3_1
  let mTail := TM2Spec.pair (TM2Spec.comp ahP3_2 tmNatShiftL1) (TM2Spec.comp ahP3_3 tmNatShiftR1)
  let mStep := TM2Spec.comp (TM2Spec.pair mAcc mTail) (tmInl nat3Enc natEnc)
  have hAcc : mAcc.timeOf x ≤ 2000 * L + 3200 ∧ mAcc.spaceOf x ≤ 300 * L + 400 := by
    have h := ah_cond_ts (TM2Spec.comp ahP3_3 tmNatMod2)
      (TM2Spec.comp (TM2Spec.pair ahP3_1 ahP3_2) tmNatAdd) ahP3_1 x hMod2
      (tB := 700 * L + 1100) (sB := 180 * L + 240)
      ⟨by split_ifs <;> (dsimp only [L] at hp hAdd ⊢; omega),
       by split_ifs <;> (dsimp only [L] at hp hAdd ⊢; omega)⟩
    simp only [ah_nat3_len] at h
    exact ⟨le_trans h.1 (by split_ifs <;> (dsimp only [L] at *; omega)),
           le_trans h.2 (by split_ifs <;> (dsimp only [L] at *; omega))⟩
  have h2a := ah_comp_ts ahP3_2 tmNatShiftL1 x hp.2.1 ⟨tmNatShiftL1_timeOf_le x.2.1, tmNatShiftL1_spaceOf_le x.2.1⟩
  have hb2 := ah_comp_ts ahP3_3 tmNatShiftR1 x hp.2.2 ⟨tmNatShiftR1_timeOf_le x.2.2, tmNatShiftR1_spaceOf_le x.2.2⟩
  have hTail : mTail.timeOf x ≤ 800 * L + 1400 ∧ mTail.spaceOf x ≤ 200 * L + 260 := by
    have h := ah_pair_ts (TM2Spec.comp ahP3_2 tmNatShiftL1) (TM2Spec.comp ahP3_3 tmNatShiftR1) x h2a hb2
    simp only [ah_nat3_len] at h
    exact ⟨le_trans h.1 (by dsimp only [L] at *; omega), le_trans h.2 (by dsimp only [L] at *; omega)⟩
  have hStep : mStep.timeOf x ≤ 12000 * L + 30000 ∧ mStep.spaceOf x ≤ 800 * L + 1200 := by
    have hNext := ah_pair_ts mAcc mTail x hAcc hTail
    have h := ah_comp_ts (TM2Spec.pair mAcc mTail) (tmInl nat3Enc natEnc) x hNext
      ⟨tmInl_timeOf_le nat3Enc natEnc _, tmInl_spaceOf_le nat3Enc natEnc _⟩
    simp only [ah_nat3_len, ah_nat2_len, sumBitEnc, List.length_cons] at h
    exact ⟨le_trans h.1 (by split_ifs <;> (dsimp only [L] at *; omega)),
           le_trans h.2 (by split_ifs <;> (dsimp only [L] at *; omega))⟩
  have hAll := ah_cond_ts (TM2Spec.comp ahP3_3 ahIsZero)
    (TM2Spec.comp ahP3_1 (tmInr nat3Enc natEnc)) mStep x hT0
    (tB := 12000 * L + 30000) (sB := 800 * L + 1200)
    ⟨by split_ifs <;> (dsimp only [L] at hDone hStep ⊢; omega),
     by split_ifs <;> (dsimp only [L] at hDone hStep ⊢; omega)⟩
  simp only [ah_nat3_len] at hAll
  refine ⟨?_, ?_⟩
  · exact le_trans hAll.1 (by split_ifs <;> simp only [sumBitEnc, ah_nat3_len, List.length_cons] <;>
      (dsimp only [L] at *; omega))
  · exact le_trans hAll.2 (by split_ifs <;> simp only [sumBitEnc, ah_nat3_len, List.length_cons] <;>
      (dsimp only [L] at *; omega))

private noncomputable def tmSmallMulLoop :
    TM2Spec nat3Enc natEnc (fun x => x.1 + x.2.1 * x.2.2) :=
  let L0 : ℕ × (ℕ × ℕ) → ℕ :=
    fun x => (natEnc (x.1 + x.2.1 * x.2.2)).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
  tmLoopBounded (fun x => x.1 + x.2.1 * x.2.2) tmSmallMulStep
    (fun x => ((natEnc x.2.2).length + 1) * (200000 * L0 x + 200000))
    (fun x => 5000 * L0 x + 5000)
    (fun x0 => by
      set W := (natEnc (x0.1 + x0.2.1 * x0.2.2)).length + (natEnc x0.2.1).length + (natEnc x0.2.2).length + 1
      have hI0 : (x0.1 + x0.2.1 * x0.2.2 = x0.1 + x0.2.1 * x0.2.2) ∧
          (natEnc x0.2.1).length + (natEnc x0.2.2).length ≤ W ∧ (natEnc x0.1).length ≤ W := by
        have h2 := natEnc_length_mono (Nat.le_add_right x0.1 (x0.2.1 * x0.2.2))
        dsimp only [W]; omega
      refine loopTrace_of_measure_le
        (fun x : ℕ × (ℕ × ℕ) => x.1 + x.2.1 * x.2.2 = x0.1 + x0.2.1 * x0.2.2 ∧
          (natEnc x.2.1).length + (natEnc x.2.2).length ≤ W ∧ (natEnc x.1).length ≤ W)
        (fun x => (natEnc x.2.2).length) (fun x => x.1 + x.2.1 * x.2.2)
        ((natEnc x0.2.2).length + 1) (200000 * W + 200000) (5000 * W + 5000)
        (fun x hx => by
          rcases hx with ⟨hinv, hab, hacc⟩
          have hW1 : 1 ≤ W := by dsimp only [W]; omega
          have hLx : (natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1 ≤ 3 * W := by omega
          have hC := tmSmallMulStep_cost x
          have hAddL := natEnc_length_add_le x.1 x.2.1
          have hShL := natEnc_length_two_mul_le x.2.1
          have hShR := natEnc_length_div_le x.2.2 2
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [smallMulStepFn]; split_ifs <;> simp only [ah_nat3_len] <;> omega
          · dsimp only [smallMulStepFn]; split_ifs <;> simp only [ah_nat3_len] <;> omega
          · dsimp only [smallMulStepFn]
            by_cases hb0 : x.2.2 = 0
            · simp [hb0]
            · simp only [decide_eq_false hb0, Bool.false_eq_true, ↓reduceIte]
              have hblen : (natEnc (x.2.2 / 2)).length + 1 = (natEnc x.2.2).length := by
                rw [natEnc_cons_div_mod hb0, List.length_cons]
              have hnext_inv :
                  (if decide (x.2.2 % 2 = 1) = true then x.1 + x.2.1 else x.1) +
                    2 * x.2.1 * (x.2.2 / 2) = x.1 + x.2.1 * x.2.2 := by
                rcases Nat.mod_two_eq_zero_or_one x.2.2 with h0 | h1
                · simp only [h0, zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte]
                  have : 2 * (x.2.2 / 2) = x.2.2 := by omega
                  calc x.1 + 2 * x.2.1 * (x.2.2 / 2) = x.1 + x.2.1 * (2 * (x.2.2 / 2)) := by ring
                    _ = x.1 + x.2.1 * x.2.2 := by rw [this]
                · simp only [h1, decide_true, ↓reduceIte]
                  have : 2 * (x.2.2 / 2) + 1 = x.2.2 := by omega
                  calc x.1 + x.2.1 + 2 * x.2.1 * (x.2.2 / 2) = x.1 + x.2.1 * (2 * (x.2.2 / 2) + 1) := by ring
                    _ = x.1 + x.2.1 * x.2.2 := by rw [this]
              refine ⟨⟨hnext_inv.trans hinv, by omega, ?_⟩, hnext_inv, by omega⟩
              have := natEnc_length_mono (by omega :
                (if decide (x.2.2 % 2 = 1) = true then x.1 + x.2.1 else x.1) ≤ x0.1 + x0.2.1 * x0.2.2)
              dsimp only [W]; omega)
        x0 hI0 le_rfl)

/-- Self-contained schoolbook binary multiplication `(a, b) ↦ a * b` in $O((|a|+|b|+1)^2)$
bit time and $O(|a|+|b|+1)$ working space. -/
noncomputable def tmSmallMul : TM2Spec nat2Enc natEnc (fun p => p.1 * p.2) :=
  let mFull := TM2Spec.comp
    (TM2Spec.pair (TM2Spec.const nat2Enc natEnc 0) (TM2Spec.id nat2Enc)) tmSmallMulLoop
  mFull.weaken (fun p => by simp) mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

theorem tmSmallMul_cost (p : ℕ × ℕ) :
    tmSmallMul.timeOf p ≤
      2000000 * ((natEnc p.1).length + (natEnc p.2).length + 1) ^ 2 + 2000000 ∧
    tmSmallMul.spaceOf p ≤
      12000 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 12000 := by
  let L := (natEnc p.1).length + (natEnc p.2).length + 1
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hLsq : L ≤ L ^ 2 := by nlinarith
  have hmulL := natEnc_length_mul_le p.1 p.2
  have hInit := ah_pair_ts (TM2Spec.const nat2Enc natEnc 0) (TM2Spec.id nat2Enc) p ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
  simp only [tm2Spec_const_timeOf, tm2Spec_const_spaceOf, tm2Spec_id_timeOf, tm2Spec_id_spaceOf,
    ah_nat2_len, natEnc_length_zero] at hInit
  have hLoop : tmSmallMulLoop.timeOf (0, p) ≤ 800000 * L ^ 2 + 800000 ∧
      tmSmallMulLoop.spaceOf (0, p) ≤ 11000 * L + 11000 := by
    dsimp only [tmSmallMulLoop]; rw [tmLoopBounded_timeOf, tmLoopBounded_spaceOf]
    simp only [zero_add, ah_nat3_len, natEnc_length_zero]
    have hmul1 : ((natEnc p.2).length + 1) *
        (200000 * ((natEnc (p.1 * p.2)).length + (natEnc p.1).length + (natEnc p.2).length + 1) + 200000) ≤
        L * (400000 * L + 200000) := Nat.mul_le_mul (by dsimp only [L]; omega) (by dsimp only [L]; omega)
    have hmul2 : L * (400000 * L + 200000) = 400000 * L ^ 2 + 200000 * L := by ring
    dsimp only [L] at hLsq hmul1 hmul2 ⊢; exact ⟨by omega, by omega⟩
  have hc := ah_comp_ts _ tmSmallMulLoop p hInit hLoop
  simp only [zero_add, ah_nat2_len, ah_nat3_len, natEnc_length_zero] at hc
  dsimp only [tmSmallMul]; rw [tm2Spec_weaken_timeOf, tm2Spec_weaken_spaceOf]
  dsimp only [L] at hLsq hc ⊢; exact ⟨by omega, by omega⟩

theorem tmSmallMul_timeOf_le (p : ℕ × ℕ) :
    tmSmallMul.timeOf p ≤
      2000000 * ((natEnc p.1).length + (natEnc p.2).length + 1) ^ 2 + 2000000 :=
  (tmSmallMul_cost p).1

theorem tmSmallMul_spaceOf_le (p : ℕ × ℕ) :
    tmSmallMul.spaceOf p ≤
      12000 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 12000 :=
  (tmSmallMul_cost p).2

attribute [irreducible] tmSmallMul

/-! ## Section 3: Logarithmic-Square Bounds & `tmBitLen` -/

private lemma add_one_sq_le_sixteen_mul_two_pow : ∀ k : ℕ, 1 ≤ k → (k + 1) ^ 2 ≤ 16 * 2 ^ (k - 1)
  | 0, h => by omega
  | 1, _ => by norm_num
  | 2, _ => by norm_num
  | 3, _ => by norm_num
  | k + 4, _ => by
    have ih := add_one_sq_le_sixteen_mul_two_pow (k + 3) (by omega)
    have hpow : 2 ^ (k + 4 - 1) = 2 * 2 ^ (k + 3 - 1) := by
      have : k + 4 - 1 = (k + 3 - 1) + 1 := by omega
      rw [this, pow_succ]; ring
    rw [hpow]; nlinarith

/-- For every `L ≥ 1`, `((natEnc L).length + 1)^2 ≤ 16 * L`. -/
theorem natEnc_length_add_one_sq_le {L : ℕ} (hL : 1 ≤ L) :
    ((natEnc L).length + 1) ^ 2 ≤ 16 * L := by
  have hne : L ≠ 0 := by omega
  exact le_trans (add_one_sq_le_sixteen_mul_two_pow (natEnc L).length (natEnc_length_pos_iff.mpr hne))
    (Nat.mul_le_mul_left 16 (two_pow_natEnc_length_sub_one_le hne))

/-- Since `Model.bitLen n = Nat.log 2 n + 1 ≥ 1`, `(|bitLen n| + 1)^2 ≤ 16 * bitLen n`. -/
theorem bitLen_enc_sq_le (n : ℕ) :
    ((natEnc (Model.bitLen n)).length + 1) ^ 2 ≤ 16 * Model.bitLen n :=
  natEnc_length_add_one_sq_le (by unfold Model.bitLen; omega)

/-- Bit-length machine `n ↦ Model.bitLen n = Nat.log 2 n + 1` in $O(\mathrm{bitLen}(n))$
time and space. -/
noncomputable def tmBitLen : TM2Spec natEnc natEnc Model.bitLen :=
  let M := TM2Spec.comp (TM2Spec.pair tmNatLog2 (TM2Spec.const natEnc natEnc 1)) tmNatAdd
  M.weaken (fun _ => rfl) M.timeOf M.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

theorem tmBitLen_cost (n : ℕ) :
    tmBitLen.timeOf n ≤ 3000 * Model.bitLen n ∧
    tmBitLen.spaceOf n ≤ 300 * Model.bitLen n := by
  have hL : (natEnc n).length ≤ Model.bitLen n := natEnc_length_le_log2_add_one n
  have hB1 : 1 ≤ Model.bitLen n := by unfold Model.bitLen; omega
  have hlogL : (natEnc (Nat.log 2 n)).length ≤ Model.bitLen n :=
    le_trans (natEnc_length_le_self _) (by unfold Model.bitLen; omega)
  have hblL : (natEnc (Nat.log 2 n + 1)).length ≤ Model.bitLen n := natEnc_length_le_self _
  have hp := ah_pair_ts tmNatLog2 (TM2Spec.const natEnc natEnc 1) n
    ⟨tmNatLog2_timeOf_le n, tmNatLog2_spaceOf_le n⟩ ⟨le_rfl, le_rfl⟩
  have hc := ah_comp_ts (TM2Spec.pair tmNatLog2 (TM2Spec.const natEnc natEnc 1)) tmNatAdd n hp
    ⟨tmNatAdd_timeOf_le (Nat.log 2 n, 1), tmNatAdd_spaceOf_le (Nat.log 2 n, 1)⟩
  simp only [tm2Spec_const_timeOf, tm2Spec_const_spaceOf, ah_nat2_len, natEnc_length_one] at hc
  dsimp only [tmBitLen, TM2Spec.weaken]
  exact ⟨le_trans hc.1 (by omega), le_trans hc.2 (by omega)⟩

theorem tmBitLen_timeOf_le (n : ℕ) : tmBitLen.timeOf n ≤ 3000 * Model.bitLen n := (tmBitLen_cost n).1
theorem tmBitLen_spaceOf_le (n : ℕ) : tmBitLen.spaceOf n ≤ 300 * Model.bitLen n := (tmBitLen_cost n).2

attribute [irreducible] tmBitLen

/-! ## Section 4: Algorithm 2 Horizon Machines (`tmHorizonTilde`, `tmHorizonH`, `tmHorizonS`) -/

/-- Explicit Bach horizon cutoff `n ↦ 2 * (Model.bitLen n)^2` (`= GRHArithmetic.H_tilde_explicit n`)
in $O(\mathrm{bitLen}(n))$ bit time and $O(\mathrm{bitLen}(n))$ working space. -/
noncomputable def tmHorizonTilde :
    TM2Spec natEnc natEnc (fun n => 2 * (Model.bitLen n) ^ 2) :=
  let mSq : TM2Spec natEnc natEnc (fun L => L * L) :=
    TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.id natEnc)) tmSmallMul
  let mRaw := TM2Spec.comp tmBitLen (TM2Spec.comp mSq tmNatShiftL1)
  mRaw.weaken (fun n => by simp [sq]) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

theorem tmHorizonTilde_cost (n : ℕ) :
    tmHorizonTilde.timeOf n ≤ 2 * 10 ^ 9 * Model.bitLen n ∧
    tmHorizonTilde.spaceOf n ≤ 10 ^ 6 * Model.bitLen n := by
  set L := Model.bitLen n
  have hL1 : 1 ≤ L := by dsimp only [L, Model.bitLen]; omega
  have hnL : (natEnc n).length ≤ L := natEnc_length_le_log2_add_one n
  have hSqB : ((natEnc L).length + 1) ^ 2 ≤ 16 * L := bitLen_enc_sq_le n
  have hLenL : (natEnc L).length ≤ L := natEnc_length_le_self L
  have hLenLL : (natEnc (L * L)).length ≤ 2 * (natEnc L).length := by
    have := natEnc_length_mul_le L L; omega
  have hLen2LL : (natEnc (2 * (L * L))).length ≤ 2 * (natEnc L).length + 1 :=
    le_trans (natEnc_length_two_mul_le (L * L)) (by omega)
  have hp := ah_pair_ts (TM2Spec.id natEnc) (TM2Spec.id natEnc) L ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
  simp only [tm2Spec_id_timeOf, tm2Spec_id_spaceOf] at hp
  have hMul' : tmSmallMul.timeOf (L, L) ≤ 2000000 * (64 * L) + 2000000 ∧
      tmSmallMul.spaceOf (L, L) ≤ 12000 * (2 * (natEnc L).length + 1) + 12000 := by
    have hm := tmSmallMul_cost (L, L)
    have hsq64 : ((natEnc L).length + (natEnc L).length + 1) ^ 2 ≤ 64 * L := by nlinarith
    exact ⟨le_trans hm.1 (by dsimp only; omega), le_trans hm.2 (by dsimp only; omega)⟩
  have hSq := ah_comp_ts _ tmSmallMul L hp hMul'
  simp only [ah_nat2_len] at hSq
  have hSh := ah_comp_ts _ tmNatShiftL1 L hSq ⟨tmNatShiftL1_timeOf_le (L * L), tmNatShiftL1_spaceOf_le (L * L)⟩
  have hFull := ah_comp_ts tmBitLen _ n (tmBitLen_cost n) hSh
  dsimp only [tmHorizonTilde]; rw [tm2Spec_weaken_timeOf, tm2Spec_weaken_spaceOf]
  exact ⟨le_trans hFull.1 (by dsimp only [L] at *; omega),
         le_trans hFull.2 (by dsimp only [L] at *; omega)⟩

theorem tmHorizonTilde_timeOf_le (n : ℕ) :
    tmHorizonTilde.timeOf n ≤ 2 * 10 ^ 9 * Model.bitLen n := (tmHorizonTilde_cost n).1
theorem tmHorizonTilde_spaceOf_le (n : ℕ) :
    tmHorizonTilde.spaceOf n ≤ 10 ^ 6 * Model.bitLen n := (tmHorizonTilde_cost n).2

attribute [irreducible] tmHorizonTilde

private noncomputable def ahMin : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => min p.1 p.2) :=
  let raw := TM2Spec.cond tmNatLe (TM2Spec.fst natEnc natEnc) (TM2Spec.snd natEnc natEnc)
  raw.weaken (fun p => by
    by_cases h : p.1 ≤ p.2
    · simp [h]
    · simp [h, Nat.min_eq_right (by omega : p.2 ≤ p.1)])
    raw.timeOf raw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma ahMin_cost (p : ℕ × ℕ) :
    let W := (natEnc p.1).length + (natEnc p.2).length + 1
    ahMin.timeOf p ≤ 200 * W + 200 ∧ ahMin.spaceOf p ≤ 80 * W + 80 := by
  intro W
  have hc := ah_cond_ts tmNatLe (TM2Spec.fst natEnc natEnc) (TM2Spec.snd natEnc natEnc) p
    ⟨tmNatLe_timeOf_le p, tmNatLe_spaceOf_le p⟩ (tB := 20 * W + 20) (sB := 15 * W + 15)
    ⟨by simp only [tm2Spec_fst_timeOf, tm2Spec_snd_timeOf]; split_ifs <;> (dsimp only [W]; omega),
     by simp only [tm2Spec_fst_spaceOf, tm2Spec_snd_spaceOf]; split_ifs <;> (dsimp only [W]; omega)⟩
  simp only [ah_nat2_len] at hc
  exact ⟨le_trans hc.1 (by split_ifs <;> (dsimp only [W]; omega)),
         le_trans hc.2 (by split_ifs <;> (dsimp only [W]; omega))⟩

/-- Capped Bach horizon `n ↦ min (n - 1) (2 * (Model.bitLen n)^2)` in $O(\mathrm{bitLen}(n))$
bit time and $O(\mathrm{bitLen}(n))$ working space. -/
noncomputable def tmHorizonH :
    TM2Spec natEnc natEnc (fun n => min (n - 1) (2 * (Model.bitLen n) ^ 2)) :=
  let mSub1 : TM2Spec natEnc natEnc (fun n => n - 1) :=
    TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1)) tmNatSub
  TM2Spec.comp (TM2Spec.pair mSub1 tmHorizonTilde) ahMin

theorem tmHorizonH_cost (n : ℕ) :
    tmHorizonH.timeOf n ≤ 10 ^ 10 * Model.bitLen n ∧
    tmHorizonH.spaceOf n ≤ 5 * 10 ^ 6 * Model.bitLen n := by
  set L := Model.bitLen n
  set H := min (n - 1) (2 * L ^ 2)
  have hL1 : 1 ≤ L := by dsimp only [L, Model.bitLen]; omega
  have hnL : (natEnc n).length ≤ L := natEnc_length_le_log2_add_one n
  have hSubL : (natEnc (n - 1)).length ≤ L := le_trans (natEnc_length_sub_le n 1) hnL
  have hHtL : (natEnc (2 * L ^ 2)).length ≤ 2 * L + 1 := by
    have h1 := natEnc_length_two_mul_le (L ^ 2)
    have h2 : (natEnc (L ^ 2)).length ≤ 2 * (natEnc L).length := by
      rw [sq]; have := natEnc_length_mul_le L L; omega
    have h3 : (natEnc L).length ≤ L := natEnc_length_le_self L
    omega
  have hHL : (natEnc H).length ≤ L := le_trans (natEnc_length_mono (Nat.min_le_left _ _)) hSubL
  have hpSub := ah_pair_ts (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1) n ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
  simp only [tm2Spec_id_timeOf, tm2Spec_id_spaceOf, tm2Spec_const_timeOf, tm2Spec_const_spaceOf,
    natEnc_length_one] at hpSub
  have hSub := ah_comp_ts _ tmNatSub n hpSub ⟨tmNatSub_timeOf_le (n, 1), tmNatSub_spaceOf_le (n, 1)⟩
  simp only [ah_nat2_len, natEnc_length_one] at hSub
  have hPair := ah_pair_ts _ tmHorizonTilde n hSub (tmHorizonTilde_cost n)
  have hComp := ah_comp_ts _ ahMin n hPair (ahMin_cost (n - 1, 2 * L ^ 2))
  simp only [ah_nat2_len] at hComp
  exact ⟨le_trans hComp.1 (by dsimp only [L, H] at *; omega),
         le_trans hComp.2 (by dsimp only [L, H] at *; omega)⟩

theorem tmHorizonH_timeOf_le (n : ℕ) : tmHorizonH.timeOf n ≤ 10 ^ 10 * Model.bitLen n := (tmHorizonH_cost n).1
theorem tmHorizonH_spaceOf_le (n : ℕ) : tmHorizonH.spaceOf n ≤ 5 * 10 ^ 6 * Model.bitLen n := (tmHorizonH_cost n).2

attribute [irreducible] tmHorizonH

private noncomputable def ahMax2 : TM2Spec natEnc natEnc (fun x => max 2 x) :=
  let mTest := TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 2)) tmNatLe
  let raw := TM2Spec.cond mTest (TM2Spec.const natEnc natEnc 2) (TM2Spec.id natEnc)
  raw.weaken (fun x => by
    dsimp only; by_cases h : x ≤ 2
    · simp [h]
    · simp [h, Nat.max_eq_right (by omega : 2 ≤ x)])
    raw.timeOf raw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma ahMax2_cost (x : ℕ) :
    let W := (natEnc x).length + 1
    ahMax2.timeOf x ≤ 300 * W + 300 ∧ ahMax2.spaceOf x ≤ 100 * W + 100 := by
  intro W
  have h2L : (natEnc 2).length = 2 := by decide
  have hp := ah_pair_ts (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 2) x ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
  simp only [tm2Spec_id_timeOf, tm2Spec_id_spaceOf, tm2Spec_const_timeOf, tm2Spec_const_spaceOf, h2L] at hp
  have ht := ah_comp_ts _ tmNatLe x hp ⟨tmNatLe_timeOf_le (x, 2), tmNatLe_spaceOf_le (x, 2)⟩
  simp only [ah_nat2_len, boolBitEnc, List.length_singleton, h2L] at ht
  have hc := ah_cond_ts _ (TM2Spec.const natEnc natEnc 2) (TM2Spec.id natEnc) x ht
    (tB := 10 * W + 10) (sB := 10 * W + 10)
    ⟨by simp only [tm2Spec_const_timeOf, tm2Spec_id_timeOf]; split_ifs <;> (dsimp only [W]; omega),
     by simp only [tm2Spec_const_spaceOf, tm2Spec_id_spaceOf]; split_ifs <;> (dsimp only [W]; omega)⟩
  dsimp only [ahMax2]; rw [tm2Spec_weaken_timeOf, tm2Spec_weaken_spaceOf]
  exact ⟨le_trans hc.1 (by split_ifs <;> ((try rw [h2L]); dsimp only [W]; omega)),
         le_trans hc.2 (by split_ifs <;> ((try rw [h2L]); dsimp only [W]; omega))⟩

/-- Segment-length machine `n ↦ max 2 (Nat.sqrt (min (n - 1) (2 * (Model.bitLen n)^2)))`
in $O(\mathrm{bitLen}(n))$ bit time and $O(\mathrm{bitLen}(n))$ working space. -/
noncomputable def tmHorizonS :
    TM2Spec natEnc natEnc (fun n => max 2 (Nat.sqrt (min (n - 1) (2 * (Model.bitLen n) ^ 2)))) :=
  TM2Spec.comp (TM2Spec.comp tmHorizonH tmNatISqrt) ahMax2

theorem tmHorizonS_cost (n : ℕ) :
    tmHorizonS.timeOf n ≤ 10 ^ 11 * Model.bitLen n ∧
    tmHorizonS.spaceOf n ≤ 2 * 10 ^ 7 * Model.bitLen n := by
  set L := Model.bitLen n
  set H := min (n - 1) (2 * L ^ 2)
  set S := max 2 (Nat.sqrt H)
  have hL1 : 1 ≤ L := by dsimp only [L, Model.bitLen]; omega
  have hnL : (natEnc n).length ≤ L := natEnc_length_le_log2_add_one n
  have hH_len_log : (natEnc H).length ≤ 2 * (natEnc L).length + 1 := by
    have h1 : (natEnc H).length ≤ (natEnc (2 * L ^ 2)).length :=
      natEnc_length_mono (Nat.min_le_right (n - 1) (2 * L ^ 2))
    have h2 := natEnc_length_two_mul_le (L ^ 2)
    have h3 : (natEnc (L ^ 2)).length ≤ 2 * (natEnc L).length := by
      rw [sq]; have := natEnc_length_mul_le L L; omega
    omega
  have hH_sq : ((natEnc H).length + 1) ^ 2 ≤ 64 * L := by
    have hsq := bitLen_enc_sq_le n; nlinarith
  have hHL : (natEnc H).length ≤ L :=
    le_trans (natEnc_length_mono (Nat.min_le_left _ _)) (le_trans (natEnc_length_sub_le n 1) hnL)
  have hSqrtL : (natEnc (Nat.sqrt H)).length ≤ L :=
    le_trans (natEnc_length_mono (Nat.sqrt_le_self H)) hHL
  have hSL : (natEnc S).length ≤ L + 2 := by
    have h2 : (natEnc 2).length = 2 := by decide
    dsimp only [S]
    rcases le_or_gt 2 (Nat.sqrt H) with h | h
    · rw [Nat.max_eq_right h]; omega
    · rw [Nat.max_eq_left (by omega)]; omega
  have hIsqrt : tmNatISqrt.timeOf H ≤ 10 ^ 10 * L ∧ tmNatISqrt.spaceOf H ≤ 40000 * L := by
    have ht := tmNatISqrt_timeOf_le H
    have hs := tmNatISqrt_spaceOf_le H
    have h1 : 150000000 * ((natEnc H).length + 1) ^ 2 ≤ 150000000 * (64 * L) :=
      Nat.mul_le_mul_left _ hH_sq
    exact ⟨by omega, by omega⟩
  have hHS := ah_comp_ts tmHorizonH tmNatISqrt n (tmHorizonH_cost n) hIsqrt
  have hFull := ah_comp_ts _ ahMax2 n hHS (ahMax2_cost (Nat.sqrt H))
  exact ⟨le_trans hFull.1 (by dsimp only [L, H, S] at *; omega),
         le_trans hFull.2 (by dsimp only [L, H, S] at *; omega)⟩

theorem tmHorizonS_timeOf_le (n : ℕ) : tmHorizonS.timeOf n ≤ 10 ^ 11 * Model.bitLen n := (tmHorizonS_cost n).1
theorem tmHorizonS_spaceOf_le (n : ℕ) : tmHorizonS.spaceOf n ≤ 2 * 10 ^ 7 * Model.bitLen n := (tmHorizonS_cost n).2

attribute [irreducible] tmHorizonS

/-! ## Section 5: Connections to `GRHArithmetic` Bounds -/

/-- Explicit Algorithm 2 Bach horizon `H(n) = min (n - 1) (2 * (bitLen n)^2)`. -/
def alg2H (n : ℕ) : ℕ := min (n - 1) (H_tilde_explicit n)

/-- Explicit Algorithm 2 segment length `S(n) = max 2 (Nat.sqrt (alg2H n))`. -/
def alg2S (n : ℕ) : ℕ := max 2 (Nat.sqrt (alg2H n))

/-- Paper Algorithm 2 lines 271–278: `H(n)` satisfies both the Miller–Bach lower bound
`min (n - 1) ⌈2 (log n)^2⌉₊ ≤ H(n) ≤ n - 1` and the explicit upper bound `H(n) ≤ 2 * (bitLen n)^2`. -/
theorem alg2H_bounds {n : ℕ} (hn : 3 < n) (hodd : Odd n) (h3 : ¬ (3 ∣ n)) :
    min (n - 1) ⌈2 * (Real.log n) ^ 2⌉₊ ≤ alg2H n ∧
      alg2H n ≤ n - 1 ∧
      alg2H n ≤ 2 * (Model.bitLen n) ^ 2 := by
  have hub := upward_horizon_bounds (H_tilde_explicit_lo n hn hodd h3)
  exact ⟨hub.1, hub.2, Nat.min_le_right _ _⟩

/-- `alg2H` satisfies `GRHArithmetic.ValidHorizon`, directly enabling `alg1Accepts_iff_prime`
and `grh_scan_correct`. -/
theorem alg2H_validHorizon : ValidHorizon alg2H :=
  validHorizon_of_upward_bound H_tilde_explicit_lo

/-- Bounds on the Algorithm 2 segment length `S(n)`: `2 ≤ S(n) ≤ 2 * bitLen n`. -/
theorem alg2S_bounds (n : ℕ) :
    2 ≤ alg2S n ∧ alg2S n ≤ 2 * Model.bitLen n := by
  have hL1 : 1 ≤ Model.bitLen n := by unfold Model.bitLen; omega
  have hH : alg2H n ≤ 2 * (Model.bitLen n) ^ 2 := Nat.min_le_right _ _
  have hsq : alg2H n ≤ (2 * Model.bitLen n) * (2 * Model.bitLen n) := by nlinarith
  have hsqrt : Nat.sqrt (alg2H n) ≤ 2 * Model.bitLen n := by
    have h1 := Nat.sqrt_le_sqrt hsq
    rwa [Nat.sqrt_eq] at h1
  unfold alg2S
  exact ⟨le_max_left _ _, max_le (by omega) hsqrt⟩

/-- Combined time and working-space summary for Algorithm 2 horizon computation `(H̃, H, S)`:
all three run in $O(\mathrm{bitLen}(n))$ bit operations and $O(\mathrm{bitLen}(n))$ bits of space. -/
theorem alg2_horizon_cost_summary (n : ℕ) :
    tmHorizonTilde.timeOf n ≤ 2 * 10 ^ 9 * Model.bitLen n ∧
    tmHorizonTilde.spaceOf n ≤ 10 ^ 6 * Model.bitLen n ∧
    tmHorizonH.timeOf n ≤ 10 ^ 10 * Model.bitLen n ∧
    tmHorizonH.spaceOf n ≤ 5 * 10 ^ 6 * Model.bitLen n ∧
    tmHorizonS.timeOf n ≤ 10 ^ 11 * Model.bitLen n ∧
    tmHorizonS.spaceOf n ≤ 2 * 10 ^ 7 * Model.bitLen n :=
  ⟨tmHorizonTilde_timeOf_le n, tmHorizonTilde_spaceOf_le n,
   tmHorizonH_timeOf_le n, tmHorizonH_spaceOf_le n,
   tmHorizonS_timeOf_le n, tmHorizonS_spaceOf_le n⟩

/-! ## Section 5: First Multiple in Segment (`firstMultPaper`, `tmFirstMultPaper`) -/

/-- Paper Algorithm 2 line 231: `m_0 = max (p^2) (⌈L' / p⌉ * p)`. -/
def firstMultPaper (L' p : ℕ) : ℕ := max (p * p) (((L' + p - 1) / p) * p)

lemma firstMultPaper_ge_sq (L' p : ℕ) : p * p ≤ firstMultPaper L' p := le_max_left _ _

lemma firstMultPaper_ge_L {L' p : ℕ} (hp : 1 ≤ p) : L' ≤ firstMultPaper L' p := by
  refine le_trans ?_ (le_max_right (p * p) _)
  have h := Nat.div_add_mod (L' + p - 1) p
  have hlt := Nat.mod_lt (L' + p - 1) (by omega : 0 < p)
  rw [mul_comm] at h; omega

lemma firstMultPaper_dvd (L' p : ℕ) : p ∣ firstMultPaper L' p := by
  unfold firstMultPaper; rcases le_or_gt (p * p) (((L' + p - 1) / p) * p) with h | h
  · rw [Nat.max_eq_right h]; exact dvd_mul_left p _
  · rw [Nat.max_eq_left (le_of_lt h)]; exact dvd_mul_left p _

lemma firstMultPaper_minimal {L' p m : ℕ} (hp : 1 ≤ p) (hL : L' ≤ m) (hsq : p * p ≤ m) (hdvd : p ∣ m) :
    firstMultPaper L' p ≤ m := by
  unfold firstMultPaper; apply max_le hsq
  rcases hdvd with ⟨k, rfl⟩
  have hle : (L' + p - 1) / p ≤ k := by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < p)]; omega
  calc ((L' + p - 1) / p) * p ≤ k * p := Nat.mul_le_mul_right p hle
    _ = p * k := mul_comm k p

private noncomputable def fmPsq : TM2Spec nat2Enc natEnc (fun x => x.2 * x.2) :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.snd natEnc natEnc) (TM2Spec.snd natEnc natEnc)) tmSmallMul
private noncomputable def fmNum : TM2Spec nat2Enc natEnc (fun x => x.1 + x.2 - 1) :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair (TM2Spec.fst natEnc natEnc) (TM2Spec.snd natEnc natEnc)) tmNatAdd) (TM2Spec.const nat2Enc natEnc 1)) tmNatSub
private noncomputable def fmCeil : TM2Spec nat2Enc natEnc (fun x => ((x.1 + x.2 - 1) / x.2) * x.2) :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair fmNum (TM2Spec.snd natEnc natEnc)) tmNatDiv) (TM2Spec.snd natEnc natEnc)) tmSmallMul
private noncomputable def fmLe : TM2Spec nat2Enc boolBitEnc (fun x => decide (x.2 * x.2 ≤ ((x.1 + x.2 - 1) / x.2) * x.2)) :=
  TM2Spec.comp (TM2Spec.pair fmPsq fmCeil) tmNatLe

/-- Compiled machine computing `firstMultPaper L' p = max (p^2) (⌈L' / p⌉ * p)` in
`O((|L'| + |p| + 1)^2)` bit time and `O(|L'| + |p| + 1)` space. -/
noncomputable def tmFirstMultPaper : TM2Spec nat2Enc natEnc (fun x => firstMultPaper x.1 x.2) :=
  (TM2Spec.cond fmLe fmCeil fmPsq).weaken (fun x => by
    unfold firstMultPaper; by_cases h : x.2 * x.2 ≤ ((x.1 + x.2 - 1) / x.2) * x.2
    · simp only [h, decide_true, ↓reduceIte, Nat.max_eq_right h]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.max_eq_left (le_of_not_ge h)])
    (TM2Spec.cond fmLe fmCeil fmPsq).timeOf (TM2Spec.cond fmLe fmCeil fmPsq).spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

theorem tmFirstMultPaper_cost (L' p : ℕ) :
    let W := (natEnc L').length + (natEnc p).length + 1
    tmFirstMultPaper.timeOf (L', p) ≤ 2 * 10 ^ 11 * W ^ 2 ∧ tmFirstMultPaper.spaceOf (L', p) ≤ 10 ^ 6 * W := by
  intro W; have hW1 : 1 ≤ W := by dsimp only [W]; omega
  have hWL : (natEnc L').length ≤ W := by dsimp only [W]; omega
  have hWp : (natEnc p).length ≤ W := by dsimp only [W]; omega
  have hWsq : W ≤ W ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left W hW1
  have hxL : (nat2Enc (L', p)).length ≤ 3 * W := by rw [ah_nat2_len]; dsimp only [W]; omega
  have hL : (TM2Spec.fst natEnc natEnc).timeOf (L', p) ≤ 20 * W ∧ (TM2Spec.fst natEnc natEnc).spaceOf (L', p) ≤ 12 * W :=
    ⟨by rw [tm2Spec_fst_timeOf]; dsimp only [W]; omega, by rw [tm2Spec_fst_spaceOf]; dsimp only [W]; omega⟩
  have hP : (TM2Spec.snd natEnc natEnc).timeOf (L', p) ≤ 20 * W ∧ (TM2Spec.snd natEnc natEnc).spaceOf (L', p) ≤ 12 * W :=
    ⟨by rw [tm2Spec_snd_timeOf]; dsimp only [W]; omega, by rw [tm2Spec_snd_spaceOf]; dsimp only [W]; omega⟩
  have hPsqL : (natEnc (p * p)).length ≤ 2 * W := le_trans (natEnc_length_mul_le p p) (by omega)
  have hNumL : (natEnc (L' + p - 1)).length ≤ W := le_trans (natEnc_length_sub_le _ 1) (le_trans (natEnc_length_add_le L' p) (by dsimp only [W]; omega))
  have hDivL : (natEnc ((L' + p - 1) / p)).length ≤ W := le_trans (natEnc_length_div_le _ p) hNumL
  have hCeilL : (natEnc (((L' + p - 1) / p) * p)).length ≤ 2 * W := le_trans (natEnc_length_mul_le _ p) (by omega)
  have hPsq : fmPsq.timeOf (L', p) ≤ 30000000 * W ^ 2 ∧ fmPsq.spaceOf (L', p) ≤ 40000 * W := by
    have hm0 := tmSmallMul_cost (p, p)
    have hsq : ((natEnc p).length + (natEnc p).length + 1) ^ 2 ≤ 4 * W ^ 2 :=
      calc ((natEnc p).length + (natEnc p).length + 1) ^ 2 ≤ (2 * W) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = 4 * W ^ 2 := by ring
    have hm : tmSmallMul.timeOf (p, p) ≤ 10000000 * W ^ 2 ∧ tmSmallMul.spaceOf (p, p) ≤ 36000 * W :=
      ⟨le_trans hm0.1 (by dsimp only; omega), le_trans hm0.2 (by dsimp only; omega)⟩
    have h := ah_comp_ts (TM2Spec.pair (TM2Spec.snd natEnc natEnc) (TM2Spec.snd natEnc natEnc)) tmSmallMul (L', p) (ah_pair_ts _ _ (L', p) hP hP) hm
    simp only [pairBitEnc_length] at h; exact ⟨le_trans h.1 (by omega), le_trans h.2 (by omega)⟩
  have hNum : fmNum.timeOf (L', p) ≤ 10000 * W ∧ fmNum.spaceOf (L', p) ≤ 2000 * W := by
    have ha := ah_comp_ts (TM2Spec.pair (TM2Spec.fst natEnc natEnc) (TM2Spec.snd natEnc natEnc)) tmNatAdd (L', p)
      (ah_pair_ts _ _ (L', p) hL hP) ⟨tmNatAdd_timeOf_le _, tmNatAdd_spaceOf_le _⟩
    have hs := ah_comp_ts (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair (TM2Spec.fst natEnc natEnc) (TM2Spec.snd natEnc natEnc)) tmNatAdd) (TM2Spec.const nat2Enc natEnc 1)) tmNatSub (L', p)
      (ah_pair_ts _ _ (L', p) ha ⟨le_rfl, le_rfl⟩) ⟨tmNatSub_timeOf_le _, tmNatSub_spaceOf_le _⟩
    have haddL : (natEnc (L' + p)).length ≤ W := le_trans (natEnc_length_add_le L' p) (by dsimp only [W]; omega)
    simp only [tm2Spec_const_timeOf, tm2Spec_const_spaceOf, pairBitEnc_length, natEnc_length_one] at ha hs
    exact ⟨le_trans hs.1 (by omega), le_trans hs.2 (by omega)⟩
  have hCeil : fmCeil.timeOf (L', p) ≤ 15000000000 * W ^ 2 ∧ fmCeil.spaceOf (L', p) ≤ 150000 * W := by
    have hdiv_sq : ((natEnc (L' + p - 1)).length + (natEnc p).length + 1) ^ 2 ≤ 4 * W ^ 2 :=
      calc ((natEnc (L' + p - 1)).length + (natEnc p).length + 1) ^ 2 ≤ (2 * W) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = 4 * W ^ 2 := by ring
    have hdv : tmNatDiv.timeOf (L' + p - 1, p) ≤ 1500000000 * W ^ 2 ∧ tmNatDiv.spaceOf (L' + p - 1, p) ≤ 66000 * W :=
      ⟨le_trans (tmNatDiv_timeOf_le _) (by dsimp only; omega), le_trans (tmNatDiv_spaceOf_le _) (by dsimp only; omega)⟩
    have hd := ah_comp_ts (TM2Spec.pair fmNum (TM2Spec.snd natEnc natEnc)) tmNatDiv (L', p) (ah_pair_ts fmNum _ (L', p) hNum hP) hdv
    have hm0 := tmSmallMul_cost ((L' + p - 1) / p, p)
    have hmul_sq : ((natEnc ((L' + p - 1) / p)).length + (natEnc p).length + 1) ^ 2 ≤ 4 * W ^ 2 :=
      calc ((natEnc ((L' + p - 1) / p)).length + (natEnc p).length + 1) ^ 2 ≤ (2 * W) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = 4 * W ^ 2 := by ring
    have hm : tmSmallMul.timeOf ((L' + p - 1) / p, p) ≤ 10000000 * W ^ 2 ∧ tmSmallMul.spaceOf ((L' + p - 1) / p, p) ≤ 36000 * W :=
      ⟨le_trans hm0.1 (by dsimp only; omega), le_trans hm0.2 (by dsimp only; omega)⟩
    have h := ah_comp_ts (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair fmNum (TM2Spec.snd natEnc natEnc)) tmNatDiv) (TM2Spec.snd natEnc natEnc)) tmSmallMul (L', p)
      (ah_pair_ts _ _ (L', p) hd hP) hm
    simp only [pairBitEnc_length] at hd h; exact ⟨le_trans h.1 (by omega), le_trans h.2 (by omega)⟩
  have hLe : fmLe.timeOf (L', p) ≤ 70000000000 * W ^ 2 ∧ fmLe.spaceOf (L', p) ≤ 300000 * W := by
    have h := ah_comp_ts (TM2Spec.pair fmPsq fmCeil) tmNatLe (L', p) (ah_pair_ts fmPsq fmCeil (L', p) hPsq hCeil) ⟨tmNatLe_timeOf_le _, tmNatLe_spaceOf_le _⟩
    simp only [pairBitEnc_length, boolBitEnc, List.length_cons, List.length_nil] at h
    exact ⟨le_trans h.1 (by omega), le_trans h.2 (by omega)⟩
  have hB : (if decide (p * p ≤ ((L' + p - 1) / p) * p) then fmCeil.timeOf (L', p) else fmPsq.timeOf (L', p)) ≤ 15000000000 * W ^ 2 ∧
      (if decide (p * p ≤ ((L' + p - 1) / p) * p) then fmCeil.spaceOf (L', p) else fmPsq.spaceOf (L', p)) ≤ 150000 * W :=
    ⟨by split_ifs <;> omega, by split_ifs <;> omega⟩
  have hCond := ah_cond_ts fmLe fmCeil fmPsq (L', p) hLe hB
  have hiteL : (natEnc (if decide (p * p ≤ ((L' + p - 1) / p) * p) then ((L' + p - 1) / p) * p else p * p)).length ≤ 2 * W := by split_ifs <;> assumption
  dsimp only [tmFirstMultPaper, TM2Spec.weaken]; dsimp only at hCond
  have ht3 : 2 * 10 ^ 11 * W ^ 2 = 200000000000 * W ^ 2 := by ring
  have hs6 : 10 ^ 6 * W = 1000000 * W := by ring
  rw [ht3, hs6]; exact ⟨le_trans hCond.1 (by omega), le_trans hCond.2 (by omega)⟩

attribute [irreducible] tmFirstMultPaper

/-! ## Section 6: Single-Pass Next-Unmarked Scanner (`tmScanRem`, `tmNextUnmarkedAux`) -/

/-- Remaining budget after scanning leading `true` bits of `l` for at most `rem` steps. -/
def scanRem : List Bool → ℕ → ℕ
  | _, 0 => 0
  | l, rem + 1 => if l.head?.getD false then scanRem l.tail rem else rem + 1

/-- Pure remaining-budget scanner on `(mask, q, rem)`. -/
def scanRemAux (mask q rem : ℕ) : ℕ := scanRem ((natEnc mask).drop q) rem

/-- First unmarked index in `[q, q + rem)` (or `q + rem` if all are marked). -/
def nextUnmarkedAux (mask q rem : ℕ) : ℕ := q + (rem - scanRemAux mask q rem)

lemma scanRem_le (l : List Bool) (rem : ℕ) : scanRem l rem ≤ rem := by
  induction rem generalizing l with
  | zero => exact le_rfl
  | succ rem ih => unfold scanRem; split_ifs; exact le_trans (ih l.tail) (Nat.le_succ _); exact le_rfl

lemma natEnc_drop_headD_eq_testBit (mask q : ℕ) :
    ((natEnc mask).drop q).head?.getD false = mask.testBit q := by
  have h : ∀ (l : List Bool) (j : ℕ), (l.drop j).head?.getD false = (bitsToNat l).testBit j := by
    intro l j; induction j generalizing l with
    | zero => simpa using (bitsToNat_testBit_zero l).symm
    | succ j ih =>
      rw [show l.drop (j + 1) = l.tail.drop j by cases l <;> simp, ih l.tail, bitsToNat_testBit_succ]
  simpa [bitsToNat_natEnc] using h (natEnc mask) q

lemma nextUnmarkedAux_ge (mask q rem : ℕ) : q ≤ nextUnmarkedAux mask q rem := Nat.le_add_right _ _
lemma nextUnmarkedAux_le (mask q rem : ℕ) : nextUnmarkedAux mask q rem ≤ q + rem := by unfold nextUnmarkedAux; omega

lemma nextUnmarkedAux_marked_lt (mask q rem r : ℕ)
    (hq : q ≤ r) (hr : r < nextUnmarkedAux mask q rem) : mask.testBit r = true := by
  unfold nextUnmarkedAux scanRemAux at hr
  induction rem generalizing q with
  | zero => simp [scanRem] at hr; omega
  | succ rem ih =>
    unfold scanRem at hr; rw [natEnc_drop_headD_eq_testBit] at hr
    cases hqbit : mask.testBit q with
    | false => simp only [hqbit, Bool.false_eq_true, ↓reduceIte] at hr; omega
    | true =>
      simp only [hqbit, ↓reduceIte] at hr
      rw [show ((natEnc mask).drop q).tail = (natEnc mask).drop (q + 1) by rw [← List.drop_one, List.drop_drop]] at hr
      have hle := scanRem_le ((natEnc mask).drop (q + 1)) rem
      rcases eq_or_lt_of_le hq with rfl | hlt
      · exact hqbit
      · exact ih (q + 1) (by omega) (by omega)

lemma nextUnmarkedAux_unmarked_of_lt (mask q rem : ℕ)
    (hlt : nextUnmarkedAux mask q rem < q + rem) : mask.testBit (nextUnmarkedAux mask q rem) = false := by
  unfold nextUnmarkedAux scanRemAux at hlt ⊢
  induction rem generalizing q with
  | zero => omega
  | succ rem ih =>
    unfold scanRem at hlt ⊢; rw [natEnc_drop_headD_eq_testBit] at hlt ⊢
    cases hqbit : mask.testBit q with
    | false => simp [hqbit]
    | true =>
      simp only [hqbit, ↓reduceIte] at hlt ⊢
      rw [show ((natEnc mask).drop q).tail = (natEnc mask).drop (q + 1) by rw [← List.drop_one, List.drop_drop]] at hlt ⊢
      have hle := scanRem_le ((natEnc mask).drop (q + 1)) rem
      rw [show q + (rem + 1 - scanRem ((natEnc mask).drop (q + 1)) rem) = q + 1 + (rem - scanRem ((natEnc mask).drop (q + 1)) rem) by omega]
      exact ih (q + 1) (by omega)

private inductive SrK | kIn | kOut | kMask | kDrop | kRem | kTmp deriving DecidableEq
private instance : Fintype SrK where
  elems := {.kIn, .kOut, .kMask, .kDrop, .kRem, .kTmp}
  complete x := by cases x <;> simp

private lemma sr_ws (s : Store (fun _ : SrK => Bool) Lsσ) :
    storeWorkSpace SrK.kIn SrK.kOut s =
      (s.stk .kMask).length + (s.stk .kDrop).length + (s.stk .kRem).length + (s.stk .kTmp).length := by
  have hfilt : (Finset.univ.filter (fun k : SrK => k ≠ SrK.kIn ∧ k ≠ SrK.kOut)) = {.kMask, .kDrop, .kRem, .kTmp} := by ext k; cases k <;> simp
  unfold storeWorkSpace; rw [hfilt, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; omega

private def srSetOuter : Action (fun _ : SrK => Bool) Lsσ := .load (fun _ => (none, none, true, false)) .done
private def srSetInner : Action (fun _ : SrK => Bool) Lsσ := .load (fun v => (none, none, v.2.2.1, true)) .done
private def srPeekDrop : Action (fun _ : SrK => Bool) Lsσ := .peek .kDrop (fun _ o => (none, none, o.isSome, false)) .done
private def srPopMask : Action (fun _ : SrK => Bool) Lsσ := .pop .kMask (fun v _ => (none, none, v.2.2.1, false)) .done
private def srCheckScan : Action (fun _ : SrK => Bool) Lsσ :=
  .peek .kRem (fun _ o1 => (o1, none, false, false)) (.peek .kMask (fun v o2 => (none, none, v.1.isSome && (o2 == some true), false)) .done)

private def srUnpack : Prog Unit (fun _ : SrK => Bool) Lsσ :=
  .seq (.act srSetOuter) (.seq (.loop (fun v => v.2.2.1) (.act (lsPopPairStep SrK.kIn SrK.kTmp)))
  (.seq (transferMapStackProg SrK.kTmp SrK.kMask _root_.id lsSl) (.seq (.act srSetOuter)
  (.seq (.loop (fun v => v.2.2.1) (.act (lsPopPairStep SrK.kIn SrK.kTmp)))
  (.seq (transferMapStackProg SrK.kTmp SrK.kDrop _root_.id lsSl) (.seq (transferMapStackProg SrK.kIn SrK.kTmp _root_.id lsSl)
  (.seq (transferMapStackProg SrK.kTmp SrK.kRem _root_.id lsSl) (.act srPeekDrop))))))))
private def srDropBody : Prog Unit (fun _ : SrK => Bool) Lsσ :=
  .seq (.act srSetInner) (.seq (.loop (fun v => v.2.2.2) (.act (lsDecStep SrK.kDrop SrK.kTmp)))
  (.seq (transferMapStackProg SrK.kTmp SrK.kDrop _root_.id lsSl) (.seq (.act srPopMask) (.act srPeekDrop))))
private def srScanBody : Prog Unit (fun _ : SrK => Bool) Lsσ :=
  .seq (.act srSetInner) (.seq (.loop (fun v => v.2.2.2) (.act (lsDecStep SrK.kRem SrK.kTmp)))
  (.seq (transferMapStackProg SrK.kTmp SrK.kRem _root_.id lsSl) (.seq (.act srPopMask) (.act srCheckScan))))
private def srFinish : Prog Unit (fun _ : SrK => Bool) Lsσ :=
  .seq (clearStackProg SrK.kMask lsSl) (.seq (transferMapStackProg SrK.kRem SrK.kTmp _root_.id lsSl) (transferMapStackProg SrK.kTmp SrK.kOut _root_.id lsSl))
private def srProg : Prog Unit (fun _ : SrK => Bool) Lsσ :=
  .seq srUnpack (.seq (.loop (fun v => v.2.2.1) srDropBody) (.seq (.act srCheckScan) (.seq (.loop (fun v => v.2.2.1) srScanBody) srFinish)))

private lemma srProg_noPush : srProg.noPush SrK.kIn :=
  ⟨⟨trivial, ⟨lsPopPairStep_noPush (src := SrK.kIn) (by decide), ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
    ⟨trivial, ⟨lsPopPairStep_noPush (src := SrK.kIn) (by decide), ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
    ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _, ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
      by simp [Prog.noPush, Action.noPush, srPeekDrop]⟩⟩⟩⟩⟩⟩⟩⟩,
   ⟨⟨trivial, ⟨lsDecStep_noPush (by decide) (by decide), ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
     ⟨by simp [Prog.noPush, Action.noPush, srPopMask], by simp [Prog.noPush, Action.noPush, srPeekDrop]⟩⟩⟩⟩,
    ⟨by simp [Prog.noPush, Action.noPush, srCheckScan],
     ⟨⟨trivial, ⟨lsDecStep_noPush (by decide) (by decide), ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
       ⟨by simp [Prog.noPush, Action.noPush, srPopMask], by simp [Prog.noPush, Action.noPush, srCheckScan]⟩⟩⟩⟩,
      ⟨clearStackProg_noPush _ _ _, ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _, transferMapStackProg_noPush _ _ _ (by decide) _ _⟩⟩⟩⟩⟩⟩

private lemma srProg_noPop : srProg.noPop SrK.kOut :=
  ⟨⟨trivial, ⟨lsPopPairStep_noPop (dst := SrK.kTmp) (by decide), ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
    ⟨trivial, ⟨lsPopPairStep_noPop (dst := SrK.kTmp) (by decide), ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
    ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _, ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
      by simp [Prog.noPop, Action.noPop, srPeekDrop]⟩⟩⟩⟩⟩⟩⟩⟩,
   ⟨⟨trivial, ⟨lsDecStep_noPop (by decide), ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
     ⟨by simp [Prog.noPop, Action.noPop, srPopMask], by simp [Prog.noPop, Action.noPop, srPeekDrop]⟩⟩⟩⟩,
    ⟨by simp [Prog.noPop, Action.noPop, srCheckScan],
     ⟨⟨trivial, ⟨lsDecStep_noPop (by decide), ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
       ⟨by simp [Prog.noPop, Action.noPop, srPopMask], by simp [Prog.noPop, Action.noPop, srCheckScan]⟩⟩⟩⟩,
      ⟨clearStackProg_noPop _ _ (by decide) _, ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _, transferMapStackProg_noPop _ _ _ (by decide) _ _⟩⟩⟩⟩⟩⟩

private lemma srAct {a : Action (fun _ : SrK => Bool) Lsσ} {s t : Store (fun _ : SrK => Bool) Lsσ} {S : ℕ}
    (hr : a.run s = t) (hs : storeWorkSpace SrK.kIn SrK.kOut s ≤ S) (ht : storeWorkSpace SrK.kIn SrK.kOut t ≤ S) :
    RunsWithin SrK.kIn SrK.kOut (fun _ => srProg) (.act a) s 1 0 S t := by
  rw [← hr]; exact RunsWithin.act_le a s hs (by rw [hr]; exact ht)

private lemma srTransfer {src dst : SrK} (hne : src ≠ dst) {s t : Store (fun _ : SrK => Bool) Lsσ} {T S : ℕ}
    (hT : 2 * (s.stk src).length + 2 ≤ T)
    (hS : storeWorkSpace SrK.kIn SrK.kOut s + (if src = SrK.kIn ∨ src = SrK.kOut then (s.stk src).length else 0) ≤ S)
    (heq : ⟨lsSl.set s.var none, Function.update (Function.update s.stk src []) dst ((s.stk src).reverse ++ s.stk dst)⟩ = t) :
    RunsWithin SrK.kIn SrK.kOut (fun _ => srProg) (transferMapStackProg src dst _root_.id lsSl) s T 0 S t := by
  refine runsWithin_congr_end
    ((transferMapStackProg_spec (k₀ := SrK.kIn) (k₁ := SrK.kOut) (body := fun _ => srProg) src dst hne _root_.id lsSl s).mono
      hT le_rfl ?_) (by simpa [List.map_id] using heq)
  by_cases h1 : src = SrK.kIn ∨ src = SrK.kOut <;> simp_all; split_ifs <;> omega

private lemma sr_head?_isSome (n : ℕ) : (natEnc n).head?.isSome = decide (n ≠ 0) := by
  cases h : natEnc n with
  | nil => simp [natEnc_eq_nil_iff.mp h]
  | cons _ _ =>
    have hne : n ≠ 0 := fun h0 => by rw [h0, natEnc_zero] at h; cases h
    simp [hne]

private lemma sr_opt_eq_true (o : Option Bool) : (o == some true) = o.getD false := by
  cases o with | none => rfl | some b => cases b <;> rfl

private lemma srUnpack_spec (x : ℕ × ℕ × ℕ) :
    let lm := natEnc x.1; let lq := natEnc x.2.1; let lr := natEnc x.2.2
    let S := lm.length + lq.length + lr.length + 2
    RunsWithin SrK.kIn SrK.kOut (fun _ => srProg) srUnpack
      (initStore SrK.kIn (none, none, false, false) ((nat3Enc x).map (Equiv.refl Bool)))
      (4 * lm.length + 4 * lq.length + 4 * lr.length + 18) 0 S
      ⟨(none, none, decide (x.2.1 ≠ 0), false), fun k => match k with | .kMask => lm | .kDrop => lq | .kRem => lr | _ => []⟩ := by
  intro lm lq lr S; set p2 := nat2Enc x.2
  let u0 : Store (fun _ : SrK => Bool) Lsσ := initStore SrK.kIn (none, none, false, false) ((nat3Enc x).map (Equiv.refl Bool))
  let u1 : Store (fun _ : SrK => Bool) Lsσ := ⟨(none, none, true, false), fun k => match k with | .kIn => nat3Enc x | _ => []⟩
  let u2 : Store (fun _ : SrK => Bool) Lsσ := ⟨(none, none, false, false), fun k => match k with | .kIn => p2 | .kTmp => lm.reverse | _ => []⟩
  let u3 : Store (fun _ : SrK => Bool) Lsσ := ⟨(none, none, false, false), fun k => match k with | .kIn => p2 | .kMask => lm | _ => []⟩
  let u4 : Store (fun _ : SrK => Bool) Lsσ := ⟨(none, none, true, false), fun k => match k with | .kIn => p2 | .kMask => lm | _ => []⟩
  let u5 : Store (fun _ : SrK => Bool) Lsσ := ⟨(none, none, false, false), fun k => match k with | .kIn => lr | .kMask => lm | .kTmp => lq.reverse | _ => []⟩
  let u6 : Store (fun _ : SrK => Bool) Lsσ := ⟨(none, none, false, false), fun k => match k with | .kIn => lr | .kMask => lm | .kDrop => lq | _ => []⟩
  let u7 : Store (fun _ : SrK => Bool) Lsσ := ⟨(none, none, false, false), fun k => match k with | .kMask => lm | .kDrop => lq | .kTmp => lr.reverse | _ => []⟩
  let u8 : Store (fun _ : SrK => Bool) Lsσ := ⟨(none, none, false, false), fun k => match k with | .kMask => lm | .kDrop => lq | .kRem => lr | _ => []⟩
  let u9 : Store (fun _ : SrK => Bool) Lsσ := ⟨(none, none, decide (x.2.1 ≠ 0), false), fun k => match k with | .kMask => lm | .kDrop => lq | .kRem => lr | _ => []⟩
  have r01 : RunsWithin SrK.kIn SrK.kOut (fun _ => srProg) (.act srSetOuter) u0 1 0 S u1 :=
    srAct ((Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [u0, initStore]⟩) (by rw [sr_ws]; simp [u0, initStore]) (by rw [sr_ws]; simp [u1])
  have r12 : RunsWithin SrK.kIn SrK.kOut (fun _ => srProg) (.loop (fun v => v.2.2.1) (.act (lsPopPairStep SrK.kIn SrK.kTmp))) u1 (2 * lm.length + 3) 0 S u2 :=
    runsWithin_congr_end (lsPopPairLoop_spec (k₀ := SrK.kIn) (k₁ := SrK.kOut) (fun _ => srProg) SrK.kIn SrK.kTmp (by decide) lm p2 S u1.stk rfl (by rw [sr_ws]; simp [u1]; omega))
      ((Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [u1]⟩)
  have r23 := srTransfer (src := SrK.kTmp) (dst := SrK.kMask) (by decide) (s := u2) (t := u3) (T := 2 * lm.length + 2) (S := S) (by simp [u2]) (by rw [sr_ws]; simp [u2]; omega) ((Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [u2]⟩)
  have r34 : RunsWithin SrK.kIn SrK.kOut (fun _ => srProg) (.act srSetOuter) u3 1 0 S u4 :=
    srAct ((Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> rfl⟩) (by rw [sr_ws]; simp [u3]; omega) (by rw [sr_ws]; simp [u4]; omega)
  have r45 : RunsWithin SrK.kIn SrK.kOut (fun _ => srProg) (.loop (fun v => v.2.2.1) (.act (lsPopPairStep SrK.kIn SrK.kTmp))) u4 (2 * lq.length + 3) 0 S u5 :=
    runsWithin_congr_end (lsPopPairLoop_spec (k₀ := SrK.kIn) (k₁ := SrK.kOut) (fun _ => srProg) SrK.kIn SrK.kTmp (by decide) lq lr S u4.stk rfl (by rw [sr_ws]; simp [u4]; omega))
      ((Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [u4]⟩)
  have r56 := srTransfer (src := SrK.kTmp) (dst := SrK.kDrop) (by decide) (s := u5) (t := u6) (T := 2 * lq.length + 2) (S := S) (by simp [u5]) (by rw [sr_ws]; simp [u5]; omega) ((Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [u5]⟩)
  have r67 := srTransfer (src := SrK.kIn) (dst := SrK.kTmp) (by decide) (s := u6) (t := u7) (T := 2 * lr.length + 2) (S := S) (by simp [u6]) (by rw [sr_ws]; simp [u6]; omega) ((Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [u6]⟩)
  have r78 := srTransfer (src := SrK.kTmp) (dst := SrK.kRem) (by decide) (s := u7) (t := u8) (T := 2 * lr.length + 2) (S := S) (by simp [u7]) (by rw [sr_ws]; simp [u7]; omega) ((Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [u7]⟩)
  have r89 : RunsWithin SrK.kIn SrK.kOut (fun _ => srProg) (.act srPeekDrop) u8 1 0 S u9 :=
    srAct ((Store.mk.injEq ..).mpr ⟨by simp [u8, lq, sr_head?_isSome], funext fun k => by cases k <;> rfl⟩) (by rw [sr_ws]; simp [u8]; omega) (by rw [sr_ws]; simp [u9]; omega)
  exact (rw_seq_flat r01 (rw_seq_flat r12 (rw_seq_flat r23 (rw_seq_flat r34 (rw_seq_flat r45
    (rw_seq_flat r56 (rw_seq_flat r67 (rw_seq_flat r78 r89)))))))).mono (by omega) le_rfl le_rfl

private lemma srDecPopStep (k : SrK) (hk1 : k ≠ SrK.kIn) (hk2 : k ≠ SrK.kOut) (hk3 : k ≠ SrK.kTmp) (hk4 : k ≠ SrK.kMask)
    (n S : ℕ) (stk : SrK → List Bool) (hl : stk k = natEnc (n + 1)) (hkt : stk .kTmp = [])
    (hws : storeWorkSpace SrK.kIn SrK.kOut (⟨(none, none, true, false), stk⟩ : Store (fun _ : SrK => Bool) Lsσ) + 1 ≤ S)
    (finAct : Action (fun _ : SrK => Bool) Lsσ) (sEnd : Store (fun _ : SrK => Bool) Lsσ)
    (hfin : finAct.run ⟨(none, none, true, false), Function.update (Function.update stk k (natEnc n)) .kMask (stk .kMask).tail⟩ = sEnd)
    (hwsEnd : storeWorkSpace SrK.kIn SrK.kOut sEnd ≤ S) :
    RunsWithin SrK.kIn SrK.kOut (fun _ => srProg)
      (.seq (.act srSetInner) (.seq (.loop (fun v => v.2.2.2) (.act (lsDecStep k SrK.kTmp)))
        (.seq (transferMapStackProg SrK.kTmp k _root_.id lsSl) (.seq (.act srPopMask) (.act finAct)))))
      ⟨(none, none, true, false), stk⟩ (4 * lsDecFlips (natEnc (n + 1)) + 8) 0 S sEnd := by
  have hne : natEnc (n + 1) ≠ [] := fun hz => Nat.succ_ne_zero n (natEnc_eq_nil_iff.mp hz)
  have hdec : lsDecBits (natEnc (n + 1)) = natEnc n := by simpa using lsDecBits_natEnc (Nat.succ_pos n)
  have hlen : (natEnc n).length ≤ (natEnc (n + 1)).length := by rw [← hdec]; exact lsDecBits_length_le _
  have hfl : lsDecFlips (natEnc (n + 1)) + ((natEnc n).drop (lsDecFlips (natEnc (n + 1)))).length = (natEnc n).length := by
    have := congrArg List.length (lsDecBits_rebuild (natEnc (n + 1))); rw [hdec, List.length_append, List.length_replicate] at this; exact this
  have htl : (stk .kMask).tail.length ≤ (stk .kMask).length := by cases stk .kMask <;> simp
  let s0 : Store (fun _ : SrK => Bool) Lsσ := ⟨(none, none, true, false), stk⟩
  let s1 : Store (fun _ : SrK => Bool) Lsσ := ⟨(none, none, true, true), stk⟩
  let s2 : Store (fun _ : SrK => Bool) Lsσ := ⟨(none, none, true, false), Function.update (Function.update stk k ((natEnc n).drop (lsDecFlips (natEnc (n + 1))))) .kTmp (List.replicate (lsDecFlips (natEnc (n + 1))) true)⟩
  let s3 : Store (fun _ : SrK => Bool) Lsσ := ⟨(none, none, true, false), Function.update stk k (natEnc n)⟩
  let s4 : Store (fun _ : SrK => Bool) Lsσ := ⟨(none, none, true, false), Function.update (Function.update stk k (natEnc n)) .kMask (stk .kMask).tail⟩
  have hws0 : storeWorkSpace SrK.kIn SrK.kOut s0 + 1 ≤ S := hws
  have hws_s2 : storeWorkSpace SrK.kIn SrK.kOut s2 ≤ S := by rw [sr_ws] at hws0 ⊢; cases k <;> simp_all [s0, s2] <;> omega
  have hws_s3 : storeWorkSpace SrK.kIn SrK.kOut s3 ≤ S := by rw [sr_ws] at hws0 ⊢; cases k <;> simp_all [s0, s3] <;> omega
  have hws_s4 : storeWorkSpace SrK.kIn SrK.kOut s4 ≤ S := by rw [sr_ws] at hws0 ⊢; cases k <;> simp_all [s0, s4] <;> omega
  have r1 : RunsWithin SrK.kIn SrK.kOut (fun _ => srProg) (.act srSetInner) s0 1 0 S s1 :=
    srAct rfl (by omega) (by rw [sr_ws] at hws0 ⊢; dsimp only [s0, s1] at *; omega)
  have r2 : RunsWithin SrK.kIn SrK.kOut (fun _ => srProg) (.loop (fun v => v.2.2.2) (.act (lsDecStep k SrK.kTmp))) s1 (2 * lsDecFlips (natEnc (n + 1)) + 3) 0 S s2 :=
    runsWithin_congr_end (lsDecLoop_spec (k₀ := SrK.kIn) (k₁ := SrK.kOut) (fun _ => srProg) k SrK.kTmp hk3 hk1 hk2 true (natEnc (n + 1)) S stk hl (fun h => natEnc_getLast h) hne (by rw [sr_ws] at hws0 ⊢; dsimp only [s0] at hws0 ⊢; omega))
      ((Store.mk.injEq ..).mpr ⟨rfl, funext fun j => by
        by_cases hj : j = .kTmp
        · subst hj; simp [hkt]
        · by_cases hjk : j = k
          · subst hjk; simp [hdec, hj]
          · simp [hj, hjk]⟩)
  have r3 : RunsWithin SrK.kIn SrK.kOut (fun _ => srProg) (transferMapStackProg SrK.kTmp k _root_.id lsSl) s2 (2 * lsDecFlips (natEnc (n + 1)) + 2) 0 S s3 := by
    refine srTransfer hk3.symm (by simp [s2]) (by simpa using hws_s2) ?_
    refine (Store.mk.injEq ..).mpr ⟨rfl, funext fun j => ?_⟩
    by_cases hjk : j = k
    · subst hjk; simp [s2, hk3]; simpa [hdec] using lsDecBits_rebuild (natEnc (n + 1))
    · by_cases hjt : j = .kTmp
      · subst hjt; dsimp only [s2, s3]; simp [hjk, hkt]
      · dsimp only [s2, s3]; simp [hjk, hjt]
  have r4 : RunsWithin SrK.kIn SrK.kOut (fun _ => srProg) (.act srPopMask) s3 1 0 S s4 :=
    srAct ((Store.mk.injEq ..).mpr ⟨rfl, funext fun j => by
      dsimp only [srPopMask, Action.run, s3, s4]
      by_cases hj : j = .kMask
      · subst hj; simp [hk4.symm]
      · simp [hj]⟩) hws_s3 hws_s4
  have r5 : RunsWithin SrK.kIn SrK.kOut (fun _ => srProg) (.act finAct) s4 1 0 S sEnd := srAct hfin hws_s4 hwsEnd
  exact (rw_seq_flat r1 (rw_seq_flat r2 (rw_seq_flat r3 (rw_seq_flat r4 r5)))).mono (by omega) le_rfl le_rfl

private lemma srDrop_spec (x : ℕ × ℕ × ℕ) (d : ℕ) :
    ∀ (l : List Bool), l.length ≤ (natEnc x.1).length → (natEnc d).length ≤ (natEnc x.2.1).length →
    RunsWithin SrK.kIn SrK.kOut (fun _ => srProg) (.loop (fun v => v.2.2.1) srDropBody)
      ⟨(none, none, decide (d ≠ 0), false), fun k => match k with | .kMask => l | .kDrop => natEnc d | .kRem => natEnc x.2.2 | _ => []⟩
      (14 * d + 4 * lsCountFalses (natEnc d) + 1) 0 ((natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 2)
      ⟨(none, none, false, false), fun k => match k with | .kMask => l.drop d | .kRem => natEnc x.2.2 | _ => []⟩ := by
  set S := (natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 2
  induction d with
  | zero =>
    intro l hl _
    have heq : (⟨(none, none, decide (0 ≠ 0), false), fun k => match k with | .kMask => l | .kDrop => natEnc 0 | .kRem => natEnc x.2.2 | _ => []⟩ : Store (fun _ : SrK => Bool) Lsσ) =
        ⟨(none, none, false, false), fun k => match k with | .kMask => l.drop 0 | .kRem => natEnc x.2.2 | _ => []⟩ :=
      (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [natEnc_zero]⟩
    rw [heq]; exact (RunsWithin.loop_false rfl).mono (by omega) le_rfl (by rw [sr_ws]; simp; omega)
  | succ d ih =>
    intro l hl hd
    have hdec : lsDecBits (natEnc (d + 1)) = natEnc d := by simpa using lsDecBits_natEnc (Nat.succ_pos d)
    have hd' : (natEnc d).length ≤ (natEnc x.2.1).length := le_trans (by rw [← hdec]; exact lsDecBits_length_le _) hd
    have hpot := lsDecFlips_pot (natEnc (d + 1)); rw [hdec] at hpot
    have htl : l.tail.length ≤ (natEnc x.1).length := by cases l with | nil => simp | cons _ _ => simp at hl ⊢; omega
    have rBody := srDecPopStep SrK.kDrop (by decide) (by decide) (by decide) (by decide) d S
      (fun k => match k with | .kMask => l | .kDrop => natEnc (d + 1) | .kRem => natEnc x.2.2 | _ => []) rfl rfl
      (by rw [sr_ws]; simp; omega) srPeekDrop
      ⟨(none, none, decide (d ≠ 0), false), fun k => match k with | .kMask => l.tail | .kDrop => natEnc d | .kRem => natEnc x.2.2 | _ => []⟩
      ((Store.mk.injEq ..).mpr ⟨by simp [sr_head?_isSome], funext fun k => by cases k <;> simp⟩) (by rw [sr_ws]; simp; omega)
    have rRec := ih l.tail htl hd'; rw [show l.tail.drop d = l.drop (d + 1) by cases l <;> simp] at rRec
    exact rw_loop_true rfl rBody rRec (by omega)

private lemma srScan_spec (x : ℕ × ℕ × ℕ) (rem : ℕ) :
    ∀ (l : List Bool), l.length ≤ (natEnc x.1).length → (natEnc rem).length ≤ (natEnc x.2.2).length →
    RunsWithin SrK.kIn SrK.kOut (fun _ => srProg) (.loop (fun v => v.2.2.1) srScanBody)
      ⟨(none, none, decide (rem ≠ 0) && l.head?.getD false, false), fun k => match k with | .kMask => l | .kRem => natEnc rem | _ => []⟩
      (14 * rem + 4 * lsCountFalses (natEnc rem) + 1) 0 ((natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 2)
      ⟨(none, none, false, false), fun k => match k with | .kMask => l.drop (rem - scanRem l rem) | .kRem => natEnc (scanRem l rem) | _ => []⟩ := by
  set S := (natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 2
  induction rem with
  | zero =>
    intro l hl _
    have heq : (⟨(none, none, decide (0 ≠ 0) && l.head?.getD false, false), fun k => match k with | .kMask => l | .kRem => natEnc 0 | _ => []⟩ : Store (fun _ : SrK => Bool) Lsσ) =
        ⟨(none, none, false, false), fun k => match k with | .kMask => l.drop (0 - scanRem l 0) | .kRem => natEnc (scanRem l 0) | _ => []⟩ :=
      (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [scanRem]⟩
    rw [heq]; exact (RunsWithin.loop_false rfl).mono (by omega) le_rfl (by rw [sr_ws]; simp [scanRem]; omega)
  | succ rem ih =>
    intro l hl hr
    cases hb : l.head?.getD false with
    | false =>
      have heq : (⟨(none, none, decide (rem + 1 ≠ 0) && false, false), fun k => match k with | .kMask => l | .kRem => natEnc (rem + 1) | _ => []⟩ : Store (fun _ : SrK => Bool) Lsσ) =
          ⟨(none, none, false, false), fun k => match k with | .kMask => l.drop (rem + 1 - scanRem l (rem + 1)) | .kRem => natEnc (scanRem l (rem + 1)) | _ => []⟩ :=
        (Store.mk.injEq ..).mpr ⟨by simp, funext fun k => by cases k <;> simp [scanRem, hb]⟩
      rw [heq]; exact (RunsWithin.loop_false rfl).mono (by omega) le_rfl (by rw [sr_ws]; simp [scanRem, hb]; omega)
    | true =>
      have hdecR : lsDecBits (natEnc (rem + 1)) = natEnc rem := by simpa using lsDecBits_natEnc (Nat.succ_pos rem)
      have hr' : (natEnc rem).length ≤ (natEnc x.2.2).length := le_trans (by rw [← hdecR]; exact lsDecBits_length_le _) hr
      have hpotR := lsDecFlips_pot (natEnc (rem + 1)); rw [hdecR] at hpotR
      have htl : l.tail.length ≤ (natEnc x.1).length := by cases l with | nil => simp | cons _ _ => simp at hl ⊢; omega
      have rBody := srDecPopStep SrK.kRem (by decide) (by decide) (by decide) (by decide) rem S
        (fun k => match k with | .kMask => l | .kRem => natEnc (rem + 1) | _ => []) rfl rfl
        (by rw [sr_ws]; simp; omega) srCheckScan
        ⟨(none, none, decide (rem ≠ 0) && l.tail.head?.getD false, false), fun k => match k with | .kMask => l.tail | .kRem => natEnc rem | _ => []⟩
        ((Store.mk.injEq ..).mpr ⟨by simp [sr_head?_isSome, sr_opt_eq_true], funext fun k => by cases k <;> simp⟩) (by rw [sr_ws]; simp; omega)
      have rRec := ih l.tail htl hr'
      have hfin : (⟨(none, none, false, false), fun k => match k with | .kMask => l.tail.drop (rem - scanRem l.tail rem) | .kRem => natEnc (scanRem l.tail rem) | _ => []⟩ : Store (fun _ : SrK => Bool) Lsσ) =
          ⟨(none, none, false, false), fun k => match k with | .kMask => l.drop (rem + 1 - scanRem l (rem + 1)) | .kRem => natEnc (scanRem l (rem + 1)) | _ => []⟩ := by
        refine (Store.mk.injEq ..).mpr ⟨rfl, funext fun k => ?_⟩
        have hstep : scanRem l (rem + 1) = scanRem l.tail rem := by simp [scanRem, hb]
        have hle := scanRem_le l.tail rem
        cases k with
        | kMask => dsimp only; rw [hstep, show rem + 1 - scanRem l.tail rem = (rem - scanRem l.tail rem) + 1 by omega]; cases l <;> simp
        | _ => simp [hstep]
      rw [hfin] at rRec; exact rw_loop_true rfl rBody rRec (by omega)

private lemma srProg_spec (x : ℕ × ℕ × ℕ) :
    let lm := natEnc x.1; let lq := natEnc x.2.1; let lr := natEnc x.2.2
    RunsWithin SrK.kIn SrK.kOut (fun _ => srProg) srProg
      (initStore SrK.kIn (none, none, false, false) ((nat3Enc x).map (Equiv.refl Bool)))
      (14 * x.2.1 + 14 * x.2.2 + 6 * lm.length + 8 * lq.length + 12 * lr.length + 28) 0
      (lm.length + lq.length + lr.length + 2)
      (haltStore SrK.kOut (none, none, false, false) ((natEnc (scanRemAux x.1 x.2.1 x.2.2)).map (Equiv.refl Bool))) := by
  intro lm lq lr; set S := lm.length + lq.length + lr.length + 2; set res := scanRemAux x.1 x.2.1 x.2.2
  have hresL : (natEnc res).length ≤ lr.length := natEnc_length_mono (scanRem_le _ _)
  have r1 := srUnpack_spec x; have r2 := srDrop_spec x x.2.1 lm le_rfl le_rfl
  have hcfQ := lsCountFalses_le lq; have hcfR := lsCountFalses_le lr
  let sDrop : Store (fun _ : SrK => Bool) Lsσ := ⟨(none, none, false, false), fun k => match k with | .kMask => lm.drop x.2.1 | .kRem => lr | _ => []⟩
  let sChk : Store (fun _ : SrK => Bool) Lsσ := ⟨(none, none, decide (x.2.2 ≠ 0) && (lm.drop x.2.1).head?.getD false, false), fun k => match k with | .kMask => lm.drop x.2.1 | .kRem => lr | _ => []⟩
  have r3 : RunsWithin SrK.kIn SrK.kOut (fun _ => srProg) (.act srCheckScan) sDrop 1 0 S sChk :=
    srAct ((Store.mk.injEq ..).mpr ⟨by simp [sDrop, lr, sr_head?_isSome, sr_opt_eq_true], funext fun k => by cases k <;> rfl⟩) (by rw [sr_ws]; simp [sDrop]; omega) (by rw [sr_ws]; simp [sChk]; omega)
  have r4 := srScan_spec x x.2.2 (lm.drop x.2.1) (by simp [lm]) le_rfl
  let f0 : Store (fun _ : SrK => Bool) Lsσ := ⟨(none, none, false, false), fun k => match k with | .kMask => (lm.drop x.2.1).drop (x.2.2 - res) | .kRem => natEnc res | _ => []⟩
  let f1 : Store (fun _ : SrK => Bool) Lsσ := ⟨(none, none, false, false), fun k => match k with | .kRem => natEnc res | _ => []⟩
  let f2 : Store (fun _ : SrK => Bool) Lsσ := ⟨(none, none, false, false), fun k => match k with | .kTmp => (natEnc res).reverse | _ => []⟩
  let f3 : Store (fun _ : SrK => Bool) Lsσ := haltStore SrK.kOut (none, none, false, false) ((natEnc res).map (Equiv.refl Bool))
  have rf1 : RunsWithin SrK.kIn SrK.kOut (fun _ => srProg) (clearStackProg SrK.kMask lsSl) f0 (2 * lm.length + 2) 0 S f1 :=
    runsWithin_congr_end ((clearStackProg_spec (k₀ := SrK.kIn) (k₁ := SrK.kOut) (body := fun _ => srProg) SrK.kMask lsSl f0).mono (by simp [f0]) le_rfl (by rw [sr_ws]; simp [f0]; omega))
      ((Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [f0]⟩)
  have rf2 := srTransfer (src := SrK.kRem) (dst := SrK.kTmp) (by decide) (s := f1) (t := f2) (T := 2 * lr.length + 2) (S := S) (by simp [f1]; omega) (by rw [sr_ws]; simp [f1]; omega) ((Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [f1]⟩)
  have rf3 := srTransfer (src := SrK.kTmp) (dst := SrK.kOut) (by decide) (s := f2) (t := f3) (T := 2 * lr.length + 2) (S := S) (by simp [f2]; omega) (by rw [sr_ws]; simp [f2]; omega) ((Store.mk.injEq ..).mpr ⟨rfl, funext fun k => by cases k <;> simp [f2]⟩)
  exact (rw_seq_flat r1 (rw_seq_flat r2 (rw_seq_flat r3 (rw_seq_flat r4 (rw_seq_flat rf1 (rw_seq_flat rf2 rf3)))))).mono
    (by dsimp only [lm, lq, lr] at hcfQ hcfR ⊢; omega) le_rfl le_rfl

private noncomputable def tmScanRem : TM2Spec nat3Enc natEnc (fun x => scanRemAux x.1 x.2.1 x.2.2) :=
  TM2Spec.of_stackProg (K := SrK) (Γ := fun _ => Bool) (σ := Lsσ) (P := Unit)
    nat3Enc natEnc (fun x => scanRemAux x.1 x.2.1 x.2.2)
    SrK.kIn SrK.kOut (none, none, false, false) (Equiv.refl Bool) (Equiv.refl Bool) (fun _ => srProg) ()
    (fun _ => srProg_noPush) (fun _ => srProg_noPop)
    (fun x => 14 * x.2.1 + 14 * x.2.2 + 6 * (natEnc x.1).length + 8 * (natEnc x.2.1).length + 12 * (natEnc x.2.2).length + 28)
    0 (fun x => (natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 2) srProg_spec

private lemma tmScanRem_cost (x : ℕ × ℕ × ℕ) :
    tmScanRem.timeOf x ≤ 40 * ((natEnc x.1).length + x.2.1 + x.2.2 + 1) ∧
    tmScanRem.spaceOf x ≤ 8 * ((natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1) := by
  have hq := natEnc_length_le_self x.2.1; have hr := natEnc_length_le_self x.2.2
  have hres : (natEnc (scanRemAux x.1 x.2.1 x.2.2)).length ≤ (natEnc x.2.2).length :=
    natEnc_length_mono (scanRem_le ((natEnc x.1).drop x.2.1) x.2.2)
  have h3 : (nat3Enc x).length = 2 * (natEnc x.1).length + 2 * (natEnc x.2.1).length + (natEnc x.2.2).length + 4 := by
    simp only [nat3Enc, nat2Enc, pairBitEnc_length]; omega
  constructor
  · change 14 * x.2.1 + 14 * x.2.2 + 6 * (natEnc x.1).length + 8 * (natEnc x.2.1).length + 12 * (natEnc x.2.2).length + 28 + 2 ≤ _; omega
  · change (natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 2 + 0 + 1 + (nat3Enc x).length + (natEnc (scanRemAux x.1 x.2.1 x.2.2)).length ≤ _
    dsimp only [scanRemAux] at hres ⊢; omega

attribute [irreducible] tmScanRem

/-- Single-pass next-unmarked scanner `(mask, (q, rem)) ↦ nextUnmarkedAux mask q rem`. -/
noncomputable def tmNextUnmarkedAux : TM2Spec nat3Enc natEnc (fun x => nextUnmarkedAux x.1 x.2.1 x.2.2) :=
  let mQ := TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc)
  let mRem := TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc)
  TM2Spec.comp (TM2Spec.pair mQ (TM2Spec.comp (TM2Spec.pair mRem tmScanRem) tmNatSub)) tmNatAdd

theorem tmNextUnmarkedAux_cost (x : ℕ × ℕ × ℕ) :
    tmNextUnmarkedAux.timeOf x ≤ 10000 * ((natEnc x.1).length + x.2.1 + x.2.2 + 1) ∧
    tmNextUnmarkedAux.spaceOf x ≤ 600 * ((natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1) := by
  set B := (natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
  have hq := natEnc_length_le_self x.2.1; have hr := natEnc_length_le_self x.2.2
  have hxL : (nat3Enc x).length ≤ 6 * B := by rw [ah_nat3_len]; dsimp only [B]; omega
  have hsrL : (natEnc (scanRemAux x.1 x.2.1 x.2.2)).length ≤ (natEnc x.2.2).length := natEnc_length_mono (scanRem_le _ _)
  have hdifL : (natEnc (x.2.2 - scanRemAux x.1 x.2.1 x.2.2)).length ≤ (natEnc x.2.2).length := natEnc_length_sub_le _ _
  have houtL : (natEnc (nextUnmarkedAux x.1 x.2.1 x.2.2)).length ≤ (natEnc x.2.1).length + (natEnc x.2.2).length + 1 :=
    le_trans (natEnc_length_add_le _ _) (by omega)
  let mQ := TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc)
  let mRem := TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc)
  have hQ : mQ.timeOf x ≤ 150 * B ∧ mQ.spaceOf x ≤ 60 * B := by
    have h := ah_comp_ts (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc) x ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
    simp only [tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf, tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf, ah_nat3_len, ah_nat2_len] at h
    exact ⟨le_trans h.1 (by dsimp only [B]; omega), le_trans h.2 (by dsimp only [B]; omega)⟩
  have hR : mRem.timeOf x ≤ 150 * B ∧ mRem.spaceOf x ≤ 60 * B := by
    have h := ah_comp_ts (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc) x ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
    simp only [tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf, ah_nat3_len, ah_nat2_len] at h
    exact ⟨le_trans h.1 (by dsimp only [B]; omega), le_trans h.2 (by dsimp only [B]; omega)⟩
  have hDiff := ah_comp_ts (TM2Spec.pair mRem tmScanRem) tmNatSub x
    (ah_pair_ts mRem tmScanRem x hR (tmScanRem_cost x)) ⟨tmNatSub_timeOf_le _, tmNatSub_spaceOf_le _⟩
  simp only [ah_nat2_len] at hDiff
  have hFull := ah_comp_ts (TM2Spec.pair mQ (TM2Spec.comp (TM2Spec.pair mRem tmScanRem) tmNatSub)) tmNatAdd x
    (ah_pair_ts mQ _ x hQ hDiff) ⟨tmNatAdd_timeOf_le _, tmNatAdd_spaceOf_le _⟩
  simp only [ah_nat2_len] at hFull; dsimp only [nat3Enc] at hxL
  exact ⟨le_trans hFull.1 (by dsimp only [B, nextUnmarkedAux] at *; omega),
         le_trans hFull.2 (by dsimp only [B, nextUnmarkedAux] at *; omega)⟩

attribute [irreducible] tmNextUnmarkedAux

end PrimeDirichletTM2.TM2.ArithSubroutines
