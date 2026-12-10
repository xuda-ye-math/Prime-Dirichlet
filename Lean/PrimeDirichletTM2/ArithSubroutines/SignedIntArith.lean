import PrimeDirichletTM2.ArithSubroutines.CombinatorCosts
import Mathlib.Basic.Real.Basic

/-!
# Signed Integer Fixed-Point Arithmetic & Half-Upward Rounding (`SignedIntArith`)

Clean, fully `[irreducible]` `Turing.FinTM2` (`TM2Spec`) arithmetic over `Model.intBitEnc`:

1. Multi-bit unsigned shifts `tmNatShiftR` (`(x, k) ↦ x / 2^k`) and `tmNatShiftL` (`(x, k) ↦ x * 2^k`).
2. Signed integer primitives on `Model.intBitEnc`:
   `tmIntIsNeg`, `tmIntNatAbs`, `tmNatToInt`, `tmNegNatToInt`, `tmIntNeg`, `tmIntAdd`, `tmIntSub`,
   `tmIntMul`, `tmIntDivFloor`, `tmIntShiftR`, `tmIntShiftL`, `tmIntScaleMul`,
   all in polynomial time and linear space.
3. Deterministic half-upward rounding `roundHalfUp u s := if s = 0 then u else Int.fdiv (u + 2^(s-1)) (2^s)`
   and `tmRoundHalfUp`, with certified error `|(roundHalfUp u s : ℝ) - (u : ℝ) / 2^s| ≤ 1/2`.
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2
open PrimeDirichletTM2.TM2.StackProg PrimeDirichletTM2.TM2.TapeSubroutines

namespace PrimeDirichletTM2.TM2.ArithSubroutines

set_option Elab.async false

private lemma si_le_sq {n : ℕ} (h : 1 ≤ n) : n ≤ n ^ 2 := by
  rw [sq]; exact Nat.le_mul_of_pos_left n h

/-! ## Section 1: Multi-Bit Unsigned Shifts (`tmNatShiftR`, `tmNatShiftL`) -/

private def shiftRStepFn (p : ℕ × ℕ) : (ℕ × ℕ) ⊕ ℕ :=
  if decide (p.1 = 0) then .inr 0
  else if decide (p.2 = 0) then .inr p.1
  else .inl (p.1 / 2, p.2 - 1)

private noncomputable def tmShiftRStep :
    TM2Spec nat2Enc (sumBitEnc nat2Enc natEnc) shiftRStepFn :=
  let mNext := TM2Spec.pair (TM2Spec.comp (TM2Spec.fst natEnc natEnc) tmNatShiftR1)
    (TM2Spec.comp (TM2Spec.snd natEnc natEnc) (tmSubConst 1))
  TM2Spec.cond (TM2Spec.comp (TM2Spec.fst natEnc natEnc) tmIsZero)
    (TM2Spec.comp (TM2Spec.const nat2Enc natEnc 0) (tmInr nat2Enc natEnc))
    (TM2Spec.cond (TM2Spec.comp (TM2Spec.snd natEnc natEnc) tmIsZero)
      (TM2Spec.comp (TM2Spec.fst natEnc natEnc) (tmInr nat2Enc natEnc))
      (TM2Spec.comp mNext (tmInl nat2Enc natEnc)))

private lemma tmShiftRStep_cost (p : ℕ × ℕ) :
    tmShiftRStep.timeOf p ≤ 9000 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 24000 ∧
    tmShiftRStep.spaceOf p ≤ 500 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 700 := by
  set L := (natEnc p.1).length + (natEnc p.2).length + 1
  have hR1 := natEnc_length_div_le p.1 2; have hS1 := natEnc_length_sub_le p.2 1
  let mNext := TM2Spec.pair (TM2Spec.comp (TM2Spec.fst natEnc natEnc) tmNatShiftR1)
    (TM2Spec.comp (TM2Spec.snd natEnc natEnc) (tmSubConst 1))
  let mInl := TM2Spec.comp mNext (tmInl nat2Enc natEnc)
  let mD0 := TM2Spec.comp (TM2Spec.const nat2Enc natEnc 0) (tmInr nat2Enc natEnc)
  let mD1 := TM2Spec.comp (TM2Spec.fst natEnc natEnc) (tmInr nat2Enc natEnc)
  let mIn := TM2Spec.cond (TM2Spec.comp (TM2Spec.snd natEnc natEnc) tmIsZero) mD1 mInl
  have hT1 := comp_ts (TM2Spec.fst natEnc natEnc) tmIsZero p ⟨le_rfl, le_rfl⟩ (tmIsZero_cost p.1)
  have hT2 := comp_ts (TM2Spec.snd natEnc natEnc) tmIsZero p ⟨le_rfl, le_rfl⟩ (tmIsZero_cost p.2)
  have hD0 := comp_ts (TM2Spec.const nat2Enc natEnc 0) (tmInr nat2Enc natEnc) p ⟨le_rfl, le_rfl⟩ ⟨tmInr_timeOf_le _ _ 0, tmInr_spaceOf_le _ _ 0⟩
  have hD1 := comp_ts (TM2Spec.fst natEnc natEnc) (tmInr nat2Enc natEnc) p ⟨le_rfl, le_rfl⟩ ⟨tmInr_timeOf_le _ _ p.1, tmInr_spaceOf_le _ _ p.1⟩
  have h1 := comp_ts (TM2Spec.fst natEnc natEnc) tmNatShiftR1 p ⟨le_rfl, le_rfl⟩ ⟨tmNatShiftR1_timeOf_le p.1, tmNatShiftR1_spaceOf_le p.1⟩
  have h2 := comp_ts (TM2Spec.snd natEnc natEnc) (tmSubConst 1) p ⟨le_rfl, le_rfl⟩ (tmSubConst_cost 1 p.2)
  have hInl := comp_ts mNext (tmInl nat2Enc natEnc) p (pair_ts _ _ p h1 h2) ⟨tmInl_timeOf_le _ _ _, tmInl_spaceOf_le _ _ _⟩
  simp only [tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf, tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf,
    tm2Spec_const_timeOf, tm2Spec_const_spaceOf, nat2Enc_len, natEnc_length_zero, natEnc_length_one,
    boolBitEnc_len, sumBitEnc_inl_len, sumBitEnc_inr_len] at hT1 hT2 hD0 hD1 hInl
  have hIn := cond_ts (TM2Spec.comp (TM2Spec.snd natEnc natEnc) tmIsZero) mD1 mInl p hT2
    (tB := 1700 * L + 3000) (sB := 200 * L + 260)
    ⟨by split_ifs <;> (dsimp only [mD1, mInl, L] at hD1 hInl ⊢; omega), by split_ifs <;> (dsimp only [mD1, mInl, L] at hD1 hInl ⊢; omega)⟩
  have hIn' : mIn.timeOf p ≤ 3900 * L + 6900 ∧ mIn.spaceOf p ≤ 310 * L + 420 :=
    ⟨hIn.1.trans (by simp only [nat2Enc_len]; split_ifs <;> simp only [sumBitEnc_inl_len, sumBitEnc_inr_len, nat2Enc_len] <;> (dsimp only [L]; omega)),
     hIn.2.trans (by simp only [nat2Enc_len]; split_ifs <;> simp only [sumBitEnc_inl_len, sumBitEnc_inr_len, nat2Enc_len] <;> (dsimp only [L]; omega))⟩
  dsimp only [tmShiftRStep]
  have hc := cond_ts (TM2Spec.comp (TM2Spec.fst natEnc natEnc) tmIsZero) mD0 mIn p hT1
    (tB := 3900 * L + 6900) (sB := 310 * L + 420)
    ⟨by split_ifs <;> (dsimp only [mD0, mIn, L] at hD0 hIn' ⊢; omega), by split_ifs <;> (dsimp only [mD0, mIn, L] at hD0 hIn' ⊢; omega)⟩
  exact ⟨hc.1.trans (by simp only [nat2Enc_len]; split_ifs <;> simp only [sumBitEnc_inl_len, sumBitEnc_inr_len, nat2Enc_len, natEnc_length_zero] <;> (dsimp only [L]; omega)),
         hc.2.trans (by simp only [nat2Enc_len]; split_ifs <;> simp only [sumBitEnc_inl_len, sumBitEnc_inr_len, nat2Enc_len, natEnc_length_zero] <;> (dsimp only [L]; omega))⟩
attribute [irreducible] tmShiftRStep

/-- Multi-bit logical right shift `(x, k) ↦ x / 2 ^ k` in `O((|x|+1)*(|x|+|k|+1))` time and `O(|x|+|k|+1)` space. -/
noncomputable def tmNatShiftR : TM2Spec nat2Enc natEnc (fun p => p.1 / 2 ^ p.2) :=
  let L0 : ℕ × ℕ → ℕ := fun p => (natEnc p.1).length + (natEnc p.2).length + 1
  tmLoopBounded (fun p => p.1 / 2 ^ p.2) tmShiftRStep
    (fun p => ((natEnc p.1).length + 1) * (20000 * L0 p + 52000))
    (fun p => 600 * L0 p + 800)
    (fun p0 => by
      set L := (natEnc p0.1).length + (natEnc p0.2).length + 1
      refine loopTrace_of_measure_le
        (fun p : ℕ × ℕ => p.1 / 2 ^ p.2 = p0.1 / 2 ^ p0.2 ∧
          (natEnc p.1).length ≤ (natEnc p0.1).length ∧ (natEnc p.2).length ≤ (natEnc p0.2).length)
        (fun p => (natEnc p.1).length) (fun p => p.1 / 2 ^ p.2)
        ((natEnc p0.1).length + 1) (20000 * L + 52000) (600 * L + 800)
        (fun p hp => by
          rcases hp with ⟨hinv, hl1, hl2⟩
          have hC := tmShiftRStep_cost p; have hR1 := natEnc_length_div_le p.1 2; have hS1 := natEnc_length_sub_le p.2 1
          refine ⟨by dsimp only [shiftRStepFn]; split_ifs <;> simp only [nat2Enc_len, natEnc_length_zero] <;> (dsimp only [L] at hC ⊢; omega),
                  by dsimp only [shiftRStepFn]; split_ifs <;> simp only [nat2Enc_len, natEnc_length_zero] <;> (dsimp only [L] at hC ⊢; omega), ?_⟩
          dsimp only [shiftRStepFn]
          by_cases h1 : p.1 = 0
          · simp [h1]
          · simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte]
            by_cases h2 : p.2 = 0
            · simp [h2]
            · simp only [decide_eq_false h2, Bool.false_eq_true, ↓reduceIte]
              have hlen : (natEnc (p.1 / 2)).length + 1 = (natEnc p.1).length := by rw [natEnc_cons_div_mod h1, List.length_cons]
              have hdiv : (p.1 / 2) / 2 ^ (p.2 - 1) = p.1 / 2 ^ p.2 := by rw [Nat.div_div_eq_div_mul, ← pow_succ']; congr 2; omega
              exact ⟨⟨hdiv.trans hinv, by omega, by omega⟩, hdiv, by omega⟩)
        p0 ⟨rfl, le_rfl, le_rfl⟩ le_rfl)

lemma tmNatShiftR_cost (p : ℕ × ℕ) :
    tmNatShiftR.timeOf p ≤ 80000 * (((natEnc p.1).length + 1) * ((natEnc p.1).length + (natEnc p.2).length + 1)) + 80000 ∧
    tmNatShiftR.spaceOf p ≤ 800 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 1000 := by
  set L := (natEnc p.1).length + (natEnc p.2).length + 1
  have hOutL := natEnc_length_div_le p.1 (2 ^ p.2)
  have h2 : L ≤ ((natEnc p.1).length + 1) * L := Nat.le_mul_of_pos_left L (by omega)
  have h3 : (natEnc p.1).length + 1 ≤ ((natEnc p.1).length + 1) * L := Nat.le_mul_of_pos_right _ (by dsimp only [L]; omega)
  have hdist : ((natEnc p.1).length + 1) * (20000 * L + 52000) =
      20000 * (((natEnc p.1).length + 1) * L) + 52000 * ((natEnc p.1).length + 1) := by ring
  dsimp only [tmNatShiftR]; rw [tmLoopBounded_timeOf, tmLoopBounded_spaceOf]; simp only [nat2Enc_len]
  exact ⟨by dsimp only [L] at h2 h3 hdist ⊢; omega, by dsimp only [L]; omega⟩
lemma tmNatShiftR_timeOf_le (p : ℕ × ℕ) :
    tmNatShiftR.timeOf p ≤ 80000 * (((natEnc p.1).length + 1) * ((natEnc p.1).length + (natEnc p.2).length + 1)) + 80000 := (tmNatShiftR_cost p).1
lemma tmNatShiftR_spaceOf_le (p : ℕ × ℕ) :
    tmNatShiftR.spaceOf p ≤ 800 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 1000 := (tmNatShiftR_cost p).2
attribute [irreducible] tmNatShiftR

private def shiftLStepFn (p : ℕ × ℕ) : (ℕ × ℕ) ⊕ ℕ :=
  if decide (p.2 = 0) then .inr p.1 else .inl (2 * p.1, p.2 - 1)

private noncomputable def tmShiftLStep :
    TM2Spec nat2Enc (sumBitEnc nat2Enc natEnc) shiftLStepFn :=
  let mNext := TM2Spec.pair (TM2Spec.comp (TM2Spec.fst natEnc natEnc) tmNatShiftL1)
    (TM2Spec.comp (TM2Spec.snd natEnc natEnc) (tmSubConst 1))
  TM2Spec.cond (TM2Spec.comp (TM2Spec.snd natEnc natEnc) tmIsZero)
    (TM2Spec.comp (TM2Spec.fst natEnc natEnc) (tmInr nat2Enc natEnc))
    (TM2Spec.comp mNext (tmInl nat2Enc natEnc))

private lemma tmShiftLStep_cost (p : ℕ × ℕ) :
    tmShiftLStep.timeOf p ≤ 4500 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 8000 ∧
    tmShiftLStep.spaceOf p ≤ 350 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 500 := by
  set L := (natEnc p.1).length + (natEnc p.2).length + 1
  have hL1 := natEnc_length_two_mul_le p.1; have hS1 := natEnc_length_sub_le p.2 1
  let mNext := TM2Spec.pair (TM2Spec.comp (TM2Spec.fst natEnc natEnc) tmNatShiftL1)
    (TM2Spec.comp (TM2Spec.snd natEnc natEnc) (tmSubConst 1))
  have hT2 := comp_ts (TM2Spec.snd natEnc natEnc) tmIsZero p ⟨le_rfl, le_rfl⟩ (tmIsZero_cost p.2)
  have hD1 := comp_ts (TM2Spec.fst natEnc natEnc) (tmInr nat2Enc natEnc) p ⟨le_rfl, le_rfl⟩ ⟨tmInr_timeOf_le _ _ p.1, tmInr_spaceOf_le _ _ p.1⟩
  have h1 := comp_ts (TM2Spec.fst natEnc natEnc) tmNatShiftL1 p ⟨le_rfl, le_rfl⟩ ⟨tmNatShiftL1_timeOf_le p.1, tmNatShiftL1_spaceOf_le p.1⟩
  have h2 := comp_ts (TM2Spec.snd natEnc natEnc) (tmSubConst 1) p ⟨le_rfl, le_rfl⟩ (tmSubConst_cost 1 p.2)
  have hInl := comp_ts mNext (tmInl nat2Enc natEnc) p (pair_ts _ _ p h1 h2) ⟨tmInl_timeOf_le _ _ _, tmInl_spaceOf_le _ _ _⟩
  simp only [tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf, tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf,
    nat2Enc_len, natEnc_length_one, boolBitEnc_len, sumBitEnc_inl_len, sumBitEnc_inr_len] at hT2 hD1 hInl
  dsimp only [tmShiftLStep]
  have hc := cond_ts (TM2Spec.comp (TM2Spec.snd natEnc natEnc) tmIsZero)
    (TM2Spec.comp (TM2Spec.fst natEnc natEnc) (tmInr nat2Enc natEnc)) (TM2Spec.comp mNext (tmInl nat2Enc natEnc)) p hT2
    (tB := 1700 * L + 3000) (sB := 200 * L + 260)
    ⟨by split_ifs <;> (dsimp only [L] at hD1 hInl ⊢; omega), by split_ifs <;> (dsimp only [L] at hD1 hInl ⊢; omega)⟩
  exact ⟨hc.1.trans (by simp only [nat2Enc_len]; split_ifs <;> simp only [sumBitEnc_inl_len, sumBitEnc_inr_len, nat2Enc_len] <;> (dsimp only [L]; omega)),
         hc.2.trans (by simp only [nat2Enc_len]; split_ifs <;> simp only [sumBitEnc_inl_len, sumBitEnc_inr_len, nat2Enc_len] <;> (dsimp only [L]; omega))⟩
attribute [irreducible] tmShiftLStep

/-- Multi-bit left shift `(x, k) ↦ x * 2 ^ k` in `O((k+1)*(|x|+k+1))` time and `O(|x|+k+1)` space. -/
noncomputable def tmNatShiftL : TM2Spec nat2Enc natEnc (fun p => p.1 * 2 ^ p.2) :=
  let W : ℕ × ℕ → ℕ := fun p => (natEnc p.1).length + p.2 + 2
  tmLoopBounded (fun p => p.1 * 2 ^ p.2) tmShiftLStep
    (fun p => (p.2 + 1) * (20000 * W p + 30000))
    (fun p => 800 * W p + 1000)
    (fun p0 => by
      set B := (natEnc p0.1).length + p0.2 + 2
      refine loopTrace_of_measure_le
        (fun p : ℕ × ℕ => p.1 * 2 ^ p.2 = p0.1 * 2 ^ p0.2 ∧
          (natEnc p.1).length + p.2 ≤ (natEnc p0.1).length + p0.2)
        (fun p => p.2) (fun p => p.1 * 2 ^ p.2)
        (p0.2 + 1) (20000 * B + 30000) (800 * B + 1000)
        (fun p hp => by
          rcases hp with ⟨hinv, hlen⟩
          have hl2 := natEnc_length_le_self p.2; have hL1 := natEnc_length_two_mul_le p.1
          have hS1 := natEnc_length_sub_le p.2 1; have hC := tmShiftLStep_cost p
          refine ⟨by dsimp only [shiftLStepFn]; split_ifs <;> simp only [nat2Enc_len] <;> (dsimp only [B] at hC ⊢; omega),
                  by dsimp only [shiftLStepFn]; split_ifs <;> simp only [nat2Enc_len] <;> (dsimp only [B] at hC ⊢; omega), ?_⟩
          dsimp only [shiftLStepFn]
          by_cases h2 : p.2 = 0
          · simp [h2]
          · simp only [decide_eq_false h2, Bool.false_eq_true, ↓reduceIte]
            have hmul : 2 * p.1 * 2 ^ (p.2 - 1) = p.1 * 2 ^ p.2 := by
              calc 2 * p.1 * 2 ^ (p.2 - 1) = p.1 * (2 * 2 ^ (p.2 - 1)) := by ring
                _ = p.1 * 2 ^ (p.2 - 1 + 1) := by rw [← pow_succ']
                _ = p.1 * 2 ^ p.2 := by congr 2; omega
            exact ⟨⟨hmul.trans hinv, by omega⟩, hmul, by omega⟩)
        p0 ⟨rfl, le_rfl⟩ le_rfl)

lemma tmNatShiftL_cost (p : ℕ × ℕ) :
    tmNatShiftL.timeOf p ≤ 80000 * ((p.2 + 1) * ((natEnc p.1).length + p.2 + 1)) + 80000 ∧
    tmNatShiftL.spaceOf p ≤ 1000 * ((natEnc p.1).length + p.2 + 1) + 2000 := by
  set W := (natEnc p.1).length + p.2 + 1
  have hl2 := natEnc_length_le_self p.2; have hOut := natEnc_length_mul_two_pow_le p.1 p.2
  have h2 : W ≤ (p.2 + 1) * W := Nat.le_mul_of_pos_left W (by omega)
  have h3 : p.2 + 1 ≤ (p.2 + 1) * W := Nat.le_mul_of_pos_right _ (by dsimp only [W]; omega)
  have hdist : (p.2 + 1) * (20000 * ((natEnc p.1).length + p.2 + 2) + 30000) =
      20000 * ((p.2 + 1) * W) + 50000 * (p.2 + 1) := by dsimp only [W]; ring
  dsimp only [tmNatShiftL]; rw [tmLoopBounded_timeOf, tmLoopBounded_spaceOf]; simp only [nat2Enc_len]
  exact ⟨by dsimp only [W] at h2 h3 hdist ⊢; omega, by dsimp only [W]; omega⟩
lemma tmNatShiftL_timeOf_le (p : ℕ × ℕ) :
    tmNatShiftL.timeOf p ≤ 80000 * ((p.2 + 1) * ((natEnc p.1).length + p.2 + 1)) + 80000 := (tmNatShiftL_cost p).1
lemma tmNatShiftL_spaceOf_le (p : ℕ × ℕ) :
    tmNatShiftL.spaceOf p ≤ 1000 * ((natEnc p.1).length + p.2 + 1) + 2000 := (tmNatShiftL_cost p).2
attribute [irreducible] tmNatShiftL

/-! ## Section 2: Signed Integer (`ℤ`) Primitives on `Model.intBitEnc` -/

abbrev int2Enc : ℤ × ℤ → List Bool := pairBitEnc intBitEnc intBitEnc
lemma intBitEnc_length (z : ℤ) : (intBitEnc z).length = (natEnc z.natAbs).length + 1 := rfl
lemma int2Enc_length (p : ℤ × ℤ) :
    (int2Enc p).length = 2 * (natEnc p.1.natAbs).length + (natEnc p.2.natAbs).length + 5 := by
  simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega

private inductive IntHeadK | kIn | kOut deriving DecidableEq
private instance : Fintype IntHeadK where elems := {.kIn, .kOut}; complete x := by cases x <;> simp
@[reducible] private def intHeadΓ : IntHeadK → Type := fun _ => Bool
private def intHeadSl : Slot (Option Bool) Bool where get x := x; set _ y := y; get_set _ _ := rfl; set_set _ _ _ := rfl

/-- Extract the sign bit `z ↦ decide (z < 0)` of `Model.intBitEnc z` in linear time and space. -/
noncomputable def tmIntIsNeg : TM2Spec intBitEnc boolBitEnc (fun z => decide (z < 0)) := by
  let peekPushAct : Action intHeadΓ (Option Bool) :=
    .peek IntHeadK.kIn (fun _ o => o) (.push IntHeadK.kOut (fun v => v.getD false) (.load (fun _ => none) .done))
  let prog : Prog Unit intHeadΓ (Option Bool) := .seq (.act peekPushAct) (clearStackProg IntHeadK.kIn intHeadSl)
  refine TM2Spec.of_stackProg (K := IntHeadK) (Γ := intHeadΓ) (σ := Option Bool) (P := Unit)
    intBitEnc boolBitEnc (fun z => decide (z < 0)) .kIn .kOut none (Equiv.refl Bool) (Equiv.refl Bool) (fun _ => prog) ()
    (fun _ => ⟨⟨by decide, trivial⟩, clearStackProg_noPush _ _ _⟩)
    (fun _ => ⟨trivial, clearStackProg_noPop _ _ (by decide) _⟩)
    (fun z => 2 * (natEnc z.natAbs).length + 5) 0 (fun _ => 0) (fun z => ?_)
  have hws0 : ∀ st : Store intHeadΓ (Option Bool), storeWorkSpace IntHeadK.kIn IntHeadK.kOut st = 0 := by
    intro st; unfold storeWorkSpace
    have hfilt : (Finset.univ.filter (fun k : IntHeadK => k ≠ IntHeadK.kIn ∧ k ≠ IntHeadK.kOut)) = ∅ := by ext k; cases k <;> simp
    rw [hfilt, Finset.sum_empty]
  let s0 : Store intHeadΓ (Option Bool) := initStore IntHeadK.kIn none ((intBitEnc z).map (Equiv.refl Bool))
  let s1 : Store intHeadΓ (Option Bool) := ⟨none, fun k => match k with | .kIn => intBitEnc z | .kOut => [decide (z < 0)]⟩
  have hact : peekPushAct.run s0 = s1 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [s0, initStore, intBitEnc]
  have r1 : RunsWithin IntHeadK.kIn IntHeadK.kOut (fun _ => prog) (.act peekPushAct) s0 1 0 0 s1 := by
    rw [← hact]; exact RunsWithin.act_le _ s0 (by rw [hws0]) (by rw [hws0])
  have r2 : RunsWithin IntHeadK.kIn IntHeadK.kOut (fun _ => prog) (clearStackProg IntHeadK.kIn intHeadSl) s1
      (2 * (intBitEnc z).length + 2) 0 0 (haltStore IntHeadK.kOut none ((boolBitEnc (decide (z < 0))).map (Equiv.refl Bool))) := by
    have hr := clearStackProg_spec (k₀ := IntHeadK.kIn) (k₁ := IntHeadK.kOut) (body := fun _ => prog) IntHeadK.kIn intHeadSl s1
    rw [hws0] at hr; change RunsWithin _ _ _ _ _ (2 * (intBitEnc z).length + 2) _ _ _ at hr
    refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s1, boolBitEnc]
  exact (r1.seq r2).mono (by rw [intBitEnc_length]; omega) (by simp) (by simp)

lemma tmIntIsNeg_cost (z : ℤ) :
    tmIntIsNeg.timeOf z ≤ 2 * (natEnc z.natAbs).length + 7 ∧ tmIntIsNeg.spaceOf z ≤ (natEnc z.natAbs).length + 3 :=
  ⟨le_rfl, by change 0 + 0 + 1 + (intBitEnc z).length + (boolBitEnc (decide (z < 0))).length ≤ _; simp [intBitEnc_length, boolBitEnc]; omega⟩
lemma tmIntIsNeg_timeOf_le (z : ℤ) : tmIntIsNeg.timeOf z ≤ 2 * (natEnc z.natAbs).length + 7 := (tmIntIsNeg_cost z).1
lemma tmIntIsNeg_spaceOf_le (z : ℤ) : tmIntIsNeg.spaceOf z ≤ (natEnc z.natAbs).length + 3 := (tmIntIsNeg_cost z).2
attribute [irreducible] tmIntIsNeg

private inductive IntAbsK | kIn | kTmp | kOut deriving DecidableEq
private instance : Fintype IntAbsK where elems := {.kIn, .kTmp, .kOut}; complete x := by cases x <;> simp
@[reducible] private def intAbsΓ : IntAbsK → Type := fun _ => Bool
private def intAbsSl : Slot (Option Bool) Bool where get x := x; set _ y := y; get_set _ _ := rfl; set_set _ _ _ := rfl
private lemma intAbs_ws {σ : Type} (st : Store intAbsΓ σ) :
    storeWorkSpace IntAbsK.kIn IntAbsK.kOut st = (st.stk IntAbsK.kTmp).length := by
  have hfilt : (Finset.univ.filter (fun k : IntAbsK => k ≠ IntAbsK.kIn ∧ k ≠ IntAbsK.kOut)) = {.kTmp} := by ext k; cases k <;> simp
  unfold storeWorkSpace; rw [hfilt, Finset.sum_singleton]

/-- Extract the magnitude `z ↦ z.natAbs` of `Model.intBitEnc z` in linear time and space. -/
noncomputable def tmIntNatAbs : TM2Spec intBitEnc natEnc Int.natAbs := by
  let prog : Prog Unit intAbsΓ (Option Bool) :=
    .seq (.act (.pop IntAbsK.kIn (fun _ _ => none) .done))
      (.seq (transferMapStackProg IntAbsK.kIn IntAbsK.kTmp _root_.id intAbsSl)
            (transferMapStackProg IntAbsK.kTmp IntAbsK.kOut _root_.id intAbsSl))
  refine TM2Spec.of_stackProg (K := IntAbsK) (Γ := intAbsΓ) (σ := Option Bool) (P := Unit)
    intBitEnc natEnc Int.natAbs .kIn .kOut none (Equiv.refl Bool) (Equiv.refl Bool) (fun _ => prog) ()
    (fun _ => ⟨trivial, ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _, transferMapStackProg_noPush _ _ _ (by decide) _ _⟩⟩)
    (fun _ => ⟨⟨by decide, trivial⟩, ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _, transferMapStackProg_noPop _ _ _ (by decide) _ _⟩⟩)
    (fun z => 4 * (natEnc z.natAbs).length + 8) 0 (fun z => (natEnc z.natAbs).length) (fun z => ?_)
  set b := decide (z < 0); set l := natEnc z.natAbs
  let s0 : Store intAbsΓ (Option Bool) := ⟨none, fun k => match k with | .kIn => b :: l | _ => []⟩
  let s1 : Store intAbsΓ (Option Bool) := ⟨none, fun k => match k with | .kIn => l | _ => []⟩
  let s2 : Store intAbsΓ (Option Bool) := ⟨none, fun k => match k with | .kTmp => l.reverse | _ => []⟩
  let s3 : Store intAbsΓ (Option Bool) := ⟨none, fun k => match k with | .kOut => l | _ => []⟩
  have hs0 : initStore IntAbsK.kIn none ((intBitEnc z).map (Equiv.refl Bool)) = s0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> simp [intBitEnc, b, l]
  have hs3 : s3 = haltStore IntAbsK.kOut none ((natEnc z.natAbs).map (Equiv.refl Bool)) := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> simp [l]
  have r1 : RunsWithin IntAbsK.kIn IntAbsK.kOut (fun _ => prog) (.act (.pop IntAbsK.kIn (fun _ _ => none) .done)) s0 1 0 l.length s1 := by
    have hr : (Action.pop (Γ := intAbsΓ) (σ := Option Bool) IntAbsK.kIn (fun _ _ => none) .done).run s0 = s1 := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> simp [s0]
    exact runsWithin_congr_end (RunsWithin.act_le _ s0 (by rw [intAbs_ws]; simp [s0]) (by rw [hr, intAbs_ws]; simp [s1])) hr
  have r2 : RunsWithin IntAbsK.kIn IntAbsK.kOut (fun _ => prog) (transferMapStackProg IntAbsK.kIn IntAbsK.kTmp _root_.id intAbsSl) s1 (2 * l.length + 2) 0 l.length s2 := by
    have hr := transferMapStackProg_spec (k₀ := IntAbsK.kIn) (k₁ := IntAbsK.kOut) (body := fun _ => prog) IntAbsK.kIn IntAbsK.kTmp (by decide) _root_.id intAbsSl s1
    have hws1 : storeWorkSpace IntAbsK.kIn IntAbsK.kOut s1 = 0 := by rw [intAbs_ws]; rfl
    have hcond : ¬ ((IntAbsK.kIn ≠ IntAbsK.kIn ∧ IntAbsK.kIn ≠ IntAbsK.kOut) ∨ IntAbsK.kTmp = IntAbsK.kIn ∨ IntAbsK.kTmp = IntAbsK.kOut) := by decide
    simp only [hcond, ↓reduceIte, hws1, zero_add] at hr
    refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩); funext k; cases k <;> simp [s1]
  have r3 : RunsWithin IntAbsK.kIn IntAbsK.kOut (fun _ => prog) (transferMapStackProg IntAbsK.kTmp IntAbsK.kOut _root_.id intAbsSl) s2 (2 * l.length + 2) 0 l.length s3 := by
    have hr := transferMapStackProg_spec (k₀ := IntAbsK.kIn) (k₁ := IntAbsK.kOut) (body := fun _ => prog) IntAbsK.kTmp IntAbsK.kOut (by decide) _root_.id intAbsSl s2
    have hws2 : storeWorkSpace IntAbsK.kIn IntAbsK.kOut s2 = l.length := by rw [intAbs_ws]; simp [s2]
    have hlen : (s2.stk IntAbsK.kTmp).length = l.length := by simp [s2]
    simp only [or_true, ↓reduceIte, add_zero, hws2, hlen] at hr
    refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩); funext k; cases k <;> simp [s2]
  rw [hs0, ← hs3]; exact (r1.seq (r2.seq r3)).mono (by omega) (by simp) (by simp)

lemma tmIntNatAbs_cost (z : ℤ) :
    tmIntNatAbs.timeOf z ≤ 4 * (natEnc z.natAbs).length + 10 ∧ tmIntNatAbs.spaceOf z ≤ 3 * (natEnc z.natAbs).length + 2 :=
  ⟨le_rfl, by change (natEnc z.natAbs).length + 0 + 1 + (intBitEnc z).length + (natEnc z.natAbs).length ≤ _; rw [intBitEnc_length]; omega⟩
lemma tmIntNatAbs_timeOf_le (z : ℤ) : tmIntNatAbs.timeOf z ≤ 4 * (natEnc z.natAbs).length + 10 := (tmIntNatAbs_cost z).1
lemma tmIntNatAbs_spaceOf_le (z : ℤ) : tmIntNatAbs.spaceOf z ≤ 3 * (natEnc z.natAbs).length + 2 := (tmIntNatAbs_cost z).2
attribute [irreducible] tmIntNatAbs

/-- Embed `ℕ` into `ℤ` (`n ↦ (n : ℤ)`). -/
noncomputable def tmNatToInt : TM2Spec natEnc intBitEnc (fun n : ℕ => (n : ℤ)) :=
  tmPrependBit false natEnc intBitEnc (fun n : ℕ => (n : ℤ)) (fun n => by simp [intBitEnc, natEnc])

lemma tmNatToInt_cost (n : ℕ) :
    tmNatToInt.timeOf n ≤ 4 * (natEnc n).length + 7 ∧ tmNatToInt.spaceOf n ≤ 3 * (natEnc n).length + 2 :=
  ⟨le_rfl, by change (natEnc n).length + 0 + 1 + (natEnc n).length + (intBitEnc (n : ℤ)).length ≤ _; simp [intBitEnc_length]; omega⟩
lemma tmNatToInt_timeOf_le (n : ℕ) : tmNatToInt.timeOf n ≤ 4 * (natEnc n).length + 7 := (tmNatToInt_cost n).1
lemma tmNatToInt_spaceOf_le (n : ℕ) : tmNatToInt.spaceOf n ≤ 3 * (natEnc n).length + 2 := (tmNatToInt_cost n).2
attribute [irreducible] tmNatToInt

private def intNegSl : Slot (Bool × Option Bool) Bool where
  get x := x.2; set x y := (x.1, y); get_set _ _ := rfl; set_set _ _ _ := rfl

/-- Negated embedding `ℕ → ℤ` (`n ↦ -(n : ℤ)`). -/
noncomputable def tmNegNatToInt : TM2Spec natEnc intBitEnc (fun n : ℕ => -(n : ℤ)) := by
  let prog : Prog Unit intAbsΓ (Bool × Option Bool) :=
    .seq (.act (.peek IntAbsK.kIn (fun _ o => (o.isSome, none)) .done))
      (.seq (transferMapStackProg IntAbsK.kIn IntAbsK.kTmp _root_.id intNegSl)
        (.seq (transferMapStackProg IntAbsK.kTmp IntAbsK.kOut _root_.id intNegSl)
          (.act (.push IntAbsK.kOut (fun v => v.1) (.load (fun _ => (false, none)) .done)))))
  refine TM2Spec.of_stackProg (K := IntAbsK) (Γ := intAbsΓ) (σ := Bool × Option Bool) (P := Unit)
    natEnc intBitEnc (fun n : ℕ => -(n : ℤ)) .kIn .kOut (false, none) (Equiv.refl Bool) (Equiv.refl Bool) (fun _ => prog) ()
    (fun _ => ⟨trivial, ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
      ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _, ⟨by decide, trivial⟩⟩⟩⟩)
    (fun _ => ⟨trivial, ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
      ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _, trivial⟩⟩⟩)
    (fun n => 4 * (natEnc n).length + 10) 0 (fun n => (natEnc n).length) (fun n => ?_)
  set l := natEnc n; set b := l.head?.isSome
  have hb_eq : b = decide (-(n : ℤ) < 0) := by
    cases n with
    | zero => rfl
    | succ m =>
      have hne : l ≠ [] := by
        intro he; have hlt := lt_two_pow_natEnc_length (m + 1)
        have h0 : (natEnc (m + 1)).length = 0 := by simp [l, he]
        rw [h0] at hlt; simp at hlt
      have hlt : -((m + 1 : ℕ) : ℤ) < 0 := by omega
      cases hl : l with
      | nil => exact absurd hl hne
      | cons c cs => simp only [b, hl, List.head?_cons, Option.isSome_some, hlt, decide_true]
  let s0 : Store intAbsΓ (Bool × Option Bool) := ⟨(false, none), fun k => match k with | .kIn => l | _ => []⟩
  let s1 : Store intAbsΓ (Bool × Option Bool) := ⟨(b, none), fun k => match k with | .kIn => l | _ => []⟩
  let s2 : Store intAbsΓ (Bool × Option Bool) := ⟨(b, none), fun k => match k with | .kTmp => l.reverse | _ => []⟩
  let s3 : Store intAbsΓ (Bool × Option Bool) := ⟨(b, none), fun k => match k with | .kOut => l | _ => []⟩
  let s4 : Store intAbsΓ (Bool × Option Bool) := ⟨(false, none), fun k => match k with | .kOut => b :: l | _ => []⟩
  have hs0 : initStore IntAbsK.kIn (false, none) (l.map (Equiv.refl Bool)) = s0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> simp
  have hs4 : s4 = haltStore IntAbsK.kOut (false, none) ((intBitEnc (-(n : ℤ))).map (Equiv.refl Bool)) := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    have henc : intBitEnc (-(n : ℤ)) = b :: l := by unfold intBitEnc; rw [← hb_eq]; simp [l]
    funext k; cases k <;> simp [henc]
  have r1 : RunsWithin IntAbsK.kIn IntAbsK.kOut (fun _ => prog) (.act (.peek IntAbsK.kIn (fun _ o => (o.isSome, none)) .done)) s0 1 0 l.length s1 := by
    have hr : (Action.peek (Γ := intAbsΓ) (σ := Bool × Option Bool) IntAbsK.kIn (fun _ o => (o.isSome, none)) .done).run s0 = s1 := by
      refine (Store.mk.injEq ..).mpr ⟨by simp [s0, b], ?_⟩; funext k; cases k <;> simp [s0]
    exact runsWithin_congr_end (RunsWithin.act_le _ s0 (by rw [intAbs_ws]; simp [s0]) (by rw [hr, intAbs_ws]; simp [s1])) hr
  have r2 : RunsWithin IntAbsK.kIn IntAbsK.kOut (fun _ => prog) (transferMapStackProg IntAbsK.kIn IntAbsK.kTmp _root_.id intNegSl) s1 (2 * l.length + 2) 0 l.length s2 := by
    have hr := transferMapStackProg_spec (k₀ := IntAbsK.kIn) (k₁ := IntAbsK.kOut) (body := fun _ => prog) IntAbsK.kIn IntAbsK.kTmp (by decide) _root_.id intNegSl s1
    have hws1 : storeWorkSpace IntAbsK.kIn IntAbsK.kOut s1 = 0 := by rw [intAbs_ws]; rfl
    have hcond : ¬ ((IntAbsK.kIn ≠ IntAbsK.kIn ∧ IntAbsK.kIn ≠ IntAbsK.kOut) ∨ IntAbsK.kTmp = IntAbsK.kIn ∨ IntAbsK.kTmp = IntAbsK.kOut) := by decide
    simp only [hcond, ↓reduceIte, hws1, zero_add] at hr
    refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩); funext k; cases k <;> simp [s1]
  have r3 : RunsWithin IntAbsK.kIn IntAbsK.kOut (fun _ => prog) (transferMapStackProg IntAbsK.kTmp IntAbsK.kOut _root_.id intNegSl) s2 (2 * l.length + 2) 0 l.length s3 := by
    have hr := transferMapStackProg_spec (k₀ := IntAbsK.kIn) (k₁ := IntAbsK.kOut) (body := fun _ => prog) IntAbsK.kTmp IntAbsK.kOut (by decide) _root_.id intNegSl s2
    have hws2 : storeWorkSpace IntAbsK.kIn IntAbsK.kOut s2 = l.length := by rw [intAbs_ws]; simp [s2]
    have hlen : (s2.stk IntAbsK.kTmp).length = l.length := by simp [s2]
    simp only [or_true, ↓reduceIte, add_zero, hws2, hlen] at hr
    refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩); funext k; cases k <;> simp [s2]
  have r4 : RunsWithin IntAbsK.kIn IntAbsK.kOut (fun _ => prog) (.act (.push IntAbsK.kOut (fun v => v.1) (.load (fun _ => (false, none)) .done))) s3 1 0 l.length s4 := by
    have hr : (Action.push (Γ := intAbsΓ) (σ := Bool × Option Bool) IntAbsK.kOut (fun v => v.1) (.load (fun _ => (false, none)) .done)).run s3 = s4 := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> simp [s3]
    exact runsWithin_congr_end (RunsWithin.act_le _ s3 (by rw [intAbs_ws]; simp [s3]) (by rw [hr, intAbs_ws]; simp [s4])) hr
  rw [hs0, ← hs4]; exact (r1.seq (r2.seq (r3.seq r4))).mono (by omega) (by simp) (by simp)

lemma tmNegNatToInt_cost (n : ℕ) :
    tmNegNatToInt.timeOf n ≤ 4 * (natEnc n).length + 12 ∧ tmNegNatToInt.spaceOf n ≤ 3 * (natEnc n).length + 2 :=
  ⟨le_rfl, by change (natEnc n).length + 0 + 1 + (natEnc n).length + (intBitEnc (-(n : ℤ))).length ≤ _; simp [intBitEnc_length]; omega⟩
lemma tmNegNatToInt_timeOf_le (n : ℕ) : tmNegNatToInt.timeOf n ≤ 4 * (natEnc n).length + 12 := (tmNegNatToInt_cost n).1
lemma tmNegNatToInt_spaceOf_le (n : ℕ) : tmNegNatToInt.spaceOf n ≤ 3 * (natEnc n).length + 2 := (tmNegNatToInt_cost n).2
attribute [irreducible] tmNegNatToInt

/-- Signed integer negation `z ↦ -z` on `Model.intBitEnc` in linear time and space. -/
noncomputable def tmIntNeg : TM2Spec intBitEnc intBitEnc (fun z : ℤ => -z) :=
  let mFull := TM2Spec.cond tmIntIsNeg (TM2Spec.comp tmIntNatAbs tmNatToInt) (TM2Spec.comp tmIntNatAbs tmNegNatToInt)
  mFull.weaken (fun z => by by_cases h : z < 0 <;> simp only [decide_eq_true_eq, h, ↓reduceIte] <;> omega)
    mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma tmIntNeg_cost (z : ℤ) :
    tmIntNeg.timeOf z ≤ 150 * (natEnc z.natAbs).length + 280 ∧ tmIntNeg.spaceOf z ≤ 24 * (natEnc z.natAbs).length + 30 := by
  dsimp only [tmIntNeg]; rw [tm2Spec_weaken_timeOf, tm2Spec_weaken_spaceOf]
  have h1 := comp_ts tmIntNatAbs tmNatToInt z (tmIntNatAbs_cost z) (tmNatToInt_cost z.natAbs)
  have h2 := comp_ts tmIntNatAbs tmNegNatToInt z (tmIntNatAbs_cost z) (tmNegNatToInt_cost z.natAbs)
  simp only [intBitEnc_length, Int.natAbs_natCast, Int.natAbs_neg] at h1 h2
  have hc := cond_ts tmIntIsNeg (TM2Spec.comp tmIntNatAbs tmNatToInt) (TM2Spec.comp tmIntNatAbs tmNegNatToInt) z
    (tmIntIsNeg_cost z) (tB := 40 * (natEnc z.natAbs).length + 70) (sB := 12 * (natEnc z.natAbs).length + 14)
    ⟨by split_ifs <;> omega, by split_ifs <;> omega⟩
  exact ⟨hc.1.trans (by simp only [intBitEnc_length]; split_ifs <;> simp only [Int.natAbs_natCast, Int.natAbs_neg] <;> omega),
         hc.2.trans (by simp only [intBitEnc_length]; split_ifs <;> simp only [Int.natAbs_natCast, Int.natAbs_neg] <;> omega)⟩
lemma tmIntNeg_timeOf_le (z : ℤ) : tmIntNeg.timeOf z ≤ 150 * (natEnc z.natAbs).length + 280 := (tmIntNeg_cost z).1
lemma tmIntNeg_spaceOf_le (z : ℤ) : tmIntNeg.spaceOf z ≤ 24 * (natEnc z.natAbs).length + 30 := (tmIntNeg_cost z).2
attribute [irreducible] tmIntNeg

private noncomputable def tmIntAbsPair : TM2Spec int2Enc nat2Enc (fun p : ℤ × ℤ => (p.1.natAbs, p.2.natAbs)) :=
  TM2Spec.pair (TM2Spec.comp (TM2Spec.fst intBitEnc intBitEnc) tmIntNatAbs)
    (TM2Spec.comp (TM2Spec.snd intBitEnc intBitEnc) tmIntNatAbs)

private lemma tmIntAbsPair_cost (p : ℤ × ℤ) :
    tmIntAbsPair.timeOf p ≤ 220 * ((natEnc p.1.natAbs).length + (natEnc p.2.natAbs).length + 1) + 320 ∧
    tmIntAbsPair.spaceOf p ≤ 40 * ((natEnc p.1.natAbs).length + (natEnc p.2.natAbs).length + 1) + 60 := by
  set L := (natEnc p.1.natAbs).length + (natEnc p.2.natAbs).length + 1
  dsimp only [tmIntAbsPair]
  have h1 := comp_ts (TM2Spec.fst intBitEnc intBitEnc) tmIntNatAbs p ⟨le_rfl, le_rfl⟩ (tmIntNatAbs_cost p.1)
  have h2 := comp_ts (TM2Spec.snd intBitEnc intBitEnc) tmIntNatAbs p ⟨le_rfl, le_rfl⟩ (tmIntNatAbs_cost p.2)
  simp only [tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf, tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf, int2Enc_length, intBitEnc_length] at h1 h2
  have hp := pair_ts _ _ p h1 h2
  exact ⟨hp.1.trans (by simp only [int2Enc_length]; dsimp only [L]; omega),
         hp.2.trans (by simp only [int2Enc_length]; dsimp only [L]; omega)⟩
attribute [irreducible] tmIntAbsPair

private noncomputable def tmIntSameSign :
    TM2Spec int2Enc boolBitEnc (fun p : ℤ × ℤ => decide (decide (p.1 < 0) = decide (p.2 < 0))) :=
  let mSa := TM2Spec.comp (TM2Spec.fst intBitEnc intBitEnc) tmIntIsNeg
  let mSb := TM2Spec.comp (TM2Spec.snd intBitEnc intBitEnc) tmIntIsNeg
  let mFull := TM2Spec.cond mSa mSb (TM2Spec.comp mSb tmBoolNot)
  mFull.weaken (fun p => by by_cases h1 : p.1 < 0 <;> by_cases h2 : p.2 < 0 <;> simp [h1, h2])
    mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmIntSameSign_cost (p : ℤ × ℤ) :
    tmIntSameSign.timeOf p ≤ 350 * ((natEnc p.1.natAbs).length + (natEnc p.2.natAbs).length + 1) + 650 ∧
    tmIntSameSign.spaceOf p ≤ 70 * ((natEnc p.1.natAbs).length + (natEnc p.2.natAbs).length + 1) + 120 := by
  set L := (natEnc p.1.natAbs).length + (natEnc p.2.natAbs).length + 1
  dsimp only [tmIntSameSign]; rw [tm2Spec_weaken_timeOf, tm2Spec_weaken_spaceOf]
  have ha := comp_ts (TM2Spec.fst intBitEnc intBitEnc) tmIntIsNeg p ⟨le_rfl, le_rfl⟩ (tmIntIsNeg_cost p.1)
  have hb := comp_ts (TM2Spec.snd intBitEnc intBitEnc) tmIntIsNeg p ⟨le_rfl, le_rfl⟩ (tmIntIsNeg_cost p.2)
  simp only [tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf, tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf,
    int2Enc_length, intBitEnc_length, boolBitEnc_len] at ha hb
  have hnb := comp_ts _ tmBoolNot p hb ⟨tmBoolNot_timeOf_le _, tmBoolNot_spaceOf_le _⟩
  simp only [int2Enc_length, boolBitEnc_len] at hnb
  have hc := cond_ts (TM2Spec.comp (TM2Spec.fst intBitEnc intBitEnc) tmIntIsNeg)
    (TM2Spec.comp (TM2Spec.snd intBitEnc intBitEnc) tmIntIsNeg)
    (TM2Spec.comp (TM2Spec.comp (TM2Spec.snd intBitEnc intBitEnc) tmIntIsNeg) tmBoolNot) p ha
    (tB := 120 * L + 240) (sB := 30 * L + 50)
    ⟨by split_ifs <;> (dsimp only [L] at hb hnb ⊢; omega), by split_ifs <;> (dsimp only [L] at hb hnb ⊢; omega)⟩
  exact ⟨hc.1.trans (by simp only [int2Enc_length, boolBitEnc_len]; dsimp only [L]; omega),
         hc.2.trans (by simp only [int2Enc_length, boolBitEnc_len]; dsimp only [L]; omega)⟩
attribute [irreducible] tmIntSameSign

private noncomputable def tmIntAddSame :
    TM2Spec int2Enc intBitEnc (fun p : ℤ × ℤ =>
      if decide (p.1 < 0) = true then -((p.1.natAbs + p.2.natAbs : ℕ) : ℤ) else ((p.1.natAbs + p.2.natAbs : ℕ) : ℤ)) :=
  let mSum := TM2Spec.comp tmIntAbsPair tmNatAdd
  let mFull := TM2Spec.cond (TM2Spec.comp (TM2Spec.fst intBitEnc intBitEnc) tmIntIsNeg)
    (TM2Spec.comp mSum tmNegNatToInt) (TM2Spec.comp mSum tmNatToInt)
  mFull.weaken (fun _ => rfl) mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmIntAddSame_cost (p : ℤ × ℤ) :
    tmIntAddSame.timeOf p ≤ 2600 * ((natEnc p.1.natAbs).length + (natEnc p.2.natAbs).length + 1) + 4800 ∧
    tmIntAddSame.spaceOf p ≤ 160 * ((natEnc p.1.natAbs).length + (natEnc p.2.natAbs).length + 1) + 280 := by
  set L := (natEnc p.1.natAbs).length + (natEnc p.2.natAbs).length + 1
  have haddL := natEnc_length_add_le p.1.natAbs p.2.natAbs
  dsimp only [tmIntAddSame]; rw [tm2Spec_weaken_timeOf, tm2Spec_weaken_spaceOf]
  let mSum := TM2Spec.comp tmIntAbsPair tmNatAdd
  have ha := comp_ts (TM2Spec.fst intBitEnc intBitEnc) tmIntIsNeg p ⟨le_rfl, le_rfl⟩ (tmIntIsNeg_cost p.1)
  have hsum := comp_ts tmIntAbsPair tmNatAdd p (tmIntAbsPair_cost p) ⟨tmNatAdd_timeOf_le _, tmNatAdd_spaceOf_le _⟩
  simp only [tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf, int2Enc_length, intBitEnc_length, boolBitEnc_len, nat2Enc_len] at ha hsum
  have hn := comp_ts mSum tmNegNatToInt p hsum (tmNegNatToInt_cost _)
  have hp := comp_ts mSum tmNatToInt p hsum (tmNatToInt_cost _)
  simp only [int2Enc_length, intBitEnc_length, Int.natAbs_neg, Int.natAbs_natCast] at hn hp
  have hc := cond_ts (TM2Spec.comp (TM2Spec.fst intBitEnc intBitEnc) tmIntIsNeg)
    (TM2Spec.comp mSum tmNegNatToInt) (TM2Spec.comp mSum tmNatToInt) p ha
    (tB := 1000 * L + 1800) (sB := 120 * L + 200)
    ⟨by split_ifs <;> (dsimp only [L] at hn hp ⊢; omega), by split_ifs <;> (dsimp only [L] at hn hp ⊢; omega)⟩
  exact ⟨hc.1.trans (by simp only [int2Enc_length, intBitEnc_length]; split_ifs <;> simp only [Int.natAbs_neg, Int.natAbs_natCast] <;> (dsimp only [L]; omega)),
         hc.2.trans (by simp only [int2Enc_length, intBitEnc_length]; split_ifs <;> simp only [Int.natAbs_neg, Int.natAbs_natCast] <;> (dsimp only [L]; omega))⟩
attribute [irreducible] tmIntAddSame

private noncomputable def tmIntAddDiff :
    TM2Spec int2Enc intBitEnc (fun p : ℤ × ℤ =>
      if decide (p.1.natAbs ≤ p.2.natAbs) then
        if decide (p.2 < 0) then -((p.2.natAbs - p.1.natAbs : ℕ) : ℤ) else ((p.2.natAbs - p.1.natAbs : ℕ) : ℤ)
      else
        if decide (p.1 < 0) then -((p.1.natAbs - p.2.natAbs : ℕ) : ℤ) else ((p.1.natAbs - p.2.natAbs : ℕ) : ℤ)) :=
  let mLe := TM2Spec.comp tmIntAbsPair tmNatLe
  let mSubBA := TM2Spec.comp (TM2Spec.comp tmIntAbsPair (tmPairSwap natEnc natEnc)) tmNatSub
  let mSubAB := TM2Spec.comp tmIntAbsPair tmNatSub
  let mFull := TM2Spec.cond mLe
    (TM2Spec.cond (TM2Spec.comp (TM2Spec.snd intBitEnc intBitEnc) tmIntIsNeg)
      (TM2Spec.comp mSubBA tmNegNatToInt) (TM2Spec.comp mSubBA tmNatToInt))
    (TM2Spec.cond (TM2Spec.comp (TM2Spec.fst intBitEnc intBitEnc) tmIntIsNeg)
      (TM2Spec.comp mSubAB tmNegNatToInt) (TM2Spec.comp mSubAB tmNatToInt))
  mFull.weaken (fun _ => rfl) mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmIntAddDiff_cost (p : ℤ × ℤ) :
    tmIntAddDiff.timeOf p ≤ 32000 * ((natEnc p.1.natAbs).length + (natEnc p.2.natAbs).length + 1) + 64000 ∧
    tmIntAddDiff.spaceOf p ≤ 1000 * ((natEnc p.1.natAbs).length + (natEnc p.2.natAbs).length + 1) + 1800 := by
  set L := (natEnc p.1.natAbs).length + (natEnc p.2.natAbs).length + 1
  have hBA := natEnc_length_sub_le p.2.natAbs p.1.natAbs; have hAB := natEnc_length_sub_le p.1.natAbs p.2.natAbs
  dsimp only [tmIntAddDiff]; rw [tm2Spec_weaken_timeOf, tm2Spec_weaken_spaceOf]
  let mSubBA := TM2Spec.comp (TM2Spec.comp tmIntAbsPair (tmPairSwap natEnc natEnc)) tmNatSub
  let mSubAB := TM2Spec.comp tmIntAbsPair tmNatSub
  let mDL := TM2Spec.cond (TM2Spec.comp (TM2Spec.snd intBitEnc intBitEnc) tmIntIsNeg)
    (TM2Spec.comp mSubBA tmNegNatToInt) (TM2Spec.comp mSubBA tmNatToInt)
  let mDG := TM2Spec.cond (TM2Spec.comp (TM2Spec.fst intBitEnc intBitEnc) tmIntIsNeg)
    (TM2Spec.comp mSubAB tmNegNatToInt) (TM2Spec.comp mSubAB tmNatToInt)
  have hle := comp_ts tmIntAbsPair tmNatLe p (tmIntAbsPair_cost p) ⟨tmNatLe_timeOf_le _, tmNatLe_spaceOf_le _⟩
  have ha := comp_ts (TM2Spec.fst intBitEnc intBitEnc) tmIntIsNeg p ⟨le_rfl, le_rfl⟩ (tmIntIsNeg_cost p.1)
  have hb := comp_ts (TM2Spec.snd intBitEnc intBitEnc) tmIntIsNeg p ⟨le_rfl, le_rfl⟩ (tmIntIsNeg_cost p.2)
  have hsw := comp_ts tmIntAbsPair (tmPairSwap natEnc natEnc) p (tmIntAbsPair_cost p) ⟨tmPairSwap_timeOf_le _ _ _, tmPairSwap_spaceOf_le _ _ _⟩
  simp only [int2Enc_length, nat2Enc_len, Prod.swap] at hsw
  have hsBA := comp_ts (TM2Spec.comp tmIntAbsPair (tmPairSwap natEnc natEnc)) tmNatSub p hsw ⟨tmNatSub_timeOf_le _, tmNatSub_spaceOf_le _⟩
  have hsAB := comp_ts tmIntAbsPair tmNatSub p (tmIntAbsPair_cost p) ⟨tmNatSub_timeOf_le _, tmNatSub_spaceOf_le _⟩
  simp only [tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf, tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf,
    int2Enc_length, intBitEnc_length, nat2Enc_len, boolBitEnc_len, Prod.swap] at hle ha hb hsBA hsAB
  have hnBA := comp_ts mSubBA tmNegNatToInt p hsBA (tmNegNatToInt_cost _)
  have hpBA := comp_ts mSubBA tmNatToInt p hsBA (tmNatToInt_cost _)
  have hnAB := comp_ts mSubAB tmNegNatToInt p hsAB (tmNegNatToInt_cost _)
  have hpAB := comp_ts mSubAB tmNatToInt p hsAB (tmNatToInt_cost _)
  simp only [int2Enc_length, intBitEnc_length, Int.natAbs_neg, Int.natAbs_natCast, Prod.swap] at hnBA hpBA hnAB hpAB
  have hDL := cond_ts (TM2Spec.comp (TM2Spec.snd intBitEnc intBitEnc) tmIntIsNeg)
    (TM2Spec.comp mSubBA tmNegNatToInt) (TM2Spec.comp mSubBA tmNatToInt) p hb (tB := 7000 * L + 14000) (sB := 600 * L + 1100)
    ⟨by split_ifs <;> (dsimp only [L] at hnBA hpBA ⊢; omega), by split_ifs <;> (dsimp only [L] at hnBA hpBA ⊢; omega)⟩
  have hDG := cond_ts (TM2Spec.comp (TM2Spec.fst intBitEnc intBitEnc) tmIntIsNeg)
    (TM2Spec.comp mSubAB tmNegNatToInt) (TM2Spec.comp mSubAB tmNatToInt) p ha (tB := 1000 * L + 1800) (sB := 150 * L + 250)
    ⟨by split_ifs <;> (dsimp only [L] at hnAB hpAB ⊢; omega), by split_ifs <;> (dsimp only [L] at hnAB hpAB ⊢; omega)⟩
  have hDL' : mDL.timeOf p ≤ 15000 * L + 30000 ∧ mDL.spaceOf p ≤ 700 * L + 1250 :=
    ⟨hDL.1.trans (by simp only [int2Enc_length, intBitEnc_length]; split_ifs <;> simp only [Int.natAbs_neg, Int.natAbs_natCast, Prod.swap] <;> (dsimp only [L]; omega)),
     hDL.2.trans (by simp only [int2Enc_length, intBitEnc_length]; split_ifs <;> simp only [Int.natAbs_neg, Int.natAbs_natCast, Prod.swap] <;> (dsimp only [L]; omega))⟩
  have hDG' : mDG.timeOf p ≤ 2200 * L + 4000 ∧ mDG.spaceOf p ≤ 350 * L + 600 :=
    ⟨hDG.1.trans (by simp only [int2Enc_length, intBitEnc_length]; split_ifs <;> simp only [Int.natAbs_neg, Int.natAbs_natCast] <;> (dsimp only [L]; omega)),
     hDG.2.trans (by simp only [int2Enc_length, intBitEnc_length]; split_ifs <;> simp only [Int.natAbs_neg, Int.natAbs_natCast] <;> (dsimp only [L]; omega))⟩
  have hc := cond_ts (TM2Spec.comp tmIntAbsPair tmNatLe) mDL mDG p hle (tB := 15000 * L + 30000) (sB := 700 * L + 1250)
    ⟨by split_ifs <;> (dsimp only [L] at hDL' hDG' ⊢; omega), by split_ifs <;> (dsimp only [L] at hDL' hDG' ⊢; omega)⟩
  exact ⟨hc.1.trans (by simp only [int2Enc_length, intBitEnc_length]; split_ifs <;> simp only [Int.natAbs_neg, Int.natAbs_natCast, Prod.swap] <;> (dsimp only [L]; omega)),
         hc.2.trans (by simp only [int2Enc_length, intBitEnc_length]; split_ifs <;> simp only [Int.natAbs_neg, Int.natAbs_natCast, Prod.swap] <;> (dsimp only [L]; omega))⟩
attribute [irreducible] tmIntAddDiff

/-- Signed integer addition `(a, b) ↦ a + b` on `Model.intBitEnc` in linear time and space. -/
noncomputable def tmIntAdd : TM2Spec int2Enc intBitEnc (fun p : ℤ × ℤ => p.1 + p.2) :=
  let mFull := TM2Spec.cond tmIntSameSign tmIntAddSame tmIntAddDiff
  mFull.weaken (fun p => by
    by_cases h1 : p.1 < 0 <;> by_cases h2 : p.2 < 0 <;>
      simp only [h1, h2, decide_true, decide_false, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true]
    · omega
    · by_cases hle : p.1.natAbs ≤ p.2.natAbs <;> simp only [hle, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true] <;> omega
    · by_cases hle : p.1.natAbs ≤ p.2.natAbs <;> simp only [hle, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true] <;> omega
    · omega)
    mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma natEnc_length_intAdd_le (a b : ℤ) :
    (natEnc (a + b).natAbs).length ≤ max (natEnc a.natAbs).length (natEnc b.natAbs).length + 1 :=
  le_trans (natEnc_length_mono (Int.natAbs_add_le a b)) (natEnc_length_add_le a.natAbs b.natAbs)

lemma tmIntAdd_cost (p : ℤ × ℤ) :
    tmIntAdd.timeOf p ≤ 70000 * ((natEnc p.1.natAbs).length + (natEnc p.2.natAbs).length + 1) + 140000 ∧
    tmIntAdd.spaceOf p ≤ 1200 * ((natEnc p.1.natAbs).length + (natEnc p.2.natAbs).length + 1) + 2200 := by
  set L := (natEnc p.1.natAbs).length + (natEnc p.2.natAbs).length + 1
  have haddL := natEnc_length_add_le p.1.natAbs p.2.natAbs
  have hBA := natEnc_length_sub_le p.2.natAbs p.1.natAbs; have hAB := natEnc_length_sub_le p.1.natAbs p.2.natAbs
  dsimp only [tmIntAdd]; rw [tm2Spec_weaken_timeOf, tm2Spec_weaken_spaceOf]
  have hc := cond_ts tmIntSameSign tmIntAddSame tmIntAddDiff p (tmIntSameSign_cost p)
    (tB := 32000 * L + 64000) (sB := 1000 * L + 1800)
    ⟨by split_ifs
        · exact (tmIntAddSame_cost p).1.trans (by dsimp only [L]; omega)
        · exact (tmIntAddDiff_cost p).1,
     by split_ifs
        · exact (tmIntAddSame_cost p).2.trans (by dsimp only [L]; omega)
        · exact (tmIntAddDiff_cost p).2⟩
  exact ⟨hc.1.trans (by simp only [int2Enc_length, intBitEnc_length]; split_ifs <;> simp only [Int.natAbs_neg, Int.natAbs_natCast] <;> (dsimp only [L]; omega)),
         hc.2.trans (by simp only [int2Enc_length, intBitEnc_length]; split_ifs <;> simp only [Int.natAbs_neg, Int.natAbs_natCast] <;> (dsimp only [L]; omega))⟩
lemma tmIntAdd_timeOf_le (p : ℤ × ℤ) :
    tmIntAdd.timeOf p ≤ 70000 * ((natEnc p.1.natAbs).length + (natEnc p.2.natAbs).length + 1) + 140000 := (tmIntAdd_cost p).1
lemma tmIntAdd_spaceOf_le (p : ℤ × ℤ) :
    tmIntAdd.spaceOf p ≤ 1200 * ((natEnc p.1.natAbs).length + (natEnc p.2.natAbs).length + 1) + 2200 := (tmIntAdd_cost p).2
attribute [irreducible] tmIntAdd

/-- Signed integer subtraction `(a, b) ↦ a - b` on `Model.intBitEnc` in linear time and space. -/
noncomputable def tmIntSub : TM2Spec int2Enc intBitEnc (fun p : ℤ × ℤ => p.1 - p.2) :=
  let mFull := TM2Spec.comp
    (TM2Spec.pair (TM2Spec.fst intBitEnc intBitEnc) (TM2Spec.comp (TM2Spec.snd intBitEnc intBitEnc) tmIntNeg))
    tmIntAdd
  mFull.weaken (fun p => by simp [sub_eq_add_neg]) mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma tmIntSub_cost (p : ℤ × ℤ) :
    tmIntSub.timeOf p ≤ 150000 * ((natEnc p.1.natAbs).length + (natEnc p.2.natAbs).length + 1) + 300000 ∧
    tmIntSub.spaceOf p ≤ 1500 * ((natEnc p.1.natAbs).length + (natEnc p.2.natAbs).length + 1) + 2600 := by
  set L := (natEnc p.1.natAbs).length + (natEnc p.2.natAbs).length + 1
  have haddL := natEnc_length_intAdd_le p.1 (-p.2)
  dsimp only [tmIntSub]; rw [tm2Spec_weaken_timeOf, tm2Spec_weaken_spaceOf]
  have hn2 := comp_ts (TM2Spec.snd intBitEnc intBitEnc) tmIntNeg p ⟨le_rfl, le_rfl⟩ (tmIntNeg_cost p.2)
  have hp := pair_ts (TM2Spec.fst intBitEnc intBitEnc) _ p ⟨le_rfl, le_rfl⟩ hn2
  have hc := comp_ts _ tmIntAdd p hp (tmIntAdd_cost (p.1, -p.2))
  simp only [tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf, tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf,
    int2Enc_length, intBitEnc_length, Int.natAbs_neg] at haddL hc
  exact ⟨hc.1.trans (by dsimp only [L]; omega), hc.2.trans (by dsimp only [L]; omega)⟩
lemma tmIntSub_timeOf_le (p : ℤ × ℤ) :
    tmIntSub.timeOf p ≤ 150000 * ((natEnc p.1.natAbs).length + (natEnc p.2.natAbs).length + 1) + 300000 := (tmIntSub_cost p).1
lemma tmIntSub_spaceOf_le (p : ℤ × ℤ) :
    tmIntSub.spaceOf p ≤ 1500 * ((natEnc p.1.natAbs).length + (natEnc p.2.natAbs).length + 1) + 2600 := (tmIntSub_cost p).2
attribute [irreducible] tmIntSub

/-- Signed integer multiplication `(a, b) ↦ a * b` in `O((|a|+|b|+1)^2)` time and `O(|a|+|b|+1)` space. -/
noncomputable def tmIntMul : TM2Spec int2Enc intBitEnc (fun p : ℤ × ℤ => p.1 * p.2) :=
  let mProd := TM2Spec.comp tmIntAbsPair tmSchoolMul
  let mFull := TM2Spec.cond tmIntSameSign (TM2Spec.comp mProd tmNatToInt) (TM2Spec.comp mProd tmNegNatToInt)
  mFull.weaken (fun p => by
    by_cases h1 : p.1 < 0 <;> by_cases h2 : p.2 < 0 <;> simp [h1, h2]
    · have ha : p.1 = -(p.1.natAbs : ℤ) := (by omega); have hb : p.2 = -(p.2.natAbs : ℤ) := (by omega)
      conv_rhs => rw [ha, hb]
      push_cast; ring
    · have ha : p.1 = -(p.1.natAbs : ℤ) := (by omega); have hb : p.2 = (p.2.natAbs : ℤ) := (by omega)
      conv_rhs => rw [ha, hb]
      push_cast; ring
    · have ha : p.1 = (p.1.natAbs : ℤ) := (by omega); have hb : p.2 = -(p.2.natAbs : ℤ) := (by omega)
      conv_rhs => rw [ha, hb]
      push_cast; ring
    · have ha : p.1 = (p.1.natAbs : ℤ) := (by omega); have hb : p.2 = (p.2.natAbs : ℤ) := (by omega)
      conv_rhs => rw [ha, hb]
      push_cast; ring)
    mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma tmIntMul_cost (p : ℤ × ℤ) :
    tmIntMul.timeOf p ≤ 2 * 10 ^ 7 * ((natEnc p.1.natAbs).length + (natEnc p.2.natAbs).length + 1) ^ 2 + 2 * 10 ^ 7 ∧
    tmIntMul.spaceOf p ≤ 15000 * ((natEnc p.1.natAbs).length + (natEnc p.2.natAbs).length + 1) + 15000 := by
  set L := (natEnc p.1.natAbs).length + (natEnc p.2.natAbs).length + 1
  have hLsq : L ≤ L ^ 2 := si_le_sq (by dsimp only [L]; omega)
  have hmulL := natEnc_length_mul_le p.1.natAbs p.2.natAbs
  dsimp only [tmIntMul]; rw [tm2Spec_weaken_timeOf, tm2Spec_weaken_spaceOf]
  let mProd := TM2Spec.comp tmIntAbsPair tmSchoolMul
  have hpr := comp_ts tmIntAbsPair tmSchoolMul p (tmIntAbsPair_cost p) ⟨tmSchoolMul_timeOf_le _, tmSchoolMul_spaceOf_le _⟩
  simp only [int2Enc_length, nat2Enc_len] at hpr
  have hp1 := comp_ts mProd tmNatToInt p hpr (tmNatToInt_cost _)
  have hp2 := comp_ts mProd tmNegNatToInt p hpr (tmNegNatToInt_cost _)
  simp only [int2Enc_length, intBitEnc_length, Int.natAbs_natCast, Int.natAbs_neg] at hp1 hp2
  have hc := cond_ts tmIntSameSign (TM2Spec.comp mProd tmNatToInt) (TM2Spec.comp mProd tmNegNatToInt) p (tmIntSameSign_cost p)
    (tB := 9 * 10 ^ 6 * L ^ 2 + 9 * 10 ^ 6) (sB := 13000 * L + 13000)
    ⟨by split_ifs <;> (dsimp only [L] at hLsq hp1 hp2 ⊢; omega),
     by split_ifs <;> (dsimp only [L] at hp1 hp2 ⊢; omega)⟩
  exact ⟨hc.1.trans (by simp only [int2Enc_length, intBitEnc_length]; split_ifs <;> simp only [Int.natAbs_natCast, Int.natAbs_neg] <;> (dsimp only [L] at hLsq ⊢; omega)),
         hc.2.trans (by simp only [int2Enc_length, intBitEnc_length]; split_ifs <;> simp only [Int.natAbs_natCast, Int.natAbs_neg] <;> (dsimp only [L]; omega))⟩
lemma tmIntMul_timeOf_le (p : ℤ × ℤ) :
    tmIntMul.timeOf p ≤ 2 * 10 ^ 7 * ((natEnc p.1.natAbs).length + (natEnc p.2.natAbs).length + 1) ^ 2 + 2 * 10 ^ 7 := (tmIntMul_cost p).1
lemma tmIntMul_spaceOf_le (p : ℤ × ℤ) :
    tmIntMul.spaceOf p ≤ 15000 * ((natEnc p.1.natAbs).length + (natEnc p.2.natAbs).length + 1) + 15000 := (tmIntMul_cost p).2
attribute [irreducible] tmIntMul

private lemma int_fdiv_eq_cases (a b : ℤ) :
    Int.fdiv a b =
      if b.natAbs = 0 then 0
      else if decide (a < 0) = decide (b < 0) then ((a.natAbs / b.natAbs : ℕ) : ℤ)
      else if a.natAbs = 0 then 0
      else -(((a.natAbs - 1) / b.natAbs + 1 : ℕ) : ℤ) := by
  by_cases hb0 : b = 0
  · subst hb0; simp [Int.fdiv_zero]
  have hbn : b.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hb0
  simp only [hbn, ↓reduceIte]
  by_cases ha0 : a = 0
  · subst ha0; by_cases hblt : b < 0 <;> simp [hblt, Int.zero_fdiv]
  cases a with
  | ofNat m =>
    rcases m with _ | m
    · exact absurd rfl ha0
    · cases b with
      | ofNat n =>
        rcases n with _ | n
        · exact absurd rfl hb0
        · have h1 : ¬ Int.ofNat (m + 1) < 0 := Int.not_lt.mpr (Int.natCast_nonneg _)
          have h2 : ¬ Int.ofNat (n + 1) < 0 := Int.not_lt.mpr (Int.natCast_nonneg _)
          simp only [h1, h2, decide_false, ↓reduceIte]; rfl
      | negSucc n =>
        have h1 : ¬ Int.ofNat (m + 1) < 0 := Int.not_lt.mpr (Int.natCast_nonneg _)
        have h2 : Int.negSucc n < 0 := Int.negSucc_lt_zero n
        simp only [h1, h2, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]
        change Int.negSucc (m / (n + 1)) = -(((m / (n + 1) + 1 : ℕ) : ℤ)); rw [Int.negSucc_eq]; push_cast; ring
  | negSucc m =>
    cases b with
    | ofNat n =>
      rcases n with _ | n
      · exact absurd rfl hb0
      · have h1 : Int.negSucc m < 0 := Int.negSucc_lt_zero m
        have h2 : ¬ Int.ofNat (n + 1) < 0 := Int.not_lt.mpr (Int.natCast_nonneg _)
        simp only [h1, h2, decide_true, decide_false, Bool.true_eq_false, ↓reduceIte]
        change Int.negSucc (m / (n + 1)) = -(((m / (n + 1) + 1 : ℕ) : ℤ)); rw [Int.negSucc_eq]; push_cast; ring
    | negSucc n =>
      have h1 : Int.negSucc m < 0 := Int.negSucc_lt_zero m; have h2 : Int.negSucc n < 0 := Int.negSucc_lt_zero n
      simp only [h1, h2, decide_true, ↓reduceIte]; rfl

private noncomputable def tmIntDivNegBranch :
    TM2Spec int2Enc intBitEnc (fun p : ℤ × ℤ => -(((p.1.natAbs - 1) / p.2.natAbs + 1 : ℕ) : ℤ)) :=
  let mA1 := TM2Spec.comp (TM2Spec.comp (TM2Spec.fst intBitEnc intBitEnc) tmIntNatAbs) (tmSubConst 1)
  let mB := TM2Spec.comp (TM2Spec.snd intBitEnc intBitEnc) tmIntNatAbs
  let mFull := TM2Spec.comp (TM2Spec.comp (TM2Spec.comp (TM2Spec.pair mA1 mB) tmNatDiv) (tmAddConst 1)) tmNegNatToInt
  mFull.weaken (fun _ => rfl) mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmIntDivNegBranch_cost (p : ℤ × ℤ) :
    tmIntDivNegBranch.timeOf p ≤ 25 * 10 ^ 8 * ((natEnc p.1.natAbs).length + (natEnc p.2.natAbs).length + 1) ^ 2 + 25 * 10 ^ 8 ∧
    tmIntDivNegBranch.spaceOf p ≤ 80000 * ((natEnc p.1.natAbs).length + (natEnc p.2.natAbs).length + 1) + 80000 := by
  set L := (natEnc p.1.natAbs).length + (natEnc p.2.natAbs).length + 1
  have hLsq : L ≤ L ^ 2 := si_le_sq (by dsimp only [L]; omega)
  have hS1 := natEnc_length_sub_le p.1.natAbs 1
  have hDivL := natEnc_length_div_le (p.1.natAbs - 1) p.2.natAbs
  have hA1 := natEnc_length_succ_le ((p.1.natAbs - 1) / p.2.natAbs)
  have hsq : ((natEnc (p.1.natAbs - 1)).length + (natEnc p.2.natAbs).length + 1) ^ 2 ≤ L ^ 2 :=
    Nat.pow_le_pow_left (by dsimp only [L]; omega) 2
  dsimp only [tmIntDivNegBranch]; rw [tm2Spec_weaken_timeOf, tm2Spec_weaken_spaceOf]
  have ha1 := comp_ts _ (tmSubConst 1) p (comp_ts (TM2Spec.fst intBitEnc intBitEnc) tmIntNatAbs p ⟨le_rfl, le_rfl⟩ (tmIntNatAbs_cost p.1)) (tmSubConst_cost 1 _)
  have hb := comp_ts (TM2Spec.snd intBitEnc intBitEnc) tmIntNatAbs p ⟨le_rfl, le_rfl⟩ (tmIntNatAbs_cost p.2)
  have hd := comp_ts _ tmNatDiv p (pair_ts _ _ p ha1 hb) ⟨tmNatDiv_timeOf_le _, tmNatDiv_spaceOf_le _⟩
  have hq := comp_ts _ (tmAddConst 1) p hd (tmAddConst_cost 1 _)
  have hc := comp_ts _ tmNegNatToInt p hq (tmNegNatToInt_cost _)
  simp only [tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf, tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf,
    int2Enc_length, intBitEnc_length, nat2Enc_len, natEnc_length_one, Int.natAbs_neg, Int.natAbs_natCast] at hc
  exact ⟨hc.1.trans (by dsimp only [L] at hLsq hsq ⊢; omega), hc.2.trans (by dsimp only [L]; omega)⟩
attribute [irreducible] tmIntDivNegBranch

/-- Signed floor division `(a, b) ↦ Int.fdiv a b` in `O((|a|+|b|+1)^2)` time and `O(|a|+|b|+1)` space. -/
noncomputable def tmIntDivFloor : TM2Spec int2Enc intBitEnc (fun p : ℤ × ℤ => Int.fdiv p.1 p.2) :=
  let mB0 := TM2Spec.comp (TM2Spec.comp (TM2Spec.snd intBitEnc intBitEnc) tmIntNatAbs) tmIsZero
  let mA0 := TM2Spec.comp (TM2Spec.comp (TM2Spec.fst intBitEnc intBitEnc) tmIntNatAbs) tmIsZero
  let mPos := TM2Spec.comp (TM2Spec.comp tmIntAbsPair tmNatDiv) tmNatToInt
  let mDiff := TM2Spec.cond mA0 (TM2Spec.const int2Enc intBitEnc 0) tmIntDivNegBranch
  let mFull := TM2Spec.cond mB0 (TM2Spec.const int2Enc intBitEnc 0) (TM2Spec.cond tmIntSameSign mPos mDiff)
  mFull.weaken (fun p => by
    rw [int_fdiv_eq_cases]
    by_cases hb : p.2.natAbs = 0
    · simp [hb]
    · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hs : decide (p.1 < 0) = decide (p.2 < 0)
      · simp [hs]
      · simp only [hs, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases ha : p.1.natAbs = 0 <;> simp [ha])
    mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma tmIntDivFloor_cost (p : ℤ × ℤ) :
    tmIntDivFloor.timeOf p ≤ 22 * 10 ^ 9 * ((natEnc p.1.natAbs).length + (natEnc p.2.natAbs).length + 1) ^ 2 + 22 * 10 ^ 9 ∧
    tmIntDivFloor.spaceOf p ≤ 90000 * ((natEnc p.1.natAbs).length + (natEnc p.2.natAbs).length + 1) + 90000 := by
  set L := (natEnc p.1.natAbs).length + (natEnc p.2.natAbs).length + 1
  have hLsq : L ≤ L ^ 2 := si_le_sq (by dsimp only [L]; omega)
  have hDiv1 := natEnc_length_div_le p.1.natAbs p.2.natAbs; have hS1 := natEnc_length_sub_le p.1.natAbs 1
  have hDiv2 := natEnc_length_div_le (p.1.natAbs - 1) p.2.natAbs; have hA1 := natEnc_length_succ_le ((p.1.natAbs - 1) / p.2.natAbs)
  dsimp only [tmIntDivFloor]; rw [tm2Spec_weaken_timeOf, tm2Spec_weaken_spaceOf]
  let mB0 := TM2Spec.comp (TM2Spec.comp (TM2Spec.snd intBitEnc intBitEnc) tmIntNatAbs) tmIsZero
  let mA0 := TM2Spec.comp (TM2Spec.comp (TM2Spec.fst intBitEnc intBitEnc) tmIntNatAbs) tmIsZero
  let mPos := TM2Spec.comp (TM2Spec.comp tmIntAbsPair tmNatDiv) tmNatToInt
  let mDiff := TM2Spec.cond mA0 (TM2Spec.const int2Enc intBitEnc 0) tmIntDivNegBranch
  let mNZ := TM2Spec.cond tmIntSameSign mPos mDiff
  have hb0 := comp_ts _ tmIsZero p (comp_ts (TM2Spec.snd intBitEnc intBitEnc) tmIntNatAbs p ⟨le_rfl, le_rfl⟩ (tmIntNatAbs_cost p.2)) (tmIsZero_cost p.2.natAbs)
  have ha0 := comp_ts _ tmIsZero p (comp_ts (TM2Spec.fst intBitEnc intBitEnc) tmIntNatAbs p ⟨le_rfl, le_rfl⟩ (tmIntNatAbs_cost p.1)) (tmIsZero_cost p.1.natAbs)
  have hPos := comp_ts _ tmNatToInt p (comp_ts tmIntAbsPair tmNatDiv p (tmIntAbsPair_cost p) ⟨tmNatDiv_timeOf_le _, tmNatDiv_spaceOf_le _⟩) (tmNatToInt_cost _)
  simp only [tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf, tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf,
    int2Enc_length, intBitEnc_length, nat2Enc_len, boolBitEnc_len, Int.natAbs_natCast] at hb0 ha0 hPos
  have hDiff := cond_ts mA0 (TM2Spec.const int2Enc intBitEnc 0) tmIntDivNegBranch p ha0
    (tB := 25 * 10 ^ 8 * L ^ 2 + 25 * 10 ^ 8) (sB := 80000 * L + 80000)
    ⟨by split_ifs
        · simp only [tm2Spec_const_timeOf, int2Enc_length]; dsimp only [L] at hLsq ⊢; omega
        · exact (tmIntDivNegBranch_cost p).1,
     by split_ifs
        · simp only [tm2Spec_const_spaceOf, int2Enc_length, intBitEnc_length, Int.natAbs_zero, natEnc_length_zero]; dsimp only [L]; omega
        · exact (tmIntDivNegBranch_cost p).2⟩
  have hDiff' : mDiff.timeOf p ≤ 51 * 10 ^ 8 * L ^ 2 + 51 * 10 ^ 8 ∧ mDiff.spaceOf p ≤ 82000 * L + 82000 :=
    ⟨hDiff.1.trans (by simp only [int2Enc_length, intBitEnc_length]; split_ifs <;> simp only [Int.natAbs_zero, natEnc_length_zero, Int.natAbs_neg, Int.natAbs_natCast] <;> (dsimp only [L] at hLsq ⊢; omega)),
     hDiff.2.trans (by simp only [int2Enc_length, intBitEnc_length]; split_ifs <;> simp only [Int.natAbs_zero, natEnc_length_zero, Int.natAbs_neg, Int.natAbs_natCast] <;> (dsimp only [L]; omega))⟩
  have hNZ := cond_ts tmIntSameSign mPos mDiff p (tmIntSameSign_cost p)
    (tB := 51 * 10 ^ 8 * L ^ 2 + 51 * 10 ^ 8) (sB := 82000 * L + 82000)
    ⟨by split_ifs
        · exact hPos.1.trans (by dsimp only [L] at hLsq ⊢; omega)
        · exact hDiff'.1,
     by split_ifs
        · exact hPos.2.trans (by dsimp only [L]; omega)
        · exact hDiff'.2⟩
  have hNZ' : mNZ.timeOf p ≤ 105 * 10 ^ 8 * L ^ 2 + 105 * 10 ^ 8 ∧ mNZ.spaceOf p ≤ 85000 * L + 85000 :=
    ⟨hNZ.1.trans (by simp only [int2Enc_length, intBitEnc_length]; split_ifs <;> simp only [Int.natAbs_zero, natEnc_length_zero, Int.natAbs_neg, Int.natAbs_natCast] <;> (dsimp only [L] at hLsq ⊢; omega)),
     hNZ.2.trans (by simp only [int2Enc_length, intBitEnc_length]; split_ifs <;> simp only [Int.natAbs_zero, natEnc_length_zero, Int.natAbs_neg, Int.natAbs_natCast] <;> (dsimp only [L]; omega))⟩
  have hc := cond_ts mB0 (TM2Spec.const int2Enc intBitEnc 0) mNZ p hb0
    (tB := 105 * 10 ^ 8 * L ^ 2 + 105 * 10 ^ 8) (sB := 85000 * L + 85000)
    ⟨by split_ifs
        · simp only [tm2Spec_const_timeOf, int2Enc_length]; dsimp only [L] at hLsq ⊢; omega
        · exact hNZ'.1,
     by split_ifs
        · simp only [tm2Spec_const_spaceOf, int2Enc_length, intBitEnc_length, Int.natAbs_zero, natEnc_length_zero]; dsimp only [L]; omega
        · exact hNZ'.2⟩
  exact ⟨hc.1.trans (by simp only [int2Enc_length, intBitEnc_length]; split_ifs <;> simp only [Int.natAbs_zero, natEnc_length_zero, Int.natAbs_neg, Int.natAbs_natCast] <;> (dsimp only [L] at hLsq ⊢; omega)),
         hc.2.trans (by simp only [int2Enc_length, intBitEnc_length]; split_ifs <;> simp only [Int.natAbs_zero, natEnc_length_zero, Int.natAbs_neg, Int.natAbs_natCast] <;> (dsimp only [L]; omega))⟩
lemma tmIntDivFloor_timeOf_le (p : ℤ × ℤ) :
    tmIntDivFloor.timeOf p ≤ 22 * 10 ^ 9 * ((natEnc p.1.natAbs).length + (natEnc p.2.natAbs).length + 1) ^ 2 + 22 * 10 ^ 9 := (tmIntDivFloor_cost p).1
lemma tmIntDivFloor_spaceOf_le (p : ℤ × ℤ) :
    tmIntDivFloor.spaceOf p ≤ 90000 * ((natEnc p.1.natAbs).length + (natEnc p.2.natAbs).length + 1) + 90000 := (tmIntDivFloor_cost p).2
attribute [irreducible] tmIntDivFloor

/-- Signed arithmetic right shift `(z, B) ↦ Int.fdiv z (2 ^ B)`. -/
noncomputable def tmIntShiftR :
    TM2Spec (pairBitEnc intBitEnc natEnc) intBitEnc (fun p : ℤ × ℕ => Int.fdiv p.1 ((2 ^ p.2 : ℕ) : ℤ)) :=
  let mNeg := TM2Spec.comp (TM2Spec.fst intBitEnc natEnc) tmIntIsNeg
  let mAbs := TM2Spec.comp (TM2Spec.fst intBitEnc natEnc) tmIntNatAbs
  let mPos := TM2Spec.comp (TM2Spec.comp (TM2Spec.pair mAbs (TM2Spec.snd intBitEnc natEnc)) tmNatShiftR) tmNatToInt
  let mNegBr := TM2Spec.comp (TM2Spec.comp (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp mAbs (tmSubConst 1)) (TM2Spec.snd intBitEnc natEnc)) tmNatShiftR) (tmAddConst 1)) tmNegNatToInt
  let mFull := TM2Spec.cond mNeg mNegBr mPos
  mFull.weaken (fun p => by
    rw [int_fdiv_eq_cases]
    have h2pos : (2 ^ p.2 : ℕ) ≠ 0 := pow_ne_zero p.2 (by decide)
    have h2n : ((2 ^ p.2 : ℕ) : ℤ).natAbs = 2 ^ p.2 := Int.natAbs_natCast _
    have h2lt : ¬ (((2 ^ p.2 : ℕ) : ℤ) < 0) := by omega
    by_cases hz : p.1 < 0
    · have hzn : p.1.natAbs ≠ 0 := by omega
      simp [hz, hzn]
    · simp [hz])
    mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma natEnc_length_intShiftR_le (z : ℤ) (B : ℕ) :
    (natEnc (Int.fdiv z ((2 ^ B : ℕ) : ℤ)).natAbs).length ≤ (natEnc z.natAbs).length + 1 := by
  rw [int_fdiv_eq_cases]
  have h2pos : (2 ^ B : ℕ) ≠ 0 := pow_ne_zero B (by decide)
  have h2n : ((2 ^ B : ℕ) : ℤ).natAbs = 2 ^ B := Int.natAbs_natCast _
  have h2lt : ¬ (((2 ^ B : ℕ) : ℤ) < 0) := by omega
  by_cases hz : z < 0
  · have hzn : z.natAbs ≠ 0 := by omega
    simp only [h2n, h2pos, ↓reduceIte, hz, h2lt, decide_true, decide_false, Bool.true_eq_false, hzn, Int.natAbs_neg, Int.natAbs_natCast]
    have := natEnc_length_succ_le ((z.natAbs - 1) / 2 ^ B)
    have := natEnc_length_div_le (z.natAbs - 1) (2 ^ B); have := natEnc_length_sub_le z.natAbs 1; omega
  · simp only [h2n, h2pos, ↓reduceIte, hz, h2lt, decide_false, Int.natAbs_natCast]
    have := natEnc_length_div_le z.natAbs (2 ^ B); omega

lemma tmIntShiftR_cost (p : ℤ × ℕ) :
    tmIntShiftR.timeOf p ≤ 16 * 10 ^ 5 * (((natEnc p.1.natAbs).length + 1) * ((natEnc p.1.natAbs).length + (natEnc p.2).length + 1)) + 16 * 10 ^ 5 ∧
    tmIntShiftR.spaceOf p ≤ 1500 * ((natEnc p.1.natAbs).length + (natEnc p.2).length + 1) + 2000 := by
  set a := (natEnc p.1.natAbs).length; set L := a + (natEnc p.2).length + 1
  have hLe : L ≤ (a + 1) * L := Nat.le_mul_of_pos_left L (by omega)
  have hS1 := natEnc_length_sub_le p.1.natAbs 1; have hD1 := natEnc_length_div_le p.1.natAbs (2 ^ p.2)
  have hD2 := natEnc_length_div_le (p.1.natAbs - 1) (2 ^ p.2); have hA1 := natEnc_length_succ_le ((p.1.natAbs - 1) / 2 ^ p.2)
  have hmulS : ((natEnc (p.1.natAbs - 1)).length + 1) * ((natEnc (p.1.natAbs - 1)).length + (natEnc p.2).length + 1) ≤ (a + 1) * L :=
    Nat.mul_le_mul (by dsimp only [a]; omega) (by dsimp only [L, a]; omega)
  dsimp only [tmIntShiftR]; rw [tm2Spec_weaken_timeOf, tm2Spec_weaken_spaceOf]
  let mAbs := TM2Spec.comp (TM2Spec.fst intBitEnc natEnc) tmIntNatAbs
  let mPos := TM2Spec.comp (TM2Spec.comp (TM2Spec.pair mAbs (TM2Spec.snd intBitEnc natEnc)) tmNatShiftR) tmNatToInt
  let mNegBr := TM2Spec.comp (TM2Spec.comp (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp mAbs (tmSubConst 1)) (TM2Spec.snd intBitEnc natEnc)) tmNatShiftR) (tmAddConst 1)) tmNegNatToInt
  have hNeg := comp_ts (TM2Spec.fst intBitEnc natEnc) tmIntIsNeg p ⟨le_rfl, le_rfl⟩ (tmIntIsNeg_cost p.1)
  have hAbs := comp_ts (TM2Spec.fst intBitEnc natEnc) tmIntNatAbs p ⟨le_rfl, le_rfl⟩ (tmIntNatAbs_cost p.1)
  have hPos := comp_ts _ tmNatToInt p (comp_ts _ tmNatShiftR p (pair_ts mAbs (TM2Spec.snd intBitEnc natEnc) p hAbs ⟨le_rfl, le_rfl⟩) (tmNatShiftR_cost _)) (tmNatToInt_cost _)
  have hSub := comp_ts mAbs (tmSubConst 1) p hAbs (tmSubConst_cost 1 _)
  have hNegBr := comp_ts _ tmNegNatToInt p (comp_ts _ (tmAddConst 1) p
    (comp_ts _ tmNatShiftR p (pair_ts _ (TM2Spec.snd intBitEnc natEnc) p hSub ⟨le_rfl, le_rfl⟩) (tmNatShiftR_cost _)) (tmAddConst_cost 1 _)) (tmNegNatToInt_cost _)
  simp only [tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf, tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf,
    pairBitEnc_length, intBitEnc_length, natEnc_length_one, boolBitEnc_len, Int.natAbs_neg, Int.natAbs_natCast] at hNeg hPos hNegBr
  have hc := cond_ts (TM2Spec.comp (TM2Spec.fst intBitEnc natEnc) tmIntIsNeg) mNegBr mPos p hNeg
    (tB := 75 * 10 ^ 4 * ((a + 1) * L) + 75 * 10 ^ 4) (sB := 1200 * L + 1600)
    ⟨by split_ifs <;> (dsimp only [mNegBr, mPos, mAbs, L, a] at hLe hmulS hPos hNegBr ⊢; omega),
     by split_ifs <;> (dsimp only [mNegBr, mPos, mAbs, L, a] at hPos hNegBr ⊢; omega)⟩
  exact ⟨hc.1.trans (by simp only [pairBitEnc_length, intBitEnc_length]; split_ifs <;> simp only [Int.natAbs_neg, Int.natAbs_natCast] <;> (dsimp only [L, a] at hLe hc ⊢; omega)),
         hc.2.trans (by simp only [pairBitEnc_length, intBitEnc_length]; split_ifs <;> simp only [Int.natAbs_neg, Int.natAbs_natCast] <;> (dsimp only [L, a] at hc ⊢; omega))⟩
lemma tmIntShiftR_timeOf_le (p : ℤ × ℕ) :
    tmIntShiftR.timeOf p ≤ 16 * 10 ^ 5 * (((natEnc p.1.natAbs).length + 1) * ((natEnc p.1.natAbs).length + (natEnc p.2).length + 1)) + 16 * 10 ^ 5 := (tmIntShiftR_cost p).1
lemma tmIntShiftR_spaceOf_le (p : ℤ × ℕ) :
    tmIntShiftR.spaceOf p ≤ 1500 * ((natEnc p.1.natAbs).length + (natEnc p.2).length + 1) + 2000 := (tmIntShiftR_cost p).2
attribute [irreducible] tmIntShiftR

/-- Signed left shift `(z, B) ↦ z * 2 ^ B`. -/
noncomputable def tmIntShiftL :
    TM2Spec (pairBitEnc intBitEnc natEnc) intBitEnc (fun p : ℤ × ℕ => p.1 * ((2 ^ p.2 : ℕ) : ℤ)) :=
  let mNeg := TM2Spec.comp (TM2Spec.fst intBitEnc natEnc) tmIntIsNeg
  let mAbs := TM2Spec.comp (TM2Spec.fst intBitEnc natEnc) tmIntNatAbs
  let mSh := TM2Spec.comp (TM2Spec.pair mAbs (TM2Spec.snd intBitEnc natEnc)) tmNatShiftL
  let mFull := TM2Spec.cond mNeg (TM2Spec.comp mSh tmNegNatToInt) (TM2Spec.comp mSh tmNatToInt)
  mFull.weaken (fun p => by
    by_cases hz : p.1 < 0 <;> simp only [hz, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true]
    · have ha : p.1 = -(p.1.natAbs : ℤ) := by omega
      conv_rhs => rw [ha]
      push_cast; ring
    · have ha : p.1 = (p.1.natAbs : ℤ) := by omega
      conv_rhs => rw [ha]
      push_cast; ring)
    mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma tmIntShiftL_cost (p : ℤ × ℕ) :
    tmIntShiftL.timeOf p ≤ 8 * 10 ^ 5 * ((p.2 + 1) * ((natEnc p.1.natAbs).length + p.2 + 1)) + 8 * 10 ^ 5 ∧
    tmIntShiftL.spaceOf p ≤ 1500 * ((natEnc p.1.natAbs).length + p.2 + 1) + 2500 := by
  set W := (natEnc p.1.natAbs).length + p.2 + 1
  have hl2 := natEnc_length_le_self p.2; have hOut := natEnc_length_mul_two_pow_le p.1.natAbs p.2
  have hWle : W ≤ (p.2 + 1) * W := Nat.le_mul_of_pos_left W (by omega)
  dsimp only [tmIntShiftL]; rw [tm2Spec_weaken_timeOf, tm2Spec_weaken_spaceOf]
  let mSh := TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.fst intBitEnc natEnc) tmIntNatAbs) (TM2Spec.snd intBitEnc natEnc)) tmNatShiftL
  have hNeg := comp_ts (TM2Spec.fst intBitEnc natEnc) tmIntIsNeg p ⟨le_rfl, le_rfl⟩ (tmIntIsNeg_cost p.1)
  have hAbs := comp_ts (TM2Spec.fst intBitEnc natEnc) tmIntNatAbs p ⟨le_rfl, le_rfl⟩ (tmIntNatAbs_cost p.1)
  have hSh := comp_ts _ tmNatShiftL p (pair_ts _ (TM2Spec.snd intBitEnc natEnc) p hAbs ⟨le_rfl, le_rfl⟩) (tmNatShiftL_cost _)
  have h1 := comp_ts mSh tmNegNatToInt p hSh (tmNegNatToInt_cost _)
  have h2 := comp_ts mSh tmNatToInt p hSh (tmNatToInt_cost _)
  simp only [tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf, tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf,
    pairBitEnc_length, intBitEnc_length, boolBitEnc_len, Int.natAbs_neg, Int.natAbs_natCast] at hNeg h1 h2
  have hc := cond_ts (TM2Spec.comp (TM2Spec.fst intBitEnc natEnc) tmIntIsNeg)
    (TM2Spec.comp mSh tmNegNatToInt) (TM2Spec.comp mSh tmNatToInt) p hNeg
    (tB := 38 * 10 ^ 4 * ((p.2 + 1) * W) + 38 * 10 ^ 4) (sB := 1200 * W + 2200)
    ⟨by split_ifs <;> (dsimp only [W] at hWle h1 h2 ⊢; omega), by split_ifs <;> (dsimp only [W] at h1 h2 ⊢; omega)⟩
  exact ⟨hc.1.trans (by simp only [pairBitEnc_length, intBitEnc_length]; split_ifs <;> simp only [Int.natAbs_neg, Int.natAbs_natCast] <;> (dsimp only [W] at hWle ⊢; omega)),
         hc.2.trans (by simp only [pairBitEnc_length, intBitEnc_length]; split_ifs <;> simp only [Int.natAbs_neg, Int.natAbs_natCast] <;> (dsimp only [W]; omega))⟩
lemma tmIntShiftL_timeOf_le (p : ℤ × ℕ) :
    tmIntShiftL.timeOf p ≤ 8 * 10 ^ 5 * ((p.2 + 1) * ((natEnc p.1.natAbs).length + p.2 + 1)) + 8 * 10 ^ 5 := (tmIntShiftL_cost p).1
lemma tmIntShiftL_spaceOf_le (p : ℤ × ℕ) :
    tmIntShiftL.spaceOf p ≤ 1500 * ((natEnc p.1.natAbs).length + p.2 + 1) + 2500 := (tmIntShiftL_cost p).2
attribute [irreducible] tmIntShiftL

/-- Fixed-point scaled multiplication `((x, y), B) ↦ Int.fdiv (x * y) (2 ^ B)`. -/
noncomputable def tmIntScaleMul :
    TM2Spec (pairBitEnc int2Enc natEnc) intBitEnc (fun p : (ℤ × ℤ) × ℕ => Int.fdiv (p.1.1 * p.1.2) ((2 ^ p.2 : ℕ) : ℤ)) :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.fst int2Enc natEnc) tmIntMul) (TM2Spec.snd int2Enc natEnc)) tmIntShiftR

lemma tmIntScaleMul_cost (p : (ℤ × ℤ) × ℕ) :
    tmIntScaleMul.timeOf p ≤ 2 * 10 ^ 8 * ((natEnc p.1.1.natAbs).length + (natEnc p.1.2.natAbs).length + (natEnc p.2).length + 1) ^ 2 + 2 * 10 ^ 8 ∧
    tmIntScaleMul.spaceOf p ≤ 20000 * ((natEnc p.1.1.natAbs).length + (natEnc p.1.2.natAbs).length + (natEnc p.2).length + 1) + 20000 := by
  set L := (natEnc p.1.1.natAbs).length + (natEnc p.1.2.natAbs).length + (natEnc p.2).length + 1
  have hLsq : L ≤ L ^ 2 := si_le_sq (by dsimp only [L]; omega)
  have hmulL : (natEnc (p.1.1 * p.1.2).natAbs).length ≤ L := by
    rw [Int.natAbs_mul]; have := natEnc_length_mul_le p.1.1.natAbs p.1.2.natAbs; dsimp only [L]; omega
  have hOutL : (natEnc (Int.fdiv (p.1.1 * p.1.2) ((2 ^ p.2 : ℕ) : ℤ)).natAbs).length ≤ L + 1 := by
    have := natEnc_length_intShiftR_le (p.1.1 * p.1.2) p.2; omega
  have hsq1 : ((natEnc p.1.1.natAbs).length + (natEnc p.1.2.natAbs).length + 1) ^ 2 ≤ L ^ 2 :=
    Nat.pow_le_pow_left (by dsimp only [L]; omega) 2
  have hsq2 : ((natEnc (p.1.1 * p.1.2).natAbs).length + 1) * ((natEnc (p.1.1 * p.1.2).natAbs).length + (natEnc p.2).length + 1) ≤ 4 * L ^ 2 := by
    calc _ ≤ (2 * L) * (2 * L) := Nat.mul_le_mul (by omega) (by dsimp only [L]; omega)
      _ = 4 * L ^ 2 := by ring
  dsimp only [tmIntScaleMul]
  have hm := comp_ts (TM2Spec.fst int2Enc natEnc) tmIntMul p ⟨le_rfl, le_rfl⟩ (tmIntMul_cost p.1)
  have hc := comp_ts _ tmIntShiftR p (pair_ts _ (TM2Spec.snd int2Enc natEnc) p hm ⟨le_rfl, le_rfl⟩) (tmIntShiftR_cost _)
  simp only [tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf, tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf,
    pairBitEnc_length, intBitEnc_length] at hc
  exact ⟨hc.1.trans (by dsimp only [L] at hLsq hsq1 hsq2 ⊢; omega), hc.2.trans (by dsimp only [L]; omega)⟩
lemma tmIntScaleMul_timeOf_le (p : (ℤ × ℤ) × ℕ) :
    tmIntScaleMul.timeOf p ≤ 2 * 10 ^ 8 * ((natEnc p.1.1.natAbs).length + (natEnc p.1.2.natAbs).length + (natEnc p.2).length + 1) ^ 2 + 2 * 10 ^ 8 := (tmIntScaleMul_cost p).1
lemma tmIntScaleMul_spaceOf_le (p : (ℤ × ℤ) × ℕ) :
    tmIntScaleMul.spaceOf p ≤ 20000 * ((natEnc p.1.1.natAbs).length + (natEnc p.1.2.natAbs).length + (natEnc p.2).length + 1) + 20000 := (tmIntScaleMul_cost p).2
attribute [irreducible] tmIntScaleMul

/-! ## Section 3: Deterministic Half-Upward Rounding (`roundHalfUp`, `tmRoundHalfUp`) -/

/-- Deterministic half-upward rounding `(u, s) ↦ ⌊(u + 2^(s - 1)) / 2^s⌋` (returning `u` when `s = 0`).
Implements the tie-breaking rounding of Paper Lemma 6 (`|u_t - 2^(P_0) Re(w_t)| ≤ 5/8`). -/
def roundHalfUp (u : ℤ) (s : ℕ) : ℤ :=
  if s = 0 then u else Int.fdiv (u + ((2 ^ (s - 1) : ℕ) : ℤ)) ((2 ^ s : ℕ) : ℤ)

theorem roundHalfUp_zero (u : ℤ) : roundHalfUp u 0 = u := rfl

theorem roundHalfUp_int_bounds (u : ℤ) {s : ℕ} (hs : 1 ≤ s) :
    (roundHalfUp u s) * ((2 ^ s : ℕ) : ℤ) - ((2 ^ (s - 1) : ℕ) : ℤ) ≤ u ∧
    u < (roundHalfUp u s) * ((2 ^ s : ℕ) : ℤ) + ((2 ^ (s - 1) : ℕ) : ℤ) := by
  have hs0 : s ≠ 0 := by omega
  simp only [roundHalfUp, hs0, ↓reduceIte]
  have h2s : (0 : ℤ) < ((2 ^ s : ℕ) : ℤ) := by positivity
  have hpow : ((2 ^ s : ℕ) : ℤ) = 2 * ((2 ^ (s - 1) : ℕ) : ℤ) := by
    have : 2 ^ s = 2 * 2 ^ (s - 1) := by rw [← pow_succ']; congr 1; omega
    exact_mod_cast this
  set x : ℤ := u + ((2 ^ (s - 1) : ℕ) : ℤ)
  set d : ℤ := ((2 ^ s : ℕ) : ℤ)
  have hlo : Int.fdiv x d * d ≤ x := by
    rw [Int.fdiv_eq_ediv_of_nonneg _ (le_of_lt h2s)]
    exact Int.ediv_mul_le x (ne_of_gt h2s)
  have hhi : x < (Int.fdiv x d + 1) * d := by
    rw [Int.fdiv_eq_ediv_of_nonneg _ (le_of_lt h2s)]
    have hmod := Int.emod_lt_of_pos x h2s
    have hdm := Int.emod_def x d
    linarith
  constructor <;> linarith

theorem roundHalfUp_abs_sub_le (u : ℤ) (s : ℕ) :
    |(roundHalfUp u s : ℝ) - (u : ℝ) / (2 : ℝ) ^ s| ≤ 1 / 2 := by
  by_cases hs : s = 0
  · subst hs; simp [roundHalfUp]
  · have hb := roundHalfUp_int_bounds u (by omega : 1 ≤ s)
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
    have hpow : (2 : ℝ) ^ (s - 1) = (2 : ℝ) ^ s / 2 := by
      have : (2 : ℝ) ^ s = 2 * (2 : ℝ) ^ (s - 1) := by rw [← pow_succ']; congr 1; omega
      linarith
    have hlo : (roundHalfUp u s : ℝ) * (2 : ℝ) ^ s - (2 : ℝ) ^ (s - 1) ≤ (u : ℝ) := by exact_mod_cast hb.1
    have hhi : (u : ℝ) < (roundHalfUp u s : ℝ) * (2 : ℝ) ^ s + (2 : ℝ) ^ (s - 1) := by exact_mod_cast hb.2
    have h1 : (roundHalfUp u s : ℝ) - 1 / 2 ≤ (u : ℝ) / (2 : ℝ) ^ s := (le_div_iff₀ h2pos).mpr (by linarith)
    have h2 : (u : ℝ) / (2 : ℝ) ^ s ≤ (roundHalfUp u s : ℝ) + 1 / 2 := (div_le_iff₀ h2pos).mpr (by linarith)
    rw [abs_le]; constructor <;> linarith

private noncomputable def tmRoundHalfUpPos :
    TM2Spec (pairBitEnc intBitEnc natEnc) intBitEnc
      (fun p : ℤ × ℕ => Int.fdiv (p.1 + ((1 * 2 ^ (p.2 - 1) : ℕ) : ℤ)) ((2 ^ p.2 : ℕ) : ℤ)) :=
  let mHalf := TM2Spec.comp
    (TM2Spec.comp
      (TM2Spec.pair (TM2Spec.const (pairBitEnc intBitEnc natEnc) natEnc 1)
        (TM2Spec.comp (TM2Spec.snd intBitEnc natEnc) (tmSubConst 1)))
      tmNatShiftL)
    tmNatToInt
  let mSum := TM2Spec.comp (TM2Spec.pair (TM2Spec.fst intBitEnc natEnc) mHalf) tmIntAdd
  TM2Spec.comp (TM2Spec.pair mSum (TM2Spec.snd intBitEnc natEnc)) tmIntShiftR

private lemma tmRoundHalfUpPos_cost (p : ℤ × ℕ) :
    tmRoundHalfUpPos.timeOf p ≤ 5 * 10 ^ 7 * ((natEnc p.1.natAbs).length + p.2 + 1) ^ 2 + 5 * 10 ^ 7 ∧
    tmRoundHalfUpPos.spaceOf p ≤ 8000 * ((natEnc p.1.natAbs).length + p.2 + 1) + 12000 := by
  set W := (natEnc p.1.natAbs).length + p.2 + 1
  have hWsq : W ≤ W ^ 2 := si_le_sq (by dsimp only [W]; omega)
  have hsL := natEnc_length_le_self p.2; have hs1L := natEnc_length_sub_le p.2 1
  have hHalfL : (natEnc (1 * 2 ^ (p.2 - 1))).length ≤ p.2 + 1 := by
    have := natEnc_length_mul_two_pow_le 1 (p.2 - 1); rw [natEnc_length_one] at this; omega
  have hSumL : (natEnc (p.1 + ((1 * 2 ^ (p.2 - 1) : ℕ) : ℤ)).natAbs).length ≤ W + 1 := by
    have := natEnc_length_intAdd_le p.1 ((1 * 2 ^ (p.2 - 1) : ℕ) : ℤ)
    simp only [Int.natAbs_natCast] at this; dsimp only [W]; omega
  have hOutL : (natEnc (Int.fdiv (p.1 + ((1 * 2 ^ (p.2 - 1) : ℕ) : ℤ)) ((2 ^ p.2 : ℕ) : ℤ)).natAbs).length ≤ W + 2 := by
    have := natEnc_length_intShiftR_le (p.1 + ((1 * 2 ^ (p.2 - 1) : ℕ) : ℤ)) p.2; omega
  have hShMul : (p.2 - 1 + 1) * (1 + (p.2 - 1) + 1) ≤ 2 * W ^ 2 := by
    calc (p.2 - 1 + 1) * (1 + (p.2 - 1) + 1) ≤ W * (2 * W) := Nat.mul_le_mul (by dsimp only [W]; omega) (by dsimp only [W]; omega)
      _ = 2 * W ^ 2 := by ring
  have hRShMul : ((natEnc (p.1 + ((1 * 2 ^ (p.2 - 1) : ℕ) : ℤ)).natAbs).length + 1) *
      ((natEnc (p.1 + ((1 * 2 ^ (p.2 - 1) : ℕ) : ℤ)).natAbs).length + (natEnc p.2).length + 1) ≤ 12 * W ^ 2 := by
    calc _ ≤ (3 * W) * (4 * W) := Nat.mul_le_mul (by dsimp only [W]; omega) (by dsimp only [W]; omega)
      _ = 12 * W ^ 2 := by ring
  dsimp only [tmRoundHalfUpPos]
  have hS1 := comp_ts (TM2Spec.snd intBitEnc natEnc) (tmSubConst 1) p ⟨le_rfl, le_rfl⟩ (tmSubConst_cost 1 p.2)
  have hSh := comp_ts _ tmNatShiftL p (pair_ts (TM2Spec.const _ natEnc 1) _ p ⟨le_rfl, le_rfl⟩ hS1) (tmNatShiftL_cost _)
  have hHalf := comp_ts _ tmNatToInt p hSh (tmNatToInt_cost _)
  have hSum := comp_ts _ tmIntAdd p (pair_ts (TM2Spec.fst intBitEnc natEnc) _ p ⟨le_rfl, le_rfl⟩ hHalf) (tmIntAdd_cost _)
  have hAll := comp_ts _ tmIntShiftR p (pair_ts _ (TM2Spec.snd intBitEnc natEnc) p hSum ⟨le_rfl, le_rfl⟩) (tmIntShiftR_cost _)
  simp only [tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf, tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf,
    tm2Spec_const_timeOf, tm2Spec_const_spaceOf, pairBitEnc_length, intBitEnc_length, natEnc_length_one, Int.natAbs_natCast] at hAll
  exact ⟨hAll.1.trans (by dsimp only [W] at hWsq hShMul hRShMul ⊢; omega),
         hAll.2.trans (by dsimp only [W]; omega)⟩
attribute [irreducible] tmRoundHalfUpPos

/-- `FinTM2` deterministic half-upward rounding `(u, s) ↦ roundHalfUp u s` in `O((|u|+s+1)^2)` time
and `O(|u|+s+1)` space. -/
noncomputable def tmRoundHalfUp :
    TM2Spec (pairBitEnc intBitEnc natEnc) intBitEnc (fun p : ℤ × ℕ => roundHalfUp p.1 p.2) :=
  let mFull := TM2Spec.cond (TM2Spec.comp (TM2Spec.snd intBitEnc natEnc) tmIsZero)
    (TM2Spec.fst intBitEnc natEnc) tmRoundHalfUpPos
  mFull.weaken (fun p => by unfold roundHalfUp; by_cases hs : p.2 = 0 <;> simp [hs])
    mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

theorem tmRoundHalfUp_cost (p : ℤ × ℕ) :
    tmRoundHalfUp.timeOf p ≤ 11 * 10 ^ 7 * ((natEnc p.1.natAbs).length + p.2 + 1) ^ 2 + 11 * 10 ^ 7 ∧
    tmRoundHalfUp.spaceOf p ≤ 10000 * ((natEnc p.1.natAbs).length + p.2 + 1) + 15000 := by
  set W := (natEnc p.1.natAbs).length + p.2 + 1
  have hWsq : W ≤ W ^ 2 := si_le_sq (by dsimp only [W]; omega)
  have hsL := natEnc_length_le_self p.2
  have hHalfL : (natEnc (1 * 2 ^ (p.2 - 1))).length ≤ p.2 + 1 := by
    have := natEnc_length_mul_two_pow_le 1 (p.2 - 1); rw [natEnc_length_one] at this; omega
  have hOutL : (natEnc (Int.fdiv (p.1 + ((1 * 2 ^ (p.2 - 1) : ℕ) : ℤ)) ((2 ^ p.2 : ℕ) : ℤ)).natAbs).length ≤ W + 2 := by
    have h1 := natEnc_length_intShiftR_le (p.1 + ((1 * 2 ^ (p.2 - 1) : ℕ) : ℤ)) p.2
    have h2 := natEnc_length_intAdd_le p.1 ((1 * 2 ^ (p.2 - 1) : ℕ) : ℤ)
    simp only [Int.natAbs_natCast] at h2; dsimp only [W]; omega
  dsimp only [tmRoundHalfUp]; rw [tm2Spec_weaken_timeOf, tm2Spec_weaken_spaceOf]
  have hZ := comp_ts (TM2Spec.snd intBitEnc natEnc) tmIsZero p ⟨le_rfl, le_rfl⟩ (tmIsZero_cost p.2)
  simp only [tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf, pairBitEnc_length, intBitEnc_length, boolBitEnc_len] at hZ
  have hc := cond_ts (TM2Spec.comp (TM2Spec.snd intBitEnc natEnc) tmIsZero)
    (TM2Spec.fst intBitEnc natEnc) tmRoundHalfUpPos p hZ
    (tB := 5 * 10 ^ 7 * W ^ 2 + 5 * 10 ^ 7) (sB := 8000 * W + 12000)
    ⟨by split_ifs
        · simp only [tm2Spec_fst_timeOf, intBitEnc_length]; dsimp only [W] at hWsq ⊢; omega
        · exact (tmRoundHalfUpPos_cost p).1,
     by split_ifs
        · simp only [tm2Spec_fst_spaceOf, intBitEnc_length]; dsimp only [W]; omega
        · exact (tmRoundHalfUpPos_cost p).2⟩
  exact ⟨hc.1.trans (by simp only [pairBitEnc_length, intBitEnc_length]; split_ifs <;> (dsimp only [W] at hWsq ⊢; omega)),
         hc.2.trans (by simp only [pairBitEnc_length, intBitEnc_length]; split_ifs <;> (dsimp only [W]; omega))⟩

theorem tmRoundHalfUp_timeOf_le (p : ℤ × ℕ) :
    tmRoundHalfUp.timeOf p ≤ 11 * 10 ^ 7 * ((natEnc p.1.natAbs).length + p.2 + 1) ^ 2 + 11 * 10 ^ 7 := (tmRoundHalfUp_cost p).1
theorem tmRoundHalfUp_spaceOf_le (p : ℤ × ℕ) :
    tmRoundHalfUp.spaceOf p ≤ 10000 * ((natEnc p.1.natAbs).length + p.2 + 1) + 15000 := (tmRoundHalfUp_cost p).2
attribute [irreducible] tmRoundHalfUp

end PrimeDirichletTM2.TM2.ArithSubroutines
