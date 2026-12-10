import PrimeDirichletTM2.ArithSubroutines.Transcendentals.ExpSinCosSpec
import PrimeDirichletTM2.ArithSubroutines.Transcendentals.PiAndLog

/-!
# Shared Combinator, Taylor-Step, and Exp-Squaring Machines (`Transcendentals.TaylorStep`)

Provides `[irreducible]` `FinTM2` building blocks:
- `cond_ts_big`: generic big-constant `TM2Spec.cond` cost combinator
- `tmTaylorTermStep`, `tmTaylorTermStep_cost` (shared by `Exp` and `SinCos`)
- `tmExpSqLoop`, `tmExpSqLoop_cost` (fixed-point repeated squaring loop)
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines

namespace PrimeDirichletTM2.TM2.ArithSubroutines.Transcendentals

set_option Elab.async false

lemma cond_ts_big {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {c : α → Bool} {f g : α → β} (M_c : TM2Spec ea boolBitEnc c)
    (M_t : TM2Spec ea eb f) (M_f : TM2Spec ea eb g) (a : α)
    {X Y cC cT cF sC sT sF cOut sOut : ℕ}
    (h1 : M_c.timeOf a ≤ cC * X + cC ∧ M_c.spaceOf a ≤ sC * Y + sC)
    (h2 : M_t.timeOf a ≤ cT * X + cT ∧ M_t.spaceOf a ≤ sT * Y + sT)
    (h3 : M_f.timeOf a ≤ cF * X + cF ∧ M_f.spaceOf a ≤ sF * Y + sF)
    (hlT : 6 * (ea a).length + 4 * (eb (if c a = true then f a else g a)).length + 20 ≤ 2000 * X + 2000)
    (hlS : 3 * (ea a).length + 2 * (eb (if c a = true then f a else g a)).length + 1 ≤ 1000 * Y + 1000)
    (hT : 2 * cC + 2 * max cT cF + 2000 ≤ cOut) (hS : sC + max sT sF + 1000 ≤ sOut) :
    (TM2Spec.cond M_c M_t M_f).timeOf a ≤ cOut * X + cOut ∧
    (TM2Spec.cond M_c M_t M_f).spaceOf a ≤ sOut * Y + sOut := by
  have h23 : (if c a = true then M_t.timeOf a else M_f.timeOf a) ≤ max cT cF * X + max cT cF ∧
      (if c a = true then M_t.spaceOf a else M_f.spaceOf a) ≤ max sT sF * Y + max sT sF := by
    by_cases hca : c a = true
    · simp only [hca]
      exact ⟨le_trans h2.1 (Nat.add_le_add (Nat.mul_le_mul_right X (le_max_left _ _)) (le_max_left _ _)),
             le_trans h2.2 (Nat.add_le_add (Nat.mul_le_mul_right Y (le_max_left _ _)) (le_max_left _ _))⟩
    · simp only [hca]
      exact ⟨le_trans h3.1 (Nat.add_le_add (Nat.mul_le_mul_right X (le_max_right _ _)) (le_max_right _ _)),
             le_trans h3.2 (Nat.add_le_add (Nat.mul_le_mul_right Y (le_max_right _ _)) (le_max_right _ _))⟩
  have hc := cond_ts M_c M_t M_f a h1 h23
  have hTX := Nat.mul_le_mul_right X hT
  have hSY := Nat.mul_le_mul_right Y hS
  have heT : 2 * (cC * X + cC) + 2 * (max cT cF * X + max cT cF) + (2000 * X + 2000) =
      (2 * cC + 2 * max cT cF + 2000) * X + (2 * cC + 2 * max cT cF + 2000) := by ring
  have heS : (sC * Y + sC) + (max sT sF * Y + max sT sF) + (1000 * Y + 1000) =
      (sC + max sT sF + 1000) * Y + (sC + max sT sF + 1000) := by ring
  have hreT : ∀ p q r s t : ℕ, p + q + r + s + t = p + q + (r + s + t) := fun _ _ _ _ _ => by ring
  have hreS : ∀ p q r s t : ℕ, p + q + r + s + t = p + q + (r + s + t) := fun _ _ _ _ _ => by ring
  constructor
  · refine le_trans hc.1 ?_; rw [hreT]
    exact le_trans (Nat.add_le_add_left hlT _) (by rw [heT]; exact Nat.add_le_add hTX hT)
  · refine le_trans hc.2 ?_; rw [hreS]
    exact le_trans (Nat.add_le_add_left hlS _) (by rw [heS]; exact Nat.add_le_add hSY hS)

/-! ## Section 1: Shared Integer Length Lemmas & `tmTaylorTermStep` -/

lemma intFdiv_pos_natAbs_le (a : ℤ) (b : ℕ) (hb : 0 < b) :
    (Int.fdiv a (b : ℤ)).natAbs ≤ a.natAbs + 1 := by
  have h1 := abs_intFdiv_sub_div_le_one a hb
  have h2 : |(a : ℝ) / (b : ℝ)| ≤ |(a : ℝ)| := by
    rw [abs_div, abs_of_pos (by exact_mod_cast hb : (0 : ℝ) < (b : ℝ))]
    exact div_le_self (abs_nonneg _) (by exact_mod_cast hb)
  have h3 : |(Int.fdiv a (b : ℤ) : ℝ)| ≤ |(a : ℝ)| + 1 := by
    have htri := abs_add_le ((Int.fdiv a (b : ℤ) : ℝ) - (a : ℝ) / (b : ℝ)) ((a : ℝ) / (b : ℝ))
    rw [sub_add_cancel] at htri; linarith
  have h4 : ((Int.fdiv a (b : ℤ)).natAbs : ℝ) ≤ ((a.natAbs + 1 : ℕ) : ℝ) := by
    rw [int_natAbs_cast_real]; push_cast; rw [int_natAbs_cast_real]; exact h3
  exact_mod_cast h4

lemma natEnc_length_intFdiv_pos_le (a : ℤ) (b : ℕ) (hb : 0 < b) :
    (natEnc (Int.fdiv a (b : ℤ)).natAbs).length ≤ (natEnc a.natAbs).length + 1 :=
  le_trans (natEnc_length_mono (intFdiv_pos_natAbs_le a b hb)) (natEnc_length_succ_le a.natAbs)

lemma taylorTermStep_natAbs_le_of_le (y : ℤ) (B' : ℕ) (term : ℤ) (k : ℕ)
    (hy : y.natAbs ≤ 2 ^ B') :
    (taylorTermStep y B' term k).natAbs ≤ term.natAbs + 2 := by
  unfold taylorTermStep
  have h1 : (Int.fdiv (term * y) ((2 ^ B' : ℕ) : ℤ)).natAbs ≤ term.natAbs + 1 := by
    have hf := abs_intFdiv_sub_div_le_one (term * y) (by positivity : 0 < 2 ^ B')
    have h2p : (0 : ℝ) < (2 : ℝ) ^ B' := by positivity
    have hmul : |((term * y : ℤ) : ℝ) / ((2 ^ B' : ℕ) : ℝ)| ≤ |(term : ℝ)| := by
      push_cast
      rw [abs_div, abs_mul, abs_of_pos h2p, div_le_iff₀ h2p]
      have hyR : |(y : ℝ)| ≤ (2 : ℝ) ^ B' := by
        rw [← int_natAbs_cast_real]; exact_mod_cast hy
      exact mul_le_mul_of_nonneg_left hyR (abs_nonneg _)
    have h3 : |(Int.fdiv (term * y) ((2 ^ B' : ℕ) : ℤ) : ℝ)| ≤ |(term : ℝ)| + 1 := by
      have htri := abs_add_le
        ((Int.fdiv (term * y) ((2 ^ B' : ℕ) : ℤ) : ℝ) - ((term * y : ℤ) : ℝ) / ((2 ^ B' : ℕ) : ℝ))
        (((term * y : ℤ) : ℝ) / ((2 ^ B' : ℕ) : ℝ))
      rw [sub_add_cancel] at htri; linarith
    have h4 : ((Int.fdiv (term * y) ((2 ^ B' : ℕ) : ℤ)).natAbs : ℝ) ≤ ((term.natAbs + 1 : ℕ) : ℝ) := by
      rw [int_natAbs_cast_real]; push_cast; rw [int_natAbs_cast_real]; exact h3
    exact_mod_cast h4
  have h2 := intFdiv_pos_natAbs_le (Int.fdiv (term * y) ((2 ^ B' : ℕ) : ℤ)) (k + 1) (Nat.succ_pos k)
  omega

lemma natEnc_length_taylorTermStep_le (y : ℤ) (B' : ℕ) (term : ℤ) (k : ℕ) :
    (natEnc (taylorTermStep y B' term k).natAbs).length ≤
      (natEnc term.natAbs).length + (natEnc y.natAbs).length + 2 := by
  unfold taylorTermStep
  have h1 := natEnc_length_intFdiv_pos_le (Int.fdiv (term * y) ((2 ^ B' : ℕ) : ℤ)) (k + 1) (Nat.succ_pos k)
  have h2 := natEnc_length_intShiftR_le (term * y) B'
  have h3 : (natEnc (term * y).natAbs).length ≤ (natEnc term.natAbs).length + (natEnc y.natAbs).length := by
    rw [Int.natAbs_mul]; exact natEnc_length_mul_le term.natAbs y.natAbs
  omega

abbrev taylorStepInEnc : ((ℤ × ℕ) × (ℤ × ℕ)) → List Bool :=
  pairBitEnc (pairBitEnc intBitEnc natEnc) (pairBitEnc intBitEnc natEnc)

private noncomputable def tmTaylorNum :
    TM2Spec taylorStepInEnc intBitEnc (fun p : (ℤ × ℕ) × (ℤ × ℕ) => Int.fdiv (p.2.1 * p.1.1) ((2 ^ p.1.2 : ℕ) : ℤ)) :=
  let mY := TM2Spec.comp (TM2Spec.fst (pairBitEnc intBitEnc natEnc) (pairBitEnc intBitEnc natEnc))
    (TM2Spec.fst intBitEnc natEnc)
  let mB' := TM2Spec.comp (TM2Spec.fst (pairBitEnc intBitEnc natEnc) (pairBitEnc intBitEnc natEnc))
    (TM2Spec.snd intBitEnc natEnc)
  let mT := TM2Spec.comp (TM2Spec.snd (pairBitEnc intBitEnc natEnc) (pairBitEnc intBitEnc natEnc))
    (TM2Spec.fst intBitEnc natEnc)
  TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mT mY) mB') tmIntScaleMul

private lemma tmTaylorNum_cost (p : (ℤ × ℕ) × (ℤ × ℕ)) :
    let L := (natEnc p.1.1.natAbs).length + (natEnc p.1.2).length +
      (natEnc p.2.1.natAbs).length + (natEnc p.2.2).length + 1
    tmTaylorNum.timeOf p ≤ 10 ^ 9 * L ^ 2 + 10 ^ 9 ∧
    tmTaylorNum.spaceOf p ≤ 10 ^ 5 * L + 10 ^ 5 := by
  rcases p with ⟨⟨y, B'⟩, ⟨t, k⟩⟩
  set L := (natEnc y.natAbs).length + (natEnc B').length + (natEnc t.natAbs).length + (natEnc k).length + 1
  have hL1 : 1 ≤ L := by omega
  have hLsq : L ≤ L ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left L hL1
  have h1 := natEnc_length_intShiftR_le (t * y) B'
  have h2 : (natEnc (t * y).natAbs).length ≤ (natEnc t.natAbs).length + (natEnc y.natAbs).length := by
    rw [Int.natAbs_mul]; exact natEnc_length_mul_le t.natAbs y.natAbs
  have hpL : (taylorStepInEnc ((y, B'), (t, k))).length ≤ 10 * L + 20 := by
    simp only [taylorStepInEnc, pairBitEnc_length, intBitEnc_length]; omega
  dsimp only [tmTaylorNum]
  have hF : (TM2Spec.fst (pairBitEnc intBitEnc natEnc) (pairBitEnc intBitEnc natEnc)).timeOf ((y, B'), (t, k)) ≤
      100 * L + 100 ∧
      (TM2Spec.fst (pairBitEnc intBitEnc natEnc) (pairBitEnc intBitEnc natEnc)).spaceOf ((y, B'), (t, k)) ≤
      60 * L + 60 := by
    rw [tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf]; simp only [pairBitEnc_length, intBitEnc_length]; omega
  have hS : (TM2Spec.snd (pairBitEnc intBitEnc natEnc) (pairBitEnc intBitEnc natEnc)).timeOf ((y, B'), (t, k)) ≤
      100 * L + 100 ∧
      (TM2Spec.snd (pairBitEnc intBitEnc natEnc) (pairBitEnc intBitEnc natEnc)).spaceOf ((y, B'), (t, k)) ≤
      60 * L + 60 := by
    rw [tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf]; simp only [pairBitEnc_length, intBitEnc_length]; omega
  have hY := comp_ts_big (c₂ := 50) (s₂ := 50) (cT := 3000) (cS := 1500) _ _ ((y, B'), (t, k)) hF
    ⟨by rw [tm2Spec_fst_timeOf]; simp only [intBitEnc_length]; omega,
     by rw [tm2Spec_fst_spaceOf]; simp only [intBitEnc_length]; omega⟩
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hB' := comp_ts_big (c₂ := 50) (s₂ := 50) (cT := 3000) (cS := 1500) _ _ ((y, B'), (t, k)) hF
    ⟨by rw [tm2Spec_snd_timeOf]; simp only [intBitEnc_length]; omega,
     by rw [tm2Spec_snd_spaceOf]; simp only [intBitEnc_length]; omega⟩
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hT := comp_ts_big (c₂ := 50) (s₂ := 50) (cT := 3000) (cS := 1500) _ _ ((y, B'), (t, k)) hS
    ⟨by rw [tm2Spec_fst_timeOf]; simp only [intBitEnc_length]; omega,
     by rw [tm2Spec_fst_spaceOf]; simp only [intBitEnc_length]; omega⟩
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hTY := pair_ts_big (cT := 15000) (cS := 5000) _ _ ((y, B'), (t, k)) hT hY
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hArg := pair_ts_big (cT := 4 * 10 ^ 4) (cS := 10 ^ 4) _ _ ((y, B'), (t, k)) hTY hB'
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hArgSq : (TM2Spec.pair (TM2Spec.pair _ _) _).timeOf ((y, B'), (t, k)) ≤ 4 * 10 ^ 4 * L ^ 2 + 4 * 10 ^ 4 ∧
      (TM2Spec.pair (TM2Spec.pair _ _) _).spaceOf ((y, B'), (t, k)) ≤ 10 ^ 4 * L + 10 ^ 4 :=
    ⟨le_trans hArg.1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hLsq) _), hArg.2⟩
  have hSM := tmIntScaleMul_cost ((t, y), B')
  have hSML : (natEnc t.natAbs).length + (natEnc y.natAbs).length + (natEnc B').length + 1 ≤ L := by omega
  have hSM2 : tmIntScaleMul.timeOf ((t, y), B') ≤ 2 * 10 ^ 8 * L ^ 2 + 2 * 10 ^ 8 ∧
      tmIntScaleMul.spaceOf ((t, y), B') ≤ 20000 * L + 20000 :=
    ⟨le_trans hSM.1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hSML 2)) _),
     le_trans hSM.2 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hSML) _)⟩
  have hLL := lin_le_2000 hLsq
    (a := (taylorStepInEnc ((y, B'), (t, k))).length)
    (b := (pairBitEnc int2Enc natEnc ((t, y), B')).length)
    (c := (intBitEnc (Int.fdiv (t * y) ((2 ^ B' : ℕ) : ℤ))).length)
    (by omega)
    (by simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega)
    (by rw [intBitEnc_length]; omega)
  exact comp_ts_big (c₂ := 2 * 10 ^ 8) (s₂ := 20000) (cT := 10 ^ 9) (cS := 10 ^ 5)
    _ tmIntScaleMul ((y, B'), (t, k)) hArgSq hSM2 hLL.1 hLL.2.1 (by norm_num) (by norm_num)

attribute [irreducible] tmTaylorNum

private noncomputable def tmTaylorDen :
    TM2Spec taylorStepInEnc intBitEnc (fun p : (ℤ × ℕ) × (ℤ × ℕ) => ((p.2.2 + 1 : ℕ) : ℤ)) :=
  let mK := TM2Spec.comp (TM2Spec.snd (pairBitEnc intBitEnc natEnc) (pairBitEnc intBitEnc natEnc))
    (TM2Spec.snd intBitEnc natEnc)
  TM2Spec.comp (TM2Spec.comp mK (tmAddConst 1)) tmNatToInt

private lemma tmTaylorDen_cost (p : (ℤ × ℕ) × (ℤ × ℕ)) :
    let L := (natEnc p.1.1.natAbs).length + (natEnc p.1.2).length +
      (natEnc p.2.1.natAbs).length + (natEnc p.2.2).length + 1
    tmTaylorDen.timeOf p ≤ 3 * 10 ^ 4 * L + 3 * 10 ^ 4 ∧
    tmTaylorDen.spaceOf p ≤ 5000 * L + 5000 := by
  rcases p with ⟨⟨y, B'⟩, ⟨t, k⟩⟩
  set L := (natEnc y.natAbs).length + (natEnc B').length + (natEnc t.natAbs).length + (natEnc k).length + 1
  have h1L : (natEnc 1).length ≤ 1 := by decide
  have hk1 := natEnc_length_succ_le k
  dsimp only [tmTaylorDen]
  have hS : (TM2Spec.snd (pairBitEnc intBitEnc natEnc) (pairBitEnc intBitEnc natEnc)).timeOf ((y, B'), (t, k)) ≤
      100 * L + 100 ∧
      (TM2Spec.snd (pairBitEnc intBitEnc natEnc) (pairBitEnc intBitEnc natEnc)).spaceOf ((y, B'), (t, k)) ≤
      60 * L + 60 := by
    rw [tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf]; simp only [pairBitEnc_length, intBitEnc_length]; omega
  have hK := comp_ts_big (c₂ := 50) (s₂ := 50) (cT := 3000) (cS := 1500) _ _ ((y, B'), (t, k)) hS
    ⟨by rw [tm2Spec_snd_timeOf]; simp only [intBitEnc_length]; omega,
     by rw [tm2Spec_snd_spaceOf]; simp only [intBitEnc_length]; omega⟩
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hK1 := comp_ts_big (c₂ := 500) (s₂ := 200) (cT := 10 ^ 4) (cS := 3000) _ (tmAddConst 1) ((y, B'), (t, k)) hK
    ⟨le_trans (tmAddConst_cost 1 k).1 (by omega), le_trans (tmAddConst_cost 1 k).2 (by omega)⟩
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  exact comp_ts_big (c₂ := 50) (s₂ := 50) (cT := 3 * 10 ^ 4) (cS := 5000) _ tmNatToInt ((y, B'), (t, k)) hK1
    ⟨le_trans (tmNatToInt_cost (k + 1)).1 (by omega), le_trans (tmNatToInt_cost (k + 1)).2 (by omega)⟩
    (by simp only [pairBitEnc_length, intBitEnc_length, Int.natAbs_natCast]; omega)
    (by simp only [pairBitEnc_length, intBitEnc_length, Int.natAbs_natCast]; omega) (by norm_num) (by norm_num)

attribute [irreducible] tmTaylorDen

/-- Shared `FinTM2` step `taylorTermStep y B' term k = ⌊⌊term * y / 2^B'⌋ / (k + 1)⌋`. -/
noncomputable def tmTaylorTermStep :
    TM2Spec taylorStepInEnc intBitEnc (fun p : (ℤ × ℕ) × (ℤ × ℕ) => taylorTermStep p.1.1 p.1.2 p.2.1 p.2.2) :=
  TM2Spec.comp (TM2Spec.pair tmTaylorNum tmTaylorDen) tmIntDivFloor

lemma tmTaylorTermStep_cost (p : (ℤ × ℕ) × (ℤ × ℕ)) :
    let L := (natEnc p.1.1.natAbs).length + (natEnc p.1.2).length +
      (natEnc p.2.1.natAbs).length + (natEnc p.2.2).length + 1
    tmTaylorTermStep.timeOf p ≤ 5 * 10 ^ 11 * L ^ 2 + 5 * 10 ^ 11 ∧
    tmTaylorTermStep.spaceOf p ≤ 5 * 10 ^ 5 * L + 5 * 10 ^ 5 := by
  rcases p with ⟨⟨y, B'⟩, ⟨t, k⟩⟩
  set L := (natEnc y.natAbs).length + (natEnc B').length + (natEnc t.natAbs).length + (natEnc k).length + 1
  have hL1 : 1 ≤ L := by omega
  have hLsq : L ≤ L ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left L hL1
  have hnumL : (natEnc (Int.fdiv (t * y) ((2 ^ B' : ℕ) : ℤ)).natAbs).length ≤ L := by
    have h1 := natEnc_length_intShiftR_le (t * y) B'
    have h2 : (natEnc (t * y).natAbs).length ≤ (natEnc t.natAbs).length + (natEnc y.natAbs).length := by
      rw [Int.natAbs_mul]; exact natEnc_length_mul_le t.natAbs y.natAbs
    omega
  have hdenL : (natEnc ((k + 1 : ℕ) : ℤ).natAbs).length ≤ L := by
    rw [Int.natAbs_natCast]; have := natEnc_length_succ_le k; omega
  have houtL : (natEnc (taylorTermStep y B' t k).natAbs).length ≤ L + 1 := by
    have := natEnc_length_taylorTermStep_le y B' t k; omega
  dsimp only [tmTaylorTermStep]
  have hN := tmTaylorNum_cost ((y, B'), (t, k))
  have hD := tmTaylorDen_cost ((y, B'), (t, k))
  dsimp only at hN hD
  have hDsq : tmTaylorDen.timeOf ((y, B'), (t, k)) ≤ 3 * 10 ^ 4 * L ^ 2 + 3 * 10 ^ 4 ∧
      tmTaylorDen.spaceOf ((y, B'), (t, k)) ≤ 5000 * L + 5000 :=
    ⟨le_trans hD.1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hLsq) _), hD.2⟩
  have hP := pair_ts_big (cT := 3 * 10 ^ 9) (cS := 2 * 10 ^ 5) tmTaylorNum tmTaylorDen ((y, B'), (t, k)) hN hDsq
    (lin_le_2000 hLsq
      (by simp only [taylorStepInEnc, pairBitEnc_length, intBitEnc_length]; omega)
      (by dsimp only; rw [intBitEnc_length]; omega)
      (by dsimp only; rw [intBitEnc_length]; omega)).2.2.1
    (lin_le_2000 hLsq
      (by simp only [taylorStepInEnc, pairBitEnc_length, intBitEnc_length]; omega)
      (by dsimp only; rw [intBitEnc_length]; omega)
      (by dsimp only; rw [intBitEnc_length]; omega)).2.2.2 (by norm_num) (by norm_num)
  have hDiv := tmIntDivFloor_cost (Int.fdiv (t * y) ((2 ^ B' : ℕ) : ℤ), ((k + 1 : ℕ) : ℤ))
  have hDivArg : (natEnc (Int.fdiv (t * y) ((2 ^ B' : ℕ) : ℤ)).natAbs).length +
      (natEnc ((k + 1 : ℕ) : ℤ).natAbs).length + 1 ≤ 3 * L := by omega
  have hDiv2 : tmIntDivFloor.timeOf (Int.fdiv (t * y) ((2 ^ B' : ℕ) : ℤ), ((k + 1 : ℕ) : ℤ)) ≤
      2 * 10 ^ 11 * L ^ 2 + 2 * 10 ^ 11 ∧
      tmIntDivFloor.spaceOf (Int.fdiv (t * y) ((2 ^ B' : ℕ) : ℤ), ((k + 1 : ℕ) : ℤ)) ≤
      27 * 10 ^ 4 * L + 27 * 10 ^ 4 := by
    constructor
    · refine le_trans hDiv.1 ?_
      have hsq : ((natEnc (Int.fdiv (t * y) ((2 ^ B' : ℕ) : ℤ)).natAbs).length +
          (natEnc ((k + 1 : ℕ) : ℤ).natAbs).length + 1) ^ 2 ≤ 9 * L ^ 2 := by
        have := Nat.pow_le_pow_left hDivArg 2; rwa [mul_pow] at this
      exact Nat.add_le_add (le_trans (Nat.mul_le_mul_left _ hsq)
        (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right (L ^ 2) (by norm_num))) (by norm_num)
    · exact le_trans hDiv.2 (scale_lin_le hDivArg (by norm_num) (by norm_num))
  have hLL := lin_le_2000 hLsq
    (a := (taylorStepInEnc ((y, B'), (t, k))).length)
    (b := (int2Enc (Int.fdiv (t * y) ((2 ^ B' : ℕ) : ℤ), ((k + 1 : ℕ) : ℤ))).length)
    (c := (intBitEnc (taylorTermStep y B' t k)).length)
    (by simp only [taylorStepInEnc, pairBitEnc_length, intBitEnc_length]; omega)
    (by rw [int2Enc_length]; dsimp only; omega)
    (by rw [intBitEnc_length]; omega)
  exact comp_ts_big (c₂ := 2 * 10 ^ 11) (s₂ := 27 * 10 ^ 4) (cT := 5 * 10 ^ 11) (cS := 5 * 10 ^ 5)
    _ tmIntDivFloor ((y, B'), (t, k)) hP hDiv2 hLL.1 hLL.2.1 (by norm_num) (by norm_num)

attribute [irreducible] tmTaylorTermStep

/-! ## Section 2: `expSqLoop` on `FinTM2` -/

abbrev ExpSqS := ℕ × (ℤ × ℕ)

abbrev expSqEnc : ExpSqS → List Bool := pairBitEnc natEnc (pairBitEnc intBitEnc natEnc)

private def expSqStepFn (s : ExpSqS) : ExpSqS ⊕ ℤ :=
  if s.2.2 = 0 then Sum.inr s.2.1
  else Sum.inl (s.1, (Int.fdiv (s.2.1 * s.2.1) ((2 ^ s.1 : ℕ) : ℤ), s.2.2 - 1))

private noncomputable def tmExpSqNext :
    TM2Spec expSqEnc expSqEnc (fun s : ExpSqS => (s.1, (Int.fdiv (s.2.1 * s.2.1) ((2 ^ s.1 : ℕ) : ℤ), s.2.2 - 1))) :=
  let mB' := TM2Spec.fst natEnc (pairBitEnc intBitEnc natEnc)
  let mS := TM2Spec.snd natEnc (pairBitEnc intBitEnc natEnc)
  let mU := TM2Spec.comp mS (TM2Spec.fst intBitEnc natEnc)
  let mR := TM2Spec.comp mS (TM2Spec.snd intBitEnc natEnc)
  let mSq := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mU mU) mB') tmIntScaleMul
  let mR1 := TM2Spec.comp mR (tmSubConst 1)
  TM2Spec.pair mB' (TM2Spec.pair mSq mR1)

private lemma tmExpSqNext_cost (s : ExpSqS) :
    let W := (natEnc s.1).length + (natEnc s.2.1.natAbs).length + (natEnc s.2.2).length + 1
    tmExpSqNext.timeOf s ≤ 8 * 10 ^ 9 * W ^ 2 + 8 * 10 ^ 9 ∧
    tmExpSqNext.spaceOf s ≤ 2 * 10 ^ 5 * W + 2 * 10 ^ 5 := by
  rcases s with ⟨B', ⟨u, rem⟩⟩
  set W := (natEnc B').length + (natEnc u.natAbs).length + (natEnc rem).length + 1
  have hW1 : 1 ≤ W := by omega
  have hWsq : W ≤ W ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left W hW1
  have h1L : (natEnc 1).length ≤ 1 := by decide
  have hsL : (expSqEnc (B', (u, rem))).length ≤ 10 * W + 20 := by
    simp only [expSqEnc, pairBitEnc_length, intBitEnc_length]; omega
  have hsqL : (natEnc (Int.fdiv (u * u) ((2 ^ B' : ℕ) : ℤ)).natAbs).length ≤ 2 * W := by
    have h1 := natEnc_length_intShiftR_le (u * u) B'
    have h2 : (natEnc (u * u).natAbs).length ≤ (natEnc u.natAbs).length + (natEnc u.natAbs).length := by
      rw [Int.natAbs_mul]; exact natEnc_length_mul_le u.natAbs u.natAbs
    omega
  have hr1L : (natEnc (rem - 1)).length ≤ W := le_trans (natEnc_length_sub_le rem 1) (by omega)
  dsimp only [tmExpSqNext]
  have hB' : (TM2Spec.fst natEnc (pairBitEnc intBitEnc natEnc)).timeOf (B', (u, rem)) ≤ 100 * W + 100 ∧
      (TM2Spec.fst natEnc (pairBitEnc intBitEnc natEnc)).spaceOf (B', (u, rem)) ≤ 60 * W + 60 := by
    rw [tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf]; simp only [pairBitEnc_length, intBitEnc_length]; omega
  have hS : (TM2Spec.snd natEnc (pairBitEnc intBitEnc natEnc)).timeOf (B', (u, rem)) ≤ 100 * W + 100 ∧
      (TM2Spec.snd natEnc (pairBitEnc intBitEnc natEnc)).spaceOf (B', (u, rem)) ≤ 60 * W + 60 := by
    rw [tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf]; simp only [pairBitEnc_length, intBitEnc_length]; omega
  have hU := comp_ts_big (c₂ := 50) (s₂ := 50) (cT := 3000) (cS := 1500) _ _ _ hS
    ⟨by rw [tm2Spec_fst_timeOf]; simp only [intBitEnc_length]; omega,
     by rw [tm2Spec_fst_spaceOf]; simp only [intBitEnc_length]; omega⟩
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hR := comp_ts_big (c₂ := 50) (s₂ := 50) (cT := 3000) (cS := 1500) _ _ _ hS
    ⟨by rw [tm2Spec_snd_timeOf]; simp only [intBitEnc_length]; omega,
     by rw [tm2Spec_snd_spaceOf]; simp only [intBitEnc_length]; omega⟩
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hUU := pair_ts_big (cT := 15000) (cS := 5000) _ _ _ hU hU
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hArg0 := pair_ts_big (cT := 4 * 10 ^ 4) (cS := 10 ^ 4) _ _ _ hUU hB'
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hArg : (TM2Spec.pair _ _).timeOf (B', (u, rem)) ≤ 4 * 10 ^ 4 * W ^ 2 + 4 * 10 ^ 4 ∧
      (TM2Spec.pair _ _).spaceOf (B', (u, rem)) ≤ 10 ^ 4 * W + 10 ^ 4 :=
    ⟨le_trans hArg0.1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hWsq) _), hArg0.2⟩
  have hSM := tmIntScaleMul_cost ((u, u), B')
  have hSMW : (natEnc u.natAbs).length + (natEnc u.natAbs).length + (natEnc B').length + 1 ≤ 2 * W := by omega
  have hSM2 : tmIntScaleMul.timeOf ((u, u), B') ≤ 8 * 10 ^ 8 * W ^ 2 + 8 * 10 ^ 8 ∧
      tmIntScaleMul.spaceOf ((u, u), B') ≤ 40000 * W + 40000 := by
    constructor
    · refine le_trans hSM.1 ?_
      have hsq : ((natEnc u.natAbs).length + (natEnc u.natAbs).length + (natEnc B').length + 1) ^ 2 ≤ 4 * W ^ 2 := by
        have := Nat.pow_le_pow_left hSMW 2; rwa [mul_pow] at this
      exact Nat.add_le_add (le_trans (Nat.mul_le_mul_left _ hsq)
        (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right (W ^ 2) (by norm_num))) (by norm_num)
    · exact le_trans hSM.2 (scale_lin_le hSMW (by norm_num) (by norm_num))
  have hSq := comp_ts_big (c₂ := 8 * 10 ^ 8) (s₂ := 40000) (cT := 17 * 10 ^ 8) (cS := 6 * 10 ^ 4)
    _ tmIntScaleMul _ hArg hSM2
    (lin_le_2000 hWsq (le_trans hsL (by omega)) (by simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega)
      (by dsimp only; rw [intBitEnc_length]; omega)).1
    (lin_le_2000 hWsq (le_trans hsL (by omega)) (by simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega)
      (by dsimp only; rw [intBitEnc_length]; omega)).2.1 (by norm_num) (by norm_num)
  have hR10 := comp_ts_big (c₂ := 500) (s₂ := 200) (cT := 10 ^ 4) (cS := 3000) _ (tmSubConst 1) _ hR
    ⟨le_trans (tmSubConst_cost 1 rem).1 (by omega), le_trans (tmSubConst_cost 1 rem).2 (by omega)⟩
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hR1 : (TM2Spec.comp _ (tmSubConst 1)).timeOf (B', (u, rem)) ≤ 10 ^ 4 * W ^ 2 + 10 ^ 4 ∧
      (TM2Spec.comp _ (tmSubConst 1)).spaceOf (B', (u, rem)) ≤ 3000 * W + 3000 :=
    ⟨le_trans hR10.1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hWsq) _), hR10.2⟩
  have hP1 := pair_ts_big (cT := 35 * 10 ^ 8) (cS := 8 * 10 ^ 4) _ _ _ hSq hR1
    (lin_le_2000 hWsq (le_trans hsL (by omega)) (by dsimp only; rw [intBitEnc_length]; omega) (by dsimp only; omega)).2.2.1
    (lin_le_2000 hWsq (le_trans hsL (by omega)) (by dsimp only; rw [intBitEnc_length]; omega) (by dsimp only; omega)).2.2.2 (by norm_num) (by norm_num)
  have hB'sq : (TM2Spec.fst natEnc (pairBitEnc intBitEnc natEnc)).timeOf (B', (u, rem)) ≤ 100 * W ^ 2 + 100 ∧
      (TM2Spec.fst natEnc (pairBitEnc intBitEnc natEnc)).spaceOf (B', (u, rem)) ≤ 60 * W + 60 :=
    ⟨le_trans hB'.1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hWsq) _), hB'.2⟩
  have hLL := lin_le_2000 hWsq
    (a := (expSqEnc (B', (u, rem))).length)
    (b := (natEnc B').length)
    (c := (pairBitEnc intBitEnc natEnc (Int.fdiv (u * u) ((2 ^ B' : ℕ) : ℤ), rem - 1)).length)
    (by omega) (by omega) (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
  exact pair_ts_big (cT := 8 * 10 ^ 9) (cS := 2 * 10 ^ 5) _ _ _ hB'sq hP1 hLL.2.2.1 hLL.2.2.2
    (by norm_num) (by norm_num)

attribute [irreducible] tmExpSqNext

private noncomputable def tmExpSqStep :
    TM2Spec expSqEnc (sumBitEnc expSqEnc intBitEnc) expSqStepFn :=
  let mS := TM2Spec.snd natEnc (pairBitEnc intBitEnc natEnc)
  let mU := TM2Spec.comp mS (TM2Spec.fst intBitEnc natEnc)
  let mR := TM2Spec.comp mS (TM2Spec.snd intBitEnc natEnc)
  let mC := TM2Spec.comp mR tmIsZero
  let mT := TM2Spec.comp mU (tmInr expSqEnc intBitEnc)
  let mF := TM2Spec.comp tmExpSqNext (tmInl expSqEnc intBitEnc)
  let m := TM2Spec.cond mC mT mF
  m.weaken (fun s => by unfold expSqStepFn; by_cases h : s.2.2 = 0 <;> simp [h])
    m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmExpSqStep_cost (s : ExpSqS) :
    let W := (natEnc s.1).length + (natEnc s.2.1.natAbs).length + (natEnc s.2.2).length + 1
    tmExpSqStep.timeOf s ≤ 4 * 10 ^ 10 * W ^ 2 + 4 * 10 ^ 10 ∧
    tmExpSqStep.spaceOf s ≤ 4 * 10 ^ 5 * W + 4 * 10 ^ 5 := by
  rcases s with ⟨B', ⟨u, rem⟩⟩
  set W := (natEnc B').length + (natEnc u.natAbs).length + (natEnc rem).length + 1
  have hW1 : 1 ≤ W := by omega
  have hWsq : W ≤ W ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left W hW1
  have hsL : (expSqEnc (B', (u, rem))).length ≤ 10 * W + 20 := by
    simp only [expSqEnc, pairBitEnc_length, intBitEnc_length]; omega
  have hsqL : (natEnc (Int.fdiv (u * u) ((2 ^ B' : ℕ) : ℤ)).natAbs).length ≤ 2 * W := by
    have h1 := natEnc_length_intShiftR_le (u * u) B'
    have h2 : (natEnc (u * u).natAbs).length ≤ (natEnc u.natAbs).length + (natEnc u.natAbs).length := by
      rw [Int.natAbs_mul]; exact natEnc_length_mul_le u.natAbs u.natAbs
    omega
  have hr1L : (natEnc (rem - 1)).length ≤ W := le_trans (natEnc_length_sub_le rem 1) (by omega)
  have hNextL : (expSqEnc (B', (Int.fdiv (u * u) ((2 ^ B' : ℕ) : ℤ), rem - 1))).length ≤ 16 * W + 20 := by
    simp only [expSqEnc, pairBitEnc_length, intBitEnc_length]; omega
  dsimp only [tmExpSqStep, TM2Spec.weaken]
  have hS : (TM2Spec.snd natEnc (pairBitEnc intBitEnc natEnc)).timeOf (B', (u, rem)) ≤ 100 * W + 100 ∧
      (TM2Spec.snd natEnc (pairBitEnc intBitEnc natEnc)).spaceOf (B', (u, rem)) ≤ 60 * W + 60 := by
    rw [tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf]; simp only [pairBitEnc_length, intBitEnc_length]; omega
  have hU := comp_ts_big (c₂ := 50) (s₂ := 50) (cT := 3000) (cS := 1500) _ _ _ hS
    ⟨by rw [tm2Spec_fst_timeOf]; simp only [intBitEnc_length]; omega,
     by rw [tm2Spec_fst_spaceOf]; simp only [intBitEnc_length]; omega⟩
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hR := comp_ts_big (c₂ := 50) (s₂ := 50) (cT := 3000) (cS := 1500) _ _ _ hS
    ⟨by rw [tm2Spec_snd_timeOf]; simp only [intBitEnc_length]; omega,
     by rw [tm2Spec_snd_spaceOf]; simp only [intBitEnc_length]; omega⟩
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hC := comp_ts_big (c₂ := 200) (s₂ := 50) (cT := 10 ^ 4) (cS := 3000) _ tmIsZero _ hR
    ⟨le_trans (tmIsZero_cost rem).1 (by omega), le_trans (tmIsZero_cost rem).2 (by omega)⟩
    (by simp only [pairBitEnc_length, intBitEnc_length, boolBitEnc, List.length_singleton]; omega)
    (by simp only [pairBitEnc_length, intBitEnc_length, boolBitEnc, List.length_singleton]; omega)
    (by norm_num) (by norm_num)
  have hT := comp_ts_big (c₂ := 20) (s₂ := 20) (cT := 10 ^ 4) (cS := 3000) _ _ _ hU
    ⟨le_trans (tmInr_timeOf_le expSqEnc intBitEnc u) (by rw [intBitEnc_length]; omega),
     le_trans (tmInr_spaceOf_le expSqEnc intBitEnc u) (by rw [intBitEnc_length]; omega)⟩
    (by simp only [pairBitEnc_length, sumBitEnc_inr_len, intBitEnc_length]; omega)
    (by simp only [pairBitEnc_length, sumBitEnc_inr_len, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hN := tmExpSqNext_cost (B', (u, rem))
  dsimp only at hN
  have hCsq : (TM2Spec.comp _ tmIsZero).timeOf (B', (u, rem)) ≤ 10 ^ 4 * W ^ 2 + 10 ^ 4 ∧
      (TM2Spec.comp _ tmIsZero).spaceOf (B', (u, rem)) ≤ 3000 * W + 3000 :=
    ⟨le_trans hC.1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hWsq) _), hC.2⟩
  have hTsq : (TM2Spec.comp _ (tmInr expSqEnc intBitEnc)).timeOf (B', (u, rem)) ≤ 10 ^ 4 * W ^ 2 + 10 ^ 4 ∧
      (TM2Spec.comp _ (tmInr expSqEnc intBitEnc)).spaceOf (B', (u, rem)) ≤ 3000 * W + 3000 :=
    ⟨le_trans hT.1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hWsq) _), hT.2⟩
  have hF := comp_ts_big (c₂ := 200) (s₂ := 100) (cT := 17 * 10 ^ 9) (cS := 3 * 10 ^ 5)
    tmExpSqNext _ _ hN
    ⟨le_trans (tmInl_timeOf_le expSqEnc intBitEnc _)
        (le_trans (by dsimp only; omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hWsq) _)),
     le_trans (tmInl_spaceOf_le expSqEnc intBitEnc _) (by dsimp only; omega)⟩
    (lin_le_2000 hWsq (le_trans hsL (by omega)) (by dsimp only; omega) (by dsimp only; rw [sumBitEnc_inl_len]; omega)).1
    (lin_le_2000 hWsq (le_trans hsL (by omega)) (by dsimp only; omega) (by dsimp only; rw [sumBitEnc_inl_len]; omega)).2.1
    (by norm_num) (by norm_num)
  have hOutL : (sumBitEnc expSqEnc intBitEnc
      (if decide (rem = 0) = true then Sum.inr u
       else Sum.inl (B', (Int.fdiv (u * u) ((2 ^ B' : ℕ) : ℤ), rem - 1)))).length ≤ 16 * W + 22 := by
    by_cases h : rem = 0 <;> simp only [h, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true,
      sumBitEnc_inr_len, sumBitEnc_inl_len, intBitEnc_length] <;> omega
  have hLL := lin_le_2000 hWsq (a := (expSqEnc (B', (u, rem))).length)
    (b := 0) (c := (sumBitEnc expSqEnc intBitEnc
      (if decide (rem = 0) = true then Sum.inr u
       else Sum.inl (B', (Int.fdiv (u * u) ((2 ^ B' : ℕ) : ℤ), rem - 1)))).length)
    (le_trans hsL (by omega)) (by omega) (by omega)
  exact cond_ts_big (cOut := 4 * 10 ^ 10) (sOut := 4 * 10 ^ 5) _ _ _ (B', (u, rem))
    hCsq hTsq hF
    (by dsimp only; exact le_trans (by dsimp only [expSqEnc]; omega) hLL.2.2.1)
    (by dsimp only; exact le_trans (by dsimp only [expSqEnc]; omega) hLL.2.2.2)
    (by norm_num) (by norm_num)

attribute [irreducible] tmExpSqStep

open Classical in
noncomputable def expSqMaxW (s0 : ExpSqS) : ℕ :=
  if ∀ j ≤ s0.2.2, (expSqLoop s0.1 j s0.2.1).natAbs ≤ 2 ^ (2 * s0.1)
  then 4 * s0.1 + (natEnc s0.2.1.natAbs).length + s0.2.2 + 8
  else 2 ^ s0.2.2 * ((natEnc s0.2.1.natAbs).length + 2) + s0.1 + s0.2.2 + 8

private lemma expSqLoop_succ (B' : ℕ) :
    ∀ (j : ℕ) (u : ℤ),
      expSqLoop B' (j + 1) u = Int.fdiv (expSqLoop B' j u * expSqLoop B' j u) ((2 ^ B' : ℕ) : ℤ)
  | 0, _ => rfl
  | j + 1, _ => expSqLoop_succ B' j _

private lemma expSqLoop_len_le (B' : ℕ) (u0 : ℤ) (j : ℕ) :
    (natEnc (expSqLoop B' j u0).natAbs).length + 1 ≤ 2 ^ j * ((natEnc u0.natAbs).length + 1) := by
  induction j with
  | zero => simp [expSqLoop]
  | succ j ih =>
    rw [expSqLoop_succ]
    have h1 := natEnc_length_intShiftR_le (expSqLoop B' j u0 * expSqLoop B' j u0) B'
    have h2 : (natEnc (expSqLoop B' j u0 * expSqLoop B' j u0).natAbs).length ≤
        (natEnc (expSqLoop B' j u0).natAbs).length + (natEnc (expSqLoop B' j u0).natAbs).length := by
      rw [Int.natAbs_mul]; exact natEnc_length_mul_le _ _
    rw [pow_succ', mul_assoc]; omega

private def expSqInv (s0 s : ExpSqS) : Prop :=
  s.1 = s0.1 ∧
  s.2.2 ≤ s0.2.2 ∧
  s.2.1 = expSqLoop s0.1 (s0.2.2 - s.2.2) s0.2.1 ∧
  expSqLoop s.1 s.2.2 s.2.1 = expSqLoop s0.1 s0.2.2 s0.2.1

private lemma expSqInv_width_le (s0 s : ExpSqS) (h : expSqInv s0 s) :
    (natEnc s.1).length + (natEnc s.2.1.natAbs).length + (natEnc s.2.2).length + 1 ≤ expSqMaxW s0 := by
  rcases h with ⟨h1, hrem, hu, _⟩
  rw [h1, hu]
  have hB'L : (natEnc s0.1).length ≤ s0.1 := natEnc_length_le_self _
  have hrL : (natEnc s.2.2).length ≤ s0.2.2 := le_trans (natEnc_length_le_self _) hrem
  dsimp only [expSqMaxW]
  split_ifs with hcap
  · have huL : (natEnc (expSqLoop s0.1 (s0.2.2 - s.2.2) s0.2.1).natAbs).length ≤ 2 * s0.1 + 1 :=
      le_trans (natEnc_length_mono (hcap _ (Nat.sub_le _ _))) (natEnc_length_two_pow_le _)
    omega
  · have huL := expSqLoop_len_le s0.1 s0.2.1 (s0.2.2 - s.2.2)
    have hpow : 2 ^ (s0.2.2 - s.2.2) ≤ 2 ^ s0.2.2 := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
    have hmul : 2 ^ (s0.2.2 - s.2.2) * ((natEnc s0.2.1.natAbs).length + 1) ≤
        2 ^ s0.2.2 * ((natEnc s0.2.1.natAbs).length + 2) :=
      Nat.mul_le_mul hpow (by omega)
    omega

private lemma expSqLoop_step_time (s0 s : ExpSqS) (h : expSqInv s0 s) :
    2 * tmExpSqStep.timeOf s + 4 * (expSqEnc s).length +
      4 * Sum.elim (fun x' => (expSqEnc x').length) (fun y => (intBitEnc y).length) (expSqStepFn s) + 12 ≤
      10 ^ 11 * (expSqMaxW s0) ^ 2 + 10 ^ 11 := by
  have hw := expSqInv_width_le s0 s h
  have hW1 : 1 ≤ expSqMaxW s0 := by unfold expSqMaxW; split_ifs <;> omega
  have hWsq : expSqMaxW s0 ≤ (expSqMaxW s0) ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ hW1
  have hsL : (expSqEnc s).length ≤ 10 * expSqMaxW s0 + 20 := by
    simp only [expSqEnc, pairBitEnc_length, intBitEnc_length]; omega
  have houtL : Sum.elim (fun x' => (expSqEnc x').length) (fun y => (intBitEnc y).length) (expSqStepFn s) ≤
      16 * expSqMaxW s0 + 22 := by
    dsimp only [expSqStepFn]; split_ifs
    · simp only [Sum.elim_inr, intBitEnc_length]; omega
    · simp only [Sum.elim_inl, expSqEnc, pairBitEnc_length, intBitEnc_length]
      have h1 := natEnc_length_intShiftR_le (s.2.1 * s.2.1) s.1
      have h2 : (natEnc (s.2.1 * s.2.1).natAbs).length ≤ 2 * (natEnc s.2.1.natAbs).length := by
        rw [Int.natAbs_mul]; have := natEnc_length_mul_le s.2.1.natAbs s.2.1.natAbs; omega
      have h3 := natEnc_length_sub_le s.2.2 1; omega
  have hst := le_trans (tmExpSqStep_cost s).1
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw 2)) _)
  have h2st : 2 * tmExpSqStep.timeOf s ≤ 8 * 10 ^ 10 * (expSqMaxW s0) ^ 2 + 8 * 10 ^ 10 := by
    have hmul := Nat.mul_le_mul_left 2 hst
    have heq : 2 * (4 * 10 ^ 10 * (expSqMaxW s0) ^ 2 + 4 * 10 ^ 10) =
        8 * 10 ^ 10 * (expSqMaxW s0) ^ 2 + 8 * 10 ^ 10 := (fun a w => by ring) (10 ^ 10) ((expSqMaxW s0) ^ 2)
    rwa [heq] at hmul
  have hsm : 4 * (expSqEnc s).length +
      4 * Sum.elim (fun x' => (expSqEnc x').length) (fun y => (intBitEnc y).length) (expSqStepFn s) + 12 ≤
      10 ^ 10 * (expSqMaxW s0) ^ 2 + 10 ^ 10 := by
    have h0 : 4 * (expSqEnc s).length +
        4 * Sum.elim (fun x' => (expSqEnc x').length) (fun y => (intBitEnc y).length) (expSqStepFn s) + 12 ≤
        200 * expSqMaxW s0 + 200 := by omega
    exact le_trans h0 (Nat.add_le_add (le_trans (Nat.mul_le_mul_left 200 hWsq)
      (Nat.mul_le_mul_right _ (by norm_num))) (by norm_num))
  have hre : ∀ a b c d : ℕ, a + b + c + d = a + (b + c + d) := fun _ _ _ _ => by ring
  rw [hre]
  refine le_trans (Nat.add_le_add h2st hsm) ?_
  have hfin : 8 * 10 ^ 10 * (expSqMaxW s0) ^ 2 + 8 * 10 ^ 10 + (10 ^ 10 * (expSqMaxW s0) ^ 2 + 10 ^ 10) =
      9 * 10 ^ 10 * (expSqMaxW s0) ^ 2 + 9 * 10 ^ 10 := (fun a w => by ring) (10 ^ 10) ((expSqMaxW s0) ^ 2)
  rw [hfin]; exact Nat.add_le_add (Nat.mul_le_mul_right _ (by norm_num)) (by norm_num)

private lemma expSqLoop_step_space (s0 s : ExpSqS) (h : expSqInv s0 s) :
    max (tmExpSqStep.spaceOf s) (max (expSqEnc s).length
      (Sum.elim (fun x' => (expSqEnc x').length) (fun y => (intBitEnc y).length) (expSqStepFn s))) ≤
      4 * 10 ^ 5 * expSqMaxW s0 + 4 * 10 ^ 5 := by
  have hw := expSqInv_width_le s0 s h
  have hst := le_trans (tmExpSqStep_cost s).2 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hw) _)
  have hsL : (expSqEnc s).length ≤ 10 * expSqMaxW s0 + 20 := by
    simp only [expSqEnc, pairBitEnc_length, intBitEnc_length]; omega
  have houtL : Sum.elim (fun x' => (expSqEnc x').length) (fun y => (intBitEnc y).length) (expSqStepFn s) ≤
      16 * expSqMaxW s0 + 22 := by
    dsimp only [expSqStepFn]; split_ifs
    · simp only [Sum.elim_inr, intBitEnc_length]; omega
    · simp only [Sum.elim_inl, expSqEnc, pairBitEnc_length, intBitEnc_length]
      have h1 := natEnc_length_intShiftR_le (s.2.1 * s.2.1) s.1
      have h2 : (natEnc (s.2.1 * s.2.1).natAbs).length ≤ 2 * (natEnc s.2.1.natAbs).length := by
        rw [Int.natAbs_mul]; have := natEnc_length_mul_le s.2.1.natAbs s.2.1.natAbs; omega
      have h3 := natEnc_length_sub_le s.2.2 1; omega
  exact max_le hst (max_le (by omega) (by omega))

noncomputable def tmExpSqLoop :
    TM2Spec expSqEnc intBitEnc (fun s : ExpSqS => expSqLoop s.1 s.2.2 s.2.1) :=
  tmLoopBounded (fun s : ExpSqS => expSqLoop s.1 s.2.2 s.2.1)
    tmExpSqStep
    (fun s0 => (s0.2.2 + 1) * (10 ^ 11 * (expSqMaxW s0) ^ 2 + 10 ^ 11))
    (fun s0 => 4 * 10 ^ 5 * expSqMaxW s0 + 4 * 10 ^ 5)
    (fun s0 => loopTrace_of_measure_le (expSqInv s0) (fun s => s.2.2)
      (fun _ => expSqLoop s0.1 s0.2.2 s0.2.1)
      (s0.2.2 + 1) (10 ^ 11 * (expSqMaxW s0) ^ 2 + 10 ^ 11)
      (4 * 10 ^ 5 * expSqMaxW s0 + 4 * 10 ^ 5)
      (fun s hs => by
        have ht := expSqLoop_step_time s0 s hs
        have hsp := expSqLoop_step_space s0 s hs
        refine ⟨?_, ?_, ?_⟩
        · cases hf : expSqStepFn s with
          | inl x' => simp only [hf, Sum.elim_inl] at ht; exact ht
          | inr y => simp only [hf, Sum.elim_inr] at ht; exact ht
        · cases hf : expSqStepFn s with
          | inl x' => simp only [hf, Sum.elim_inl] at hsp; exact hsp
          | inr y => simp only [hf, Sum.elim_inr] at hsp; exact hsp
        · rcases hs with ⟨h1, hrem, hu, hinv⟩
          dsimp only [expSqStepFn]
          split_ifs with hr0
          · rw [← hinv, hr0]; rfl
          · obtain ⟨r', hr'⟩ : ∃ r', s.2.2 = r' + 1 := ⟨s.2.2 - 1, by omega⟩
            have hsub : s0.2.2 - (s.2.2 - 1) = (s0.2.2 - s.2.2) + 1 := by omega
            refine ⟨⟨h1, by dsimp only; omega, ?_, ?_⟩, rfl, by dsimp only; omega⟩
            · rw [hsub, expSqLoop_succ, ← hu, h1]
            · rw [← hinv, hr', Nat.add_sub_cancel]; rfl)
      s0 ⟨rfl, le_rfl, by simp [expSqLoop], rfl⟩ (Nat.lt_succ_self _))

lemma tmExpSqLoop_cost (s0 : ExpSqS)
    (hcap : ∀ j ≤ s0.2.2, (expSqLoop s0.1 j s0.2.1).natAbs ≤ 2 ^ (2 * s0.1))
    {W : ℕ} (hW : 4 * s0.1 + (natEnc s0.2.1.natAbs).length + s0.2.2 + 8 ≤ W) :
    tmExpSqLoop.timeOf s0 ≤ 3 * 10 ^ 11 * ((s0.2.2 + 1) * W ^ 2) + 3 * 10 ^ 11 * (s0.2.2 + 1) + 10 ^ 5 * W + 10 ^ 5 ∧
    tmExpSqLoop.spaceOf s0 ≤ 10 ^ 6 * W + 10 ^ 6 := by
  have hmax : expSqMaxW s0 ≤ W := by
    unfold expSqMaxW; rw [ite_eq_left_iff.mpr (fun h => (h hcap).elim)]; exact hW
  have hs0L : (expSqEnc s0).length ≤ 10 * W + 20 := by
    simp only [expSqEnc, pairBitEnc_length, intBitEnc_length]
    have h1 := natEnc_length_le_self s0.1; have h2 := natEnc_length_le_self s0.2.2; omega
  have hOutL : (natEnc (expSqLoop s0.1 s0.2.2 s0.2.1).natAbs).length ≤ 2 * s0.1 + 1 :=
    le_trans (natEnc_length_mono (hcap s0.2.2 le_rfl)) (natEnc_length_two_pow_le _)
  dsimp only [tmExpSqLoop]
  rw [tmLoopBounded_timeOf, tmLoopBounded_spaceOf]
  constructor
  · have hsq : (expSqMaxW s0) ^ 2 ≤ W ^ 2 := Nat.pow_le_pow_left hmax 2
    have hstep : 10 ^ 11 * (expSqMaxW s0) ^ 2 + 10 ^ 11 ≤ 10 ^ 11 * W ^ 2 + 10 ^ 11 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ hsq) _
    have hmul := Nat.mul_le_mul_left (s0.2.2 + 1) hstep
    have hdist : (s0.2.2 + 1) * (10 ^ 11 * W ^ 2 + 10 ^ 11) =
        10 ^ 11 * ((s0.2.2 + 1) * W ^ 2) + 10 ^ 11 * (s0.2.2 + 1) :=
      (fun a c d => by ring) (10 ^ 11) (s0.2.2 + 1) (W ^ 2)
    have hT : (s0.2.2 + 1) * (10 ^ 11 * (expSqMaxW s0) ^ 2 + 10 ^ 11) ≤
        3 * 10 ^ 11 * ((s0.2.2 + 1) * W ^ 2) + 3 * 10 ^ 11 * (s0.2.2 + 1) := by
      rw [hdist] at hmul
      exact le_trans hmul (Nat.add_le_add (Nat.mul_le_mul_right _ (by norm_num))
        (Nat.mul_le_mul_right _ (by norm_num)))
    have hC : 4 * (expSqEnc s0).length +
        4 * (intBitEnc (expSqLoop s0.1 s0.2.2 s0.2.1)).length + 14 ≤ 10 ^ 5 * W + 10 ^ 5 := by
      rw [intBitEnc_length]; omega
    have hL : 4 * (expSqEnc s0).length +
        (s0.2.2 + 1) * (10 ^ 11 * (expSqMaxW s0) ^ 2 + 10 ^ 11) +
        4 * (intBitEnc (expSqLoop s0.1 s0.2.2 s0.2.1)).length + 14 =
        (s0.2.2 + 1) * (10 ^ 11 * (expSqMaxW s0) ^ 2 + 10 ^ 11) +
        (4 * (expSqEnc s0).length + 4 * (intBitEnc (expSqLoop s0.1 s0.2.2 s0.2.1)).length + 14) :=
      (fun a b c d => by ring) (4 * (expSqEnc s0).length)
        ((s0.2.2 + 1) * (10 ^ 11 * (expSqMaxW s0) ^ 2 + 10 ^ 11))
        (4 * (intBitEnc (expSqLoop s0.1 s0.2.2 s0.2.1)).length) 14
    have hR : 3 * 10 ^ 11 * ((s0.2.2 + 1) * W ^ 2) + 3 * 10 ^ 11 * (s0.2.2 + 1) + 10 ^ 5 * W + 10 ^ 5 =
        (3 * 10 ^ 11 * ((s0.2.2 + 1) * W ^ 2) + 3 * 10 ^ 11 * (s0.2.2 + 1)) + (10 ^ 5 * W + 10 ^ 5) :=
      (fun a b c d => by ring) (3 * 10 ^ 11 * ((s0.2.2 + 1) * W ^ 2))
        (3 * 10 ^ 11 * (s0.2.2 + 1)) (10 ^ 5 * W) (10 ^ 5)
    rw [hL, hR]; exact Nat.add_le_add hT hC
  · rw [intBitEnc_length]
    have h1 : max (4 * 10 ^ 5 * expSqMaxW s0 + 4 * 10 ^ 5)
        (max (expSqEnc s0).length ((natEnc (expSqLoop s0.1 s0.2.2 s0.2.1).natAbs).length + 1)) ≤
        4 * 10 ^ 5 * W + 4 * 10 ^ 5 :=
      max_le (Nat.add_le_add_right (Nat.mul_le_mul_left _ hmax) _) (max_le (by omega) (by omega))
    have h2 : 1 + (expSqEnc s0).length + ((natEnc (expSqLoop s0.1 s0.2.2 s0.2.1).natAbs).length + 1) ≤
        10 ^ 5 * W + 10 ^ 5 := by omega
    have hL : ∀ a b c d : ℕ, a + b + c + d = a + (b + c + d) := fun _ _ _ _ => by ring
    rw [hL]
    have h3 : 4 * 10 ^ 5 * W + 4 * 10 ^ 5 + (10 ^ 5 * W + 10 ^ 5) = 5 * 10 ^ 5 * W + 5 * 10 ^ 5 :=
      (fun a w => by ring) (10 ^ 5) W
    exact le_trans (Nat.add_le_add h1 h2) (by rw [h3]; exact Nat.add_le_add (Nat.mul_le_mul_right W (by norm_num)) (by norm_num))

attribute [irreducible] tmExpSqLoop

end PrimeDirichletTM2.TM2.ArithSubroutines.Transcendentals
