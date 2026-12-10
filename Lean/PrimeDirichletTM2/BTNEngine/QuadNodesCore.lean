import PrimeDirichletTM2.BTNEngine.QuadComplexCore

/-!
# Shared Quadrature Node Evaluators & Bitwise Exponential Weight Loop

Shared certified fixed-point evaluators and `[irreducible]` padded `PTM2` machines used by both
`QuadPhaseEvalTM2` and `QuadLogEvalTM2`:
1. **`twoPowNegFixed`**, **`cauchyAngleFixed`**, **`laplaceEtaFixed`**, **`laplaceTauFixed`**,
   **`laplaceNodeFixed`** with explicit error bounds (`16 ≤ P₁`) and padded `PTM2` realizations.
2. **Rotated exponent builders** `negRotExpArgFixed` (`-t e^{-iφ} (1/2 + e^{iφ})`) and
   `posRotExpArgFixed` (`t e^{-iφ}`) with error and `expM` bounds.
3. **Shared bitwise weight loop** `bitExpWeightsList` (generating `M` rounded `IntPair` weights
   satisfying the exact `5/8` coordinate rounding bound of `matrixChain_driver_tm2`) and its
   `[irreducible]` padded `PTM2.loop` realization `tmBitExpWeightsListPad`.
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines
open PrimeDirichletTM2.TM2.ArithSubroutines
open PrimeDirichletTM2.TM2.ArithSubroutines.Transcendentals
open PrimeDirichletTM2.QuadratureMath

namespace PrimeDirichletTM2.TM2.BTNEngine

set_option Elab.async false

/-! ## Section 1: Elementary Fixed-Point Node Evaluators -/

/-- Fixed-point approximation to `2^(-s)` at scale `2^B`. -/
def twoPowNegFixed (s B : ℕ) : ℤ :=
  if s ≤ B then ((2 ^ (B - s) : ℕ) : ℤ) else 0

lemma twoPowNegFixed_err (s B : ℕ) :
    |(twoPowNegFixed s B : ℝ) / (2 : ℝ) ^ B - (2 : ℝ) ^ (-(s : ℤ))| ≤ 1 / (2 : ℝ) ^ B := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  unfold twoPowNegFixed
  split_ifs with h
  · have hEq : (((2 ^ (B - s) : ℕ) : ℤ) : ℝ) / (2 : ℝ) ^ B = (2 : ℝ) ^ (-(s : ℤ)) := by
      push_cast
      rw [zpow_neg, zpow_natCast, div_eq_iff (ne_of_gt h2pos), inv_mul_eq_div,
        eq_div_iff (by positivity : (2 : ℝ) ^ s ≠ 0), ← pow_add, Nat.sub_add_cancel h]
    rw [hEq, sub_self, abs_zero]; positivity
  · simp only [Int.cast_zero, zero_div, zero_sub, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(s : ℤ)))]
    rw [zpow_neg, zpow_natCast, one_div]
    exact inv_anti₀ h2pos (pow_le_pow_right₀ (by norm_num) (by omega))

def twoPowNegFixedPad (s B : ℕ) (pad : List Bool) : ℤ :=
  if decide (s ≤ B) then ((if decide (B - s ≤ pad.length) then 2 ^ (B - s) else 0 : ℕ) : ℤ) else 0

lemma twoPowNegFixedPad_eq {s B : ℕ} {pad : List Bool} (h : B ≤ pad.length) :
    twoPowNegFixedPad s B pad = twoPowNegFixed s B := by
  unfold twoPowNegFixedPad twoPowNegFixed
  by_cases hs : s ≤ B
  · have hsub : B - s ≤ pad.length := by omega
    simp [hs, hsub]
  · simp [hs]

private noncomputable def ptmTwoPowNegFixedPadRaw :
    PTM2 (pairBitEnc nat2Enc boolListBitEnc) intBitEnc (fun p => twoPowNegFixedPad p.1.1 p.1.2 p.2) :=
  let pe := pairBitEnc nat2Enc boolListBitEnc
  let mIn := PTM2.fst nat2Enc boolListBitEnc
  let mPad := PTM2.snd nat2Enc boolListBitEnc
  let mS := mIn.comp (PTM2.fst natEnc natEnc)
  let mB := mIn.comp (PTM2.snd natEnc natEnc)
  let mDiff := (mB.pair mS).comp PTM2.natSub
  let mPow := ((mDiff.pair mPad).comp ptmTwoPowPad).comp PTM2.natToInt
  (((mS.pair mB).comp PTM2.natLe).cond mPow (PTM2.const pe intBitEnc 0)).weaken (fun _ => rfl)

noncomputable def tmTwoPowNegFixedPad := ptmTwoPowNegFixedPadRaw.spec
lemma polyTM2_twoPowNegFixedPad : PolyTM2 tmTwoPowNegFixedPad := ptmTwoPowNegFixedPadRaw.poly
attribute [irreducible] tmTwoPowNegFixedPad
noncomputable def ptmTwoPowNegFixedPad :
    PTM2 (pairBitEnc nat2Enc boolListBitEnc) intBitEnc (fun p => twoPowNegFixedPad p.1.1 p.1.2 p.2) :=
  ⟨tmTwoPowNegFixedPad, polyTM2_twoPowNegFixedPad⟩

/-- Fixed-point Cauchy angle `θ_n = 2 π n / (24 P₁) = π n / (12 P₁)` at scale `2^B`. -/
def cauchyAngleFixed (P₁ n B : ℕ) : ℤ :=
  Int.fdiv (piFixed (B + 2) * (n : ℤ)) ((48 * P₁ : ℕ) : ℤ)

lemma cauchyAngleFixed_err {P₁ n : ℕ} (hP : 1 ≤ P₁) (hn : n < cauchyL1 P₁) (B : ℕ) :
    |(cauchyAngleFixed P₁ n B : ℝ) / (2 : ℝ) ^ B - cauchyAngle P₁ n| ≤ 2 / (2 : ℝ) ^ B := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have h48pos : 0 < 48 * P₁ := by omega
  have h48R : (0 : ℝ) < (48 * P₁ : ℕ) := by exact_mod_cast h48pos
  have hPpos : (0 : ℝ) < (P₁ : ℝ) := by exact_mod_cast hP
  have hf := abs_intFdiv_sub_div_le_one (piFixed (B + 2) * (n : ℤ)) h48pos
  have hpi := piFixed_spec (B + 2)
  rw [zpow_neg, zpow_natCast, pow_add, show (2 : ℝ) ^ 2 = 4 by norm_num] at hpi
  have hdiv1 : |(cauchyAngleFixed P₁ n B : ℝ) / (2 : ℝ) ^ B -
      ((piFixed (B + 2) : ℝ) / ((2 : ℝ) ^ B * 4)) * ((n : ℝ) / (12 * (P₁ : ℝ)))| ≤ 1 / (2 : ℝ) ^ B := by
    have heq : (cauchyAngleFixed P₁ n B : ℝ) / (2 : ℝ) ^ B -
        ((piFixed (B + 2) : ℝ) / ((2 : ℝ) ^ B * 4)) * ((n : ℝ) / (12 * (P₁ : ℝ))) =
        ((cauchyAngleFixed P₁ n B : ℝ) - ((piFixed (B + 2) * (n : ℤ) : ℤ) : ℝ) / ((48 * P₁ : ℕ) : ℝ)) /
          (2 : ℝ) ^ B := by
      push_cast; field_simp [ne_of_gt h2pos, ne_of_gt hPpos]; ring
    rw [heq, abs_div, abs_of_pos h2pos]
    exact div_le_div_of_nonneg_right (by simpa only [cauchyAngleFixed] using hf) (le_of_lt h2pos)
  have hcauchy_eq : cauchyAngle P₁ n = Real.pi * ((n : ℝ) / (12 * (P₁ : ℝ))) := by
    unfold cauchyAngle cauchyL1; push_cast; field_simp [ne_of_gt hPpos]; ring
  have hn_le : (n : ℝ) / (12 * (P₁ : ℝ)) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hnat : n ≤ 24 * P₁ := by unfold cauchyL1 at hn; omega
    have hr : (n : ℝ) ≤ 24 * (P₁ : ℝ) := by exact_mod_cast hnat
    linarith
  have hdiv2 : |((piFixed (B + 2) : ℝ) / ((2 : ℝ) ^ B * 4)) * ((n : ℝ) / (12 * (P₁ : ℝ))) -
      cauchyAngle P₁ n| ≤ 1 / (2 : ℝ) ^ B := by
    rw [hcauchy_eq, ← sub_mul, abs_mul, abs_of_nonneg (show 0 ≤ (n : ℝ) / (12 * (P₁ : ℝ)) by positivity)]
    calc |(piFixed (B + 2) : ℝ) / ((2 : ℝ) ^ B * 4) - Real.pi| * ((n : ℝ) / (12 * (P₁ : ℝ)))
        ≤ ((2 : ℝ) ^ B * 4)⁻¹ * 2 := mul_le_mul hpi hn_le (by positivity) (by positivity)
      _ ≤ 1 / (2 : ℝ) ^ B := by rw [mul_inv, one_div]; linarith [inv_pos.mpr h2pos]
  have htri := abs_sub_le ((cauchyAngleFixed P₁ n B : ℝ) / (2 : ℝ) ^ B)
    (((piFixed (B + 2) : ℝ) / ((2 : ℝ) ^ B * 4)) * ((n : ℝ) / (12 * (P₁ : ℝ)))) (cauchyAngle P₁ n)
  have h2sum : (1 : ℝ) / (2 : ℝ) ^ B + 1 / (2 : ℝ) ^ B = 2 / (2 : ℝ) ^ B := by ring
  linarith

def cauchyAngleFixedPad (P₁ n B : ℕ) (pad : List Bool) : ℤ :=
  let piVal := if decide (B + 2 ≤ pad.length) then piFixed (B + 2) else 0
  Int.fdiv (piVal * (n : ℤ)) ((48 * P₁ : ℕ) : ℤ)

lemma cauchyAngleFixedPad_eq {P₁ n B : ℕ} {pad : List Bool} (h : B + 2 ≤ pad.length) :
    cauchyAngleFixedPad P₁ n B pad = cauchyAngleFixed P₁ n B := by
  unfold cauchyAngleFixedPad cauchyAngleFixed; simp [h]

private noncomputable def ptmCauchyAngleFixedPadRaw :
    PTM2 (pairBitEnc nat3Enc boolListBitEnc) intBitEnc
      (fun p => cauchyAngleFixedPad p.1.1 p.1.2.1 p.1.2.2 p.2) :=
  let pe := pairBitEnc nat3Enc boolListBitEnc
  let mIn := PTM2.fst nat3Enc boolListBitEnc
  let mPad := PTM2.snd nat3Enc boolListBitEnc
  let mP := mIn.comp (PTM2.fst natEnc nat2Enc)
  let mN := (mIn.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let mB := (mIn.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let mPi := (((mB.comp (PTM2.addConst 2)).pair mPad).comp ptmPiFixedPad)
  let mNum := (mPi.pair (mN.comp PTM2.natToInt)).comp PTM2.intMul
  let mDen := (((PTM2.const pe natEnc 48).pair mP).comp PTM2.natMul).comp PTM2.natToInt
  ((mNum.pair mDen).comp PTM2.intDivFloor).weaken (fun _ => rfl)

noncomputable def tmCauchyAngleFixedPad := ptmCauchyAngleFixedPadRaw.spec
lemma polyTM2_cauchyAngleFixedPad : PolyTM2 tmCauchyAngleFixedPad := ptmCauchyAngleFixedPadRaw.poly
attribute [irreducible] tmCauchyAngleFixedPad
noncomputable def ptmCauchyAngleFixedPad :
    PTM2 (pairBitEnc nat3Enc boolListBitEnc) intBitEnc
      (fun p => cauchyAngleFixedPad p.1.1 p.1.2.1 p.1.2.2 p.2) :=
  ⟨tmCauchyAngleFixedPad, polyTM2_cauchyAngleFixedPad⟩

/-- Fixed-point Laplace step `η(P₁) = (3 P₁ + log(6 P₁)) / (4 P₁²)` at scale `2^B`. -/
def laplaceEtaFixed (P₁ B : ℕ) : ℤ :=
  let num : ℤ := ((3 * P₁ : ℕ) : ℤ) * ((2 ^ B : ℕ) : ℤ) + logSmallFixed (6 * P₁) B
  Int.fdiv num ((laplaceL0 P₁ : ℕ) : ℤ)

lemma laplaceEtaFixed_err {P₁ : ℕ} (hP : 16 ≤ P₁) (B : ℕ) :
    |(laplaceEtaFixed P₁ B : ℝ) / (2 : ℝ) ^ B - laplaceEta P₁| ≤ 2 / (2 : ℝ) ^ B := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have hL0pos : 0 < laplaceL0 P₁ := by unfold laplaceL0; positivity
  have hL0ge1 : (1 : ℝ) ≤ (laplaceL0 P₁ : ℝ) := by exact_mod_cast hL0pos
  set num : ℤ := ((3 * P₁ : ℕ) : ℤ) * ((2 ^ B : ℕ) : ℤ) + logSmallFixed (6 * P₁) B
  have hf := abs_intFdiv_sub_div_le_one num hL0pos
  have hlog := logSmallFixed_spec (m := 6 * P₁) (by omega) B
  rw [zpow_neg, zpow_natCast, ← one_div] at hlog
  have hdiv1 : |(laplaceEtaFixed P₁ B : ℝ) / (2 : ℝ) ^ B - (num : ℝ) / ((laplaceL0 P₁ : ℝ) * (2 : ℝ) ^ B)| ≤
      1 / (2 : ℝ) ^ B := by
    have heq : (laplaceEtaFixed P₁ B : ℝ) / (2 : ℝ) ^ B - (num : ℝ) / ((laplaceL0 P₁ : ℝ) * (2 : ℝ) ^ B) =
        ((Int.fdiv num ((laplaceL0 P₁ : ℕ) : ℤ) : ℝ) - (num : ℝ) / ((laplaceL0 P₁ : ℕ) : ℝ)) / (2 : ℝ) ^ B := by
      unfold laplaceEtaFixed; dsimp only [num]; field_simp [ne_of_gt h2pos]
    rw [heq, abs_div, abs_of_pos h2pos]
    exact div_le_div_of_nonneg_right hf (le_of_lt h2pos)
  have hdiv2 : |(num : ℝ) / ((laplaceL0 P₁ : ℝ) * (2 : ℝ) ^ B) - laplaceEta P₁| ≤ 1 / (2 : ℝ) ^ B := by
    have heq : (num : ℝ) / ((laplaceL0 P₁ : ℝ) * (2 : ℝ) ^ B) - laplaceEta P₁ =
        ((logSmallFixed (6 * P₁) B : ℝ) / (2 : ℝ) ^ B - Real.log ((6 * P₁ : ℕ) : ℝ)) / (laplaceL0 P₁ : ℝ) := by
      dsimp only [num]; unfold laplaceEta; push_cast
      field_simp [ne_of_gt h2pos, ne_of_gt (by positivity : (0 : ℝ) < (laplaceL0 P₁ : ℝ))]; ring
    rw [heq, abs_div, abs_of_pos (show (0 : ℝ) < (laplaceL0 P₁ : ℝ) by positivity)]
    exact le_trans (div_le_self (abs_nonneg _) hL0ge1) hlog
  have htri := abs_sub_le ((laplaceEtaFixed P₁ B : ℝ) / (2 : ℝ) ^ B)
    ((num : ℝ) / ((laplaceL0 P₁ : ℝ) * (2 : ℝ) ^ B)) (laplaceEta P₁)
  have h2sum : (1 : ℝ) / (2 : ℝ) ^ B + 1 / (2 : ℝ) ^ B = 2 / (2 : ℝ) ^ B := by ring
  linarith

def laplaceEtaFixedPad (P₁ B : ℕ) (pad : List Bool) : ℤ :=
  let t2 : ℤ := ((if decide (B ≤ pad.length) then 2 ^ B else 0 : ℕ) : ℤ)
  let lg : ℤ := if decide (B ≤ pad.length) then logSmallFixed (6 * P₁) B else 0
  let num : ℤ := ((3 * P₁ : ℕ) : ℤ) * t2 + lg
  Int.fdiv num ((laplaceL0 P₁ : ℕ) : ℤ)

lemma laplaceEtaFixedPad_eq {P₁ B : ℕ} {pad : List Bool} (h : B ≤ pad.length) :
    laplaceEtaFixedPad P₁ B pad = laplaceEtaFixed P₁ B := by
  unfold laplaceEtaFixedPad laplaceEtaFixed; simp [h]

private noncomputable def ptmLaplaceL0' : PTM2 natEnc natEnc laplaceL0 :=
  ((((PTM2.const natEnc natEnc 4).pair ((PTM2.id natEnc).pair (PTM2.id natEnc) |>.comp PTM2.natMul)).comp
    PTM2.natMul)).weaken (fun P => by dsimp only [id]; unfold laplaceL0; ring)

private noncomputable def ptmLaplaceEtaFixedPadRaw :
    PTM2 (pairBitEnc nat2Enc boolListBitEnc) intBitEnc (fun p => laplaceEtaFixedPad p.1.1 p.1.2 p.2) :=
  let pe := pairBitEnc nat2Enc boolListBitEnc
  let mIn := PTM2.fst nat2Enc boolListBitEnc
  let mPad := PTM2.snd nat2Enc boolListBitEnc
  let mP := mIn.comp (PTM2.fst natEnc natEnc)
  let mB := mIn.comp (PTM2.snd natEnc natEnc)
  let m3P := (((PTM2.const pe natEnc 3).pair mP).comp PTM2.natMul).comp PTM2.natToInt
  let m6P := ((PTM2.const pe natEnc 6).pair mP).comp PTM2.natMul
  let mT2 := ((mB.pair mPad).comp ptmTwoPowPad).comp PTM2.natToInt
  let mLg := ((m6P.pair mB).pair mPad).comp ptmLogSmallFixedPad
  let mNum := (((m3P.pair mT2).comp PTM2.intMul).pair mLg).comp PTM2.intAdd
  let mDen := (mP.comp ptmLaplaceL0').comp PTM2.natToInt
  ((mNum.pair mDen).comp PTM2.intDivFloor).weaken (fun _ => rfl)

noncomputable def tmLaplaceEtaFixedPad := ptmLaplaceEtaFixedPadRaw.spec
lemma polyTM2_laplaceEtaFixedPad : PolyTM2 tmLaplaceEtaFixedPad := ptmLaplaceEtaFixedPadRaw.poly
attribute [irreducible] tmLaplaceEtaFixedPad
noncomputable def ptmLaplaceEtaFixedPad :
    PTM2 (pairBitEnc nat2Enc boolListBitEnc) intBitEnc (fun p => laplaceEtaFixedPad p.1.1 p.1.2 p.2) :=
  ⟨tmLaplaceEtaFixedPad, polyTM2_laplaceEtaFixedPad⟩

/-- Fixed-point Laplace mesh point `τ_ν = -3 P₁ + ν (3 P₁ + log(6 P₁)) / L₀` at scale `2^B`
(multiplying by `ν` before dividing by `L₀` avoids precision amplification). -/
def laplaceTauFixed (P₁ ν B : ℕ) : ℤ :=
  let base : ℤ := ((3 * P₁ : ℕ) : ℤ) * ((2 ^ B : ℕ) : ℤ)
  let num : ℤ := (ν : ℤ) * (base + logSmallFixed (6 * P₁) B)
  (-base) + Int.fdiv num ((laplaceL0 P₁ : ℕ) : ℤ)

lemma laplaceTauFixed_err {P₁ ν : ℕ} (hP : 16 ≤ P₁) (hν : ν < laplaceL0 P₁) (B : ℕ) :
    |(laplaceTauFixed P₁ ν B : ℝ) / (2 : ℝ) ^ B - laplaceTau P₁ ν| ≤ 2 / (2 : ℝ) ^ B := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have hL0pos : 0 < laplaceL0 P₁ := by unfold laplaceL0; positivity
  have hL0R : (0 : ℝ) < (laplaceL0 P₁ : ℝ) := by exact_mod_cast hL0pos
  set base : ℤ := ((3 * P₁ : ℕ) : ℤ) * ((2 ^ B : ℕ) : ℤ)
  set num : ℤ := (ν : ℤ) * (base + logSmallFixed (6 * P₁) B)
  have hf := abs_intFdiv_sub_div_le_one num hL0pos
  have hlog := logSmallFixed_spec (m := 6 * P₁) (by omega) B
  rw [zpow_neg, zpow_natCast, ← one_div] at hlog
  have hν_le : (ν : ℝ) / (laplaceL0 P₁ : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast le_of_lt hν) (le_of_lt hL0R)
  have hsplit : (laplaceTauFixed P₁ ν B : ℝ) / (2 : ℝ) ^ B - laplaceTau P₁ ν =
      ((Int.fdiv num ((laplaceL0 P₁ : ℕ) : ℤ) : ℝ) - (num : ℝ) / ((laplaceL0 P₁ : ℕ) : ℝ)) / (2 : ℝ) ^ B +
      ((ν : ℝ) / (laplaceL0 P₁ : ℝ)) *
        ((logSmallFixed (6 * P₁) B : ℝ) / (2 : ℝ) ^ B - Real.log ((6 * P₁ : ℕ) : ℝ)) := by
    unfold laplaceTauFixed laplaceTau laplaceEta
    dsimp only [num, base]; push_cast
    field_simp [ne_of_gt h2pos, ne_of_gt hL0R]; ring
  rw [hsplit]
  have h1 : |((Int.fdiv num ((laplaceL0 P₁ : ℕ) : ℤ) : ℝ) - (num : ℝ) / ((laplaceL0 P₁ : ℕ) : ℝ)) /
      (2 : ℝ) ^ B| ≤ 1 / (2 : ℝ) ^ B := by
    rw [abs_div, abs_of_pos h2pos]; exact div_le_div_of_nonneg_right hf (le_of_lt h2pos)
  have h2 : |((ν : ℝ) / (laplaceL0 P₁ : ℝ)) *
      ((logSmallFixed (6 * P₁) B : ℝ) / (2 : ℝ) ^ B - Real.log ((6 * P₁ : ℕ) : ℝ))| ≤ 1 / (2 : ℝ) ^ B := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc ((ν : ℝ) / (laplaceL0 P₁ : ℝ)) *
          |(logSmallFixed (6 * P₁) B : ℝ) / (2 : ℝ) ^ B - Real.log ((6 * P₁ : ℕ) : ℝ)|
        ≤ 1 * (1 / (2 : ℝ) ^ B) := mul_le_mul hν_le hlog (abs_nonneg _) zero_le_one
      _ = 1 / (2 : ℝ) ^ B := one_mul _
  have htri := abs_add_le
    (((Int.fdiv num ((laplaceL0 P₁ : ℕ) : ℤ) : ℝ) - (num : ℝ) / ((laplaceL0 P₁ : ℕ) : ℝ)) / (2 : ℝ) ^ B)
    (((ν : ℝ) / (laplaceL0 P₁ : ℝ)) *
      ((logSmallFixed (6 * P₁) B : ℝ) / (2 : ℝ) ^ B - Real.log ((6 * P₁ : ℕ) : ℝ)))
  have h2sum : (1 : ℝ) / (2 : ℝ) ^ B + 1 / (2 : ℝ) ^ B = 2 / (2 : ℝ) ^ B := by ring
  linarith

lemma expM_laplaceTauFixed_le {P₁ ν : ℕ} (hP : 16 ≤ P₁) (hν : ν < laplaceL0 P₁) (B : ℕ) :
    expM (laplaceTauFixed P₁ ν B) B ≤ 3 * P₁ + 3 := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have herr := laplaceTauFixed_err hP hν B
  have htau_lo : -(3 * (P₁ : ℝ)) ≤ laplaceTau P₁ ν := by
    unfold laplaceTau
    have hη := le_of_lt (laplaceEta_pos hP)
    nlinarith [Nat.cast_nonneg (α := ℝ) ν]
  have htau_hi : laplaceTau P₁ ν ≤ (P₁ : ℝ) := by
    have hlt : laplaceTau P₁ ν < Real.log (6 * (P₁ : ℝ)) := by
      have h1 := laplaceNode_lt hP hν
      unfold laplaceNode at h1
      rw [← Real.exp_log (by positivity : (0 : ℝ) < 6 * (P₁ : ℝ))] at h1
      exact Real.exp_lt_exp.mp h1
    linarith [log_six_mul_le hP]
  have htau_abs : |laplaceTau P₁ ν| ≤ 3 * (P₁ : ℝ) := abs_le.mpr ⟨htau_lo, by linarith⟩
  have h2le : 2 / (2 : ℝ) ^ B ≤ 2 :=
    div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  have habs_div : |(laplaceTauFixed P₁ ν B : ℝ) / (2 : ℝ) ^ B| ≤ 3 * (P₁ : ℝ) + 2 := by
    have htri := abs_sub_abs_le_abs_sub ((laplaceTauFixed P₁ ν B : ℝ) / (2 : ℝ) ^ B) (laplaceTau P₁ ν)
    linarith
  rw [abs_div, abs_of_pos h2pos, div_le_iff₀ h2pos] at habs_div
  have hnat_le : (laplaceTauFixed P₁ ν B).natAbs ≤ (3 * P₁ + 2) * 2 ^ B := by
    have hcast : ((laplaceTauFixed P₁ ν B).natAbs : ℝ) = |(laplaceTauFixed P₁ ν B : ℝ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
    rw [← hcast] at habs_div
    exact_mod_cast habs_div
  unfold expM
  have hdiv : (laplaceTauFixed P₁ ν B).natAbs / 2 ^ B ≤ 3 * P₁ + 2 :=
    Nat.div_le_of_le_mul (by simpa [mul_comm] using hnat_le)
  omega

def laplaceTauFixedPad (P₁ ν B : ℕ) (pad : List Bool) : ℤ :=
  let t2 : ℤ := ((if decide (B ≤ pad.length) then 2 ^ B else 0 : ℕ) : ℤ)
  let lg : ℤ := if decide (B ≤ pad.length) then logSmallFixed (6 * P₁) B else 0
  let base : ℤ := ((3 * P₁ : ℕ) : ℤ) * t2
  let num : ℤ := (ν : ℤ) * (base + lg)
  (-base) + Int.fdiv num ((laplaceL0 P₁ : ℕ) : ℤ)

lemma laplaceTauFixedPad_eq {P₁ ν B : ℕ} {pad : List Bool} (h : B ≤ pad.length) :
    laplaceTauFixedPad P₁ ν B pad = laplaceTauFixed P₁ ν B := by
  unfold laplaceTauFixedPad laplaceTauFixed; simp [h]

private noncomputable def ptmLaplaceTauFixedPadRaw :
    PTM2 (pairBitEnc nat3Enc boolListBitEnc) intBitEnc
      (fun p => laplaceTauFixedPad p.1.1 p.1.2.1 p.1.2.2 p.2) :=
  let pe := pairBitEnc nat3Enc boolListBitEnc
  let mIn := PTM2.fst nat3Enc boolListBitEnc
  let mPad := PTM2.snd nat3Enc boolListBitEnc
  let mP := mIn.comp (PTM2.fst natEnc nat2Enc)
  let mNu := (mIn.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let mB := (mIn.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let m3P := (((PTM2.const pe natEnc 3).pair mP).comp PTM2.natMul).comp PTM2.natToInt
  let m6P := ((PTM2.const pe natEnc 6).pair mP).comp PTM2.natMul
  let mT2 := ((mB.pair mPad).comp ptmTwoPowPad).comp PTM2.natToInt
  let mLg := ((m6P.pair mB).pair mPad).comp ptmLogSmallFixedPad
  let mBase := (m3P.pair mT2).comp PTM2.intMul
  let mNum := ((mNu.comp PTM2.natToInt).pair ((mBase.pair mLg).comp PTM2.intAdd)).comp PTM2.intMul
  let mDen := (mP.comp ptmLaplaceL0').comp PTM2.natToInt
  (((mBase.comp PTM2.intNeg).pair ((mNum.pair mDen).comp PTM2.intDivFloor)).comp PTM2.intAdd).weaken (fun _ => rfl)

noncomputable def tmLaplaceTauFixedPad := ptmLaplaceTauFixedPadRaw.spec
lemma polyTM2_laplaceTauFixedPad : PolyTM2 tmLaplaceTauFixedPad := ptmLaplaceTauFixedPadRaw.poly
attribute [irreducible] tmLaplaceTauFixedPad
noncomputable def ptmLaplaceTauFixedPad :
    PTM2 (pairBitEnc nat3Enc boolListBitEnc) intBitEnc
      (fun p => laplaceTauFixedPad p.1.1 p.1.2.1 p.1.2.2 p.2) :=
  ⟨tmLaplaceTauFixedPad, polyTM2_laplaceTauFixedPad⟩

/-- Fixed-point Laplace node `t_ν = exp(τ_ν)` at scale `2^B`. -/
def laplaceNodeFixed (P₁ ν B : ℕ) : ℤ :=
  expFixed (laplaceTauFixed P₁ ν B) B

lemma laplaceNodeFixed_err {P₁ ν B : ℕ} (hP : 16 ≤ P₁) (hν : ν < laplaceL0 P₁) (hB : 2 ≤ B) :
    |(laplaceNodeFixed P₁ ν B : ℝ) / (2 : ℝ) ^ B - laplaceNode P₁ ν| ≤
      (24 * (P₁ : ℝ) + 1) / (2 : ℝ) ^ B := by
  set τh : ℝ := (laplaceTauFixed P₁ ν B : ℝ) / (2 : ℝ) ^ B
  set τ : ℝ := laplaceTau P₁ ν
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have h2ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ B := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ B := pow_le_pow_right₀ (by norm_num) hB
  have htau_err : |τh - τ| ≤ 2 / (2 : ℝ) ^ B := laplaceTauFixed_err hP hν B
  have htau_half : |τh - τ| ≤ 1 / 2 := by
    have : 2 / (2 : ℝ) ^ B ≤ 2 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2ge4
    linarith
  have hmax_le : max τh τ ≤ Real.log (6 * (P₁ : ℝ)) + 1 / 2 := by
    have hlt : τ < Real.log (6 * (P₁ : ℝ)) := by
      have h1 := laplaceNode_lt hP hν
      unfold laplaceNode at h1
      rw [← Real.exp_log (by positivity : (0 : ℝ) < 6 * (P₁ : ℝ))] at h1
      exact Real.exp_lt_exp.mp h1
    have hτh : τh ≤ τ + 1 / 2 := by linarith [(abs_le.mp htau_half).2]
    exact max_le (by linarith) (by linarith)
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ 4 := by
      rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hexp_max : Real.exp (max τh τ) ≤ 12 * (P₁ : ℝ) := by
    calc Real.exp (max τh τ) ≤ Real.exp (Real.log (6 * (P₁ : ℝ)) + 1 / 2) := Real.exp_le_exp.mpr hmax_le
      _ = 6 * (P₁ : ℝ) * Real.exp (1 / 2) := by rw [Real.exp_add, Real.exp_log (by positivity)]
      _ ≤ 6 * (P₁ : ℝ) * 2 := mul_le_mul_of_nonneg_left hexp_half (by positivity)
      _ = 12 * (P₁ : ℝ) := by ring
  have hlip : |Real.exp τh - Real.exp τ| ≤ 24 * (P₁ : ℝ) / (2 : ℝ) ^ B := by
    have hc := norm_cexp_sub_cexp_le (τh : ℂ) (τ : ℂ)
    simp only [Complex.ofReal_re, ← Complex.ofReal_exp, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs] at hc
    calc |Real.exp τh - Real.exp τ|
        ≤ Real.exp (max τh τ) * |τh - τ| := hc
      _ ≤ (12 * (P₁ : ℝ)) * (2 / (2 : ℝ) ^ B) := mul_le_mul hexp_max htau_err (abs_nonneg _) (by positivity)
      _ = 24 * (P₁ : ℝ) / (2 : ℝ) ^ B := by ring
  have hexp_sp : |(laplaceNodeFixed P₁ ν B : ℝ) / (2 : ℝ) ^ B - Real.exp τh| ≤ 1 / (2 : ℝ) ^ B := by
    have := expFixed_spec (laplaceTauFixed P₁ ν B) B
    rwa [zpow_neg, zpow_natCast, ← one_div] at this
  unfold laplaceNode
  have htri := abs_sub_le ((laplaceNodeFixed P₁ ν B : ℝ) / (2 : ℝ) ^ B) (Real.exp τh) (Real.exp τ)
  have hsum : 1 / (2 : ℝ) ^ B + 24 * (P₁ : ℝ) / (2 : ℝ) ^ B = (24 * (P₁ : ℝ) + 1) / (2 : ℝ) ^ B := by ring
  linarith

def laplaceNodeFixedPad (P₁ ν B : ℕ) (pad : List Bool) : ℤ :=
  expFixedPad (laplaceTauFixedPad P₁ ν B pad) B pad

lemma laplaceNodeFixedPad_eq {P₁ ν B : ℕ} {pad : List Bool}
    (hP : 16 ≤ P₁) (hν : ν < laplaceL0 P₁) (hpad : B + (3 * P₁ + 3) ≤ pad.length) :
    laplaceNodeFixedPad P₁ ν B pad = laplaceNodeFixed P₁ ν B := by
  unfold laplaceNodeFixedPad laplaceNodeFixed expFixedPad
  rw [laplaceTauFixedPad_eq (by omega)]
  have hexp := expM_laplaceTauFixed_le hP hν B
  have hcond : B + expM (laplaceTauFixed P₁ ν B) B ≤ pad.length := by omega
  simp [hcond]

private noncomputable def ptmLaplaceNodeFixedPadRaw :
    PTM2 (pairBitEnc nat3Enc boolListBitEnc) intBitEnc
      (fun p => laplaceNodeFixedPad p.1.1 p.1.2.1 p.1.2.2 p.2) :=
  let mIn := PTM2.fst nat3Enc boolListBitEnc
  let mPad := PTM2.snd nat3Enc boolListBitEnc
  let mB := (mIn.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  (((ptmLaplaceTauFixedPad.pair mB).pair mPad).comp ptmExpFixedPad).weaken (fun _ => rfl)

noncomputable def tmLaplaceNodeFixedPad := ptmLaplaceNodeFixedPadRaw.spec
lemma polyTM2_laplaceNodeFixedPad : PolyTM2 tmLaplaceNodeFixedPad := ptmLaplaceNodeFixedPadRaw.poly
attribute [irreducible] tmLaplaceNodeFixedPad
noncomputable def ptmLaplaceNodeFixedPad :
    PTM2 (pairBitEnc nat3Enc boolListBitEnc) intBitEnc
      (fun p => laplaceNodeFixedPad p.1.1 p.1.2.1 p.1.2.2 p.2) :=
  ⟨tmLaplaceNodeFixedPad, polyTM2_laplaceNodeFixedPad⟩

/-! ## Section 2: Rotated Complex Exponents (`negRotExpArgFixed` & `posRotExpArgFixed`) -/

/-- Exact rotated complex exponent `-t e^{-iφ} (1/2 + e^{iφ}) = -t (1 + (1/2) e^{-iφ})`. -/
noncomputable def negRotExpArg (P₁ n ν : ℕ) : ℂ :=
  let φ : ℂ := (cauchyAngle P₁ n : ℂ)
  (-(laplaceNode P₁ ν : ℂ)) * Complex.exp (-Complex.I * φ) * ((1 / 2 : ℂ) + Complex.exp (Complex.I * φ))

/-- Exact rotated complex exponent `+t e^{-iφ}`. -/
noncomputable def posRotExpArg (P₁ n ν : ℕ) : ℂ :=
  let φ : ℂ := (cauchyAngle P₁ n : ℂ)
  (laplaceNode P₁ ν : ℂ) * Complex.exp (-Complex.I * φ)

lemma negRotExpArg_re_im (P₁ n ν : ℕ) :
    (negRotExpArg P₁ n ν).re = -laplaceNode P₁ ν - laplaceNode P₁ ν * Real.cos (cauchyAngle P₁ n) / 2 ∧
    (negRotExpArg P₁ n ν).im = laplaceNode P₁ ν * Real.sin (cauchyAngle P₁ n) / 2 := by
  set t := laplaceNode P₁ ν
  set φ := cauchyAngle P₁ n
  have hexp_inv : Complex.exp (-Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  have hrew : negRotExpArg P₁ n ν = -(t : ℂ) * (1 + (1 / 2 : ℂ) * Complex.exp (-Complex.I * (φ : ℂ))) := by
    unfold negRotExpArg
    calc -(t : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) * ((1 / 2 : ℂ) + Complex.exp (Complex.I * (φ : ℂ)))
        = -(t : ℂ) * (Complex.exp (-Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ)) +
            (1 / 2 : ℂ) * Complex.exp (-Complex.I * (φ : ℂ))) := by ring
      _ = _ := by rw [hexp_inv]
  have hcis : Complex.exp (-Complex.I * (φ : ℂ)) = (Real.cos φ : ℂ) - (Real.sin φ : ℂ) * Complex.I := by
    rw [show -Complex.I * (φ : ℂ) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin, sub_eq_add_neg]
  rw [hrew, hcis]
  constructor
  · simp [Complex.mul_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re]; ring
  · simp [Complex.mul_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re]; ring

lemma posRotExpArg_re_im (P₁ n ν : ℕ) :
    (posRotExpArg P₁ n ν).re = laplaceNode P₁ ν * Real.cos (cauchyAngle P₁ n) ∧
    (posRotExpArg P₁ n ν).im = -(laplaceNode P₁ ν * Real.sin (cauchyAngle P₁ n)) := by
  set t := laplaceNode P₁ ν
  set φ := cauchyAngle P₁ n
  have hcis : Complex.exp (-Complex.I * (φ : ℂ)) = (Real.cos φ : ℂ) - (Real.sin φ : ℂ) * Complex.I := by
    rw [show -Complex.I * (φ : ℂ) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin, sub_eq_add_neg]
  unfold posRotExpArg; dsimp only; rw [hcis]
  constructor
  · simp [t, φ, Complex.mul_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  · simp [t, φ, Complex.mul_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re]

lemma sinCosFixed_cauchy_err {P₁ n B : ℕ} (hP : 1 ≤ P₁) (hn : n < cauchyL1 P₁) :
    let sc := sinCosFixed (cauchyAngleFixed P₁ n B) B
    |(sc.1 : ℝ) / (2 : ℝ) ^ B - Real.cos (cauchyAngle P₁ n)| ≤ 3 / (2 : ℝ) ^ B ∧
    |(sc.2 : ℝ) / (2 : ℝ) ^ B - Real.sin (cauchyAngle P₁ n)| ≤ 3 / (2 : ℝ) ^ B := by
  set φh : ℝ := (cauchyAngleFixed P₁ n B : ℝ) / (2 : ℝ) ^ B
  set φ : ℝ := cauchyAngle P₁ n
  have hφ : |φh - φ| ≤ 2 / (2 : ℝ) ^ B := cauchyAngleFixed_err hP hn B
  have hC := sinCosFixed_cos_spec (cauchyAngleFixed P₁ n B) B
  have hS := sinCosFixed_sin_spec (cauchyAngleFixed P₁ n B) B
  rw [zpow_neg, zpow_natCast, ← one_div] at hC hS
  have hlipC : |Real.cos φh - Real.cos φ| ≤ |φh - φ| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul φh φ
  have hlipS : |Real.sin φh - Real.sin φ| ≤ |φh - φ| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul φh φ
  have h3sum : (1 : ℝ) / (2 : ℝ) ^ B + 2 / (2 : ℝ) ^ B = 3 / (2 : ℝ) ^ B := by ring
  constructor
  · have := abs_sub_le (((sinCosFixed (cauchyAngleFixed P₁ n B) B).1 : ℝ) / (2 : ℝ) ^ B) (Real.cos φh) (Real.cos φ)
    linarith
  · have := abs_sub_le (((sinCosFixed (cauchyAngleFixed P₁ n B) B).2 : ℝ) / (2 : ℝ) ^ B) (Real.sin φh) (Real.sin φ)
    linarith

/-- Fixed-point approximation to `negRotExpArg P₁ n ν` at scale `2^B`. -/
def negRotExpArgFixed (P₁ n ν B : ℕ) : IntPair :=
  let t := laplaceNodeFixed P₁ ν B
  let sc := sinCosFixed (cauchyAngleFixed P₁ n B) B
  (-t - Int.fdiv (t * sc.1) ((2 ^ (B + 1) : ℕ) : ℤ),
    Int.fdiv (t * sc.2) ((2 ^ (B + 1) : ℕ) : ℤ))

/-- Fixed-point approximation to `posRotExpArg P₁ n ν` at scale `2^B`. -/
def posRotExpArgFixed (P₁ n ν B : ℕ) : IntPair :=
  let t := laplaceNodeFixed P₁ ν B
  let sc := sinCosFixed (cauchyAngleFixed P₁ n B) B
  (Int.fdiv (t * sc.1) ((2 ^ B : ℕ) : ℤ), -Int.fdiv (t * sc.2) ((2 ^ B : ℕ) : ℤ))

private lemma fixed_prod_trig_err {P₁ B : ℕ} {t_int c_int : ℤ} {t c : ℝ}
    (ht_pos : 0 ≤ t) (ht_le : t ≤ 6 * (P₁ : ℝ))
    (ht_err : |(t_int : ℝ) / (2 : ℝ) ^ B - t| ≤ (24 * (P₁ : ℝ) + 1) / (2 : ℝ) ^ B)
    (hc_err : |(c_int : ℝ) / (2 : ℝ) ^ B - c| ≤ 3 / (2 : ℝ) ^ B)
    (hc_le : |c| ≤ 1) (hB : 2 ≤ B) :
    |((t_int : ℝ) / (2 : ℝ) ^ B) * ((c_int : ℝ) / (2 : ℝ) ^ B) - t * c| ≤
      (66 * (P₁ : ℝ) + 2) / (2 : ℝ) ^ B := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have h2ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ B := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ B := pow_le_pow_right₀ (by norm_num) hB
  have hc_hat : |(c_int : ℝ) / (2 : ℝ) ^ B| ≤ 2 := by
    have htri := abs_sub_abs_le_abs_sub ((c_int : ℝ) / (2 : ℝ) ^ B) c
    have h3 : 3 / (2 : ℝ) ^ B ≤ 3 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2ge4
    linarith
  have hsplit : ((t_int : ℝ) / (2 : ℝ) ^ B) * ((c_int : ℝ) / (2 : ℝ) ^ B) - t * c =
      ((t_int : ℝ) / (2 : ℝ) ^ B - t) * ((c_int : ℝ) / (2 : ℝ) ^ B) +
      t * ((c_int : ℝ) / (2 : ℝ) ^ B - c) := by ring
  rw [hsplit]
  calc |_ + _| ≤ |((t_int : ℝ) / (2 : ℝ) ^ B - t) * ((c_int : ℝ) / (2 : ℝ) ^ B)| +
        |t * ((c_int : ℝ) / (2 : ℝ) ^ B - c)| := abs_add_le _ _
    _ = |(t_int : ℝ) / (2 : ℝ) ^ B - t| * |(c_int : ℝ) / (2 : ℝ) ^ B| +
        t * |(c_int : ℝ) / (2 : ℝ) ^ B - c| := by rw [abs_mul, abs_mul, abs_of_nonneg ht_pos]
    _ ≤ ((24 * (P₁ : ℝ) + 1) / (2 : ℝ) ^ B) * 2 + (6 * (P₁ : ℝ)) * (3 / (2 : ℝ) ^ B) :=
        add_le_add (mul_le_mul ht_err hc_hat (abs_nonneg _) (by positivity))
          (mul_le_mul ht_le hc_err (abs_nonneg _) (by positivity))
    _ = (66 * (P₁ : ℝ) + 2) / (2 : ℝ) ^ B := by ring

lemma negRotExpArgFixed_err {P₁ n ν B : ℕ} (hP : 16 ≤ P₁) (hn : n < cauchyL1 P₁)
    (hν : ν < laplaceL0 P₁) (hB : 2 ≤ B) :
    ‖roundedWeightOfPair B (negRotExpArgFixed P₁ n ν B) - negRotExpArg P₁ n ν‖ ≤
      (91 * (P₁ : ℝ) + 5) / (2 : ℝ) ^ B := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have h2B1 : 0 < 2 ^ (B + 1) := by positivity
  set t_int := laplaceNodeFixed P₁ ν B
  set sc := sinCosFixed (cauchyAngleFixed P₁ n B) B
  set t := laplaceNode P₁ ν
  set φ := cauchyAngle P₁ n
  have ht_pos : 0 ≤ t := le_of_lt (laplaceNode_pos P₁ ν)
  have ht_le : t ≤ 6 * (P₁ : ℝ) := le_of_lt (laplaceNode_lt hP hν)
  have ht_err := laplaceNodeFixed_err hP hν hB
  have hsc := sinCosFixed_cauchy_err (by omega : 1 ≤ P₁) hn (B := B)
  have hmulC := fixed_prod_trig_err ht_pos ht_le ht_err hsc.1 (Real.abs_cos_le_one φ) hB
  have hmulS := fixed_prod_trig_err ht_pos ht_le ht_err hsc.2 (Real.abs_sin_le_one φ) hB
  have hhalf : ∀ (c_int : ℤ) (c : ℝ),
      |((t_int : ℝ) / (2 : ℝ) ^ B) * ((c_int : ℝ) / (2 : ℝ) ^ B) - t * c| ≤ (66 * (P₁ : ℝ) + 2) / (2 : ℝ) ^ B →
      |((Int.fdiv (t_int * c_int) ((2 ^ (B + 1) : ℕ) : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ B - t * c / 2| ≤
        (33 * (P₁ : ℝ) + 2) / (2 : ℝ) ^ B := by
    intro c_int c hm
    have hf := abs_intFdiv_sub_div_le_one (t_int * c_int) h2B1
    have h1 : |((Int.fdiv (t_int * c_int) ((2 ^ (B + 1) : ℕ) : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ B -
        ((t_int : ℝ) / (2 : ℝ) ^ B) * ((c_int : ℝ) / (2 : ℝ) ^ B) / 2| ≤ 1 / (2 : ℝ) ^ B := by
      have heq : ((Int.fdiv (t_int * c_int) ((2 ^ (B + 1) : ℕ) : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ B -
          ((t_int : ℝ) / (2 : ℝ) ^ B) * ((c_int : ℝ) / (2 : ℝ) ^ B) / 2 =
          (((Int.fdiv (t_int * c_int) ((2 ^ (B + 1) : ℕ) : ℤ) : ℤ) : ℝ) -
            ((t_int * c_int : ℤ) : ℝ) / ((2 ^ (B + 1) : ℕ) : ℝ)) / (2 : ℝ) ^ B := by
        push_cast; rw [pow_succ]; field_simp [ne_of_gt h2pos]; ring
      rw [heq, abs_div, abs_of_pos h2pos]; exact div_le_div_of_nonneg_right hf (le_of_lt h2pos)
    have h2 : |((t_int : ℝ) / (2 : ℝ) ^ B) * ((c_int : ℝ) / (2 : ℝ) ^ B) / 2 - t * c / 2| ≤
        (33 * (P₁ : ℝ) + 1) / (2 : ℝ) ^ B := by
      rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc _ ≤ ((66 * (P₁ : ℝ) + 2) / (2 : ℝ) ^ B) / 2 := div_le_div_of_nonneg_right hm (by norm_num)
        _ = (33 * (P₁ : ℝ) + 1) / (2 : ℝ) ^ B := by ring
    have htri := abs_sub_le (((Int.fdiv (t_int * c_int) ((2 ^ (B + 1) : ℕ) : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ B)
      (((t_int : ℝ) / (2 : ℝ) ^ B) * ((c_int : ℝ) / (2 : ℝ) ^ B) / 2) (t * c / 2)
    have hsum : 1 / (2 : ℝ) ^ B + (33 * (P₁ : ℝ) + 1) / (2 : ℝ) ^ B = (33 * (P₁ : ℝ) + 2) / (2 : ℝ) ^ B := by ring
    linarith
  have hC := hhalf sc.1 (Real.cos φ) hmulC
  have hS := hhalf sc.2 (Real.sin φ) hmulS
  have hreim := negRotExpArg_re_im P₁ n ν
  have hre : |(roundedWeightOfPair B (negRotExpArgFixed P₁ n ν B) - negRotExpArg P₁ n ν).re| ≤
      (57 * (P₁ : ℝ) + 3) / (2 : ℝ) ^ B := by
    rw [Complex.sub_re, roundedWeightOfPair_re, hreim.1]
    have heq : ((negRotExpArgFixed P₁ n ν B).1 : ℝ) / (2 : ℝ) ^ B - (-t - t * Real.cos φ / 2) =
        -((t_int : ℝ) / (2 : ℝ) ^ B - t) -
        (((Int.fdiv (t_int * sc.1) ((2 ^ (B + 1) : ℕ) : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ B - t * Real.cos φ / 2) := by
      unfold negRotExpArgFixed; dsimp only [t_int, sc]; push_cast; ring
    rw [heq]
    have htri : ∀ a b : ℝ, |-a - b| ≤ |a| + |b| := fun a b => by
      calc |-a - b| = |-(a + b)| := by ring_nf
        _ = |a + b| := abs_neg _
        _ ≤ |a| + |b| := abs_add_le _ _
    have hsum : (24 * (P₁ : ℝ) + 1) / (2 : ℝ) ^ B + (33 * (P₁ : ℝ) + 2) / (2 : ℝ) ^ B =
        (57 * (P₁ : ℝ) + 3) / (2 : ℝ) ^ B := by ring
    linarith [htri ((t_int : ℝ) / (2 : ℝ) ^ B - t)
      (((Int.fdiv (t_int * sc.1) ((2 ^ (B + 1) : ℕ) : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ B - t * Real.cos φ / 2)]
  have him : |(roundedWeightOfPair B (negRotExpArgFixed P₁ n ν B) - negRotExpArg P₁ n ν).im| ≤
      (33 * (P₁ : ℝ) + 2) / (2 : ℝ) ^ B := by
    rw [Complex.sub_im, roundedWeightOfPair_im, hreim.2]
    exact hS
  have hnorm := Complex.norm_le_abs_re_add_abs_im (roundedWeightOfPair B (negRotExpArgFixed P₁ n ν B) -
    negRotExpArg P₁ n ν)
  have hsum : (57 * (P₁ : ℝ) + 3) / (2 : ℝ) ^ B + (33 * (P₁ : ℝ) + 2) / (2 : ℝ) ^ B ≤
      (91 * (P₁ : ℝ) + 5) / (2 : ℝ) ^ B := by
    have : (57 * (P₁ : ℝ) + 3) / (2 : ℝ) ^ B + (33 * (P₁ : ℝ) + 2) / (2 : ℝ) ^ B =
        (90 * (P₁ : ℝ) + 5) / (2 : ℝ) ^ B := by ring
    rw [this]; exact div_le_div_of_nonneg_right (by linarith) (le_of_lt h2pos)
  linarith

lemma posRotExpArgFixed_err {P₁ n ν B : ℕ} (hP : 16 ≤ P₁) (hn : n < cauchyL1 P₁)
    (hν : ν < laplaceL0 P₁) (hB : 2 ≤ B) :
    ‖roundedWeightOfPair B (posRotExpArgFixed P₁ n ν B) - posRotExpArg P₁ n ν‖ ≤
      (132 * (P₁ : ℝ) + 6) / (2 : ℝ) ^ B := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have h2nat : 0 < 2 ^ B := by positivity
  set t_int := laplaceNodeFixed P₁ ν B
  set sc := sinCosFixed (cauchyAngleFixed P₁ n B) B
  set t := laplaceNode P₁ ν
  set φ := cauchyAngle P₁ n
  have ht_pos : 0 ≤ t := le_of_lt (laplaceNode_pos P₁ ν)
  have ht_le : t ≤ 6 * (P₁ : ℝ) := le_of_lt (laplaceNode_lt hP hν)
  have ht_err := laplaceNodeFixed_err hP hν hB
  have hsc := sinCosFixed_cauchy_err (by omega : 1 ≤ P₁) hn (B := B)
  have hmulC := fixed_prod_trig_err ht_pos ht_le ht_err hsc.1 (Real.abs_cos_le_one φ) hB
  have hmulS := fixed_prod_trig_err ht_pos ht_le ht_err hsc.2 (Real.abs_sin_le_one φ) hB
  have hfull : ∀ (c_int : ℤ) (c : ℝ),
      |((t_int : ℝ) / (2 : ℝ) ^ B) * ((c_int : ℝ) / (2 : ℝ) ^ B) - t * c| ≤ (66 * (P₁ : ℝ) + 2) / (2 : ℝ) ^ B →
      |((Int.fdiv (t_int * c_int) ((2 ^ B : ℕ) : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ B - t * c| ≤
        (66 * (P₁ : ℝ) + 3) / (2 : ℝ) ^ B := by
    intro c_int c hm
    have hf := abs_intFdiv_sub_div_le_one (t_int * c_int) h2nat
    have h1 : |((Int.fdiv (t_int * c_int) ((2 ^ B : ℕ) : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ B -
        ((t_int : ℝ) / (2 : ℝ) ^ B) * ((c_int : ℝ) / (2 : ℝ) ^ B)| ≤ 1 / (2 : ℝ) ^ B := by
      have heq : ((Int.fdiv (t_int * c_int) ((2 ^ B : ℕ) : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ B -
          ((t_int : ℝ) / (2 : ℝ) ^ B) * ((c_int : ℝ) / (2 : ℝ) ^ B) =
          (((Int.fdiv (t_int * c_int) ((2 ^ B : ℕ) : ℤ) : ℤ) : ℝ) -
            ((t_int * c_int : ℤ) : ℝ) / ((2 ^ B : ℕ) : ℝ)) / (2 : ℝ) ^ B := by
        push_cast; field_simp [ne_of_gt h2pos]
      rw [heq, abs_div, abs_of_pos h2pos]; exact div_le_div_of_nonneg_right hf (le_of_lt h2pos)
    have htri := abs_sub_le (((Int.fdiv (t_int * c_int) ((2 ^ B : ℕ) : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ B)
      (((t_int : ℝ) / (2 : ℝ) ^ B) * ((c_int : ℝ) / (2 : ℝ) ^ B)) (t * c)
    have hsum : 1 / (2 : ℝ) ^ B + (66 * (P₁ : ℝ) + 2) / (2 : ℝ) ^ B = (66 * (P₁ : ℝ) + 3) / (2 : ℝ) ^ B := by ring
    linarith
  have hC := hfull sc.1 (Real.cos φ) hmulC
  have hS := hfull sc.2 (Real.sin φ) hmulS
  have hreim := posRotExpArg_re_im P₁ n ν
  have hre : |(roundedWeightOfPair B (posRotExpArgFixed P₁ n ν B) - posRotExpArg P₁ n ν).re| ≤
      (66 * (P₁ : ℝ) + 3) / (2 : ℝ) ^ B := by
    rw [Complex.sub_re, roundedWeightOfPair_re, hreim.1]; exact hC
  have him : |(roundedWeightOfPair B (posRotExpArgFixed P₁ n ν B) - posRotExpArg P₁ n ν).im| ≤
      (66 * (P₁ : ℝ) + 3) / (2 : ℝ) ^ B := by
    rw [Complex.sub_im, roundedWeightOfPair_im, hreim.2]
    have heq : ((posRotExpArgFixed P₁ n ν B).2 : ℝ) / (2 : ℝ) ^ B - -(t * Real.sin φ) =
        -(((Int.fdiv (t_int * sc.2) ((2 ^ B : ℕ) : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ B - t * Real.sin φ) := by
      unfold posRotExpArgFixed; dsimp only [t_int, sc]; push_cast; ring
    rw [heq, abs_neg]; exact hS
  have hnorm := Complex.norm_le_abs_re_add_abs_im (roundedWeightOfPair B (posRotExpArgFixed P₁ n ν B) -
    posRotExpArg P₁ n ν)
  have hsum : (66 * (P₁ : ℝ) + 3) / (2 : ℝ) ^ B + (66 * (P₁ : ℝ) + 3) / (2 : ℝ) ^ B =
      (132 * (P₁ : ℝ) + 6) / (2 : ℝ) ^ B := by ring
  linarith

/-- Helper: bound `expM x B` from `|x / 2^B| ≤ R`. -/
lemma expM_le_of_div_abs_le {x : ℤ} {B R : ℕ}
    (h : |(x : ℝ) / (2 : ℝ) ^ B| ≤ (R : ℝ)) : expM x B ≤ R + 1 := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  rw [abs_div, abs_of_pos h2pos, div_le_iff₀ h2pos] at h
  have hcast : (x.natAbs : ℝ) = |(x : ℝ)| := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
  rw [← hcast] at h
  have hnat : x.natAbs ≤ R * 2 ^ B := by exact_mod_cast h
  unfold expM
  have := Nat.div_le_of_le_mul (by simpa [mul_comm] using hnat)
  omega

lemma negRotExpArgFixed_re_bounds {P₁ n ν B : ℕ} (hP : 16 ≤ P₁) (hn : n < cauchyL1 P₁)
    (hν : ν < laplaceL0 P₁) (hB : 8 ≤ B) :
    ((negRotExpArgFixed P₁ n ν B).1 : ℝ) / (2 : ℝ) ^ B ≤ (P₁ : ℝ) ∧
    expM (negRotExpArgFixed P₁ n ν B).1 B ≤ 10 * P₁ + 2 := by
  have h2ge : (256 : ℝ) ≤ (2 : ℝ) ^ B := by
    calc (256 : ℝ) = (2 : ℝ) ^ 8 := by norm_num
      _ ≤ (2 : ℝ) ^ B := pow_le_pow_right₀ (by norm_num) hB
  have herr := le_trans (Complex.abs_re_le_norm _) (negRotExpArgFixed_err (B := B) hP hn hν (by omega))
  rw [Complex.sub_re, roundedWeightOfPair_re] at herr
  have hreim := (negRotExpArg_re_im P₁ n ν).1
  have ht_pos : 0 < laplaceNode P₁ ν := laplaceNode_pos P₁ ν
  have ht_le : laplaceNode P₁ ν ≤ 6 * (P₁ : ℝ) := le_of_lt (laplaceNode_lt hP hν)
  have hcos := Real.neg_one_le_cos (cauchyAngle P₁ n)
  have hcos2 := Real.cos_le_one (cauchyAngle P₁ n)
  have hre_hi : (negRotExpArg P₁ n ν).re ≤ 0 := by rw [hreim]; nlinarith
  have hre_lo : -(9 * (P₁ : ℝ)) ≤ (negRotExpArg P₁ n ν).re := by rw [hreim]; nlinarith
  have herr_le : (91 * (P₁ : ℝ) + 5) / (2 : ℝ) ^ B ≤ (P₁ : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have hP16 : (16 : ℝ) ≤ (P₁ : ℝ) := by exact_mod_cast hP
    nlinarith
  have hlo_hi := abs_le.mp (le_trans herr herr_le)
  refine ⟨by linarith, expM_le_of_div_abs_le (R := 10 * P₁ + 1) ?_⟩
  push_cast; rw [abs_le]; constructor <;> linarith

lemma posRotExpArgFixed_re_bounds {P₁ n ν B : ℕ} (hP : 16 ≤ P₁) (hn : n < cauchyL1 P₁)
    (hν : ν < laplaceL0 P₁) (hB : 8 ≤ B) :
    ((posRotExpArgFixed P₁ n ν B).1 : ℝ) / (2 : ℝ) ^ B ≤ 6 * (P₁ : ℝ) + (132 * (P₁ : ℝ) + 6) / (2 : ℝ) ^ B ∧
    expM (posRotExpArgFixed P₁ n ν B).1 B ≤ 7 * P₁ + 2 := by
  have h2ge : (256 : ℝ) ≤ (2 : ℝ) ^ B := by
    calc (256 : ℝ) = (2 : ℝ) ^ 8 := by norm_num
      _ ≤ (2 : ℝ) ^ B := pow_le_pow_right₀ (by norm_num) hB
  have herr := le_trans (Complex.abs_re_le_norm _) (posRotExpArgFixed_err (B := B) hP hn hν (by omega))
  rw [Complex.sub_re, roundedWeightOfPair_re] at herr
  have hreim := (posRotExpArg_re_im P₁ n ν).1
  have ht_pos : 0 < laplaceNode P₁ ν := laplaceNode_pos P₁ ν
  have ht_le : laplaceNode P₁ ν ≤ 6 * (P₁ : ℝ) := le_of_lt (laplaceNode_lt hP hν)
  have hre_abs : |(posRotExpArg P₁ n ν).re| ≤ 6 * (P₁ : ℝ) := by
    rw [hreim, abs_mul, abs_of_pos ht_pos]
    calc laplaceNode P₁ ν * |Real.cos (cauchyAngle P₁ n)|
        ≤ (6 * (P₁ : ℝ)) * 1 := mul_le_mul ht_le (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
      _ = 6 * (P₁ : ℝ) := mul_one _
  have herr_le : (132 * (P₁ : ℝ) + 6) / (2 : ℝ) ^ B ≤ (P₁ : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have hP16 : (16 : ℝ) ≤ (P₁ : ℝ) := by exact_mod_cast hP
    nlinarith
  have h1 := abs_le.mp herr
  have h2 := abs_le.mp hre_abs
  refine ⟨by linarith, expM_le_of_div_abs_le (R := 7 * P₁ + 1) ?_⟩
  push_cast; rw [abs_le]; constructor <;> linarith

def negRotExpArgFixedPad (P₁ n ν B : ℕ) (pad : List Bool) : IntPair :=
  let t := laplaceNodeFixedPad P₁ ν B pad
  let θ := cauchyAngleFixedPad P₁ n B pad
  let sc := if decide (B ≤ pad.length) then sinCosFixed θ B else (0, 0)
  (-t - Int.fdiv (t * sc.1) ((2 ^ (B + 1) : ℕ) : ℤ),
    Int.fdiv (t * sc.2) ((2 ^ (B + 1) : ℕ) : ℤ))

def posRotExpArgFixedPad (P₁ n ν B : ℕ) (pad : List Bool) : IntPair :=
  let t := laplaceNodeFixedPad P₁ ν B pad
  let θ := cauchyAngleFixedPad P₁ n B pad
  let sc := if decide (B ≤ pad.length) then sinCosFixed θ B else (0, 0)
  (Int.fdiv (t * sc.1) ((2 ^ B : ℕ) : ℤ), -Int.fdiv (t * sc.2) ((2 ^ B : ℕ) : ℤ))

lemma negRotExpArgFixedPad_eq {P₁ n ν B : ℕ} {pad : List Bool}
    (hP : 16 ≤ P₁) (hν : ν < laplaceL0 P₁) (hpad : B + (3 * P₁ + 3) ≤ pad.length) :
    negRotExpArgFixedPad P₁ n ν B pad = negRotExpArgFixed P₁ n ν B := by
  unfold negRotExpArgFixedPad negRotExpArgFixed
  rw [laplaceNodeFixedPad_eq hP hν hpad, cauchyAngleFixedPad_eq (by omega)]
  have hB : B ≤ pad.length := by omega
  simp [hB]

lemma posRotExpArgFixedPad_eq {P₁ n ν B : ℕ} {pad : List Bool}
    (hP : 16 ≤ P₁) (hν : ν < laplaceL0 P₁) (hpad : B + (3 * P₁ + 3) ≤ pad.length) :
    posRotExpArgFixedPad P₁ n ν B pad = posRotExpArgFixed P₁ n ν B := by
  unfold posRotExpArgFixedPad posRotExpArgFixed
  rw [laplaceNodeFixedPad_eq hP hν hpad, cauchyAngleFixedPad_eq (by omega)]
  have hB : B ≤ pad.length := by omega
  simp [hB]

private noncomputable def ptmNegRotExpArgFixedPadRaw :
    PTM2 (pairBitEnc nat4Enc boolListBitEnc) intPairEnc
      (fun p => negRotExpArgFixedPad p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2) :=
  let mIn := PTM2.fst nat4Enc boolListBitEnc
  let mPad := PTM2.snd nat4Enc boolListBitEnc
  let mP := (mIn.comp (PTM2.fst nat2Enc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let mN := (mIn.comp (PTM2.fst nat2Enc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let mNu := (mIn.comp (PTM2.snd nat2Enc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let mB := (mIn.comp (PTM2.snd nat2Enc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let mT := ((mP.pair (mNu.pair mB)).pair mPad).comp ptmLaplaceNodeFixedPad
  let mTh := ((mP.pair (mN.pair mB)).pair mPad).comp ptmCauchyAngleFixedPad
  let mSC := ((mTh.pair mB).pair mPad).comp ptmSinCosFixedPad
  let mSC1 := mSC.comp (PTM2.fst intBitEnc intBitEnc)
  let mSC2 := mSC.comp (PTM2.snd intBitEnc intBitEnc)
  let mB1 := mB.comp (PTM2.addConst 1)
  let mRe := ((mT.comp PTM2.intNeg).pair (((mT.pair mSC1).comp PTM2.intMul |>.pair mB1).comp PTM2.intShiftR)).comp PTM2.intSub
  let mIm := (((mT.pair mSC2).comp PTM2.intMul).pair mB1).comp PTM2.intShiftR
  (mRe.pair mIm).weaken (fun _ => rfl)

noncomputable def tmNegRotExpArgFixedPad := ptmNegRotExpArgFixedPadRaw.spec
lemma polyTM2_negRotExpArgFixedPad : PolyTM2 tmNegRotExpArgFixedPad := ptmNegRotExpArgFixedPadRaw.poly
attribute [irreducible] tmNegRotExpArgFixedPad
noncomputable def ptmNegRotExpArgFixedPad :
    PTM2 (pairBitEnc nat4Enc boolListBitEnc) intPairEnc
      (fun p => negRotExpArgFixedPad p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2) :=
  ⟨tmNegRotExpArgFixedPad, polyTM2_negRotExpArgFixedPad⟩

private noncomputable def ptmPosRotExpArgFixedPadRaw :
    PTM2 (pairBitEnc nat4Enc boolListBitEnc) intPairEnc
      (fun p => posRotExpArgFixedPad p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2) :=
  let mIn := PTM2.fst nat4Enc boolListBitEnc
  let mPad := PTM2.snd nat4Enc boolListBitEnc
  let mP := (mIn.comp (PTM2.fst nat2Enc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let mN := (mIn.comp (PTM2.fst nat2Enc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let mNu := (mIn.comp (PTM2.snd nat2Enc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let mB := (mIn.comp (PTM2.snd nat2Enc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let mT := ((mP.pair (mNu.pair mB)).pair mPad).comp ptmLaplaceNodeFixedPad
  let mTh := ((mP.pair (mN.pair mB)).pair mPad).comp ptmCauchyAngleFixedPad
  let mSC := ((mTh.pair mB).pair mPad).comp ptmSinCosFixedPad
  let mSC1 := mSC.comp (PTM2.fst intBitEnc intBitEnc)
  let mSC2 := mSC.comp (PTM2.snd intBitEnc intBitEnc)
  let mRe := (((mT.pair mSC1).comp PTM2.intMul).pair mB).comp PTM2.intShiftR
  let mIm := ((((mT.pair mSC2).comp PTM2.intMul).pair mB).comp PTM2.intShiftR).comp PTM2.intNeg
  (mRe.pair mIm).weaken (fun _ => rfl)

noncomputable def tmPosRotExpArgFixedPad := ptmPosRotExpArgFixedPadRaw.spec
lemma polyTM2_posRotExpArgFixedPad : PolyTM2 tmPosRotExpArgFixedPad := ptmPosRotExpArgFixedPadRaw.poly
attribute [irreducible] tmPosRotExpArgFixedPad
noncomputable def ptmPosRotExpArgFixedPad :
    PTM2 (pairBitEnc nat4Enc boolListBitEnc) intPairEnc
      (fun p => posRotExpArgFixedPad p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2) :=
  ⟨tmPosRotExpArgFixedPad, polyTM2_posRotExpArgFixedPad⟩

end PrimeDirichletTM2.TM2.BTNEngine
