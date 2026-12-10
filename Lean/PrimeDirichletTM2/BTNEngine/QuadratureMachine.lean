import PrimeDirichletTM2.BTNEngine.QuadLogEvalTM2

/-!
# Stage A1: Combined Rotated Laplace–Cauchy Quadrature Evaluators (`QuadratureMachine`)

Top-level Stage A1 module assembling `QuadWeightsCore`, `QuadComplexCore`, `QuadNodesCore`,
`QuadBitLoopCore`, `QuadPhaseEvalTM2`, and `QuadLogEvalTM2` into certified `FinTM2` evaluators
for Paper Lemma 5 / Lemma 6 and Remark 1:
1. **`quadScalarApprox`** & **`quadScalarApprox_err`**: approximates `quadScalar ℓ_d ℓ_m ℓ_y P₁ σ`
   within `2^(-P₂)` (for `16 ≤ P₁`, `2 ≤ ℓ_y`), realized by `[irreducible]` `tmQuadScalarApproxPad`
   (`PolyTM2`) and unpadded `tmQuadScalarApprox` (cost polynomial in
   `P₁ + P₂ + |ℓ_d| + |ℓ_m| + |ℓ_y| + |σ| + 1`).
2. **`quadWeightsApprox`**, **`quadWeightsApprox_length`**, **`quadWeightsApprox_hRound`**, &
   **`quadTrueWeight_prod_eq`**: produces `4 * M` rounded `IntPair` weights in the exact wire order
   `(d_0..d_{M-1}, h_0..h_{M-1}, m_0..m_{M-1}, y_0..y_{M-1})` matching `SigmaBoxSpec.lean`
   (`sigmaBoxDesignatedWires a = List.range (4 * a.M')`), where every coordinate satisfies the exact
   `5/8` rounding hypothesis of `matrixChain_driver_tm2`, realized by `[irreducible]`
   `tmQuadWeightsApproxPad` (`PolyTM2`) and unpadded `tmQuadWeightsApprox` (cost polynomial in
   `M + P₁ + P₀ + |ℓ_d| + |ℓ_m| + |ℓ_y| + |σ| + 1`).
3. **`PolySize` bridge lemmas** (`quadWeightsApprox_polySize`, `phaseWeightsApprox_polySize`,
   `quadScalarApprox_polySize`, `phaseScalarApprox_polySize`) for zero-friction plug-in to
   `matrixChain_driver_tm2` in Stage B.
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines
open PrimeDirichletTM2.TM2.ArithSubroutines
open PrimeDirichletTM2.TM2.ArithSubroutines.Transcendentals
open PrimeDirichletTM2.QuadratureMath

namespace PrimeDirichletTM2.TM2.BTNEngine

set_option Elab.async false

/-! ## Section 1: `quadScalarApprox` — Combined Lemma 6 Scalar Evaluator & `TM2Spec` -/

/-- Certified fixed-point approximation to `quadScalar ℓ_d ℓ_m ℓ_y P₁ σ` at precision `2^(-P₂)`. -/
def quadScalarApprox (ℓ_d ℓ_m ℓ_y P₁ : ℕ) (σ : QuadTupleRaw) (P₂ : ℕ) : IntPair :=
  let g := (natEnc ℓ_m).length + 32
  let Pint := P₂ + g
  let s1 := phaseScalarApprox ℓ_d P₁ σ.1 Pint
  let s2 := logScalarApprox ℓ_m P₁ σ.2.1 Pint
  let s3 := invLogScalarApprox ℓ_y P₁ σ.2.2 Pint
  let s12 := cMulFixed Pint s1 s2
  let s123 := cMulFixed Pint s12 s3
  roundWeight g s123

/-- Certified error bound for `quadScalarApprox`: within `2^(-P₂)` of `quadScalar ℓ_d ℓ_m ℓ_y P₁ σ`
whenever `16 ≤ P₁` and `2 ≤ ℓ_y`. -/
theorem quadScalarApprox_err {ℓ_d ℓ_m ℓ_y P₁ : ℕ} (hP : 16 ≤ P₁) (hℓy : 2 ≤ ℓ_y)
    (σ : QuadTuple ℓ_d P₁) (P₂ : ℕ) :
    ‖roundedWeightOfPair P₂ (quadScalarApprox ℓ_d ℓ_m ℓ_y P₁ (quadTupleToRaw σ) P₂) -
      quadScalar ℓ_d ℓ_m ℓ_y P₁ σ‖ ≤ (2 : ℝ) ^ (-(P₂ : ℤ)) := by
  set g := (natEnc ℓ_m).length + 32
  set Pint := P₂ + g
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ Pint := by positivity
  have h2inv : (2 : ℝ) ^ (-(Pint : ℤ)) = 1 / (2 : ℝ) ^ Pint := by rw [zpow_neg, zpow_natCast, one_div]
  have hLpow : (ℓ_m : ℝ) ≤ (2 : ℝ) ^ (natEnc ℓ_m).length := by
    exact_mod_cast le_of_lt (lt_two_pow_natEnc_length ℓ_m)
  have h1L : (1 : ℝ) ≤ (2 : ℝ) ^ (natEnc ℓ_m).length := one_le_pow₀ (by norm_num)
  have h2Pint_ge : (2 : ℝ) ^ 32 * (2 : ℝ) ^ (natEnc ℓ_m).length ≤ (2 : ℝ) ^ Pint := by
    calc (2 : ℝ) ^ 32 * (2 : ℝ) ^ (natEnc ℓ_m).length
        = (2 : ℝ) ^ ((natEnc ℓ_m).length + 32) := by rw [← pow_add, add_comm]
      _ ≤ (2 : ℝ) ^ Pint := pow_le_pow_right₀ (by norm_num) (by omega)
  have h32 : (2 : ℝ) ^ 32 = 4294967296 := by norm_num
  set a := phaseScalar ℓ_d P₁ σ.1
  set b := logScalar ℓ_m P₁ σ.2.1
  set c := invLogScalar ℓ_y P₁ σ.2.2
  set s1 := phaseScalarApprox ℓ_d P₁ (phaseTupleToRaw σ.1) Pint
  set s2 := logScalarApprox ℓ_m P₁ (logTupleToRaw σ.2.1) Pint
  set s3 := invLogScalarApprox ℓ_y P₁ (logTupleToRaw σ.2.2) Pint
  set s12 := cMulFixed Pint s1 s2
  set s123 := cMulFixed Pint s12 s3
  have ha_bd : ‖a‖ ≤ 24576 := by
    have h1 := phaseScalar_norm_le hP σ.1
    have h2 : Real.exp (2 * Real.pi) ≤ 4096 := le_of_lt (by simpa [show (2 : ℝ) ^ 12 = 4096 by norm_num] using exp_two_pi_lt)
    linarith
  have hb_bd : ‖b‖ ≤ 6 * ((ℓ_m : ℝ) + 6) := logScalar_norm_le hP σ.2.1
  have hc_bd : ‖c‖ ≤ 21 := invLogScalar_norm_le hP hℓy σ.2.2
  have hs1_err : ‖roundedWeightOfPair Pint s1 - a‖ ≤ 1 / (2 : ℝ) ^ Pint := by
    rw [← h2inv]; exact phaseScalarApprox_err hP σ.1 Pint
  have hs2_err : ‖roundedWeightOfPair Pint s2 - b‖ ≤ 1 / (2 : ℝ) ^ Pint := by
    rw [← h2inv]; exact logScalarApprox_err hP σ.2.1 Pint
  have hs3_err : ‖roundedWeightOfPair Pint s3 - c‖ ≤ 1 / (2 : ℝ) ^ Pint := by
    rw [← h2inv]; exact invLogScalarApprox_err hP hℓy σ.2.2 Pint
  have h1le : 1 / (2 : ℝ) ^ Pint ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (le_of_lt h2pos)
  have hs1_bd : ‖roundedWeightOfPair Pint s1‖ ≤ 24577 := by
    have ht := norm_sub_norm_le (roundedWeightOfPair Pint s1) a
    linarith only [ht, hs1_err, ha_bd, h1le]
  -- Step 1: error of s12 vs a * b
  have hs12_err : ‖roundedWeightOfPair Pint s12 - a * b‖ ≤ (24579 + 6 * ((ℓ_m : ℝ) + 6)) / (2 : ℝ) ^ Pint := by
    have hm := cMulFixed_err Pint s1 s2
    have hp : ‖roundedWeightOfPair Pint s1 * roundedWeightOfPair Pint s2 - a * b‖ ≤
        (24577 + 6 * ((ℓ_m : ℝ) + 6)) / (2 : ℝ) ^ Pint := by
      have hsp : roundedWeightOfPair Pint s1 * roundedWeightOfPair Pint s2 - a * b =
          roundedWeightOfPair Pint s1 * (roundedWeightOfPair Pint s2 - b) +
          (roundedWeightOfPair Pint s1 - a) * b := by ring
      rw [hsp]
      calc ‖_ + _‖ ≤ ‖roundedWeightOfPair Pint s1 * (roundedWeightOfPair Pint s2 - b)‖ +
            ‖(roundedWeightOfPair Pint s1 - a) * b‖ := norm_add_le _ _
        _ = ‖roundedWeightOfPair Pint s1‖ * ‖roundedWeightOfPair Pint s2 - b‖ +
            ‖roundedWeightOfPair Pint s1 - a‖ * ‖b‖ := by rw [norm_mul, norm_mul]
        _ ≤ 24577 * (1 / (2 : ℝ) ^ Pint) + (1 / (2 : ℝ) ^ Pint) * (6 * ((ℓ_m : ℝ) + 6)) :=
            add_le_add (mul_le_mul hs1_bd hs2_err (norm_nonneg _) (by norm_num))
              (mul_le_mul hs1_err hb_bd (norm_nonneg _) (by positivity))
        _ = (24577 + 6 * ((ℓ_m : ℝ) + 6)) / (2 : ℝ) ^ Pint := by ring
    have htri := norm_sub_le_norm_sub_add_norm_sub (roundedWeightOfPair Pint s12)
      (roundedWeightOfPair Pint s1 * roundedWeightOfPair Pint s2) (a * b)
    have hsum : 2 / (2 : ℝ) ^ Pint + (24577 + 6 * ((ℓ_m : ℝ) + 6)) / (2 : ℝ) ^ Pint =
        (24579 + 6 * ((ℓ_m : ℝ) + 6)) / (2 : ℝ) ^ Pint := by ring
    linarith only [hm, hp, htri, hsum]
  have hab_bd : ‖a * b‖ ≤ 147456 * ((ℓ_m : ℝ) + 6) := by
    rw [norm_mul]
    calc ‖a‖ * ‖b‖ ≤ 24576 * (6 * ((ℓ_m : ℝ) + 6)) := mul_le_mul ha_bd hb_bd (norm_nonneg _) (by norm_num)
      _ = 147456 * ((ℓ_m : ℝ) + 6) := by ring
  have hs12_bd : ‖roundedWeightOfPair Pint s12‖ ≤ 147456 * ((ℓ_m : ℝ) + 6) + 1 := by
    have ht := norm_sub_norm_le (roundedWeightOfPair Pint s12) (a * b)
    have hle1 : (24579 + 6 * ((ℓ_m : ℝ) + 6)) / (2 : ℝ) ^ Pint ≤ 1 := by
      rw [div_le_one h2pos]; nlinarith only [hLpow, h1L, h2Pint_ge, h32]
    linarith only [ht, hs12_err, hab_bd, hle1]
  -- Step 2: error of s123 vs a * b * c
  have hpre : ‖roundedWeightOfPair (P₂ + g) s123 - quadScalar ℓ_d ℓ_m ℓ_y P₁ σ‖ ≤
      (2 : ℝ) ^ (-((P₂ + 3 : ℕ) : ℤ)) := by
    have hq_eq : quadScalar ℓ_d ℓ_m ℓ_y P₁ σ = a * b * c := rfl
    rw [hq_eq]
    have hm := cMulFixed_err Pint s12 s3
    have hp : ‖roundedWeightOfPair Pint s12 * roundedWeightOfPair Pint s3 - (a * b) * c‖ ≤
        (516160 + 147582 * ((ℓ_m : ℝ) + 6)) / (2 : ℝ) ^ Pint := by
      have hsp : roundedWeightOfPair Pint s12 * roundedWeightOfPair Pint s3 - (a * b) * c =
          roundedWeightOfPair Pint s12 * (roundedWeightOfPair Pint s3 - c) +
          (roundedWeightOfPair Pint s12 - a * b) * c := by ring
      rw [hsp]
      calc ‖_ + _‖ ≤ ‖roundedWeightOfPair Pint s12 * (roundedWeightOfPair Pint s3 - c)‖ +
            ‖(roundedWeightOfPair Pint s12 - a * b) * c‖ := norm_add_le _ _
        _ = ‖roundedWeightOfPair Pint s12‖ * ‖roundedWeightOfPair Pint s3 - c‖ +
            ‖roundedWeightOfPair Pint s12 - a * b‖ * ‖c‖ := by rw [norm_mul, norm_mul]
        _ ≤ (147456 * ((ℓ_m : ℝ) + 6) + 1) * (1 / (2 : ℝ) ^ Pint) +
            ((24579 + 6 * ((ℓ_m : ℝ) + 6)) / (2 : ℝ) ^ Pint) * 21 :=
            add_le_add (mul_le_mul hs12_bd hs3_err (norm_nonneg _) (by positivity))
              (mul_le_mul hs12_err hc_bd (norm_nonneg _) (by positivity))
        _ = (516160 + 147582 * ((ℓ_m : ℝ) + 6)) / (2 : ℝ) ^ Pint := by ring
    have htri := norm_sub_le_norm_sub_add_norm_sub (roundedWeightOfPair Pint s123)
      (roundedWeightOfPair Pint s12 * roundedWeightOfPair Pint s3) (a * b * c)
    have hnum : 2 + (516160 + 147582 * ((ℓ_m : ℝ) + 6)) ≤ (2 : ℝ) ^ (g - 3) := by
      have hg : g - 3 = (natEnc ℓ_m).length + 29 := by omega
      rw [hg, pow_add]
      have h29 : (2 : ℝ) ^ 29 = 536870912 := by norm_num
      nlinarith only [hLpow, h1L, h29]
    have hpow_rhs : (2 : ℝ) ^ (g - 3) / (2 : ℝ) ^ Pint = (2 : ℝ) ^ (-((P₂ + 3 : ℕ) : ℤ)) := by
      rw [zpow_neg, zpow_natCast, show Pint = (P₂ + 3) + (g - 3) by omega, pow_add]
      field_simp [ne_of_gt (by positivity : (0 : ℝ) < (2 : ℝ) ^ (g - 3)),
        ne_of_gt (by positivity : (0 : ℝ) < (2 : ℝ) ^ (P₂ + 3))]
    have hsum : 2 / (2 : ℝ) ^ Pint + (516160 + 147582 * ((ℓ_m : ℝ) + 6)) / (2 : ℝ) ^ Pint =
        (2 + (516160 + 147582 * ((ℓ_m : ℝ) + 6))) / (2 : ℝ) ^ Pint := by ring
    calc ‖roundedWeightOfPair Pint s123 - a * b * c‖
        ≤ (2 + (516160 + 147582 * ((ℓ_m : ℝ) + 6))) / (2 : ℝ) ^ Pint := by linarith only [hm, hp, htri, hsum]
      _ ≤ (2 : ℝ) ^ (g - 3) / (2 : ℝ) ^ Pint := div_le_div_of_nonneg_right hnum (le_of_lt h2pos)
      _ = (2 : ℝ) ^ (-((P₂ + 3 : ℕ) : ℤ)) := hpow_rhs
  have hdef : quadScalarApprox ℓ_d ℓ_m ℓ_y P₁ (quadTupleToRaw σ) P₂ = roundWeight g s123 := rfl
  rw [hdef]
  exact (roundWeight_five_eighths P₂ g s123 (quadScalar ℓ_d ℓ_m ℓ_y P₁ σ) hpre).2.2

/-- Input type `((ℓ_d, (ℓ_m, ℓ_y)), (P₁, (σ, P₂)))` for `tmQuadScalarApprox`. -/
abbrev QuadScalarIn := (ℕ × (ℕ × ℕ)) × (ℕ × (QuadTupleRaw × ℕ))
abbrev quadScalarInEnc : QuadScalarIn → List Bool :=
  pairBitEnc nat3Enc (pairBitEnc natEnc (pairBitEnc quadTupleRawEnc natEnc))

def quadScalarApproxPad (inp : QuadScalarIn) (pad : List Bool) : IntPair :=
  let ℓ_d := inp.1.1; let ℓ_m := inp.1.2.1; let ℓ_y := inp.1.2.2
  let P₁ := inp.2.1; let σ := inp.2.2.1; let P₂ := inp.2.2.2
  let g := (natEnc ℓ_m).length + 32
  let Pint := P₂ + g
  let s1 := phaseScalarApproxPad (ℓ_d, (P₁, (σ.1, Pint))) pad
  let s2 := logScalarApproxPad (ℓ_m, (P₁, (σ.2.1, Pint))) pad
  let s3 := invLogScalarApproxPad (ℓ_y, (P₁, (σ.2.2, Pint))) pad
  let s12 := cMulFixed Pint s1 s2
  let s123 := cMulFixed Pint s12 s3
  roundWeightPad g s123 pad

def quadScalarPadLen (inp : QuadScalarIn) : ℕ :=
  2 * inp.2.2.2 + 14 * inp.2.1 + 2 * (natEnc inp.1.2.1).length + 2 * (natEnc inp.1.2.2).length + 160

lemma quadScalarApproxPad_eq {ℓ_d ℓ_m ℓ_y P₁ : ℕ} (hP : 16 ≤ P₁) (σ : QuadTuple ℓ_d P₁) (P₂ : ℕ)
    {pad : List Bool}
    (hpad : quadScalarPadLen ((ℓ_d, (ℓ_m, ℓ_y)), (P₁, (quadTupleToRaw σ, P₂))) ≤ pad.length) :
    quadScalarApproxPad ((ℓ_d, (ℓ_m, ℓ_y)), (P₁, (quadTupleToRaw σ, P₂))) pad =
      quadScalarApprox ℓ_d ℓ_m ℓ_y P₁ (quadTupleToRaw σ) P₂ := by
  dsimp only [quadScalarPadLen] at hpad
  unfold quadScalarApproxPad quadScalarApprox quadTupleToRaw
  dsimp only
  set g := (natEnc ℓ_m).length + 32
  set Pint := P₂ + g
  rw [phaseScalarApproxPad_eq hP σ.1 Pint (by unfold phaseScalarPadLen; dsimp only; omega),
    logScalarApproxPad_eq hP σ.2.1 Pint (by unfold logScalarPadLen; dsimp only; omega),
    invLogScalarApproxPad_eq hP σ.2.2 Pint (by unfold invLogScalarPadLen; dsimp only; omega),
    roundWeightPad_eq (by omega)]

private noncomputable def ptmQuadScalarApproxPadRaw :
    PTM2 (pairBitEnc quadScalarInEnc boolListBitEnc) intPairEnc
      (fun p => quadScalarApproxPad p.1 p.2) :=
  let mIn := PTM2.fst quadScalarInEnc boolListBitEnc
  let mPad := PTM2.snd quadScalarInEnc boolListBitEnc
  let mLs := mIn.comp (PTM2.fst nat3Enc (pairBitEnc natEnc (pairBitEnc quadTupleRawEnc natEnc)))
  let mRest := mIn.comp (PTM2.snd nat3Enc (pairBitEnc natEnc (pairBitEnc quadTupleRawEnc natEnc)))
  let mLd := mLs.comp (PTM2.fst natEnc nat2Enc)
  let mLm := (mLs.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let mLy := (mLs.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let mP1 := mRest.comp (PTM2.fst natEnc (pairBitEnc quadTupleRawEnc natEnc))
  let mSP := mRest.comp (PTM2.snd natEnc (pairBitEnc quadTupleRawEnc natEnc))
  let mSig := mSP.comp (PTM2.fst quadTupleRawEnc natEnc)
  let mP2 := mSP.comp (PTM2.snd quadTupleRawEnc natEnc)
  let mS1Raw := mSig.comp (PTM2.fst phaseTupleRawEnc (pairBitEnc logTupleRawEnc logTupleRawEnc))
  let mS23Raw := mSig.comp (PTM2.snd phaseTupleRawEnc (pairBitEnc logTupleRawEnc logTupleRawEnc))
  let mS2Raw := mS23Raw.comp (PTM2.fst logTupleRawEnc logTupleRawEnc)
  let mS3Raw := mS23Raw.comp (PTM2.snd logTupleRawEnc logTupleRawEnc)
  let mG := (mLm.comp PTM2.natBitLen).comp (PTM2.addConst 32)
  let mPint := (mP2.pair mG).comp PTM2.natAdd
  let m1 := ((mLd.pair (mP1.pair (mS1Raw.pair mPint))).pair mPad).comp ptmPhaseScalarApproxPad
  let m2 := ((mLm.pair (mP1.pair (mS2Raw.pair mPint))).pair mPad).comp ptmLogScalarApproxPad
  let m3 := ((mLy.pair (mP1.pair (mS3Raw.pair mPint))).pair mPad).comp ptmInvLogScalarApproxPad
  let m12 := (mPint.pair (m1.pair m2)).comp ptmCMulFixed
  let m123 := (mPint.pair (m12.pair m3)).comp ptmCMulFixed
  (((mG.pair m123).pair mPad).comp ptmRoundWeightPad).weaken (fun _ => rfl)

/-- Padded `PolyTM2` machine for `quadScalarApproxPad`. -/
noncomputable def tmQuadScalarApproxPad := ptmQuadScalarApproxPadRaw.spec
theorem polyTM2_quadScalarApproxPad : PolyTM2 tmQuadScalarApproxPad := ptmQuadScalarApproxPadRaw.poly
attribute [irreducible] tmQuadScalarApproxPad
noncomputable def ptmQuadScalarApproxPad :
    PTM2 (pairBitEnc quadScalarInEnc boolListBitEnc) intPairEnc
      (fun p => quadScalarApproxPad p.1 p.2) :=
  ⟨tmQuadScalarApproxPad, polyTM2_quadScalarApproxPad⟩

private noncomputable def ptmQuadScalarPadLen : PTM2 quadScalarInEnc natEnc quadScalarPadLen :=
  let mLs := PTM2.fst nat3Enc (pairBitEnc natEnc (pairBitEnc quadTupleRawEnc natEnc))
  let mLm := (mLs.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let mLy := (mLs.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let mRest := PTM2.snd nat3Enc (pairBitEnc natEnc (pairBitEnc quadTupleRawEnc natEnc))
  let mP1 := mRest.comp (PTM2.fst natEnc (pairBitEnc quadTupleRawEnc natEnc))
  let mP2 := (mRest.comp (PTM2.snd natEnc (pairBitEnc quadTupleRawEnc natEnc))).comp (PTM2.snd quadTupleRawEnc natEnc)
  let m2P2 := mP2.comp PTM2.natShiftL1
  let m14P1 := ((PTM2.const quadScalarInEnc natEnc 14).pair mP1).comp PTM2.natMul
  let m2Lm := (mLm.comp PTM2.natBitLen).comp PTM2.natShiftL1
  let m2Ly := (mLy.comp PTM2.natBitLen).comp PTM2.natShiftL1
  ((((((m2P2.pair m14P1).comp PTM2.natAdd).pair m2Lm).comp PTM2.natAdd).pair m2Ly).comp PTM2.natAdd |>.comp
    (PTM2.addConst 160)).weaken (fun _ => rfl)

/-- Unpadded `TM2Spec` for `quadScalarApprox` (agrees with `quadScalarApprox` on all valid
`QuadTuple` inputs with `16 ≤ P₁`, with cost polynomial in `P₁ + P₂ + |ℓ_d| + |ℓ_m| + |ℓ_y| + |σ| + 1`). -/
noncomputable def tmQuadScalarApprox :
    TM2Spec quadScalarInEnc intPairEnc
      (fun inp => quadScalarApproxPad inp (List.replicate (quadScalarPadLen inp) false)) :=
  unpadTM2 ptmQuadScalarPadLen ptmQuadScalarApproxPad

theorem tmQuadScalarApprox_fn_eq {ℓ_d ℓ_m ℓ_y P₁ : ℕ} (hP : 16 ≤ P₁) (σ : QuadTuple ℓ_d P₁) (P₂ : ℕ) :
    quadScalarApproxPad ((ℓ_d, (ℓ_m, ℓ_y)), (P₁, (quadTupleToRaw σ, P₂)))
      (List.replicate (quadScalarPadLen ((ℓ_d, (ℓ_m, ℓ_y)), (P₁, (quadTupleToRaw σ, P₂)))) false) =
      quadScalarApprox ℓ_d ℓ_m ℓ_y P₁ (quadTupleToRaw σ) P₂ :=
  quadScalarApproxPad_eq hP σ P₂ (by simp)

theorem tmQuadScalarApprox_cost :
    ∃ C d : ℕ, ∀ inp : QuadScalarIn,
      tmQuadScalarApprox.timeOf inp ≤ C * ((quadScalarInEnc inp).length + quadScalarPadLen inp + 1) ^ d ∧
      tmQuadScalarApprox.spaceOf inp ≤ C * ((quadScalarInEnc inp).length + quadScalarPadLen inp + 1) ^ d :=
  unpadTM2_cost ptmQuadScalarPadLen ptmQuadScalarApproxPad

attribute [irreducible] tmQuadScalarApprox

/-! ## Section 2: `quadWeightsApprox` — Combined `4 * M` Bitwise Weights & `TM2Spec` -/

/-- Exact target weight for wire `t : Fin (4 * M)` in the `SigmaBoxSpec.lean` wire order:
- `0 .. M - 1`: `quadFactorD` (bus 0, `d`)
- `M .. 2M - 1`: `quadFactorH` (bus 1, `h`)
- `2M .. 3M - 1`: `quadFactorM` (bus 2, `m`)
- `3M .. 4M - 1`: `quadFactorY` (bus 3, `y`) -/
noncomputable def quadTrueWeight (ℓ_d ℓ_m ℓ_y M P₁ : ℕ) (σ : QuadTuple ℓ_d P₁) (t : Fin (4 * M)) : ℂ :=
  if t.val < M then quadFactorD ℓ_d P₁ σ t.val
  else if t.val < 2 * M then quadFactorH ℓ_d P₁ σ (t.val - M)
  else if t.val < 3 * M then quadFactorM ℓ_d ℓ_m P₁ σ (t.val - 2 * M)
  else quadFactorY ℓ_d ℓ_y P₁ σ (t.val - 3 * M)

/-- Bit selector matching the `SigmaBoxSpec.lean` 4-bus wire layout `(d, h, m, y)`. -/
def quadBitAt (M d h m y : ℕ) (t : ℕ) : Bool :=
  if t < M then d.testBit t
  else if t < 2 * M then h.testBit (t - M)
  else if t < 3 * M then m.testBit (t - 2 * M)
  else y.testBit (t - 3 * M)

/-- Product over all `4 * M` wires in `SigmaBoxSpec` order equals the bitwise product in `W_quad`. -/
theorem quadTrueWeight_prod_eq (ℓ_d ℓ_m ℓ_y M P₁ d h m y : ℕ) (σ : QuadTuple ℓ_d P₁) :
    (∏ t : Fin (4 * M),
      if quadBitAt M d h m y t.val then quadTrueWeight ℓ_d ℓ_m ℓ_y M P₁ σ t else 1) =
    ∏ j ∈ Finset.range M,
      (if d.testBit j then quadFactorD ℓ_d P₁ σ j else 1) *
      (if h.testBit j then quadFactorH ℓ_d P₁ σ j else 1) *
      (if m.testBit j then quadFactorM ℓ_d ℓ_m P₁ σ j else 1) *
      (if y.testBit j then quadFactorY ℓ_d ℓ_y P₁ σ j else 1) := by
  have h1 : (∏ t : Fin (4 * M),
      if quadBitAt M d h m y t.val then quadTrueWeight ℓ_d ℓ_m ℓ_y M P₁ σ t else 1) =
      ∏ k ∈ Finset.range (4 * M),
        if quadBitAt M d h m y k then
          (if k < M then quadFactorD ℓ_d P₁ σ k
           else if k < 2 * M then quadFactorH ℓ_d P₁ σ (k - M)
           else if k < 3 * M then quadFactorM ℓ_d ℓ_m P₁ σ (k - 2 * M)
           else quadFactorY ℓ_d ℓ_y P₁ σ (k - 3 * M))
        else 1 := by
    rw [← Fin.prod_univ_eq_prod_range]; rfl
  rw [h1, show 4 * M = ((M + M) + M) + M by omega,
    Finset.prod_range_add, Finset.prod_range_add, Finset.prod_range_add,
    Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_) ?_
  · refine Finset.prod_congr rfl fun j hj => ?_
    have hjlt : j < M := Finset.mem_range.mp hj
    simp [quadBitAt, hjlt]
  · refine Finset.prod_congr rfl fun j hj => ?_
    have hjlt : j < M := Finset.mem_range.mp hj
    have h1' : ¬(M + j < M) := by omega
    have h2' : M + j < 2 * M := by omega
    simp [quadBitAt, h1', h2']
  · refine Finset.prod_congr rfl fun j hj => ?_
    have hjlt : j < M := Finset.mem_range.mp hj
    have h1' : ¬(M + M + j < M) := by omega
    have h2' : ¬(M + M + j < 2 * M) := by omega
    have h3' : M + M + j < 3 * M := by omega
    have hsub : M + M + j - 2 * M = j := by omega
    simp [quadBitAt, h1', h2', h3', hsub]
  · refine Finset.prod_congr rfl fun j _ => ?_
    have h1' : ¬(M + M + M + j < M) := by omega
    have h2' : ¬(M + M + M + j < 2 * M) := by omega
    have h3' : ¬(M + M + M + j < 3 * M) := by omega
    have hsub : M + M + M + j - 3 * M = j := by omega
    simp [quadBitAt, h1', h2', h3', hsub]

/-- Certified `4 * M`-element list of rounded bitwise weights in `SigmaBoxSpec.lean` wire order
`(d_0..d_{M-1}, h_0..h_{M-1}, m_0..m_{M-1}, y_0..y_{M-1})` at precision `2^(-P₀)`. -/
def quadWeightsApprox (ℓ_d ℓ_m ℓ_y M P₁ : ℕ) (σ : QuadTupleRaw) (P₀ : ℕ) : List IntPair :=
  (phaseWeightsApprox ℓ_d M P₁ σ.1 P₀ ++ logWeightsApprox ℓ_m M P₁ σ.2.1 P₀) ++
    logWeightsApprox ℓ_y M P₁ σ.2.2 P₀

theorem quadWeightsApprox_length (ℓ_d ℓ_m ℓ_y M P₁ : ℕ) (σ : QuadTupleRaw) (P₀ : ℕ) :
    (quadWeightsApprox ℓ_d ℓ_m ℓ_y M P₁ σ P₀).length = 4 * M := by
  unfold quadWeightsApprox
  simp only [List.length_append, phaseWeightsApprox_length, logWeightsApprox_length]; omega

/-- Exact `5/8` coordinate rounding certificate for every wire `t : Fin (4 * M)`, matching
the `hRound` hypothesis of `matrixChain_driver_tm2`. -/
theorem quadWeightsApprox_hRound {ℓ_d ℓ_m ℓ_y M P₁ : ℕ} (hP : 16 ≤ P₁) (σ : QuadTuple ℓ_d P₁) (P₀ : ℕ)
    (t : Fin (4 * M)) :
    let uv := (quadWeightsApprox ℓ_d ℓ_m ℓ_y M P₁ (quadTupleToRaw σ) P₀)[t.val]'(by
      rw [quadWeightsApprox_length]; exact t.isLt)
    let w := quadTrueWeight ℓ_d ℓ_m ℓ_y M P₁ σ t
    |(uv.1 : ℝ) - (2 : ℝ) ^ P₀ * w.re| ≤ 5 / 8 ∧
    |(uv.2 : ℝ) - (2 : ℝ) ^ P₀ * w.im| ≤ 5 / 8 := by
  by_cases h2M : t.val < 2 * M
  · -- Buses 0 and 1: `phaseWeightsApprox` (`d` and `h`)
    have hget : (quadWeightsApprox ℓ_d ℓ_m ℓ_y M P₁ (quadTupleToRaw σ) P₀)[t.val]'(by
        rw [quadWeightsApprox_length]; exact t.isLt) =
        (phaseWeightsApprox ℓ_d M P₁ (phaseTupleToRaw σ.1) P₀)[t.val]'(by
          rw [phaseWeightsApprox_length]; exact h2M) := by
      unfold quadWeightsApprox
      rw [List.getElem_append_left (by simp [phaseWeightsApprox_length, logWeightsApprox_length]; omega),
        List.getElem_append_left (by rw [phaseWeightsApprox_length]; exact h2M)]
      rfl
    have hw : quadTrueWeight ℓ_d ℓ_m ℓ_y M P₁ σ t = phaseTrueWeight ℓ_d M P₁ σ.1 ⟨t.val, h2M⟩ := by
      unfold quadTrueWeight phaseTrueWeight quadFactorD quadFactorH
      by_cases hM : t.val < M <;> simp [hM, h2M]
    dsimp only; rw [hget, hw]
    exact phaseWeightsApprox_hRound hP σ.1 P₀ ⟨t.val, h2M⟩
  · by_cases h3M : t.val < 3 * M
    · -- Bus 2: `logWeightsApprox` (`m`)
      have hj : t.val - 2 * M < M := by omega
      have hget : (quadWeightsApprox ℓ_d ℓ_m ℓ_y M P₁ (quadTupleToRaw σ) P₀)[t.val]'(by
          rw [quadWeightsApprox_length]; exact t.isLt) =
          (logWeightsApprox ℓ_m M P₁ (logTupleToRaw σ.2.1) P₀)[t.val - 2 * M]'(by
            rw [logWeightsApprox_length]; exact hj) := by
        unfold quadWeightsApprox
        rw [List.getElem_append_left (by simp [phaseWeightsApprox_length, logWeightsApprox_length]; omega),
          List.getElem_append_right (by rw [phaseWeightsApprox_length]; omega)]
        simp only [phaseWeightsApprox_length]; rfl
      have hw : quadTrueWeight ℓ_d ℓ_m ℓ_y M P₁ σ t = logFactorM ℓ_m P₁ σ.2.1 (t.val - 2 * M) := by
        unfold quadTrueWeight quadFactorM
        have hM : ¬(t.val < M) := by omega
        simp [hM, h2M, h3M]
      dsimp only; rw [hget, hw]
      exact logWeightsApprox_hRound hP σ.2.1 P₀ ⟨t.val - 2 * M, hj⟩
    · -- Bus 3: `logWeightsApprox` (`y`)
      have hj : t.val - 3 * M < M := by omega
      have hget : (quadWeightsApprox ℓ_d ℓ_m ℓ_y M P₁ (quadTupleToRaw σ) P₀)[t.val]'(by
          rw [quadWeightsApprox_length]; exact t.isLt) =
          (logWeightsApprox ℓ_y M P₁ (logTupleToRaw σ.2.2) P₀)[t.val - 3 * M]'(by
            rw [logWeightsApprox_length]; exact hj) := by
        unfold quadWeightsApprox
        rw [List.getElem_append_right (by simp [phaseWeightsApprox_length, logWeightsApprox_length]; omega)]
        have hlen : (phaseWeightsApprox ℓ_d M P₁ (quadTupleToRaw σ).1 P₀ ++
            logWeightsApprox ℓ_m M P₁ (quadTupleToRaw σ).2.1 P₀).length = 3 * M := by
          simp only [List.length_append, phaseWeightsApprox_length, logWeightsApprox_length]; omega
        simp only [hlen]; rfl
      have hw : quadTrueWeight ℓ_d ℓ_m ℓ_y M P₁ σ t = logFactorM ℓ_y P₁ σ.2.2 (t.val - 3 * M) := by
        unfold quadTrueWeight quadFactorY invLogFactorY
        have hM : ¬(t.val < M) := by omega
        simp [hM, h2M, h3M]
      dsimp only; rw [hget, hw]
      exact logWeightsApprox_hRound hP σ.2.2 P₀ ⟨t.val - 3 * M, hj⟩

/-- Input type `(((ℓ_d, (ℓ_m, ℓ_y)), M), (P₁, (σ, P₀)))` for `tmQuadWeightsApprox`. -/
abbrev QuadWeightsIn := ((ℕ × (ℕ × ℕ)) × ℕ) × (ℕ × (QuadTupleRaw × ℕ))
abbrev quadWeightsInEnc : QuadWeightsIn → List Bool :=
  pairBitEnc (pairBitEnc nat3Enc natEnc) (pairBitEnc natEnc (pairBitEnc quadTupleRawEnc natEnc))

def quadWeightsApproxPad (inp : QuadWeightsIn) (pad : List Bool) : List IntPair :=
  let ℓ_d := inp.1.1.1; let ℓ_m := inp.1.1.2.1; let ℓ_y := inp.1.1.2.2; let M := inp.1.2
  let P₁ := inp.2.1; let σ := inp.2.2.1; let P₀ := inp.2.2.2
  (phaseWeightsApproxPad ((ℓ_d, M), (P₁, (σ.1, P₀))) pad ++
    logWeightsApproxPad ((ℓ_m, M), (P₁, (σ.2.1, P₀))) pad) ++
    logWeightsApproxPad ((ℓ_y, M), (P₁, (σ.2.2, P₀))) pad

def quadWeightsPadLen (inp : QuadWeightsIn) : ℕ :=
  inp.1.2 + inp.2.2.2 + 22 * inp.2.1 + 40

lemma quadWeightsApproxPad_eq {ℓ_d ℓ_m ℓ_y M P₁ : ℕ} (hP : 16 ≤ P₁) (σ : QuadTuple ℓ_d P₁) (P₀ : ℕ)
    {pad : List Bool}
    (hpad : quadWeightsPadLen (((ℓ_d, (ℓ_m, ℓ_y)), M), (P₁, (quadTupleToRaw σ, P₀))) ≤ pad.length) :
    quadWeightsApproxPad (((ℓ_d, (ℓ_m, ℓ_y)), M), (P₁, (quadTupleToRaw σ, P₀))) pad =
      quadWeightsApprox ℓ_d ℓ_m ℓ_y M P₁ (quadTupleToRaw σ) P₀ := by
  dsimp only [quadWeightsPadLen] at hpad
  unfold quadWeightsApproxPad quadWeightsApprox quadTupleToRaw
  dsimp only
  rw [phaseWeightsApproxPad_eq hP σ.1 P₀ (by unfold phaseWeightsPadLen; dsimp only; omega),
    logWeightsApproxPad_eq hP σ.2.1 P₀ (by unfold logWeightsPadLen; dsimp only; omega),
    logWeightsApproxPad_eq hP σ.2.2 P₀ (by unfold logWeightsPadLen; dsimp only; omega)]

private noncomputable def ptmQuadWeightsApproxPadRaw :
    PTM2 (pairBitEnc quadWeightsInEnc boolListBitEnc) intPairListEnc
      (fun p => quadWeightsApproxPad p.1 p.2) :=
  let mIn := PTM2.fst quadWeightsInEnc boolListBitEnc
  let mPad := PTM2.snd quadWeightsInEnc boolListBitEnc
  let mLsM := mIn.comp (PTM2.fst (pairBitEnc nat3Enc natEnc) (pairBitEnc natEnc (pairBitEnc quadTupleRawEnc natEnc)))
  let mRest := mIn.comp (PTM2.snd (pairBitEnc nat3Enc natEnc) (pairBitEnc natEnc (pairBitEnc quadTupleRawEnc natEnc)))
  let mLs := mLsM.comp (PTM2.fst nat3Enc natEnc)
  let mM := mLsM.comp (PTM2.snd nat3Enc natEnc)
  let mLd := mLs.comp (PTM2.fst natEnc nat2Enc)
  let mLm := (mLs.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let mLy := (mLs.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let mP1 := mRest.comp (PTM2.fst natEnc (pairBitEnc quadTupleRawEnc natEnc))
  let mSP := mRest.comp (PTM2.snd natEnc (pairBitEnc quadTupleRawEnc natEnc))
  let mSig := mSP.comp (PTM2.fst quadTupleRawEnc natEnc)
  let mP0 := mSP.comp (PTM2.snd quadTupleRawEnc natEnc)
  let mS1 := mSig.comp (PTM2.fst phaseTupleRawEnc (pairBitEnc logTupleRawEnc logTupleRawEnc))
  let mS23 := mSig.comp (PTM2.snd phaseTupleRawEnc (pairBitEnc logTupleRawEnc logTupleRawEnc))
  let mS2 := mS23.comp (PTM2.fst logTupleRawEnc logTupleRawEnc)
  let mS3 := mS23.comp (PTM2.snd logTupleRawEnc logTupleRawEnc)
  let mW1 := (((mLd.pair mM).pair (mP1.pair (mS1.pair mP0))).pair mPad).comp ptmPhaseWeightsApproxPad
  let mW2 := (((mLm.pair mM).pair (mP1.pair (mS2.pair mP0))).pair mPad).comp ptmLogWeightsApproxPad
  let mW3 := (((mLy.pair mM).pair (mP1.pair (mS3.pair mP0))).pair mPad).comp ptmLogWeightsApproxPad
  let m12 := (mW1.pair mW2).comp (PTM2.listAppend intPairEnc (0, 0))
  ((m12.pair mW3).comp (PTM2.listAppend intPairEnc (0, 0))).weaken (fun _ => rfl)

/-- Padded `PolyTM2` machine for `quadWeightsApproxPad`. -/
noncomputable def tmQuadWeightsApproxPad := ptmQuadWeightsApproxPadRaw.spec
theorem polyTM2_quadWeightsApproxPad : PolyTM2 tmQuadWeightsApproxPad := ptmQuadWeightsApproxPadRaw.poly
attribute [irreducible] tmQuadWeightsApproxPad
noncomputable def ptmQuadWeightsApproxPad :
    PTM2 (pairBitEnc quadWeightsInEnc boolListBitEnc) intPairListEnc
      (fun p => quadWeightsApproxPad p.1 p.2) :=
  ⟨tmQuadWeightsApproxPad, polyTM2_quadWeightsApproxPad⟩

private noncomputable def ptmQuadWeightsPadLen : PTM2 quadWeightsInEnc natEnc quadWeightsPadLen :=
  let mM := (PTM2.fst (pairBitEnc nat3Enc natEnc) (pairBitEnc natEnc (pairBitEnc quadTupleRawEnc natEnc))).comp
    (PTM2.snd nat3Enc natEnc)
  let mRest := PTM2.snd (pairBitEnc nat3Enc natEnc) (pairBitEnc natEnc (pairBitEnc quadTupleRawEnc natEnc))
  let mP1 := mRest.comp (PTM2.fst natEnc (pairBitEnc quadTupleRawEnc natEnc))
  let mP0 := (mRest.comp (PTM2.snd natEnc (pairBitEnc quadTupleRawEnc natEnc))).comp (PTM2.snd quadTupleRawEnc natEnc)
  let m22P1 := ((PTM2.const quadWeightsInEnc natEnc 22).pair mP1).comp PTM2.natMul
  ((((mM.pair mP0).comp PTM2.natAdd).pair m22P1).comp PTM2.natAdd |>.comp (PTM2.addConst 40)).weaken (fun p => by
    unfold quadWeightsPadLen; omega)

/-- Unpadded `TM2Spec` for `quadWeightsApprox` (agrees with `quadWeightsApprox` on all valid
`QuadTuple` inputs with `16 ≤ P₁`, with cost polynomial in `M + P₁ + P₀ + |ℓ_d| + |ℓ_m| + |ℓ_y| + |σ| + 1`). -/
noncomputable def tmQuadWeightsApprox :
    TM2Spec quadWeightsInEnc intPairListEnc
      (fun inp => quadWeightsApproxPad inp (List.replicate (quadWeightsPadLen inp) false)) :=
  unpadTM2 ptmQuadWeightsPadLen ptmQuadWeightsApproxPad

theorem tmQuadWeightsApprox_fn_eq {ℓ_d ℓ_m ℓ_y M P₁ : ℕ} (hP : 16 ≤ P₁) (σ : QuadTuple ℓ_d P₁) (P₀ : ℕ) :
    quadWeightsApproxPad (((ℓ_d, (ℓ_m, ℓ_y)), M), (P₁, (quadTupleToRaw σ, P₀)))
      (List.replicate (quadWeightsPadLen (((ℓ_d, (ℓ_m, ℓ_y)), M), (P₁, (quadTupleToRaw σ, P₀)))) false) =
      quadWeightsApprox ℓ_d ℓ_m ℓ_y M P₁ (quadTupleToRaw σ) P₀ :=
  quadWeightsApproxPad_eq hP σ P₀ (by simp)

theorem tmQuadWeightsApprox_cost :
    ∃ C d : ℕ, ∀ inp : QuadWeightsIn,
      tmQuadWeightsApprox.timeOf inp ≤ C * ((quadWeightsInEnc inp).length + quadWeightsPadLen inp + 1) ^ d ∧
      tmQuadWeightsApprox.spaceOf inp ≤ C * ((quadWeightsInEnc inp).length + quadWeightsPadLen inp + 1) ^ d :=
  unpadTM2_cost ptmQuadWeightsPadLen ptmQuadWeightsApproxPad

attribute [irreducible] tmQuadWeightsApprox

/-! ## Section 3: `PolySize` Bridge Lemmas for `matrixChain_driver_tm2` -/

theorem phaseScalarApprox_polySize (size : PhaseScalarIn → ℕ)
    (hsize : ∃ Cs ds, ∀ x, (phaseScalarInEnc x).length + phaseScalarPadLen x + 1 ≤ Cs * (size x) ^ ds)
    (hpos : ∀ x, 1 ≤ size x) :
    PolySize size tmPhaseScalarApprox := by
  rcases hsize with ⟨Cs, ds, hbd⟩
  exact polySize_of_valuePoly hpos tmPhaseScalarApprox_cost hbd

theorem phaseWeightsApprox_polySize (size : PhaseWeightsIn → ℕ)
    (hsize : ∃ Cs ds, ∀ x, (phaseWeightsInEnc x).length + phaseWeightsPadLen x + 1 ≤ Cs * (size x) ^ ds)
    (hpos : ∀ x, 1 ≤ size x) :
    PolySize size tmPhaseWeightsApprox := by
  rcases hsize with ⟨Cs, ds, hbd⟩
  exact polySize_of_valuePoly hpos tmPhaseWeightsApprox_cost hbd

theorem quadScalarApprox_polySize (size : QuadScalarIn → ℕ)
    (hsize : ∃ Cs ds, ∀ x, (quadScalarInEnc x).length + quadScalarPadLen x + 1 ≤ Cs * (size x) ^ ds)
    (hpos : ∀ x, 1 ≤ size x) :
    PolySize size tmQuadScalarApprox := by
  rcases hsize with ⟨Cs, ds, hbd⟩
  exact polySize_of_valuePoly hpos tmQuadScalarApprox_cost hbd

theorem quadWeightsApprox_polySize (size : QuadWeightsIn → ℕ)
    (hsize : ∃ Cs ds, ∀ x, (quadWeightsInEnc x).length + quadWeightsPadLen x + 1 ≤ Cs * (size x) ^ ds)
    (hpos : ∀ x, 1 ≤ size x) :
    PolySize size tmQuadWeightsApprox := by
  rcases hsize with ⟨Cs, ds, hbd⟩
  exact polySize_of_valuePoly hpos tmQuadWeightsApprox_cost hbd

end PrimeDirichletTM2.TM2.BTNEngine
