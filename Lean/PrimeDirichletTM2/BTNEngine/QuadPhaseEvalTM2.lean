import PrimeDirichletTM2.BTNEngine.QuadBitLoopCore

/-!
# Certified `FinTM2` Evaluators for Factor 1 (`phaseScalar` and `phaseFactorD/H`)

Provides certified fixed-point evaluators and `[irreducible]` `TM2Spec` / `PolyTM2` machines for
Factor 1 (both Remark 1 phase-only quadrature and Factor 1 of Lemma 6):
1. **`phaseScalarApprox`** & **`phaseScalarApprox_err`**: approximates `phaseScalar ℓ_d P₁ σ₁`
   within `2^(-P₂)` (for `16 ≤ P₁`), realized by `[irreducible]` `tmPhaseScalarApproxPad`
   (`PolyTM2`) and unpadded `tmPhaseScalarApprox` (polynomial in `P₁ + P₂ + |ℓ_d| + |σ₁| + 1`).
2. **`phaseWeightsApprox`** & **`phaseWeightsApprox_hRound`**: produces `2 * M` rounded `IntPair`
   weights `(d_0..d_{M-1}, h_0..h_{M-1})` obeying the exact `5/8` coordinate rounding hypothesis of
   `matrixChain_driver_tm2`, realized by `[irreducible]` `tmPhaseWeightsApproxPad` (`PolyTM2`) and
   unpadded `tmPhaseWeightsApprox` (polynomial in `M + P₁ + P₀ + |ℓ_d| + |σ₁| + 1`).
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines
open PrimeDirichletTM2.TM2.ArithSubroutines
open PrimeDirichletTM2.TM2.ArithSubroutines.Transcendentals
open PrimeDirichletTM2.QuadratureMath

namespace PrimeDirichletTM2.TM2.BTNEngine

set_option Elab.async false

/-! ## Section 1: Shared Exponential Budget Lemma & `dExpandCoeffFixed` -/

/-- Uniform exponential budget used by `phaseWeightsApprox` and `logWeightsApprox`:
for `16 ≤ P₁`, `exp(6 P₁ + 2) * (132 P₁ + 10) + 5 ≤ 2^(11 P₁ + 21)`. -/
lemma bitExp_budget_le {P₁ : ℕ} (hP : 16 ≤ P₁) :
    Real.exp (max 0 (6 * (P₁ : ℝ) + 1) + 1) * ((132 * (P₁ : ℝ) + 6) + 4) + 5 ≤
      (2 : ℝ) ^ ((11 * P₁ + 24) - 3) := by
  have hmax : max (0 : ℝ) (6 * (P₁ : ℝ) + 1) + 1 = 6 * (P₁ : ℝ) + 2 := by
    rw [max_eq_right (by positivity)]; ring
  rw [hmax]
  have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have he6 : Real.exp 6 ≤ (2 : ℝ) ^ 10 := by
    have h1 : Real.exp 6 = (Real.exp 1) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    calc (Real.exp 1) ^ 6 ≤ (3 : ℝ) ^ 6 := pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) (le_of_lt he3) 6
      _ ≤ (2 : ℝ) ^ 10 := by norm_num
  have he2 : Real.exp 2 ≤ 9 := by
    have h1 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    calc (Real.exp 1) ^ 2 ≤ (3 : ℝ) ^ 2 := pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) (le_of_lt he3) 2
      _ = 9 := by norm_num
  have hexp_le : Real.exp (6 * (P₁ : ℝ) + 2) ≤ 9 * (2 : ℝ) ^ (10 * P₁) := by
    rw [Real.exp_add, show 6 * (P₁ : ℝ) = (P₁ : ℝ) * 6 by ring, Real.exp_nat_mul]
    have hpow : (Real.exp 6) ^ P₁ ≤ ((2 : ℝ) ^ 10) ^ P₁ :=
      pow_le_pow_left₀ (le_of_lt (Real.exp_pos 6)) he6 P₁
    rw [← pow_mul] at hpow
    calc (Real.exp 6) ^ P₁ * Real.exp 2
        ≤ (2 : ℝ) ^ (10 * P₁) * 9 := mul_le_mul hpow he2 (le_of_lt (Real.exp_pos 2)) (by positivity)
      _ = 9 * (2 : ℝ) ^ (10 * P₁) := mul_comm _ _
  have hPpow : (P₁ : ℝ) ≤ (2 : ℝ) ^ P₁ := by exact_mod_cast le_of_lt Nat.lt_two_pow_self
  have hP16 : (16 : ℝ) ≤ (P₁ : ℝ) := by exact_mod_cast hP
  have hlin : (132 * (P₁ : ℝ) + 6) + 4 ≤ 133 * (2 : ℝ) ^ P₁ := by linarith
  have h2pow : (2 : ℝ) ^ (10 * P₁) * (2 : ℝ) ^ P₁ = (2 : ℝ) ^ (11 * P₁) := by
    rw [← pow_add, show 10 * P₁ + P₁ = 11 * P₁ by ring]
  have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ (11 * P₁) := one_le_pow₀ (by norm_num)
  have hsub : (11 * P₁ + 24) - 3 = 11 * P₁ + 21 := by omega
  rw [hsub, pow_add]
  calc Real.exp (6 * (P₁ : ℝ) + 2) * ((132 * (P₁ : ℝ) + 6) + 4) + 5
      ≤ (9 * (2 : ℝ) ^ (10 * P₁)) * (133 * (2 : ℝ) ^ P₁) + 5 :=
        add_le_add (mul_le_mul hexp_le hlin (by positivity) (by positivity)) le_rfl
    _ = 1197 * (2 : ℝ) ^ (11 * P₁) + 5 := by
        calc (9 * (2 : ℝ) ^ (10 * P₁)) * (133 * (2 : ℝ) ^ P₁) + 5
            = 1197 * ((2 : ℝ) ^ (10 * P₁) * (2 : ℝ) ^ P₁) + 5 := by ring
          _ = 1197 * (2 : ℝ) ^ (11 * P₁) + 5 := by rw [h2pow]
    _ ≤ (2 : ℝ) ^ (11 * P₁) * (2 : ℝ) ^ 21 := by
        have : (2 : ℝ) ^ 21 = 2097152 := by norm_num
        linarith

/-- Fixed-point real approximation to `dExpandCoeff ℓ_d kOpt` at scale `2^B`. -/
def dExpandCoeffFixed (ℓ_d kOptNat B : ℕ) : ℤ :=
  if kOptNat = 0 then ((2 ^ B : ℕ) : ℤ) - twoPowNegFixed (ℓ_d + 1) B
  else -twoPowNegFixed (ℓ_d + 1 - (kOptNat - 1)) B

lemma dExpandCoeff_im (ℓ_d : ℕ) (kOpt : Option (Fin (ℓ_d + 1))) :
    (dExpandCoeff ℓ_d kOpt).im = 0 := by
  cases kOpt with
  | none =>
    unfold dExpandCoeff; dsimp only
    have hcast : (1 : ℂ) - (2 : ℂ) ^ (-(ℓ_d + 1 : ℤ)) = ((1 - (2 : ℝ) ^ (-(ℓ_d + 1 : ℤ)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.ofReal_im]
  | some k =>
    unfold dExpandCoeff; dsimp only
    have hcast : -((2 : ℂ) ^ ((k.val : ℤ) - (ℓ_d + 1 : ℤ))) =
        ((-(2 : ℝ) ^ ((k.val : ℤ) - (ℓ_d + 1 : ℤ)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.ofReal_im]

lemma dExpandCoeffFixed_err (ℓ_d : ℕ) (kOpt : Option (Fin (ℓ_d + 1))) (B : ℕ) :
    let kOptNat := match kOpt with | none => 0 | some k => k.val + 1
    |(dExpandCoeffFixed ℓ_d kOptNat B : ℝ) / (2 : ℝ) ^ B - (dExpandCoeff ℓ_d kOpt).re| ≤
      1 / (2 : ℝ) ^ B := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  cases kOpt with
  | none =>
    dsimp only [dExpandCoeffFixed, dExpandCoeff]
    simp only [↓reduceIte]
    have hre : ((1 : ℂ) - (2 : ℂ) ^ (-(ℓ_d + 1 : ℤ))).re = 1 - (2 : ℝ) ^ (-((ℓ_d + 1 : ℕ) : ℤ)) := by
      have hcast : (1 : ℂ) - (2 : ℂ) ^ (-(ℓ_d + 1 : ℤ)) =
          ((1 - (2 : ℝ) ^ (-((ℓ_d + 1 : ℕ) : ℤ)) : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.ofReal_re]
    rw [hre]
    have heq : ((((2 ^ B : ℕ) : ℤ) - twoPowNegFixed (ℓ_d + 1) B : ℤ) : ℝ) / (2 : ℝ) ^ B -
        (1 - (2 : ℝ) ^ (-((ℓ_d + 1 : ℕ) : ℤ))) =
        -((twoPowNegFixed (ℓ_d + 1) B : ℝ) / (2 : ℝ) ^ B - (2 : ℝ) ^ (-((ℓ_d + 1 : ℕ) : ℤ))) := by
      push_cast; field_simp [ne_of_gt h2pos]; ring
    rw [heq, abs_neg]
    exact twoPowNegFixed_err (ℓ_d + 1) B
  | some k =>
    dsimp only [dExpandCoeffFixed, dExpandCoeff]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hsub : (k.val : ℤ) - (ℓ_d + 1 : ℤ) = -((ℓ_d + 1 - k.val : ℕ) : ℤ) := by
      have := k.isLt; omega
    have hre : (-((2 : ℂ) ^ ((k.val : ℤ) - (ℓ_d + 1 : ℤ)))).re =
        -((2 : ℝ) ^ (-((ℓ_d + 1 - k.val : ℕ) : ℤ))) := by
      rw [hsub]
      have hcast : -((2 : ℂ) ^ (-((ℓ_d + 1 - k.val : ℕ) : ℤ))) =
          ((-((2 : ℝ) ^ (-((ℓ_d + 1 - k.val : ℕ) : ℤ))) : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.ofReal_re]
    rw [hre]
    have heq : ((-twoPowNegFixed (ℓ_d + 1 - k.val) B : ℤ) : ℝ) / (2 : ℝ) ^ B -
        -((2 : ℝ) ^ (-((ℓ_d + 1 - k.val : ℕ) : ℤ))) =
        -((twoPowNegFixed (ℓ_d + 1 - k.val) B : ℝ) / (2 : ℝ) ^ B -
          (2 : ℝ) ^ (-((ℓ_d + 1 - k.val : ℕ) : ℤ))) := by
      push_cast; ring
    rw [heq, abs_neg]
    exact twoPowNegFixed_err (ℓ_d + 1 - k.val) B

def dExpandCoeffFixedPad (ℓ_d kOptNat B : ℕ) (pad : List Bool) : ℤ :=
  if decide (kOptNat = 0) then
    ((if decide (B ≤ pad.length) then 2 ^ B else 0 : ℕ) : ℤ) - twoPowNegFixedPad (ℓ_d + 1) B pad
  else
    -twoPowNegFixedPad (ℓ_d + 1 - (kOptNat - 1)) B pad

lemma dExpandCoeffFixedPad_eq {ℓ_d kOptNat B : ℕ} {pad : List Bool} (h : B ≤ pad.length) :
    dExpandCoeffFixedPad ℓ_d kOptNat B pad = dExpandCoeffFixed ℓ_d kOptNat B := by
  unfold dExpandCoeffFixedPad dExpandCoeffFixed
  by_cases h0 : kOptNat = 0
  · simp [h0, h, twoPowNegFixedPad_eq h]
  · simp [h0, twoPowNegFixedPad_eq h]

private noncomputable def ptmDExpandCoeffFixedPadRaw :
    PTM2 (pairBitEnc nat3Enc boolListBitEnc) intBitEnc
      (fun p => dExpandCoeffFixedPad p.1.1 p.1.2.1 p.1.2.2 p.2) :=
  let mIn := PTM2.fst nat3Enc boolListBitEnc
  let mPad := PTM2.snd nat3Enc boolListBitEnc
  let mL := mIn.comp (PTM2.fst natEnc nat2Enc)
  let mK := (mIn.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let mB := (mIn.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let mL1 := mL.comp (PTM2.addConst 1)
  let mTrue := ((((mB.pair mPad).comp ptmTwoPowPad).comp PTM2.natToInt).pair
    (((mL1.pair mB).pair mPad).comp ptmTwoPowNegFixedPad)).comp PTM2.intSub
  let mS := (mL1.pair (mK.comp (PTM2.subConst 1))).comp PTM2.natSub
  let mFalse := (((mS.pair mB).pair mPad).comp ptmTwoPowNegFixedPad).comp PTM2.intNeg
  ((mK.comp PTM2.isZero).cond mTrue mFalse).weaken (fun _ => rfl)

noncomputable def tmDExpandCoeffFixedPad := ptmDExpandCoeffFixedPadRaw.spec
lemma polyTM2_dExpandCoeffFixedPad : PolyTM2 tmDExpandCoeffFixedPad := ptmDExpandCoeffFixedPadRaw.poly
attribute [irreducible] tmDExpandCoeffFixedPad
noncomputable def ptmDExpandCoeffFixedPad :
    PTM2 (pairBitEnc nat3Enc boolListBitEnc) intBitEnc
      (fun p => dExpandCoeffFixedPad p.1.1 p.1.2.1 p.1.2.2 p.2) :=
  ⟨tmDExpandCoeffFixedPad, polyTM2_dExpandCoeffFixedPad⟩

/-! ## Section 2: `phaseScalarApprox` — Certified Evaluator & `TM2Spec` -/

/-- Fixed-point exponent `2πi (1/2 + e^{iθ}) = (-2π sin θ) + i (π + 2π cos θ)` at scale `2^B`. -/
def phaseExpArgFixed (P₁ n₁ B : ℕ) : IntPair :=
  let piB := piFixed B
  let sc := sinCosFixed (cauchyAngleFixed P₁ n₁ B) B
  (-Int.fdiv (2 * piB * sc.2) ((2 ^ B : ℕ) : ℤ),
    piB + Int.fdiv (2 * piB * sc.1) ((2 ^ B : ℕ) : ℤ))

/-- Fixed-point real scalar `(1 / cauchyL1 P₁) * dExpandCoeff * η * t` at scale `2^B`. -/
def phaseRealPrefactorFixed (ℓ_d P₁ : ℕ) (σ₁ : PhaseTupleRaw) (B : ℕ) : ℤ :=
  let c := dExpandCoeffFixed ℓ_d σ₁.2.1 B
  let η := laplaceEtaFixed P₁ B
  let t := laplaceNodeFixed P₁ σ₁.2.2 B
  let ηt := Int.fdiv (η * t) ((2 ^ B : ℕ) : ℤ)
  let cηt := Int.fdiv (c * ηt) ((2 ^ B : ℕ) : ℤ)
  Int.fdiv cηt ((cauchyL1 P₁ : ℕ) : ℤ)

/-- Certified fixed-point approximation to `phaseScalar ℓ_d P₁ σ₁` at precision `2^(-P₂)`. -/
def phaseScalarApprox (ℓ_d P₁ : ℕ) (σ₁ : PhaseTupleRaw) (P₂ : ℕ) : IntPair :=
  let g := P₁ + 24
  let B := P₂ + g
  let r := phaseRealPrefactorFixed ℓ_d P₁ σ₁ B
  let e := cExpFixed B (phaseExpArgFixed P₁ σ₁.1 B)
  roundWeight g (cScaleFixed B r e)

private lemma phaseExpArg_exact_re_im (θ : ℝ) :
    let z₁ : ℂ := (1 / 2 : ℂ) + Complex.exp (Complex.I * (θ : ℂ))
    (2 * (Real.pi : ℂ) * Complex.I * z₁).re = -(2 * Real.pi * Real.sin θ) ∧
    (2 * (Real.pi : ℂ) * Complex.I * z₁).im = Real.pi + 2 * Real.pi * Real.cos θ := by
  intro z₁
  have h1 : Complex.exp (Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]; simp [Complex.ofReal_cos, Complex.ofReal_sin]
  dsimp only [z₁]; rw [h1]
  constructor
  · simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  · simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]; ring

private lemma phaseExpFixed_err {P₁ n₁ B : ℕ} (hP : 1 ≤ P₁) (hn : n₁ < cauchyL1 P₁) (hB : 8 ≤ B) :
    let θ : ℝ := cauchyAngle P₁ n₁
    let z₁ : ℂ := (1 / 2 : ℂ) + Complex.exp (Complex.I * (θ : ℂ))
    ‖roundedWeightOfPair B (cExpFixed B (phaseExpArgFixed P₁ n₁ B)) -
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z₁)‖ ≤ 540000 / (2 : ℝ) ^ B ∧
    expM (phaseExpArgFixed P₁ n₁ B).1 B ≤ 9 := by
  intro θ z₁
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have h2nat : 0 < 2 ^ B := by positivity
  have h2ge : (256 : ℝ) ≤ (2 : ℝ) ^ B := by
    calc (256 : ℝ) = (2 : ℝ) ^ 8 := by norm_num
      _ ≤ (2 : ℝ) ^ B := pow_le_pow_right₀ (by norm_num) hB
  set piB := piFixed B
  set sc := sinCosFixed (cauchyAngleFixed P₁ n₁ B) B
  have hpi : |(piB : ℝ) / (2 : ℝ) ^ B - Real.pi| ≤ 1 / (2 : ℝ) ^ B := by
    have := piFixed_spec B; rwa [zpow_neg, zpow_natCast, ← one_div] at this
  have hpi_le : |(piB : ℝ) / (2 : ℝ) ^ B| ≤ 4 := by
    have ht := abs_sub_abs_le_abs_sub ((piB : ℝ) / (2 : ℝ) ^ B) Real.pi
    rw [abs_of_pos Real.pi_pos] at ht
    have h1 : 1 / (2 : ℝ) ^ B ≤ 1 / 256 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2ge
    linarith [Real.pi_lt_d2]
  have hsc := sinCosFixed_cauchy_err hP hn (B := B)
  have hprod : ∀ (c_int : ℤ) (c : ℝ), |(c_int : ℝ) / (2 : ℝ) ^ B - c| ≤ 3 / (2 : ℝ) ^ B → |c| ≤ 1 →
      |((Int.fdiv (2 * piB * c_int) ((2 ^ B : ℕ) : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ B - 2 * Real.pi * c| ≤
        31 / (2 : ℝ) ^ B := by
    intro c_int c hc hcle
    have hf := abs_intFdiv_sub_div_le_one (2 * piB * c_int) h2nat
    have h1 : |((Int.fdiv (2 * piB * c_int) ((2 ^ B : ℕ) : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ B -
        2 * ((piB : ℝ) / (2 : ℝ) ^ B) * ((c_int : ℝ) / (2 : ℝ) ^ B)| ≤ 1 / (2 : ℝ) ^ B := by
      have heq : ((Int.fdiv (2 * piB * c_int) ((2 ^ B : ℕ) : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ B -
          2 * ((piB : ℝ) / (2 : ℝ) ^ B) * ((c_int : ℝ) / (2 : ℝ) ^ B) =
          (((Int.fdiv (2 * piB * c_int) ((2 ^ B : ℕ) : ℤ) : ℤ) : ℝ) -
            ((2 * piB * c_int : ℤ) : ℝ) / ((2 ^ B : ℕ) : ℝ)) / (2 : ℝ) ^ B := by
        push_cast; field_simp [ne_of_gt h2pos]
      rw [heq, abs_div, abs_of_pos h2pos]; exact div_le_div_of_nonneg_right hf (le_of_lt h2pos)
    have hchat : |(c_int : ℝ) / (2 : ℝ) ^ B| ≤ 2 := by
      have ht := abs_sub_abs_le_abs_sub ((c_int : ℝ) / (2 : ℝ) ^ B) c
      have h3 : 3 / (2 : ℝ) ^ B ≤ 3 / 256 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2ge
      linarith
    have h2 : |2 * ((piB : ℝ) / (2 : ℝ) ^ B) * ((c_int : ℝ) / (2 : ℝ) ^ B) - 2 * Real.pi * c| ≤
        28 / (2 : ℝ) ^ B := by
      have hsp : 2 * ((piB : ℝ) / (2 : ℝ) ^ B) * ((c_int : ℝ) / (2 : ℝ) ^ B) - 2 * Real.pi * c =
          2 * (((piB : ℝ) / (2 : ℝ) ^ B - Real.pi) * ((c_int : ℝ) / (2 : ℝ) ^ B) +
            Real.pi * ((c_int : ℝ) / (2 : ℝ) ^ B - c)) := by ring
      rw [hsp, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have htri := abs_add_le (((piB : ℝ) / (2 : ℝ) ^ B - Real.pi) * ((c_int : ℝ) / (2 : ℝ) ^ B))
        (Real.pi * ((c_int : ℝ) / (2 : ℝ) ^ B - c))
      rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos] at htri
      have ha : |(piB : ℝ) / (2 : ℝ) ^ B - Real.pi| * |(c_int : ℝ) / (2 : ℝ) ^ B| ≤ (1 / (2 : ℝ) ^ B) * 2 :=
        mul_le_mul hpi hchat (abs_nonneg _) (by positivity)
      have hb : Real.pi * |(c_int : ℝ) / (2 : ℝ) ^ B - c| ≤ 4 * (3 / (2 : ℝ) ^ B) :=
        mul_le_mul (le_of_lt Real.pi_lt_four) hc (abs_nonneg _) (by norm_num)
      have hsum : 2 * ((1 / (2 : ℝ) ^ B) * 2 + 4 * (3 / (2 : ℝ) ^ B)) = 28 / (2 : ℝ) ^ B := by ring
      linarith
    have htri := abs_sub_le (((Int.fdiv (2 * piB * c_int) ((2 ^ B : ℕ) : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ B)
      (2 * ((piB : ℝ) / (2 : ℝ) ^ B) * ((c_int : ℝ) / (2 : ℝ) ^ B)) (2 * Real.pi * c)
    have hsum : 1 / (2 : ℝ) ^ B + 28 / (2 : ℝ) ^ B ≤ 31 / (2 : ℝ) ^ B := by
      have : 1 / (2 : ℝ) ^ B + 28 / (2 : ℝ) ^ B = 29 / (2 : ℝ) ^ B := by ring
      rw [this]; exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt h2pos)
    linarith
  have hS := hprod sc.2 (Real.sin θ) hsc.2 (Real.abs_sin_le_one θ)
  have hC := hprod sc.1 (Real.cos θ) hsc.1 (Real.abs_cos_le_one θ)
  have hreim := phaseExpArg_exact_re_im θ
  have hre : |(roundedWeightOfPair B (phaseExpArgFixed P₁ n₁ B) - 2 * (Real.pi : ℂ) * Complex.I * z₁).re| ≤
      31 / (2 : ℝ) ^ B := by
    rw [Complex.sub_re, roundedWeightOfPair_re, hreim.1]
    have heq : ((phaseExpArgFixed P₁ n₁ B).1 : ℝ) / (2 : ℝ) ^ B - -(2 * Real.pi * Real.sin θ) =
        -(((Int.fdiv (2 * piB * sc.2) ((2 ^ B : ℕ) : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ B - 2 * Real.pi * Real.sin θ) := by
      unfold phaseExpArgFixed; dsimp only [piB, sc]; push_cast; ring
    rw [heq, abs_neg]; exact hS
  have him : |(roundedWeightOfPair B (phaseExpArgFixed P₁ n₁ B) - 2 * (Real.pi : ℂ) * Complex.I * z₁).im| ≤
      32 / (2 : ℝ) ^ B := by
    rw [Complex.sub_im, roundedWeightOfPair_im, hreim.2]
    have heq : ((phaseExpArgFixed P₁ n₁ B).2 : ℝ) / (2 : ℝ) ^ B - (Real.pi + 2 * Real.pi * Real.cos θ) =
        ((piB : ℝ) / (2 : ℝ) ^ B - Real.pi) +
        (((Int.fdiv (2 * piB * sc.1) ((2 ^ B : ℕ) : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ B - 2 * Real.pi * Real.cos θ) := by
      unfold phaseExpArgFixed; dsimp only [piB, sc]; push_cast; ring
    rw [heq]
    have htri := abs_add_le ((piB : ℝ) / (2 : ℝ) ^ B - Real.pi)
      (((Int.fdiv (2 * piB * sc.1) ((2 ^ B : ℕ) : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ B - 2 * Real.pi * Real.cos θ)
    have hsum : 1 / (2 : ℝ) ^ B + 31 / (2 : ℝ) ^ B = 32 / (2 : ℝ) ^ B := by ring
    linarith
  have harg_err : ‖roundedWeightOfPair B (phaseExpArgFixed P₁ n₁ B) - 2 * (Real.pi : ℂ) * Complex.I * z₁‖ ≤
      63 / (2 : ℝ) ^ B := by
    have hnorm := Complex.norm_le_abs_re_add_abs_im (roundedWeightOfPair B (phaseExpArgFixed P₁ n₁ B) -
      2 * (Real.pi : ℂ) * Complex.I * z₁)
    have hsum : 31 / (2 : ℝ) ^ B + 32 / (2 : ℝ) ^ B = 63 / (2 : ℝ) ^ B := by ring
    linarith
  have hre_abs_exact : |(2 * (Real.pi : ℂ) * Complex.I * z₁).re| ≤ 2 * Real.pi := by
    rw [hreim.1, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    calc 2 * Real.pi * |Real.sin θ| ≤ 2 * Real.pi * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) (by positivity)
      _ = 2 * Real.pi := mul_one _
  have h31 : 31 / (2 : ℝ) ^ B ≤ 1 / 2 := by
    have : 31 / (2 : ℝ) ^ B ≤ 31 / 256 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2ge
    linarith
  have hre_hat_le : ((phaseExpArgFixed P₁ n₁ B).1 : ℝ) / (2 : ℝ) ^ B ≤ 2 * Real.pi + 1 / 2 := by
    rw [Complex.sub_re, roundedWeightOfPair_re] at hre
    linarith [(abs_le.mp hre).2, (abs_le.mp hre_abs_exact).2]
  have hre_hat_abs : |((phaseExpArgFixed P₁ n₁ B).1 : ℝ) / (2 : ℝ) ^ B| ≤ 8 := by
    rw [Complex.sub_re, roundedWeightOfPair_re] at hre
    have hpi3 : 2 * Real.pi < 7 := by linarith [Real.pi_lt_d2]
    rw [abs_le]; constructor <;> linarith [(abs_le.mp hre).1, (abs_le.mp hre).2,
      (abs_le.mp hre_abs_exact).1, (abs_le.mp hre_abs_exact).2]
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ 4 := by
      rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hexp_bd : Real.exp (2 * Real.pi + 1 / 2) ≤ 8192 := by
    rw [Real.exp_add]
    have h2pi : Real.exp (2 * Real.pi) ≤ 4096 := by linarith [exp_two_pi_lt]
    calc Real.exp (2 * Real.pi) * Real.exp (1 / 2)
        ≤ 4096 * 2 := mul_le_mul h2pi hexp_half (le_of_lt (Real.exp_pos _)) (by norm_num)
      _ = 8192 := by norm_num
  constructor
  · have h1 := cExpFixed_err B (phaseExpArgFixed P₁ n₁ B)
    have h2 := norm_cexp_sub_cexp_le (roundedWeightOfPair B (phaseExpArgFixed P₁ n₁ B))
      (2 * (Real.pi : ℂ) * Complex.I * z₁)
    rw [roundedWeightOfPair_re] at h2
    have hmax : max (((phaseExpArgFixed P₁ n₁ B).1 : ℝ) / (2 : ℝ) ^ B)
        (2 * (Real.pi : ℂ) * Complex.I * z₁).re ≤ 2 * Real.pi + 1 / 2 :=
      max_le hre_hat_le (by linarith [(abs_le.mp hre_abs_exact).2])
    have hexp1 : Real.exp (((phaseExpArgFixed P₁ n₁ B).1 : ℝ) / (2 : ℝ) ^ B) ≤ 8192 :=
      le_trans (Real.exp_le_exp.mpr hre_hat_le) hexp_bd
    have hexp2 : Real.exp (max (((phaseExpArgFixed P₁ n₁ B).1 : ℝ) / (2 : ℝ) ^ B)
        (2 * (Real.pi : ℂ) * Complex.I * z₁).re) ≤ 8192 :=
      le_trans (Real.exp_le_exp.mpr hmax) hexp_bd
    have hlip : ‖Complex.exp (roundedWeightOfPair B (phaseExpArgFixed P₁ n₁ B)) -
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z₁)‖ ≤ 8192 * (63 / (2 : ℝ) ^ B) :=
      le_trans h2 (mul_le_mul hexp2 harg_err (norm_nonneg _) (by positivity))
    have h1' : (2 * Real.exp (((phaseExpArgFixed P₁ n₁ B).1 : ℝ) / (2 : ℝ) ^ B) + 5) / (2 : ℝ) ^ B ≤
        16389 / (2 : ℝ) ^ B := div_le_div_of_nonneg_right (by linarith) (le_of_lt h2pos)
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (roundedWeightOfPair B (cExpFixed B (phaseExpArgFixed P₁ n₁ B)))
      (Complex.exp (roundedWeightOfPair B (phaseExpArgFixed P₁ n₁ B)))
      (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z₁))
    have hsum : 16389 / (2 : ℝ) ^ B + 8192 * (63 / (2 : ℝ) ^ B) ≤ 540000 / (2 : ℝ) ^ B := by
      have : 16389 / (2 : ℝ) ^ B + 8192 * (63 / (2 : ℝ) ^ B) = 532485 / (2 : ℝ) ^ B := by ring
      rw [this]; exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt h2pos)
    linarith
  · exact expM_le_of_div_abs_le (R := 8) (by simpa using hre_hat_abs)

private lemma fdiv_mul_err {B : ℕ} {a b : ℤ} {x y ea eb ax by_ : ℝ}
    (hea : |(a : ℝ) / (2 : ℝ) ^ B - x| ≤ ea) (heb : |(b : ℝ) / (2 : ℝ) ^ B - y| ≤ eb)
    (hax : |(a : ℝ) / (2 : ℝ) ^ B| ≤ ax) (hby : |y| ≤ by_) (hax0 : 0 ≤ ax) :
    |((Int.fdiv (a * b) ((2 ^ B : ℕ) : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ B - x * y| ≤
      1 / (2 : ℝ) ^ B + ax * eb + ea * by_ := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have h2nat : 0 < 2 ^ B := by positivity
  have hf := abs_intFdiv_sub_div_le_one (a * b) h2nat
  have h1 : |((Int.fdiv (a * b) ((2 ^ B : ℕ) : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ B -
      ((a : ℝ) / (2 : ℝ) ^ B) * ((b : ℝ) / (2 : ℝ) ^ B)| ≤ 1 / (2 : ℝ) ^ B := by
    have heq : ((Int.fdiv (a * b) ((2 ^ B : ℕ) : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ B -
        ((a : ℝ) / (2 : ℝ) ^ B) * ((b : ℝ) / (2 : ℝ) ^ B) =
        (((Int.fdiv (a * b) ((2 ^ B : ℕ) : ℤ) : ℤ) : ℝ) -
          ((a * b : ℤ) : ℝ) / ((2 ^ B : ℕ) : ℝ)) / (2 : ℝ) ^ B := by
      push_cast; field_simp [ne_of_gt h2pos]
    rw [heq, abs_div, abs_of_pos h2pos]; exact div_le_div_of_nonneg_right hf (le_of_lt h2pos)
  have h2 : |((a : ℝ) / (2 : ℝ) ^ B) * ((b : ℝ) / (2 : ℝ) ^ B) - x * y| ≤ ax * eb + ea * by_ := by
    have hsp : ((a : ℝ) / (2 : ℝ) ^ B) * ((b : ℝ) / (2 : ℝ) ^ B) - x * y =
        ((a : ℝ) / (2 : ℝ) ^ B) * ((b : ℝ) / (2 : ℝ) ^ B - y) +
        ((a : ℝ) / (2 : ℝ) ^ B - x) * y := by ring
    rw [hsp]
    calc |_ + _| ≤ |((a : ℝ) / (2 : ℝ) ^ B) * ((b : ℝ) / (2 : ℝ) ^ B - y)| +
          |((a : ℝ) / (2 : ℝ) ^ B - x) * y| := abs_add_le _ _
      _ = |(a : ℝ) / (2 : ℝ) ^ B| * |(b : ℝ) / (2 : ℝ) ^ B - y| +
          |(a : ℝ) / (2 : ℝ) ^ B - x| * |y| := by rw [abs_mul, abs_mul]
      _ ≤ ax * eb + ea * by_ :=
          add_le_add (mul_le_mul hax heb (abs_nonneg _) hax0)
            (mul_le_mul hea hby (abs_nonneg _) (le_trans (abs_nonneg _) hea))
  have htri := abs_sub_le (((Int.fdiv (a * b) ((2 ^ B : ℕ) : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ B)
    (((a : ℝ) / (2 : ℝ) ^ B) * ((b : ℝ) / (2 : ℝ) ^ B)) (x * y)
  linarith only [h1, h2, htri]

private lemma fdiv_nat_err {B m : ℕ} {a : ℤ} {x ea : ℝ} (hm : 0 < m)
    (hea : |(a : ℝ) / (2 : ℝ) ^ B - x| ≤ ea) :
    |((Int.fdiv a (m : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ B - x / (m : ℝ)| ≤ 1 / (2 : ℝ) ^ B + ea := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hf := abs_intFdiv_sub_div_le_one a hm
  have h1 : |((Int.fdiv a (m : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ B - ((a : ℝ) / (2 : ℝ) ^ B) / (m : ℝ)| ≤
      1 / (2 : ℝ) ^ B := by
    have heq : ((Int.fdiv a (m : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ B - ((a : ℝ) / (2 : ℝ) ^ B) / (m : ℝ) =
        (((Int.fdiv a (m : ℤ) : ℤ) : ℝ) - (a : ℝ) / (m : ℝ)) / (2 : ℝ) ^ B := by
      field_simp [ne_of_gt h2pos, ne_of_gt hmR]
    rw [heq, abs_div, abs_of_pos h2pos]; exact div_le_div_of_nonneg_right hf (le_of_lt h2pos)
  have h2 : |((a : ℝ) / (2 : ℝ) ^ B) / (m : ℝ) - x / (m : ℝ)| ≤ ea := by
    rw [← sub_div, abs_div, abs_of_pos hmR]
    exact le_trans (div_le_self (abs_nonneg _) hm1) hea
  have htri := abs_sub_le (((Int.fdiv a (m : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ B)
    (((a : ℝ) / (2 : ℝ) ^ B) / (m : ℝ)) (x / (m : ℝ))
  linarith only [h1, h2, htri]

private lemma phaseRealPrefactorFixed_err {ℓ_d P₁ B : ℕ} (hP : 16 ≤ P₁) (σ₁ : PhaseTuple ℓ_d P₁)
    (hB : P₁ + 24 ≤ B) :
    let r_exact : ℝ := (1 / (cauchyL1 P₁ : ℝ)) * (dExpandCoeff ℓ_d σ₁.2.1).re *
      laplaceEta P₁ * laplaceNode P₁ σ₁.2.2.val
    |(phaseRealPrefactorFixed ℓ_d P₁ (phaseTupleToRaw σ₁) B : ℝ) / (2 : ℝ) ^ B - r_exact| ≤
      (120 * (P₁ : ℝ) + 14) / (2 : ℝ) ^ B ∧
    |(phaseRealPrefactorFixed ℓ_d P₁ (phaseTupleToRaw σ₁) B : ℝ) / (2 : ℝ) ^ B| ≤ 7 := by
  intro r_exact
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have hL1pos : 0 < cauchyL1 P₁ := cauchyL1_pos hP
  have hL1ge1 : (1 : ℝ) ≤ (cauchyL1 P₁ : ℝ) := by exact_mod_cast hL1pos
  have hc_abs : |(dExpandCoeff ℓ_d σ₁.2.1).re| ≤ 1 :=
    le_trans (Complex.abs_re_le_norm _) (norm_dExpandCoeff_le_one ℓ_d σ₁.2.1)
  have hη_pos : 0 < laplaceEta P₁ := laplaceEta_pos hP
  have hη_le : laplaceEta P₁ ≤ 1 / (P₁ : ℝ) := (laplaceEta_bounds hP).2
  have hη_le1 : laplaceEta P₁ ≤ 1 :=
    le_trans hη_le (div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ P₁)) (by positivity))
  have ht_pos : 0 < laplaceNode P₁ σ₁.2.2.val := laplaceNode_pos P₁ σ₁.2.2.val
  have ht_le : laplaceNode P₁ σ₁.2.2.val ≤ 6 * (P₁ : ℝ) := le_of_lt (laplaceNode_lt hP σ₁.2.2.isLt)
  have hηt_le : laplaceEta P₁ * laplaceNode P₁ σ₁.2.2.val ≤ 6 := by
    have hPpos : (0 : ℝ) < (P₁ : ℝ) := by positivity
    calc laplaceEta P₁ * laplaceNode P₁ σ₁.2.2.val ≤ (1 / (P₁ : ℝ)) * (6 * (P₁ : ℝ)) :=
          mul_le_mul hη_le ht_le (le_of_lt ht_pos) (by positivity)
      _ = 6 := by field_simp [ne_of_gt hPpos]
  have hPpow : (P₁ : ℝ) ≤ (2 : ℝ) ^ P₁ := by exact_mod_cast le_of_lt Nat.lt_two_pow_self
  have h2B_ge : (2 : ℝ) ^ 24 * (2 : ℝ) ^ P₁ ≤ (2 : ℝ) ^ B := by
    calc (2 : ℝ) ^ 24 * (2 : ℝ) ^ P₁ = (2 : ℝ) ^ (P₁ + 24) := by rw [← pow_add, add_comm]
      _ ≤ (2 : ℝ) ^ B := pow_le_pow_right₀ (by norm_num) hB
  have h2B_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ B := by
    have h1P : (1 : ℝ) ≤ (2 : ℝ) ^ P₁ := one_le_pow₀ (by norm_num)
    have h24 : (2 : ℝ) ^ 24 = 16777216 := by norm_num
    nlinarith only [h1P, h24, h2B_ge]
  have hc_err : |(dExpandCoeffFixed ℓ_d (phaseTupleToRaw σ₁).2.1 B : ℝ) / (2 : ℝ) ^ B -
      (dExpandCoeff ℓ_d σ₁.2.1).re| ≤ 1 / (2 : ℝ) ^ B := dExpandCoeffFixed_err ℓ_d σ₁.2.1 B
  have hη_err := laplaceEtaFixed_err hP B
  have ht_err := laplaceNodeFixed_err hP σ₁.2.2.isLt (by omega : 2 ≤ B)
  have hη_hat : |(laplaceEtaFixed P₁ B : ℝ) / (2 : ℝ) ^ B| ≤ 2 := by
    have ht := abs_sub_abs_le_abs_sub ((laplaceEtaFixed P₁ B : ℝ) / (2 : ℝ) ^ B) (laplaceEta P₁)
    rw [abs_of_pos hη_pos] at ht
    have h2l : 2 / (2 : ℝ) ^ B ≤ 1 := div_le_one_of_le₀ h2B_ge2 (le_of_lt h2pos)
    linarith only [ht, hη_err, hη_le1, h2l]
  have hηt_err : |((Int.fdiv (laplaceEtaFixed P₁ B * laplaceNodeFixed P₁ σ₁.2.2.val B)
      ((2 ^ B : ℕ) : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ B - laplaceEta P₁ * laplaceNode P₁ σ₁.2.2.val| ≤
      (60 * (P₁ : ℝ) + 3) / (2 : ℝ) ^ B := by
    have h1 := fdiv_mul_err (by_ := 6 * (P₁ : ℝ)) hη_err ht_err hη_hat
      (by rw [abs_of_pos ht_pos]; exact ht_le) (by norm_num)
    have hsum : 1 / (2 : ℝ) ^ B + 2 * ((24 * (P₁ : ℝ) + 1) / (2 : ℝ) ^ B) +
        (2 / (2 : ℝ) ^ B) * (6 * (P₁ : ℝ)) = (60 * (P₁ : ℝ) + 3) / (2 : ℝ) ^ B := by ring
    linarith only [h1, hsum]
  have hc_hat : |(dExpandCoeffFixed ℓ_d (phaseTupleToRaw σ₁).2.1 B : ℝ) / (2 : ℝ) ^ B| ≤ 2 := by
    have ht := abs_sub_abs_le_abs_sub ((dExpandCoeffFixed ℓ_d (phaseTupleToRaw σ₁).2.1 B : ℝ) / (2 : ℝ) ^ B)
      (dExpandCoeff ℓ_d σ₁.2.1).re
    have h1l : 1 / (2 : ℝ) ^ B ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (le_of_lt h2pos)
    linarith only [ht, hc_err, hc_abs, h1l]
  have hcηt_err : |((Int.fdiv (dExpandCoeffFixed ℓ_d (phaseTupleToRaw σ₁).2.1 B *
      Int.fdiv (laplaceEtaFixed P₁ B * laplaceNodeFixed P₁ σ₁.2.2.val B) ((2 ^ B : ℕ) : ℤ))
      ((2 ^ B : ℕ) : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ B -
      (dExpandCoeff ℓ_d σ₁.2.1).re * (laplaceEta P₁ * laplaceNode P₁ σ₁.2.2.val)| ≤
      (120 * (P₁ : ℝ) + 13) / (2 : ℝ) ^ B := by
    have h1 := fdiv_mul_err (by_ := 6) hc_err hηt_err hc_hat
      (by rw [abs_of_pos (mul_pos hη_pos ht_pos)]; exact hηt_le) (by norm_num)
    have hsum : 1 / (2 : ℝ) ^ B + 2 * ((60 * (P₁ : ℝ) + 3) / (2 : ℝ) ^ B) +
        (1 / (2 : ℝ) ^ B) * 6 = (120 * (P₁ : ℝ) + 13) / (2 : ℝ) ^ B := by ring
    linarith only [h1, hsum]
  have hr_err : |(phaseRealPrefactorFixed ℓ_d P₁ (phaseTupleToRaw σ₁) B : ℝ) / (2 : ℝ) ^ B - r_exact| ≤
      (120 * (P₁ : ℝ) + 14) / (2 : ℝ) ^ B := by
    have h1 := fdiv_nat_err hL1pos hcηt_err
    have hreq : ((dExpandCoeff ℓ_d σ₁.2.1).re * (laplaceEta P₁ * laplaceNode P₁ σ₁.2.2.val)) /
        (cauchyL1 P₁ : ℝ) = r_exact := by dsimp only [r_exact]; ring
    rw [hreq] at h1
    have hsum : 1 / (2 : ℝ) ^ B + (120 * (P₁ : ℝ) + 13) / (2 : ℝ) ^ B =
        (120 * (P₁ : ℝ) + 14) / (2 : ℝ) ^ B := by ring
    change |((Int.fdiv (Int.fdiv (dExpandCoeffFixed ℓ_d (phaseTupleToRaw σ₁).2.1 B *
      Int.fdiv (laplaceEtaFixed P₁ B * laplaceNodeFixed P₁ σ₁.2.2.val B) ((2 ^ B : ℕ) : ℤ))
      ((2 ^ B : ℕ) : ℤ)) ((cauchyL1 P₁ : ℕ) : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ B - r_exact| ≤ _
    linarith only [h1, hsum]
  have hr_abs : |r_exact| ≤ 6 := by
    have hrew : r_exact = (1 / (cauchyL1 P₁ : ℝ)) * ((dExpandCoeff ℓ_d σ₁.2.1).re *
        (laplaceEta P₁ * laplaceNode P₁ σ₁.2.2.val)) := by dsimp only [r_exact]; ring
    rw [hrew, abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 1 / (cauchyL1 P₁ : ℝ) by positivity),
      abs_of_pos (mul_pos hη_pos ht_pos)]
    have h1L : 1 / (cauchyL1 P₁ : ℝ) ≤ 1 := div_le_one_of_le₀ hL1ge1 (by positivity)
    calc (1 / (cauchyL1 P₁ : ℝ)) * (|(dExpandCoeff ℓ_d σ₁.2.1).re| * (laplaceEta P₁ * laplaceNode P₁ σ₁.2.2.val))
        ≤ 1 * (1 * 6) := mul_le_mul h1L (mul_le_mul hc_abs hηt_le (le_of_lt (mul_pos hη_pos ht_pos)) zero_le_one)
          (by positivity) zero_le_one
      _ = 6 := by norm_num
  refine ⟨hr_err, ?_⟩
  have ht := abs_sub_abs_le_abs_sub ((phaseRealPrefactorFixed ℓ_d P₁ (phaseTupleToRaw σ₁) B : ℝ) / (2 : ℝ) ^ B) r_exact
  have hle1 : (120 * (P₁ : ℝ) + 14) / (2 : ℝ) ^ B ≤ 1 := by
    rw [div_le_one h2pos]
    have hP16 : (16 : ℝ) ≤ (P₁ : ℝ) := by exact_mod_cast hP
    have h24 : (2 : ℝ) ^ 24 = 16777216 := by norm_num
    nlinarith only [hP16, hPpow, h2B_ge, h24]
  linarith only [ht, hr_err, hr_abs, hle1]

/-- Certified error bound for `phaseScalarApprox`: within `2^(-P₂)` of `phaseScalar ℓ_d P₁ σ₁`. -/
theorem phaseScalarApprox_err {ℓ_d P₁ : ℕ} (hP : 16 ≤ P₁) (σ₁ : PhaseTuple ℓ_d P₁) (P₂ : ℕ) :
    ‖roundedWeightOfPair P₂ (phaseScalarApprox ℓ_d P₁ (phaseTupleToRaw σ₁) P₂) -
      phaseScalar ℓ_d P₁ σ₁‖ ≤ (2 : ℝ) ^ (-(P₂ : ℤ)) := by
  set g := P₁ + 24
  set B := P₂ + g
  have hB8 : 8 ≤ B := by omega
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  set r_exact : ℝ := (1 / (cauchyL1 P₁ : ℝ)) * (dExpandCoeff ℓ_d σ₁.2.1).re *
    laplaceEta P₁ * laplaceNode P₁ σ₁.2.2.val
  set θ : ℝ := cauchyAngle P₁ σ₁.1.val
  set z₁ : ℂ := (1 / 2 : ℂ) + Complex.exp (Complex.I * (θ : ℂ))
  set e_exact : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z₁)
  have hps_eq : phaseScalar ℓ_d P₁ σ₁ = (r_exact : ℂ) * e_exact := by
    set c_ex := (dExpandCoeff ℓ_d σ₁.2.1).re
    have hdc : dExpandCoeff ℓ_d σ₁.2.1 = (c_ex : ℂ) := by
      apply Complex.ext <;> simp [c_ex, dExpandCoeff_im]
    unfold phaseScalar
    dsimp only [r_exact, e_exact, θ, z₁]
    rw [hdc, Complex.ofReal_re]; push_cast; ring
  have hPpow : (P₁ : ℝ) ≤ (2 : ℝ) ^ P₁ := by exact_mod_cast le_of_lt Nat.lt_two_pow_self
  have hpref := phaseRealPrefactorFixed_err (B := B) hP σ₁ (by omega)
  set r_i := phaseRealPrefactorFixed ℓ_d P₁ (phaseTupleToRaw σ₁) B
  set e_i := cExpFixed B (phaseExpArgFixed P₁ σ₁.1.val B)
  have hr_err : |(r_i : ℝ) / (2 : ℝ) ^ B - r_exact| ≤ (120 * (P₁ : ℝ) + 14) / (2 : ℝ) ^ B := hpref.1
  have hr_hat : |(r_i : ℝ) / (2 : ℝ) ^ B| ≤ 7 := hpref.2
  have hexp_err := (phaseExpFixed_err (by omega : 1 ≤ P₁) σ₁.1.isLt hB8).1
  have he_norm : ‖e_exact‖ ≤ 4096 := by
    dsimp only [e_exact]; rw [Complex.norm_exp, (phaseExpArg_exact_re_im θ).1]
    have hre_le : -(2 * Real.pi * Real.sin θ) ≤ 2 * Real.pi := by nlinarith [Real.neg_one_le_sin θ, Real.pi_pos]
    exact le_trans (Real.exp_le_exp.mpr hre_le) (le_of_lt (by simpa [show (2 : ℝ) ^ 12 = 4096 by norm_num] using exp_two_pi_lt))
  have hsc_err := cScaleFixed_err B r_i e_i
  have hprod_err : ‖(((r_i : ℝ) / (2 : ℝ) ^ B : ℝ) : ℂ) * roundedWeightOfPair B e_i - (r_exact : ℂ) * e_exact‖ ≤
      (491520 * (P₁ : ℝ) + 3900000) / (2 : ℝ) ^ B := by
    have hsp : (((r_i : ℝ) / (2 : ℝ) ^ B : ℝ) : ℂ) * roundedWeightOfPair B e_i - (r_exact : ℂ) * e_exact =
        (((r_i : ℝ) / (2 : ℝ) ^ B : ℝ) : ℂ) * (roundedWeightOfPair B e_i - e_exact) +
        (((r_i : ℝ) / (2 : ℝ) ^ B - r_exact : ℝ) : ℂ) * e_exact := by push_cast; ring
    rw [hsp]
    calc ‖_ + _‖ ≤ ‖(((r_i : ℝ) / (2 : ℝ) ^ B : ℝ) : ℂ) * (roundedWeightOfPair B e_i - e_exact)‖ +
          ‖(((r_i : ℝ) / (2 : ℝ) ^ B - r_exact : ℝ) : ℂ) * e_exact‖ := norm_add_le _ _
      _ = |(r_i : ℝ) / (2 : ℝ) ^ B| * ‖roundedWeightOfPair B e_i - e_exact‖ +
          |(r_i : ℝ) / (2 : ℝ) ^ B - r_exact| * ‖e_exact‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ 7 * (540000 / (2 : ℝ) ^ B) + ((120 * (P₁ : ℝ) + 14) / (2 : ℝ) ^ B) * 4096 :=
            add_le_add (mul_le_mul hr_hat hexp_err (norm_nonneg _) (by norm_num))
              (mul_le_mul hr_err he_norm (norm_nonneg _) (by positivity))
      _ ≤ (491520 * (P₁ : ℝ) + 3900000) / (2 : ℝ) ^ B := by
            have : 7 * (540000 / (2 : ℝ) ^ B) + ((120 * (P₁ : ℝ) + 14) / (2 : ℝ) ^ B) * 4096 =
                (491520 * (P₁ : ℝ) + 3837344) / (2 : ℝ) ^ B := by ring
            rw [this]; exact div_le_div_of_nonneg_right (by linarith) (le_of_lt h2pos)
  have hpre : ‖roundedWeightOfPair (P₂ + g) (cScaleFixed B r_i e_i) - phaseScalar ℓ_d P₁ σ₁‖ ≤
      (2 : ℝ) ^ (-((P₂ + 3 : ℕ) : ℤ)) := by
    rw [hps_eq]
    have htri := norm_sub_le_norm_sub_add_norm_sub (roundedWeightOfPair B (cScaleFixed B r_i e_i))
      ((((r_i : ℝ) / (2 : ℝ) ^ B : ℝ) : ℂ) * roundedWeightOfPair B e_i) ((r_exact : ℂ) * e_exact)
    have hnum : (2 + (491520 * (P₁ : ℝ) + 3900000)) ≤ (2 : ℝ) ^ (g - 3) := by
      have hP16 : (16 : ℝ) ≤ (P₁ : ℝ) := by exact_mod_cast hP
      have hg : g - 3 = P₁ + 21 := by omega
      rw [hg, pow_add]
      have h21 : (2 : ℝ) ^ 21 = 2097152 := by norm_num
      nlinarith only [hP16, hPpow, h21]
    have hpow_rhs : (2 : ℝ) ^ (g - 3) / (2 : ℝ) ^ B = (2 : ℝ) ^ (-((P₂ + 3 : ℕ) : ℤ)) := by
      rw [zpow_neg, zpow_natCast, show B = (P₂ + 3) + (g - 3) by omega, pow_add]
      field_simp [ne_of_gt (by positivity : (0 : ℝ) < (2 : ℝ) ^ (g - 3)),
        ne_of_gt (by positivity : (0 : ℝ) < (2 : ℝ) ^ (P₂ + 3))]
    have hsum : 2 / (2 : ℝ) ^ B + (491520 * (P₁ : ℝ) + 3900000) / (2 : ℝ) ^ B =
        (2 + (491520 * (P₁ : ℝ) + 3900000)) / (2 : ℝ) ^ B := by ring
    calc ‖roundedWeightOfPair B (cScaleFixed B r_i e_i) - (r_exact : ℂ) * e_exact‖
        ≤ (2 + (491520 * (P₁ : ℝ) + 3900000)) / (2 : ℝ) ^ B := by linarith only [htri, hsc_err, hprod_err, hsum]
      _ ≤ (2 : ℝ) ^ (g - 3) / (2 : ℝ) ^ B := div_le_div_of_nonneg_right hnum (le_of_lt h2pos)
      _ = (2 : ℝ) ^ (-((P₂ + 3 : ℕ) : ℤ)) := hpow_rhs
  have hdef : phaseScalarApprox ℓ_d P₁ (phaseTupleToRaw σ₁) P₂ = roundWeight g (cScaleFixed B r_i e_i) := rfl
  rw [hdef]
  exact (roundWeight_five_eighths P₂ g (cScaleFixed B r_i e_i) (phaseScalar ℓ_d P₁ σ₁) hpre).2.2

/-- Input type `(ℓ_d, (P₁, (σ₁, P₂)))` for `tmPhaseScalarApprox`. -/
abbrev PhaseScalarIn := ℕ × (ℕ × (PhaseTupleRaw × ℕ))
abbrev phaseScalarInEnc : PhaseScalarIn → List Bool :=
  pairBitEnc natEnc (pairBitEnc natEnc (pairBitEnc phaseTupleRawEnc natEnc))

def phaseExpArgFixedPad (P₁ n₁ B : ℕ) (pad : List Bool) : IntPair :=
  let piB := if decide (B ≤ pad.length) then piFixed B else 0
  let θ := cauchyAngleFixedPad P₁ n₁ B pad
  let sc := if decide (B ≤ pad.length) then sinCosFixed θ B else (0, 0)
  (-Int.fdiv (2 * piB * sc.2) ((2 ^ B : ℕ) : ℤ),
    piB + Int.fdiv (2 * piB * sc.1) ((2 ^ B : ℕ) : ℤ))

def phaseRealPrefactorFixedPad (ℓ_d P₁ : ℕ) (σ₁ : PhaseTupleRaw) (B : ℕ) (pad : List Bool) : ℤ :=
  let c := dExpandCoeffFixedPad ℓ_d σ₁.2.1 B pad
  let η := laplaceEtaFixedPad P₁ B pad
  let t := laplaceNodeFixedPad P₁ σ₁.2.2 B pad
  let ηt := Int.fdiv (η * t) ((2 ^ B : ℕ) : ℤ)
  let cηt := Int.fdiv (c * ηt) ((2 ^ B : ℕ) : ℤ)
  Int.fdiv cηt ((cauchyL1 P₁ : ℕ) : ℤ)

def phaseScalarApproxPad (inp : PhaseScalarIn) (pad : List Bool) : IntPair :=
  let ℓ_d := inp.1; let P₁ := inp.2.1; let σ₁ := inp.2.2.1; let P₂ := inp.2.2.2
  let g := P₁ + 24
  let B := P₂ + g
  let r := phaseRealPrefactorFixedPad ℓ_d P₁ σ₁ B pad
  let e := cExpFixedPad B (phaseExpArgFixedPad P₁ σ₁.1 B pad) pad
  roundWeightPad g (cScaleFixed B r e) pad

def phaseScalarPadLen (inp : PhaseScalarIn) : ℕ :=
  inp.2.2.2 + 4 * inp.2.1 + 40

lemma phaseScalarApproxPad_eq {ℓ_d P₁ : ℕ} (hP : 16 ≤ P₁) (σ₁ : PhaseTuple ℓ_d P₁) (P₂ : ℕ)
    {pad : List Bool} (hpad : phaseScalarPadLen (ℓ_d, (P₁, (phaseTupleToRaw σ₁, P₂))) ≤ pad.length) :
    phaseScalarApproxPad (ℓ_d, (P₁, (phaseTupleToRaw σ₁, P₂))) pad =
      phaseScalarApprox ℓ_d P₁ (phaseTupleToRaw σ₁) P₂ := by
  dsimp only [phaseScalarPadLen] at hpad
  unfold phaseScalarApproxPad phaseScalarApprox phaseRealPrefactorFixedPad phaseRealPrefactorFixed
    phaseExpArgFixedPad phaseExpArgFixed phaseTupleToRaw
  dsimp only
  set g := P₁ + 24; set B := P₂ + g
  have hB : B ≤ pad.length := by omega
  have hB2 : B + 2 ≤ pad.length := by omega
  have hnode : B + (3 * P₁ + 3) ≤ pad.length := by omega
  rw [dExpandCoeffFixedPad_eq hB, laplaceEtaFixedPad_eq hB,
    laplaceNodeFixedPad_eq hP σ₁.2.2.isLt hnode, cauchyAngleFixedPad_eq hB2]
  simp only [hB, decide_true, ↓reduceIte]
  have hexpM := (phaseExpFixed_err (by omega : 1 ≤ P₁) σ₁.1.isLt (by omega : 8 ≤ B)).2
  unfold phaseExpArgFixed at hexpM; dsimp only at hexpM
  rw [cExpFixedPad_eq (by dsimp only; omega), roundWeightPad_eq (by omega)]

private noncomputable def ptmPhaseScalarApproxPadRaw :
    PTM2 (pairBitEnc phaseScalarInEnc boolListBitEnc) intPairEnc
      (fun p => phaseScalarApproxPad p.1 p.2) :=
  let pe := pairBitEnc phaseScalarInEnc boolListBitEnc
  let mIn := PTM2.fst phaseScalarInEnc boolListBitEnc
  let mPad := PTM2.snd phaseScalarInEnc boolListBitEnc
  let mLd := mIn.comp (PTM2.fst natEnc (pairBitEnc natEnc (pairBitEnc phaseTupleRawEnc natEnc)))
  let mRest := mIn.comp (PTM2.snd natEnc (pairBitEnc natEnc (pairBitEnc phaseTupleRawEnc natEnc)))
  let mP1 := mRest.comp (PTM2.fst natEnc (pairBitEnc phaseTupleRawEnc natEnc))
  let mSP := mRest.comp (PTM2.snd natEnc (pairBitEnc phaseTupleRawEnc natEnc))
  let mSig := mSP.comp (PTM2.fst phaseTupleRawEnc natEnc)
  let mP2 := mSP.comp (PTM2.snd phaseTupleRawEnc natEnc)
  let mN1 := mSig.comp (PTM2.fst natEnc nat2Enc)
  let mK := (mSig.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let mNu := (mSig.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let mG := mP1.comp (PTM2.addConst 24)
  let mB := (mP2.pair mG).comp PTM2.natAdd
  let mC := ((mLd.pair (mK.pair mB)).pair mPad).comp ptmDExpandCoeffFixedPad
  let mEta := ((mP1.pair mB).pair mPad).comp ptmLaplaceEtaFixedPad
  let mT := ((mP1.pair (mNu.pair mB)).pair mPad).comp ptmLaplaceNodeFixedPad
  let mEtaT := (((mEta.pair mT).comp PTM2.intMul).pair mB).comp PTM2.intShiftR
  let mCEtaT := (((mC.pair mEtaT).comp PTM2.intMul).pair mB).comp PTM2.intShiftR
  let mL1 := (((PTM2.const pe natEnc 24).pair mP1).comp PTM2.natMul).comp PTM2.natToInt
  let mR := (mCEtaT.pair mL1).comp PTM2.intDivFloor
  let mPi := (mB.pair mPad).comp ptmPiFixedPad
  let mTh := ((mP1.pair (mN1.pair mB)).pair mPad).comp ptmCauchyAngleFixedPad
  let mSC := ((mTh.pair mB).pair mPad).comp ptmSinCosFixedPad
  let mSC1 := mSC.comp (PTM2.fst intBitEnc intBitEnc)
  let mSC2 := mSC.comp (PTM2.snd intBitEnc intBitEnc)
  let m2Pi := ((PTM2.const pe intBitEnc 2).pair mPi).comp PTM2.intMul
  let mReArg := ((((m2Pi.pair mSC2).comp PTM2.intMul).pair mB).comp PTM2.intShiftR).comp PTM2.intNeg
  let mImArg := (mPi.pair ((((m2Pi.pair mSC1).comp PTM2.intMul).pair mB).comp PTM2.intShiftR)).comp PTM2.intAdd
  let mExp := ((mB.pair (mReArg.pair mImArg)).pair mPad).comp ptmCExpFixedPad
  let mProd := (mB.pair (mR.pair mExp)).comp ptmCScaleFixed
  ((mG.pair mProd).pair mPad).comp ptmRoundWeightPad |>.weaken (fun _ => rfl)

/-- Padded `PolyTM2` machine for `phaseScalarApproxPad`. -/
noncomputable def tmPhaseScalarApproxPad := ptmPhaseScalarApproxPadRaw.spec
theorem polyTM2_phaseScalarApproxPad : PolyTM2 tmPhaseScalarApproxPad := ptmPhaseScalarApproxPadRaw.poly
attribute [irreducible] tmPhaseScalarApproxPad
noncomputable def ptmPhaseScalarApproxPad :
    PTM2 (pairBitEnc phaseScalarInEnc boolListBitEnc) intPairEnc
      (fun p => phaseScalarApproxPad p.1 p.2) :=
  ⟨tmPhaseScalarApproxPad, polyTM2_phaseScalarApproxPad⟩

private noncomputable def ptmPhaseScalarPadLen : PTM2 phaseScalarInEnc natEnc phaseScalarPadLen :=
  let mRest := PTM2.snd natEnc (pairBitEnc natEnc (pairBitEnc phaseTupleRawEnc natEnc))
  let mP1 := mRest.comp (PTM2.fst natEnc (pairBitEnc phaseTupleRawEnc natEnc))
  let mP2 := (mRest.comp (PTM2.snd natEnc (pairBitEnc phaseTupleRawEnc natEnc))).comp (PTM2.snd phaseTupleRawEnc natEnc)
  let m4P1 := (mP1.comp PTM2.natShiftL1).comp PTM2.natShiftL1
  (((mP2.pair m4P1).comp PTM2.natAdd).comp (PTM2.addConst 40)).weaken (fun p => by
    unfold phaseScalarPadLen; omega)

/-- Unpadded `TM2Spec` for `phaseScalarApprox` (agrees with `phaseScalarApprox` on all valid
`PhaseTuple` inputs with `16 ≤ P₁`, with cost polynomial in `P₁ + P₂ + |ℓ_d| + |σ₁| + 1`). -/
noncomputable def tmPhaseScalarApprox :
    TM2Spec phaseScalarInEnc intPairEnc
      (fun inp => phaseScalarApproxPad inp (List.replicate (phaseScalarPadLen inp) false)) :=
  unpadTM2 ptmPhaseScalarPadLen ptmPhaseScalarApproxPad

theorem tmPhaseScalarApprox_fn_eq {ℓ_d P₁ : ℕ} (hP : 16 ≤ P₁) (σ₁ : PhaseTuple ℓ_d P₁) (P₂ : ℕ) :
    phaseScalarApproxPad (ℓ_d, (P₁, (phaseTupleToRaw σ₁, P₂)))
      (List.replicate (phaseScalarPadLen (ℓ_d, (P₁, (phaseTupleToRaw σ₁, P₂)))) false) =
      phaseScalarApprox ℓ_d P₁ (phaseTupleToRaw σ₁) P₂ :=
  phaseScalarApproxPad_eq hP σ₁ P₂ (by simp)

theorem tmPhaseScalarApprox_cost :
    ∃ C d : ℕ, ∀ inp : PhaseScalarIn,
      tmPhaseScalarApprox.timeOf inp ≤ C * ((phaseScalarInEnc inp).length + phaseScalarPadLen inp + 1) ^ d ∧
      tmPhaseScalarApprox.spaceOf inp ≤ C * ((phaseScalarInEnc inp).length + phaseScalarPadLen inp + 1) ^ d :=
  unpadTM2_cost ptmPhaseScalarPadLen ptmPhaseScalarApproxPad

attribute [irreducible] tmPhaseScalarApprox

/-! ## Section 3: `phaseWeightsApprox` — Certified `2 * M` Bitwise Weights & `TM2Spec` -/

/-- Exact target weight for wire `t : Fin (2 * M)` in Factor 1 (`0..M-1` for `d`, `M..2M-1` for `h`). -/
noncomputable def phaseTrueWeight (ℓ_d M P₁ : ℕ) (σ₁ : PhaseTuple ℓ_d P₁) (t : Fin (2 * M)) : ℂ :=
  if t.val < M then phaseFactorD ℓ_d P₁ σ₁ t.val else phaseFactorH ℓ_d P₁ σ₁ (t.val - M)

/-- Product over all `2 * M` wires equals the Factor 1 bitwise product in `W_phase_quad`. -/
theorem phaseTrueWeight_prod_eq (ℓ_d M P₁ d h : ℕ) (σ₁ : PhaseTuple ℓ_d P₁) :
    (∏ t : Fin (2 * M),
      if (if t.val < M then d.testBit t.val else h.testBit (t.val - M)) then
        phaseTrueWeight ℓ_d M P₁ σ₁ t
      else 1) =
    ∏ j ∈ Finset.range M,
      (if d.testBit j then phaseFactorD ℓ_d P₁ σ₁ j else 1) *
      (if h.testBit j then phaseFactorH ℓ_d P₁ σ₁ j else 1) := by
  have h1 : (∏ t : Fin (2 * M),
      if (if t.val < M then d.testBit t.val else h.testBit (t.val - M)) then
        phaseTrueWeight ℓ_d M P₁ σ₁ t
      else 1) =
      ∏ k ∈ Finset.range (2 * M),
        if (if k < M then d.testBit k else h.testBit (k - M)) then
          (if k < M then phaseFactorD ℓ_d P₁ σ₁ k else phaseFactorH ℓ_d P₁ σ₁ (k - M))
        else 1 := by
    rw [← Fin.prod_univ_eq_prod_range]; rfl
  rw [h1, show 2 * M = M + M by omega, Finset.prod_range_add, Finset.prod_mul_distrib]
  congr 1
  · refine Finset.prod_congr rfl fun j hj => ?_
    have hjlt : j < M := Finset.mem_range.mp hj
    simp [hjlt]
  · refine Finset.prod_congr rfl fun j _ => ?_
    have hnot : ¬(M + j < M) := by omega
    simp [hnot]

/-- Certified `2 * M`-element list of rounded bitwise weights `(d_0..d_{M-1}, h_0..h_{M-1})`
at precision `2^(-P₀)`. -/
def phaseWeightsApprox (ℓ_d M P₁ : ℕ) (σ₁ : PhaseTupleRaw) (P₀ : ℕ) : List IntPair :=
  let g := 11 * P₁ + 24
  let B := P₀ + g
  let wD := negRotExpArgFixed P₁ σ₁.1 σ₁.2.2 B
  let wH := posRotExpArgFixed P₁ σ₁.1 σ₁.2.2 B
  bitExpWeightsList ((ℓ_d, (P₀, g)), (wD, (false, σ₁.2.1))) M ++
    bitExpWeightsList ((ℓ_d, (P₀, g)), (wH, (false, 0))) M

theorem phaseWeightsApprox_length (ℓ_d M P₁ : ℕ) (σ₁ : PhaseTupleRaw) (P₀ : ℕ) :
    (phaseWeightsApprox ℓ_d M P₁ σ₁ P₀).length = 2 * M := by
  unfold phaseWeightsApprox
  simp only [List.length_append, bitExpWeightsList_length]; omega

/-- Exact `5/8` coordinate rounding certificate for every wire `t : Fin (2 * M)`, matching
the `hRound` hypothesis of `matrixChain_driver_tm2`. -/
theorem phaseWeightsApprox_hRound {ℓ_d M P₁ : ℕ} (hP : 16 ≤ P₁) (σ₁ : PhaseTuple ℓ_d P₁) (P₀ : ℕ)
    (t : Fin (2 * M)) :
    let uv := (phaseWeightsApprox ℓ_d M P₁ (phaseTupleToRaw σ₁) P₀)[t.val]'(by
      rw [phaseWeightsApprox_length]; exact t.isLt)
    let w := phaseTrueWeight ℓ_d M P₁ σ₁ t
    |(uv.1 : ℝ) - (2 : ℝ) ^ P₀ * w.re| ≤ 5 / 8 ∧
    |(uv.2 : ℝ) - (2 : ℝ) ^ P₀ * w.im| ≤ 5 / 8 := by
  set g := 11 * P₁ + 24
  set B := P₀ + g
  have hB8 : 8 ≤ B := by omega
  have hbud := bitExp_budget_le hP
  have h2ge : (256 : ℝ) ≤ (2 : ℝ) ^ B := by
    calc (256 : ℝ) = (2 : ℝ) ^ 8 := by norm_num
      _ ≤ (2 : ℝ) ^ B := pow_le_pow_right₀ (by norm_num) hB8
  have hP16 : (16 : ℝ) ≤ (P₁ : ℝ) := by exact_mod_cast hP
  have h132_le : (132 * (P₁ : ℝ) + 6) / (2 : ℝ) ^ B ≤ (P₁ : ℝ) := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  by_cases ht : t.val < M
  · -- Bus 0: `phaseFactorD`
    have hget : (phaseWeightsApprox ℓ_d M P₁ (phaseTupleToRaw σ₁) P₀)[t.val]'(by
        rw [phaseWeightsApprox_length]; exact t.isLt) =
        bitExpWeightAt ((ℓ_d, (P₀, g)), (negRotExpArgFixed P₁ σ₁.1.val σ₁.2.2.val B,
          (false, (phaseTupleToRaw σ₁).2.1))) t.val := by
      unfold phaseWeightsApprox
      rw [List.getElem_append_left (by rw [bitExpWeightsList_length]; exact ht),
        bitExpWeightsList_getElem _ _ _ ht]
      rfl
    have hw_err : ‖roundedWeightOfPair (P₀ + g) (negRotExpArgFixed P₁ σ₁.1.val σ₁.2.2.val B) -
        negRotExpArg P₁ σ₁.1.val σ₁.2.2.val‖ ≤ (132 * (P₁ : ℝ) + 6) / (2 : ℝ) ^ (P₀ + g) := by
      refine le_trans (negRotExpArgFixed_err hP σ₁.1.isLt σ₁.2.2.isLt (by omega)) ?_
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hre_exact : (negRotExpArg P₁ σ₁.1.val σ₁.2.2.val).re ≤ 6 * (P₁ : ℝ) + 1 := by
      rw [(negRotExpArg_re_im P₁ σ₁.1.val σ₁.2.2.val).1]
      have ht0 := laplaceNode_pos P₁ σ₁.2.2.val
      have hcos := Real.neg_one_le_cos (cauchyAngle P₁ σ₁.1.val)
      nlinarith
    have hre_hat : ((negRotExpArgFixed P₁ σ₁.1.val σ₁.2.2.val B).1 : ℝ) / (2 : ℝ) ^ (P₀ + g) ≤
        6 * (P₁ : ℝ) + 1 := by
      have h1 := (negRotExpArgFixed_re_bounds (B := B) hP σ₁.1.isLt σ₁.2.2.isLt hB8).1
      linarith
    have h58 := bitExpWeightAt_hRound (ℓ := ℓ_d) (P₀ := P₀) (g := g)
      (w := negRotExpArgFixed P₁ σ₁.1.val σ₁.2.2.val B) (strictLt := false)
      (negIdxOpt := (phaseTupleToRaw σ₁).2.1) (j := t.val)
      (wExact := negRotExpArg P₁ σ₁.1.val σ₁.2.2.val) (E := 132 * (P₁ : ℝ) + 6) (R := 6 * (P₁ : ℝ) + 1)
      (by positivity) (by positivity) hw_err hre_exact hre_hat (by omega) hbud
    have htarg : (if (if false = true then t.val < ℓ_d else t.val ≤ ℓ_d) then
        let base := Complex.exp (negRotExpArg P₁ σ₁.1.val σ₁.2.2.val * (2 : ℂ) ^ ((t.val : ℤ) - (ℓ_d : ℤ)))
        if (phaseTupleToRaw σ₁).2.1 = t.val + 1 then -base else base else 1) =
        phaseTrueWeight ℓ_d M P₁ σ₁ t := by
      unfold phaseTrueWeight phaseFactorD negRotExpArg phaseTupleToRaw
      simp only [ht, ↓reduceIte, Bool.false_eq_true]
      by_cases hle : t.val ≤ ℓ_d
      · simp only [hle, ↓reduceIte]
        cases σ₁.2.1 with
        | none => simp
        | some k =>
          by_cases hk : k.val = t.val <;> simp [hk]
      · simp [hle]
    dsimp only
    rw [hget, ← htarg]
    exact h58
  · -- Bus 1: `phaseFactorH`
    have hjlt : t.val - M < M := by omega
    have hget : (phaseWeightsApprox ℓ_d M P₁ (phaseTupleToRaw σ₁) P₀)[t.val]'(by
        rw [phaseWeightsApprox_length]; exact t.isLt) =
        bitExpWeightAt ((ℓ_d, (P₀, g)), (posRotExpArgFixed P₁ σ₁.1.val σ₁.2.2.val B, (false, 0))) (t.val - M) := by
      unfold phaseWeightsApprox
      rw [List.getElem_append_right (by rw [bitExpWeightsList_length]; omega)]
      simp only [bitExpWeightsList_length]
      rw [bitExpWeightsList_getElem _ _ _ hjlt]; rfl
    have hw_err : ‖roundedWeightOfPair (P₀ + g) (posRotExpArgFixed P₁ σ₁.1.val σ₁.2.2.val B) -
        posRotExpArg P₁ σ₁.1.val σ₁.2.2.val‖ ≤ (132 * (P₁ : ℝ) + 6) / (2 : ℝ) ^ (P₀ + g) :=
      posRotExpArgFixed_err hP σ₁.1.isLt σ₁.2.2.isLt (by omega)
    have hre_exact : (posRotExpArg P₁ σ₁.1.val σ₁.2.2.val).re ≤ 6 * (P₁ : ℝ) + 1 := by
      rw [(posRotExpArg_re_im P₁ σ₁.1.val σ₁.2.2.val).1]
      have ht_pos := laplaceNode_pos P₁ σ₁.2.2.val
      have ht_le := le_of_lt (laplaceNode_lt hP σ₁.2.2.isLt)
      nlinarith [Real.cos_le_one (cauchyAngle P₁ σ₁.1.val)]
    have hre_hat : ((posRotExpArgFixed P₁ σ₁.1.val σ₁.2.2.val B).1 : ℝ) / (2 : ℝ) ^ (P₀ + g) ≤
        6 * (P₁ : ℝ) + 1 := by
      have h1 := (posRotExpArgFixed_re_bounds (B := B) hP σ₁.1.isLt σ₁.2.2.isLt hB8).1
      have hB24 : (2 : ℝ) ^ 24 * (2 : ℝ) ^ P₁ ≤ (2 : ℝ) ^ B := by
        calc (2 : ℝ) ^ 24 * (2 : ℝ) ^ P₁ = (2 : ℝ) ^ (P₁ + 24) := by rw [← pow_add, add_comm]
          _ ≤ (2 : ℝ) ^ B := pow_le_pow_right₀ (by norm_num) (by omega)
      have hPpow : (P₁ : ℝ) ≤ (2 : ℝ) ^ P₁ := by exact_mod_cast le_of_lt Nat.lt_two_pow_self
      have hle1 : (132 * (P₁ : ℝ) + 6) / (2 : ℝ) ^ B ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : (2 : ℝ) ^ 24 = 16777216 := by norm_num
        nlinarith
      linarith
    have h58 := bitExpWeightAt_hRound (ℓ := ℓ_d) (P₀ := P₀) (g := g)
      (w := posRotExpArgFixed P₁ σ₁.1.val σ₁.2.2.val B) (strictLt := false)
      (negIdxOpt := 0) (j := t.val - M)
      (wExact := posRotExpArg P₁ σ₁.1.val σ₁.2.2.val) (E := 132 * (P₁ : ℝ) + 6) (R := 6 * (P₁ : ℝ) + 1)
      (by positivity) (by positivity) hw_err hre_exact hre_hat (by omega) hbud
    have htarg : (if (if false = true then t.val - M < ℓ_d else t.val - M ≤ ℓ_d) then
        let base := Complex.exp (posRotExpArg P₁ σ₁.1.val σ₁.2.2.val * (2 : ℂ) ^ (((t.val - M : ℕ) : ℤ) - (ℓ_d : ℤ)))
        if 0 = (t.val - M) + 1 then -base else base else 1) =
        phaseTrueWeight ℓ_d M P₁ σ₁ t := by
      unfold phaseTrueWeight phaseFactorH posRotExpArg
      simp [ht]
    dsimp only
    rw [hget, ← htarg]
    exact h58

/-- Input type `((ℓ_d, M), (P₁, (σ₁, P₀)))` for `tmPhaseWeightsApprox`. -/
abbrev PhaseWeightsIn := (ℕ × ℕ) × (ℕ × (PhaseTupleRaw × ℕ))
abbrev phaseWeightsInEnc : PhaseWeightsIn → List Bool :=
  pairBitEnc nat2Enc (pairBitEnc natEnc (pairBitEnc phaseTupleRawEnc natEnc))

def phaseWeightsApproxPad (inp : PhaseWeightsIn) (pad : List Bool) : List IntPair :=
  let ℓ_d := inp.1.1; let M := inp.1.2; let P₁ := inp.2.1; let σ₁ := inp.2.2.1; let P₀ := inp.2.2.2
  let g := 11 * P₁ + 24
  let B := P₀ + g
  let wD := negRotExpArgFixedPad P₁ σ₁.1 σ₁.2.2 B pad
  let wH := posRotExpArgFixedPad P₁ σ₁.1 σ₁.2.2 B pad
  bitExpWeightsListPad ((ℓ_d, (P₀, g)), (wD, (false, σ₁.2.1))) M pad ++
    bitExpWeightsListPad ((ℓ_d, (P₀, g)), (wH, (false, 0))) M pad

def phaseWeightsPadLen (inp : PhaseWeightsIn) : ℕ :=
  inp.1.2 + inp.2.2.2 + 22 * inp.2.1 + 40

lemma phaseWeightsApproxPad_eq {ℓ_d M P₁ : ℕ} (hP : 16 ≤ P₁) (σ₁ : PhaseTuple ℓ_d P₁) (P₀ : ℕ)
    {pad : List Bool} (hpad : phaseWeightsPadLen ((ℓ_d, M), (P₁, (phaseTupleToRaw σ₁, P₀))) ≤ pad.length) :
    phaseWeightsApproxPad ((ℓ_d, M), (P₁, (phaseTupleToRaw σ₁, P₀))) pad =
      phaseWeightsApprox ℓ_d M P₁ (phaseTupleToRaw σ₁) P₀ := by
  dsimp only [phaseWeightsPadLen] at hpad
  unfold phaseWeightsApproxPad phaseWeightsApprox phaseTupleToRaw
  dsimp only
  set g := 11 * P₁ + 24; set B := P₀ + g
  have hB8 : 8 ≤ B := by omega
  have hArgPad : B + (3 * P₁ + 3) ≤ pad.length := by omega
  rw [negRotExpArgFixedPad_eq hP σ₁.2.2.isLt hArgPad, posRotExpArgFixedPad_eq hP σ₁.2.2.isLt hArgPad]
  have hExpD := (negRotExpArgFixed_re_bounds (B := B) hP σ₁.1.isLt σ₁.2.2.isLt hB8).2
  have hExpH := (posRotExpArgFixed_re_bounds (B := B) hP σ₁.1.isLt σ₁.2.2.isLt hB8).2
  dsimp only [B] at hExpD hExpH ⊢
  rw [bitExpWeightsListPad_eq (by omega) (by dsimp only; omega),
    bitExpWeightsListPad_eq (by omega) (by dsimp only; omega)]

private noncomputable def ptmPhaseWeightsApproxPadRaw :
    PTM2 (pairBitEnc phaseWeightsInEnc boolListBitEnc) intPairListEnc
      (fun p => phaseWeightsApproxPad p.1 p.2) :=
  let pe := pairBitEnc phaseWeightsInEnc boolListBitEnc
  let mIn := PTM2.fst phaseWeightsInEnc boolListBitEnc
  let mPad := PTM2.snd phaseWeightsInEnc boolListBitEnc
  let mLM := mIn.comp (PTM2.fst nat2Enc (pairBitEnc natEnc (pairBitEnc phaseTupleRawEnc natEnc)))
  let mRest := mIn.comp (PTM2.snd nat2Enc (pairBitEnc natEnc (pairBitEnc phaseTupleRawEnc natEnc)))
  let mLd := mLM.comp (PTM2.fst natEnc natEnc)
  let mM := mLM.comp (PTM2.snd natEnc natEnc)
  let mP1 := mRest.comp (PTM2.fst natEnc (pairBitEnc phaseTupleRawEnc natEnc))
  let mSP := mRest.comp (PTM2.snd natEnc (pairBitEnc phaseTupleRawEnc natEnc))
  let mSig := mSP.comp (PTM2.fst phaseTupleRawEnc natEnc)
  let mP0 := mSP.comp (PTM2.snd phaseTupleRawEnc natEnc)
  let mN1 := mSig.comp (PTM2.fst natEnc nat2Enc)
  let mK := (mSig.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let mNu := (mSig.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let mG := (((PTM2.const pe natEnc 11).pair mP1).comp PTM2.natMul).comp (PTM2.addConst 24)
  let mB := (mP0.pair mG).comp PTM2.natAdd
  let mArgs := (mP1.pair mN1).pair (mNu.pair mB)
  let mWD := (mArgs.pair mPad).comp ptmNegRotExpArgFixedPad
  let mWH := (mArgs.pair mPad).comp ptmPosRotExpArgFixedPad
  let mCfgD := (mLd.pair (mP0.pair mG)).pair (mWD.pair ((PTM2.const pe boolBitEnc false).pair mK))
  let mCfgH := (mLd.pair (mP0.pair mG)).pair (mWH.pair ((PTM2.const pe boolBitEnc false).pair (PTM2.const pe natEnc 0)))
  let mLD := ((mCfgD.pair mM).pair mPad).comp ptmBitExpWeightsListPad
  let mLH := ((mCfgH.pair mM).pair mPad).comp ptmBitExpWeightsListPad
  ((mLD.pair mLH).comp (PTM2.listAppend intPairEnc (0, 0))).weaken (fun _ => rfl)

/-- Padded `PolyTM2` machine for `phaseWeightsApproxPad`. -/
noncomputable def tmPhaseWeightsApproxPad := ptmPhaseWeightsApproxPadRaw.spec
theorem polyTM2_phaseWeightsApproxPad : PolyTM2 tmPhaseWeightsApproxPad := ptmPhaseWeightsApproxPadRaw.poly
attribute [irreducible] tmPhaseWeightsApproxPad
noncomputable def ptmPhaseWeightsApproxPad :
    PTM2 (pairBitEnc phaseWeightsInEnc boolListBitEnc) intPairListEnc
      (fun p => phaseWeightsApproxPad p.1 p.2) :=
  ⟨tmPhaseWeightsApproxPad, polyTM2_phaseWeightsApproxPad⟩

private noncomputable def ptmPhaseWeightsPadLen : PTM2 phaseWeightsInEnc natEnc phaseWeightsPadLen :=
  let mM := (PTM2.fst nat2Enc (pairBitEnc natEnc (pairBitEnc phaseTupleRawEnc natEnc))).comp (PTM2.snd natEnc natEnc)
  let mRest := PTM2.snd nat2Enc (pairBitEnc natEnc (pairBitEnc phaseTupleRawEnc natEnc))
  let mP1 := mRest.comp (PTM2.fst natEnc (pairBitEnc phaseTupleRawEnc natEnc))
  let mP0 := (mRest.comp (PTM2.snd natEnc (pairBitEnc phaseTupleRawEnc natEnc))).comp (PTM2.snd phaseTupleRawEnc natEnc)
  let m22P1 := ((PTM2.const phaseWeightsInEnc natEnc 22).pair mP1).comp PTM2.natMul
  ((((mM.pair mP0).comp PTM2.natAdd).pair m22P1).comp PTM2.natAdd |>.comp (PTM2.addConst 40)).weaken (fun p => by
    unfold phaseWeightsPadLen; omega)

/-- Unpadded `TM2Spec` for `phaseWeightsApprox` (agrees with `phaseWeightsApprox` on all valid
`PhaseTuple` inputs with `16 ≤ P₁`, with cost polynomial in `M + P₁ + P₀ + |ℓ_d| + |σ₁| + 1`). -/
noncomputable def tmPhaseWeightsApprox :
    TM2Spec phaseWeightsInEnc intPairListEnc
      (fun inp => phaseWeightsApproxPad inp (List.replicate (phaseWeightsPadLen inp) false)) :=
  unpadTM2 ptmPhaseWeightsPadLen ptmPhaseWeightsApproxPad

theorem tmPhaseWeightsApprox_fn_eq {ℓ_d M P₁ : ℕ} (hP : 16 ≤ P₁) (σ₁ : PhaseTuple ℓ_d P₁) (P₀ : ℕ) :
    phaseWeightsApproxPad ((ℓ_d, M), (P₁, (phaseTupleToRaw σ₁, P₀)))
      (List.replicate (phaseWeightsPadLen ((ℓ_d, M), (P₁, (phaseTupleToRaw σ₁, P₀)))) false) =
      phaseWeightsApprox ℓ_d M P₁ (phaseTupleToRaw σ₁) P₀ :=
  phaseWeightsApproxPad_eq hP σ₁ P₀ (by simp)

theorem tmPhaseWeightsApprox_cost :
    ∃ C d : ℕ, ∀ inp : PhaseWeightsIn,
      tmPhaseWeightsApprox.timeOf inp ≤ C * ((phaseWeightsInEnc inp).length + phaseWeightsPadLen inp + 1) ^ d ∧
      tmPhaseWeightsApprox.spaceOf inp ≤ C * ((phaseWeightsInEnc inp).length + phaseWeightsPadLen inp + 1) ^ d :=
  unpadTM2_cost ptmPhaseWeightsPadLen ptmPhaseWeightsApproxPad

attribute [irreducible] tmPhaseWeightsApprox

end PrimeDirichletTM2.TM2.BTNEngine
