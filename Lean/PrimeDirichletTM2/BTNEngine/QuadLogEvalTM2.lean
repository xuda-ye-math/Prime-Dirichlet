import PrimeDirichletTM2.BTNEngine.QuadPhaseEvalTM2

/-!
# Certified `FinTM2` Evaluators for Factors 2 and 3 (`logScalar`, `invLogScalar`, `logFactorM/Y`)

Provides certified fixed-point evaluators and `[irreducible]` `TM2Spec` / `PolyTM2` machines for
Factors 2 (`log m`) and 3 (`(log y)⁻¹`) of Lemma 6:
1. **`logScalarApprox`** & **`logScalarApprox_err`**: approximates `logScalar ℓ_m P₁ σ₂` within
   `2^(-P₂)` (for `16 ≤ P₁`), realized by `[irreducible]` `tmLogScalarApproxPad` (`PolyTM2`) and
   unpadded `tmLogScalarApprox` (polynomial in `P₁ + P₂ + |ℓ_m| + |σ₂| + 1`).
2. **`invLogScalarApprox`** & **`invLogScalarApprox_err`**: approximates `invLogScalar ℓ_y P₁ σ₃`
   within `2^(-P₂)` (for `16 ≤ P₁`, `2 ≤ ℓ_y`), realized by `[irreducible]` `tmInvLogScalarApproxPad`
   (`PolyTM2`) and unpadded `tmInvLogScalarApprox` (polynomial in `P₁ + P₂ + |ℓ_y| + |σ₃| + 1`).
3. **`logWeightsApprox`** & **`logWeightsApprox_hRound`**: produces `M` rounded `IntPair` weights
   obeying the exact `5/8` coordinate rounding hypothesis of `matrixChain_driver_tm2` for both
   `logFactorM` and `invLogFactorY`, realized by `[irreducible]` `tmLogWeightsApproxPad` (`PolyTM2`)
   and unpadded `tmLogWeightsApprox` (polynomial in `M + P₁ + P₀ + |ℓ| + |σ| + 1`).
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines
open PrimeDirichletTM2.TM2.ArithSubroutines
open PrimeDirichletTM2.TM2.ArithSubroutines.Transcendentals
open PrimeDirichletTM2.QuadratureMath

namespace PrimeDirichletTM2.TM2.BTNEngine

set_option Elab.async false

/-! ## Section 1: Lipschitz Bound for `Complex.log (3/2 + exp (I * x))` & Shared Log Helpers -/

/-- `Complex.log (3/2 + exp (I * x))` is 2-Lipschitz on `ℝ` (since `Re(3/2 + e^{ix}) ≥ 1/2`). -/
lemma complex_log_circle_lipschitz (x₁ x₂ : ℝ) :
    ‖Complex.log ((3 / 2 : ℂ) + Complex.exp (Complex.I * (x₁ : ℂ))) -
      Complex.log ((3 / 2 : ℂ) + Complex.exp (Complex.I * (x₂ : ℂ)))‖ ≤ 2 * |x₁ - x₂| := by
  let g : ℝ → ℂ := fun x => (3 / 2 : ℂ) + Complex.exp (Complex.I * (x : ℂ))
  let f : ℝ → ℂ := fun x => Complex.log (g x)
  have hre : ∀ x : ℝ, (1 / 2 : ℝ) ≤ (g x).re := fun x => by
    have hcos : (Complex.exp (Complex.I * (x : ℂ))).re = Real.cos x := by
      rw [mul_comm, Complex.exp_mul_I]; simp [Complex.cos_ofReal_re]
    dsimp only [g]; simp [hcos]; linarith [Real.neg_one_le_cos x]
  have hderiv : ∀ x : ℝ, HasDerivAt f ((Complex.I * Complex.exp (Complex.I * (x : ℂ))) / g x) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ)) Complex.I x := by
      simpa using h1.const_mul Complex.I
    have h3 : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ)))
        (Complex.exp (Complex.I * (x : ℂ)) * Complex.I) x := h2.cexp
    have h4 : HasDerivAt g (Complex.I * Complex.exp (Complex.I * (x : ℂ))) x := by
      simpa [g, mul_comm] using h3.const_add (3 / 2 : ℂ)
    have hslit : g x ∈ Complex.slitPlane := Or.inl (by linarith [hre x])
    have hc : HasDerivAt (fun t : ℝ => Complex.log (g t))
        ((Complex.I * Complex.exp (Complex.I * (x : ℂ))) * (g x)⁻¹) x := by
      simpa [Function.comp_def, mul_comm] using
        HasDerivAt.scomp x (Complex.hasDerivAt_log hslit) h4
    simpa [f, div_eq_mul_inv] using hc
  have hbd : ∀ x ∈ (Set.univ : Set ℝ), ‖(Complex.I * Complex.exp (Complex.I * (x : ℂ))) / g x‖ ≤ 2 := by
    intro x _
    rw [norm_div, norm_mul, Complex.norm_I, one_mul,
      show Complex.I * (x : ℂ) = (x : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I]
    have hge : (1 / 2 : ℝ) ≤ ‖g x‖ := le_trans (hre x) (Complex.re_le_norm _)
    rw [div_le_iff₀ (by linarith)]; linarith
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hderiv x).hasDerivWithinAt) hbd convex_univ (Set.mem_univ x₂) (Set.mem_univ x₁)
  simpa only [f, g, Real.norm_eq_abs] using h

/-- Shared fixed-point real scalar `(1 / cauchyL1 P₁) * laplaceEta P₁ * laplaceNode P₁ ν` at scale `2^B`. -/
def logRealPrefactorFixed (P₁ ν B : ℕ) : ℤ :=
  let ηt := Int.fdiv (laplaceEtaFixed P₁ B * laplaceNodeFixed P₁ ν B) ((2 ^ B : ℕ) : ℤ)
  Int.fdiv ηt ((cauchyL1 P₁ : ℕ) : ℤ)

/-- Shared fixed-point top-bit complex exponential `exp(-t e^{-iφ} (z - 1))` at scale `2^B`. -/
def topBitExpFixed (P₁ n ν B : ℕ) : IntPair :=
  cExpFixed B (negRotExpArgFixed P₁ n ν B)

/-- Shared fixed-point product `((1 / cauchyL1 P₁) * η * t) * exp(-t e^{-iφ} (z - 1))` at scale `2^B`. -/
def logCommonFactorFixed (P₁ n ν B : ℕ) : IntPair :=
  cScaleFixed B (logRealPrefactorFixed P₁ ν B) (topBitExpFixed P₁ n ν B)

/-- Shared fixed-point complex logarithm `ℓ * log 2 + Complex.log (3/2 + exp (I * φ))` at scale `2^B`. -/
def logSumFixed (ℓ P₁ n B : ℕ) : IntPair :=
  let cl := complexLogCircleFixed (cauchyAngleFixed P₁ n B) B
  ((ℓ : ℤ) * log2Fixed B + cl.1, cl.2)

private lemma logCommonFactorFixed_err {P₁ n ν B : ℕ} (hP : 16 ≤ P₁) (hn : n < cauchyL1 P₁)
    (hν : ν < laplaceL0 P₁) (hB : P₁ + 24 ≤ B) :
    let φ : ℂ := (cauchyAngle P₁ n : ℂ)
    let z : ℂ := (3 / 2 : ℂ) + Complex.exp (Complex.I * φ)
    let common : ℂ := (1 / (cauchyL1 P₁ : ℂ)) * (laplaceEta P₁ : ℂ) * (laplaceNode P₁ ν : ℂ) *
      Complex.exp (-(laplaceNode P₁ ν : ℂ) * Complex.exp (-Complex.I * φ) * (z - 1))
    ‖roundedWeightOfPair B (logCommonFactorFixed P₁ n ν B) - common‖ ≤
      (1334 * (P₁ : ℝ) + 141) / (2 : ℝ) ^ B ∧
    ‖roundedWeightOfPair B (logCommonFactorFixed P₁ n ν B)‖ ≤ 7 ∧
    ‖common‖ ≤ 6 := by
  intro φ z common
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have h2nat : 0 < 2 ^ B := by positivity
  have hL1pos : 0 < cauchyL1 P₁ := cauchyL1_pos hP
  have hL1ge1 : (1 : ℝ) ≤ (cauchyL1 P₁ : ℝ) := by exact_mod_cast hL1pos
  have hPpow : (P₁ : ℝ) ≤ (2 : ℝ) ^ P₁ := by exact_mod_cast le_of_lt Nat.lt_two_pow_self
  have h2B_ge : (2 : ℝ) ^ 24 * (2 : ℝ) ^ P₁ ≤ (2 : ℝ) ^ B := by
    calc (2 : ℝ) ^ 24 * (2 : ℝ) ^ P₁ = (2 : ℝ) ^ (P₁ + 24) := by rw [← pow_add, add_comm]
      _ ≤ (2 : ℝ) ^ B := pow_le_pow_right₀ (by norm_num) hB
  have h24 : (2 : ℝ) ^ 24 = 16777216 := by norm_num
  have hP16 : (16 : ℝ) ≤ (P₁ : ℝ) := by exact_mod_cast hP
  have hη_pos : 0 < laplaceEta P₁ := laplaceEta_pos hP
  have hη_le : laplaceEta P₁ ≤ 1 / (P₁ : ℝ) := (laplaceEta_bounds hP).2
  have hη_le1 : laplaceEta P₁ ≤ 1 :=
    le_trans hη_le (div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ P₁)) (by positivity))
  have ht_pos : 0 < laplaceNode P₁ ν := laplaceNode_pos P₁ ν
  have ht_le : laplaceNode P₁ ν ≤ 6 * (P₁ : ℝ) := le_of_lt (laplaceNode_lt hP hν)
  have hηt_le : laplaceEta P₁ * laplaceNode P₁ ν ≤ 6 := by
    have hPpos : (0 : ℝ) < (P₁ : ℝ) := by positivity
    calc laplaceEta P₁ * laplaceNode P₁ ν ≤ (1 / (P₁ : ℝ)) * (6 * (P₁ : ℝ)) :=
          mul_le_mul hη_le ht_le (le_of_lt ht_pos) (by positivity)
      _ = 6 := by field_simp [ne_of_gt hPpos]
  -- 1. Real prefactor error
  set r_exact : ℝ := (1 / (cauchyL1 P₁ : ℝ)) * (laplaceEta P₁ * laplaceNode P₁ ν)
  have hr_abs : |r_exact| ≤ 6 := by
    rw [abs_of_pos (by positivity : 0 < r_exact)]
    have h1L : 1 / (cauchyL1 P₁ : ℝ) ≤ 1 := div_le_one_of_le₀ hL1ge1 (by positivity)
    calc (1 / (cauchyL1 P₁ : ℝ)) * (laplaceEta P₁ * laplaceNode P₁ ν)
        ≤ 1 * 6 := mul_le_mul h1L hηt_le (by positivity) zero_le_one
      _ = 6 := one_mul 6
  have hr_err : |(logRealPrefactorFixed P₁ ν B : ℝ) / (2 : ℝ) ^ B - r_exact| ≤
      (60 * (P₁ : ℝ) + 4) / (2 : ℝ) ^ B := by
    have hη_err := laplaceEtaFixed_err hP B
    have ht_err := laplaceNodeFixed_err hP hν (by omega : 2 ≤ B)
    have h2B_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ B := by
      have h1P : (1 : ℝ) ≤ (2 : ℝ) ^ P₁ := one_le_pow₀ (by norm_num)
      nlinarith only [h1P, h24, h2B_ge]
    have hη_hat : |(laplaceEtaFixed P₁ B : ℝ) / (2 : ℝ) ^ B| ≤ 2 := by
      have ht := abs_sub_abs_le_abs_sub ((laplaceEtaFixed P₁ B : ℝ) / (2 : ℝ) ^ B) (laplaceEta P₁)
      rw [abs_of_pos hη_pos] at ht
      have h2l : 2 / (2 : ℝ) ^ B ≤ 1 := div_le_one_of_le₀ h2B_ge2 (le_of_lt h2pos)
      linarith only [ht, hη_err, hη_le1, h2l]
    have hηt_err : |((Int.fdiv (laplaceEtaFixed P₁ B * laplaceNodeFixed P₁ ν B) ((2 ^ B : ℕ) : ℤ) : ℤ) : ℝ) /
        (2 : ℝ) ^ B - laplaceEta P₁ * laplaceNode P₁ ν| ≤ (60 * (P₁ : ℝ) + 3) / (2 : ℝ) ^ B := by
      have hf := abs_intFdiv_sub_div_le_one (laplaceEtaFixed P₁ B * laplaceNodeFixed P₁ ν B) h2nat
      have h1 : |((Int.fdiv (laplaceEtaFixed P₁ B * laplaceNodeFixed P₁ ν B) ((2 ^ B : ℕ) : ℤ) : ℤ) : ℝ) /
          (2 : ℝ) ^ B - ((laplaceEtaFixed P₁ B : ℝ) / (2 : ℝ) ^ B) *
          ((laplaceNodeFixed P₁ ν B : ℝ) / (2 : ℝ) ^ B)| ≤ 1 / (2 : ℝ) ^ B := by
        have heq : ((Int.fdiv (laplaceEtaFixed P₁ B * laplaceNodeFixed P₁ ν B) ((2 ^ B : ℕ) : ℤ) : ℤ) : ℝ) /
            (2 : ℝ) ^ B - ((laplaceEtaFixed P₁ B : ℝ) / (2 : ℝ) ^ B) *
            ((laplaceNodeFixed P₁ ν B : ℝ) / (2 : ℝ) ^ B) =
            (((Int.fdiv (laplaceEtaFixed P₁ B * laplaceNodeFixed P₁ ν B) ((2 ^ B : ℕ) : ℤ) : ℤ) : ℝ) -
              ((laplaceEtaFixed P₁ B * laplaceNodeFixed P₁ ν B : ℤ) : ℝ) / ((2 ^ B : ℕ) : ℝ)) /
              (2 : ℝ) ^ B := by push_cast; field_simp [ne_of_gt h2pos]
        rw [heq, abs_div, abs_of_pos h2pos]; exact div_le_div_of_nonneg_right hf (le_of_lt h2pos)
      have h2 : |((laplaceEtaFixed P₁ B : ℝ) / (2 : ℝ) ^ B) * ((laplaceNodeFixed P₁ ν B : ℝ) / (2 : ℝ) ^ B) -
          laplaceEta P₁ * laplaceNode P₁ ν| ≤ (60 * (P₁ : ℝ) + 2) / (2 : ℝ) ^ B := by
        have hsp : ((laplaceEtaFixed P₁ B : ℝ) / (2 : ℝ) ^ B) * ((laplaceNodeFixed P₁ ν B : ℝ) / (2 : ℝ) ^ B) -
            laplaceEta P₁ * laplaceNode P₁ ν =
            ((laplaceEtaFixed P₁ B : ℝ) / (2 : ℝ) ^ B) * ((laplaceNodeFixed P₁ ν B : ℝ) / (2 : ℝ) ^ B - laplaceNode P₁ ν) +
            ((laplaceEtaFixed P₁ B : ℝ) / (2 : ℝ) ^ B - laplaceEta P₁) * laplaceNode P₁ ν := by ring
        rw [hsp]
        calc |_ + _| ≤ _ + _ := abs_add_le _ _
          _ = |(laplaceEtaFixed P₁ B : ℝ) / (2 : ℝ) ^ B| * |(laplaceNodeFixed P₁ ν B : ℝ) / (2 : ℝ) ^ B - laplaceNode P₁ ν| +
              |(laplaceEtaFixed P₁ B : ℝ) / (2 : ℝ) ^ B - laplaceEta P₁| * laplaceNode P₁ ν := by
                rw [abs_mul, abs_mul, abs_of_pos ht_pos]
          _ ≤ 2 * ((24 * (P₁ : ℝ) + 1) / (2 : ℝ) ^ B) + (2 / (2 : ℝ) ^ B) * (6 * (P₁ : ℝ)) :=
              add_le_add (mul_le_mul hη_hat ht_err (abs_nonneg _) (by norm_num))
                (mul_le_mul hη_err ht_le (le_of_lt ht_pos) (by positivity))
          _ = (60 * (P₁ : ℝ) + 2) / (2 : ℝ) ^ B := by ring
      have htri := abs_sub_le
        (((Int.fdiv (laplaceEtaFixed P₁ B * laplaceNodeFixed P₁ ν B) ((2 ^ B : ℕ) : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ B)
        (((laplaceEtaFixed P₁ B : ℝ) / (2 : ℝ) ^ B) * ((laplaceNodeFixed P₁ ν B : ℝ) / (2 : ℝ) ^ B))
        (laplaceEta P₁ * laplaceNode P₁ ν)
      have hsum : 1 / (2 : ℝ) ^ B + (60 * (P₁ : ℝ) + 2) / (2 : ℝ) ^ B = (60 * (P₁ : ℝ) + 3) / (2 : ℝ) ^ B := by ring
      linarith only [h1, h2, htri, hsum]
    set ηt_i := Int.fdiv (laplaceEtaFixed P₁ B * laplaceNodeFixed P₁ ν B) ((2 ^ B : ℕ) : ℤ)
    have hf := abs_intFdiv_sub_div_le_one ηt_i hL1pos
    have h1 : |(logRealPrefactorFixed P₁ ν B : ℝ) / (2 : ℝ) ^ B - ((ηt_i : ℝ) / (2 : ℝ) ^ B) / (cauchyL1 P₁ : ℝ)| ≤
        1 / (2 : ℝ) ^ B := by
      have heq : (logRealPrefactorFixed P₁ ν B : ℝ) / (2 : ℝ) ^ B - ((ηt_i : ℝ) / (2 : ℝ) ^ B) / (cauchyL1 P₁ : ℝ) =
          (((Int.fdiv ηt_i ((cauchyL1 P₁ : ℕ) : ℤ) : ℤ) : ℝ) - (ηt_i : ℝ) / ((cauchyL1 P₁ : ℕ) : ℝ)) /
            (2 : ℝ) ^ B := by
        unfold logRealPrefactorFixed; dsimp only [ηt_i]
        field_simp [ne_of_gt h2pos, ne_of_gt (show (0 : ℝ) < (cauchyL1 P₁ : ℝ) by positivity)]
      rw [heq, abs_div, abs_of_pos h2pos]; exact div_le_div_of_nonneg_right hf (le_of_lt h2pos)
    have h2 : |((ηt_i : ℝ) / (2 : ℝ) ^ B) / (cauchyL1 P₁ : ℝ) - r_exact| ≤ (60 * (P₁ : ℝ) + 3) / (2 : ℝ) ^ B := by
      have heq : ((ηt_i : ℝ) / (2 : ℝ) ^ B) / (cauchyL1 P₁ : ℝ) - r_exact =
          ((ηt_i : ℝ) / (2 : ℝ) ^ B - laplaceEta P₁ * laplaceNode P₁ ν) / (cauchyL1 P₁ : ℝ) := by
        dsimp only [r_exact]; ring
      rw [heq, abs_div, abs_of_pos (show (0 : ℝ) < (cauchyL1 P₁ : ℝ) by positivity)]
      exact le_trans (div_le_self (abs_nonneg _) hL1ge1) hηt_err
    have htri := abs_sub_le ((logRealPrefactorFixed P₁ ν B : ℝ) / (2 : ℝ) ^ B)
      (((ηt_i : ℝ) / (2 : ℝ) ^ B) / (cauchyL1 P₁ : ℝ)) r_exact
    have hsum : 1 / (2 : ℝ) ^ B + (60 * (P₁ : ℝ) + 3) / (2 : ℝ) ^ B = (60 * (P₁ : ℝ) + 4) / (2 : ℝ) ^ B := by ring
    linarith only [h1, h2, htri, hsum]
  have hr_hat : |(logRealPrefactorFixed P₁ ν B : ℝ) / (2 : ℝ) ^ B| ≤ 7 := by
    have ht := abs_sub_abs_le_abs_sub ((logRealPrefactorFixed P₁ ν B : ℝ) / (2 : ℝ) ^ B) r_exact
    have hle1 : (60 * (P₁ : ℝ) + 4) / (2 : ℝ) ^ B ≤ 1 := by
      rw [div_le_one h2pos]; nlinarith only [hP16, hPpow, h2B_ge, h24]
    linarith only [ht, hr_err, hr_abs, hle1]
  -- 2. Top-bit exponential error
  have harg_eq : -(laplaceNode P₁ ν : ℂ) * Complex.exp (-Complex.I * φ) * (z - 1) = negRotExpArg P₁ n ν := by
    unfold negRotExpArg; dsimp only [φ, z]
    have hz1 : (3 / 2 : ℂ) + Complex.exp (Complex.I * (cauchyAngle P₁ n : ℂ)) - 1 =
        (1 / 2 : ℂ) + Complex.exp (Complex.I * (cauchyAngle P₁ n : ℂ)) := by ring
    rw [hz1]
  have htop_norm : ‖Complex.exp (negRotExpArg P₁ n ν)‖ ≤ 1 := by
    rw [← harg_eq]; exact norm_top_bit_exp_le_one (laplaceNode P₁ ν) (cauchyAngle P₁ n) ht_pos
  have htop_err : ‖roundedWeightOfPair B (topBitExpFixed P₁ n ν B) - Complex.exp (negRotExpArg P₁ n ν)‖ ≤
      (182 * (P₁ : ℝ) + 19) / (2 : ℝ) ^ B := by
    have hw := negRotExpArgFixed_err (B := B) hP hn hν (by omega)
    have hre_ex : (negRotExpArg P₁ n ν).re ≤ 0 := by
      rw [(negRotExpArg_re_im P₁ n ν).1]; nlinarith [Real.neg_one_le_cos (cauchyAngle P₁ n), ht_pos]
    have hre_diff : |((negRotExpArgFixed P₁ n ν B).1 : ℝ) / (2 : ℝ) ^ B - (negRotExpArg P₁ n ν).re| ≤
        (91 * (P₁ : ℝ) + 5) / (2 : ℝ) ^ B := by
      have h1 := le_trans (Complex.abs_re_le_norm _) hw
      rwa [Complex.sub_re, roundedWeightOfPair_re] at h1
    have h91 : (91 * (P₁ : ℝ) + 5) / (2 : ℝ) ^ B ≤ 1 / 2 := by
      rw [div_le_iff₀ h2pos]; nlinarith only [hP16, hPpow, h2B_ge, h24]
    have hre_hat : ((negRotExpArgFixed P₁ n ν B).1 : ℝ) / (2 : ℝ) ^ B ≤ 1 / 2 := by
      linarith only [(abs_le.mp hre_diff).2, hre_ex, h91]
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ 4 := by
        rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have h1 := cExpFixed_err B (negRotExpArgFixed P₁ n ν B)
    have h2 := norm_cexp_sub_cexp_le (roundedWeightOfPair B (negRotExpArgFixed P₁ n ν B)) (negRotExpArg P₁ n ν)
    rw [roundedWeightOfPair_re] at h2
    have hexp1 : Real.exp (((negRotExpArgFixed P₁ n ν B).1 : ℝ) / (2 : ℝ) ^ B) ≤ 2 :=
      le_trans (Real.exp_le_exp.mpr hre_hat) hexp_half
    have hexp2 : Real.exp (max (((negRotExpArgFixed P₁ n ν B).1 : ℝ) / (2 : ℝ) ^ B) (negRotExpArg P₁ n ν).re) ≤ 2 :=
      le_trans (Real.exp_le_exp.mpr (max_le hre_hat (by linarith))) hexp_half
    have h1' : (2 * Real.exp (((negRotExpArgFixed P₁ n ν B).1 : ℝ) / (2 : ℝ) ^ B) + 5) / (2 : ℝ) ^ B ≤
        9 / (2 : ℝ) ^ B := div_le_div_of_nonneg_right (by linarith) (le_of_lt h2pos)
    have h2' : ‖Complex.exp (roundedWeightOfPair B (negRotExpArgFixed P₁ n ν B)) -
        Complex.exp (negRotExpArg P₁ n ν)‖ ≤ 2 * ((91 * (P₁ : ℝ) + 5) / (2 : ℝ) ^ B) :=
      le_trans h2 (mul_le_mul hexp2 hw (norm_nonneg _) (by positivity))
    have htri := norm_sub_le_norm_sub_add_norm_sub (roundedWeightOfPair B (topBitExpFixed P₁ n ν B))
      (Complex.exp (roundedWeightOfPair B (negRotExpArgFixed P₁ n ν B))) (Complex.exp (negRotExpArg P₁ n ν))
    have hsum : 9 / (2 : ℝ) ^ B + 2 * ((91 * (P₁ : ℝ) + 5) / (2 : ℝ) ^ B) =
        (182 * (P₁ : ℝ) + 19) / (2 : ℝ) ^ B := by ring
    dsimp only [topBitExpFixed] at htri ⊢
    linarith only [h1, h1', h2', htri, hsum]
  -- 3. Combine into logCommonFactorFixed
  have hcommon_eq : common = (r_exact : ℂ) * Complex.exp (negRotExpArg P₁ n ν) := by
    dsimp only [common, r_exact]; rw [harg_eq]; push_cast; ring
  have hcommon_norm : ‖common‖ ≤ 6 := by
    rw [hcommon_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |r_exact| * ‖Complex.exp (negRotExpArg P₁ n ν)‖ ≤ 6 * 1 :=
          mul_le_mul hr_abs htop_norm (norm_nonneg _) (by norm_num)
      _ = 6 := mul_one 6
  have htot_err : ‖roundedWeightOfPair B (logCommonFactorFixed P₁ n ν B) - common‖ ≤
      (1334 * (P₁ : ℝ) + 141) / (2 : ℝ) ^ B := by
    rw [hcommon_eq]
    have hsc := cScaleFixed_err B (logRealPrefactorFixed P₁ ν B) (topBitExpFixed P₁ n ν B)
    have hprod : ‖(((logRealPrefactorFixed P₁ ν B : ℝ) / (2 : ℝ) ^ B : ℝ) : ℂ) *
        roundedWeightOfPair B (topBitExpFixed P₁ n ν B) - (r_exact : ℂ) * Complex.exp (negRotExpArg P₁ n ν)‖ ≤
        (1334 * (P₁ : ℝ) + 139) / (2 : ℝ) ^ B := by
      have hsp : (((logRealPrefactorFixed P₁ ν B : ℝ) / (2 : ℝ) ^ B : ℝ) : ℂ) *
            roundedWeightOfPair B (topBitExpFixed P₁ n ν B) - (r_exact : ℂ) * Complex.exp (negRotExpArg P₁ n ν) =
          (((logRealPrefactorFixed P₁ ν B : ℝ) / (2 : ℝ) ^ B : ℝ) : ℂ) *
            (roundedWeightOfPair B (topBitExpFixed P₁ n ν B) - Complex.exp (negRotExpArg P₁ n ν)) +
          (((logRealPrefactorFixed P₁ ν B : ℝ) / (2 : ℝ) ^ B - r_exact : ℝ) : ℂ) *
            Complex.exp (negRotExpArg P₁ n ν) := by push_cast; ring
      rw [hsp]
      calc ‖_ + _‖ ≤ _ + _ := norm_add_le _ _
        _ = |(logRealPrefactorFixed P₁ ν B : ℝ) / (2 : ℝ) ^ B| *
              ‖roundedWeightOfPair B (topBitExpFixed P₁ n ν B) - Complex.exp (negRotExpArg P₁ n ν)‖ +
            |(logRealPrefactorFixed P₁ ν B : ℝ) / (2 : ℝ) ^ B - r_exact| *
              ‖Complex.exp (negRotExpArg P₁ n ν)‖ := by
              rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ 7 * ((182 * (P₁ : ℝ) + 19) / (2 : ℝ) ^ B) + ((60 * (P₁ : ℝ) + 4) / (2 : ℝ) ^ B) * 1 :=
              add_le_add (mul_le_mul hr_hat htop_err (norm_nonneg _) (by norm_num))
                (mul_le_mul hr_err htop_norm (norm_nonneg _) (by positivity))
        _ = (1334 * (P₁ : ℝ) + 137) / (2 : ℝ) ^ B := by ring
        _ ≤ (1334 * (P₁ : ℝ) + 139) / (2 : ℝ) ^ B := div_le_div_of_nonneg_right (by linarith) (le_of_lt h2pos)
    have htri := norm_sub_le_norm_sub_add_norm_sub (roundedWeightOfPair B (logCommonFactorFixed P₁ n ν B))
      ((((logRealPrefactorFixed P₁ ν B : ℝ) / (2 : ℝ) ^ B : ℝ) : ℂ) *
        roundedWeightOfPair B (topBitExpFixed P₁ n ν B))
      ((r_exact : ℂ) * Complex.exp (negRotExpArg P₁ n ν))
    have hsum : 2 / (2 : ℝ) ^ B + (1334 * (P₁ : ℝ) + 139) / (2 : ℝ) ^ B =
        (1334 * (P₁ : ℝ) + 141) / (2 : ℝ) ^ B := by ring
    dsimp only [logCommonFactorFixed] at htri ⊢
    linarith only [hsc, hprod, htri, hsum]
  refine ⟨htot_err, ?_, hcommon_norm⟩
  have hle1 : (1334 * (P₁ : ℝ) + 141) / (2 : ℝ) ^ B ≤ 1 := by
    rw [div_le_one h2pos]; nlinarith only [hP16, hPpow, h2B_ge, h24]
  have ht := norm_sub_norm_le (roundedWeightOfPair B (logCommonFactorFixed P₁ n ν B)) common
  linarith only [ht, htot_err, hcommon_norm, hle1]

private lemma logSumFixed_err {ℓ P₁ n : ℕ} (hP : 1 ≤ P₁) (hn : n < cauchyL1 P₁) (B : ℕ) :
    let φ : ℂ := (cauchyAngle P₁ n : ℂ)
    let z : ℂ := (3 / 2 : ℂ) + Complex.exp (Complex.I * φ)
    let L : ℂ := (ℓ : ℂ) * (Real.log 2 : ℂ) + Complex.log z
    ‖roundedWeightOfPair B (logSumFixed ℓ P₁ n B) - L‖ ≤ ((ℓ : ℝ) + 6) / (2 : ℝ) ^ B ∧
    ‖L‖ ≤ (ℓ : ℝ) + 6 := by
  intro φ z L
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  set θ_i := cauchyAngleFixed P₁ n B
  set cl := complexLogCircleFixed θ_i B
  set φh : ℝ := (θ_i : ℝ) / (2 : ℝ) ^ B
  have hlog2 : |(log2Fixed B : ℝ) / (2 : ℝ) ^ B - Real.log 2| ≤ 1 / (2 : ℝ) ^ B := by
    have := log2Fixed_spec B; rwa [zpow_neg, zpow_natCast, ← one_div] at this
  have hcl_re : |(cl.1 : ℝ) / (2 : ℝ) ^ B -
      (Complex.log ((3 / 2 : ℂ) + Complex.exp (Complex.I * (φh : ℂ)))).re| ≤ 1 / (2 : ℝ) ^ B := by
    have := complexLogCircleFixed_re_spec θ_i B; rwa [zpow_neg, zpow_natCast, ← one_div] at this
  have hcl_im : |(cl.2 : ℝ) / (2 : ℝ) ^ B -
      (Complex.log ((3 / 2 : ℂ) + Complex.exp (Complex.I * (φh : ℂ)))).im| ≤ 1 / (2 : ℝ) ^ B := by
    have := complexLogCircleFixed_im_spec θ_i B; rwa [zpow_neg, zpow_natCast, ← one_div] at this
  have hcl_err1 : ‖roundedWeightOfPair B cl -
      Complex.log ((3 / 2 : ℂ) + Complex.exp (Complex.I * (φh : ℂ)))‖ ≤ 2 / (2 : ℝ) ^ B := by
    have hnorm := Complex.norm_le_abs_re_add_abs_im
      (roundedWeightOfPair B cl - Complex.log ((3 / 2 : ℂ) + Complex.exp (Complex.I * (φh : ℂ))))
    rw [Complex.sub_re, Complex.sub_im, roundedWeightOfPair_re, roundedWeightOfPair_im] at hnorm
    have h2sum : 1 / (2 : ℝ) ^ B + 1 / (2 : ℝ) ^ B = 2 / (2 : ℝ) ^ B := by ring
    linarith only [hnorm, hcl_re, hcl_im, h2sum]
  have hcl_err2 : ‖Complex.log ((3 / 2 : ℂ) + Complex.exp (Complex.I * (φh : ℂ))) - Complex.log z‖ ≤
      4 / (2 : ℝ) ^ B := by
    have hlip := complex_log_circle_lipschitz φh (cauchyAngle P₁ n)
    have hφ := cauchyAngleFixed_err hP hn B
    calc ‖Complex.log ((3 / 2 : ℂ) + Complex.exp (Complex.I * (φh : ℂ))) - Complex.log z‖
        ≤ 2 * |φh - cauchyAngle P₁ n| := hlip
      _ ≤ 2 * (2 / (2 : ℝ) ^ B) := mul_le_mul_of_nonneg_left hφ (by norm_num)
      _ = 4 / (2 : ℝ) ^ B := by ring
  have hcl_tot : ‖roundedWeightOfPair B cl - Complex.log z‖ ≤ 6 / (2 : ℝ) ^ B := by
    have htri := norm_sub_le_norm_sub_add_norm_sub (roundedWeightOfPair B cl)
      (Complex.log ((3 / 2 : ℂ) + Complex.exp (Complex.I * (φh : ℂ)))) (Complex.log z)
    have h6 : 2 / (2 : ℝ) ^ B + 4 / (2 : ℝ) ^ B = 6 / (2 : ℝ) ^ B := by ring
    linarith only [htri, hcl_err1, hcl_err2, h6]
  have hsplit : roundedWeightOfPair B (logSumFixed ℓ P₁ n B) - L =
      ((((ℓ : ℝ) * ((log2Fixed B : ℝ) / (2 : ℝ) ^ B - Real.log 2)) : ℝ) : ℂ) +
        (roundedWeightOfPair B cl - Complex.log z) := by
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, roundedWeightOfPair_re,
        logSumFixed, cl, θ_i, L, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
        Complex.ofReal_im, mul_zero, sub_zero, Int.cast_add, Int.cast_mul, Int.cast_natCast]
      ring
    · simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, roundedWeightOfPair_im,
        logSumFixed, cl, θ_i, L, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
        Complex.ofReal_re, mul_zero, zero_mul, add_zero, zero_add]
  have hL_norm : ‖L‖ ≤ (ℓ : ℝ) + 6 := by
    have hcos : (Complex.exp (Complex.I * φ)).re = Real.cos (cauchyAngle P₁ n) := by
      dsimp only [φ]; rw [mul_comm, Complex.exp_mul_I]; simp [Complex.cos_ofReal_re]
    have hz_re : (1 / 4 : ℝ) ≤ z.re := by dsimp only [z]; simp [hcos]; linarith [Real.neg_one_le_cos (cauchyAngle P₁ n)]
    have hz_norm : ‖z‖ ≤ 11 / 4 := by
      calc ‖z‖ ≤ ‖(3 / 2 : ℂ)‖ + ‖Complex.exp (Complex.I * φ)‖ := norm_add_le _ _
        _ = 3 / 2 + 1 := by rw [Complex.norm_exp]; simp [φ]
        _ ≤ 11 / 4 := by norm_num
    have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc ‖L‖ ≤ ‖(ℓ : ℂ) * (Real.log 2 : ℂ)‖ + ‖Complex.log z‖ := norm_add_le _ _
      _ = (ℓ : ℝ) * Real.log 2 + ‖Complex.log z‖ := by
          rw [norm_mul, Complex.norm_natCast, Complex.norm_real,
            Real.norm_of_nonneg (le_of_lt (Real.log_pos (by norm_num)))]
      _ ≤ (ℓ : ℝ) * 1 + 6 := add_le_add (mul_le_mul_of_nonneg_left hlog2_le1 (Nat.cast_nonneg _))
            (norm_complex_log_le_six hz_re hz_norm)
      _ = (ℓ : ℝ) + 6 := by ring
  refine ⟨?_, hL_norm⟩
  rw [hsplit]
  calc ‖_ + _‖ ≤ ‖((((ℓ : ℝ) * ((log2Fixed B : ℝ) / (2 : ℝ) ^ B - Real.log 2)) : ℝ) : ℂ)‖ +
        ‖roundedWeightOfPair B cl - Complex.log z‖ := norm_add_le _ _
    _ = (ℓ : ℝ) * |(log2Fixed B : ℝ) / (2 : ℝ) ^ B - Real.log 2| +
        ‖roundedWeightOfPair B cl - Complex.log z‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    _ ≤ (ℓ : ℝ) * (1 / (2 : ℝ) ^ B) + 6 / (2 : ℝ) ^ B :=
          add_le_add (mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)) hcl_tot
    _ = ((ℓ : ℝ) + 6) / (2 : ℝ) ^ B := by ring

/-! ### Padded `PTM2` Machines for `logCommonFactorFixed` & `logSumFixed` -/

def logCommonFactorFixedPad (P₁ n ν B : ℕ) (pad : List Bool) : IntPair :=
  let ηt := Int.fdiv (laplaceEtaFixedPad P₁ B pad * laplaceNodeFixedPad P₁ ν B pad) ((2 ^ B : ℕ) : ℤ)
  let r := Int.fdiv ηt ((cauchyL1 P₁ : ℕ) : ℤ)
  let top := cExpFixedPad B (negRotExpArgFixedPad P₁ n ν B pad) pad
  cScaleFixed B r top

lemma logCommonFactorFixedPad_eq {P₁ n ν B : ℕ} {pad : List Bool}
    (hP : 16 ≤ P₁) (hn : n < cauchyL1 P₁) (hν : ν < laplaceL0 P₁) (hB : 8 ≤ B)
    (hpad : B + (10 * P₁ + 2) ≤ pad.length) :
    logCommonFactorFixedPad P₁ n ν B pad = logCommonFactorFixed P₁ n ν B := by
  unfold logCommonFactorFixedPad logCommonFactorFixed logRealPrefactorFixed topBitExpFixed
  rw [laplaceEtaFixedPad_eq (by omega), laplaceNodeFixedPad_eq hP hν (by omega),
    negRotExpArgFixedPad_eq hP hν (by omega)]
  have hexpM := (negRotExpArgFixed_re_bounds (B := B) hP hn hν hB).2
  rw [cExpFixedPad_eq (by omega)]

private noncomputable def ptmLogCommonFactorFixedPadRaw :
    PTM2 (pairBitEnc nat4Enc boolListBitEnc) intPairEnc
      (fun p => logCommonFactorFixedPad p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2) :=
  let pe := pairBitEnc nat4Enc boolListBitEnc
  let mIn := PTM2.fst nat4Enc boolListBitEnc
  let mPad := PTM2.snd nat4Enc boolListBitEnc
  let mP := (mIn.comp (PTM2.fst nat2Enc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let mNu := (mIn.comp (PTM2.snd nat2Enc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let mB := (mIn.comp (PTM2.snd nat2Enc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let mEta := ((mP.pair mB).pair mPad).comp ptmLaplaceEtaFixedPad
  let mT := ((mP.pair (mNu.pair mB)).pair mPad).comp ptmLaplaceNodeFixedPad
  let mEtaT := (((mEta.pair mT).comp PTM2.intMul).pair mB).comp PTM2.intShiftR
  let mL1 := (((PTM2.const pe natEnc 24).pair mP).comp PTM2.natMul).comp PTM2.natToInt
  let mR := (mEtaT.pair mL1).comp PTM2.intDivFloor
  let mTop := ((mB.pair ptmNegRotExpArgFixedPad).pair mPad).comp ptmCExpFixedPad
  ((mB.pair (mR.pair mTop)).comp ptmCScaleFixed).weaken (fun _ => rfl)

noncomputable def tmLogCommonFactorFixedPad := ptmLogCommonFactorFixedPadRaw.spec
lemma polyTM2_logCommonFactorFixedPad : PolyTM2 tmLogCommonFactorFixedPad := ptmLogCommonFactorFixedPadRaw.poly
attribute [irreducible] tmLogCommonFactorFixedPad
noncomputable def ptmLogCommonFactorFixedPad :
    PTM2 (pairBitEnc nat4Enc boolListBitEnc) intPairEnc
      (fun p => logCommonFactorFixedPad p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2) :=
  ⟨tmLogCommonFactorFixedPad, polyTM2_logCommonFactorFixedPad⟩

def logSumFixedPad (ℓ P₁ n B : ℕ) (pad : List Bool) : IntPair :=
  let θ := cauchyAngleFixedPad P₁ n B pad
  let cl := if decide (B ≤ pad.length) then complexLogCircleFixed θ B else (0, 0)
  let l2 := if decide (B ≤ pad.length) then log2Fixed B else 0
  ((ℓ : ℤ) * l2 + cl.1, cl.2)

lemma logSumFixedPad_eq {ℓ P₁ n B : ℕ} {pad : List Bool} (hpad : B + 2 ≤ pad.length) :
    logSumFixedPad ℓ P₁ n B pad = logSumFixed ℓ P₁ n B := by
  unfold logSumFixedPad logSumFixed
  rw [cauchyAngleFixedPad_eq hpad]
  have hB : B ≤ pad.length := by omega
  simp [hB]

private noncomputable def ptmLogSumFixedPadRaw :
    PTM2 (pairBitEnc nat4Enc boolListBitEnc) intPairEnc
      (fun p => logSumFixedPad p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2) :=
  let mIn := PTM2.fst nat4Enc boolListBitEnc
  let mPad := PTM2.snd nat4Enc boolListBitEnc
  let mL := (mIn.comp (PTM2.fst nat2Enc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let mP := (mIn.comp (PTM2.fst nat2Enc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let mN := (mIn.comp (PTM2.snd nat2Enc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let mB := (mIn.comp (PTM2.snd nat2Enc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let mTh := ((mP.pair (mN.pair mB)).pair mPad).comp ptmCauchyAngleFixedPad
  let mCL := ((mTh.pair mB).pair mPad).comp ptmComplexLogCircleFixedPad
  let mCL1 := mCL.comp (PTM2.fst intBitEnc intBitEnc)
  let mCL2 := mCL.comp (PTM2.snd intBitEnc intBitEnc)
  let mL2 := (mB.pair mPad).comp ptmLog2FixedPad
  let mRe := ((((mL.comp PTM2.natToInt).pair mL2).comp PTM2.intMul).pair mCL1).comp PTM2.intAdd
  (mRe.pair mCL2).weaken (fun _ => rfl)

noncomputable def tmLogSumFixedPad := ptmLogSumFixedPadRaw.spec
lemma polyTM2_logSumFixedPad : PolyTM2 tmLogSumFixedPad := ptmLogSumFixedPadRaw.poly
attribute [irreducible] tmLogSumFixedPad
noncomputable def ptmLogSumFixedPad :
    PTM2 (pairBitEnc nat4Enc boolListBitEnc) intPairEnc
      (fun p => logSumFixedPad p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2) :=
  ⟨tmLogSumFixedPad, polyTM2_logSumFixedPad⟩

/-! ## Section 2: `logScalarApprox` & `invLogScalarApprox` — Certified Evaluators & `TM2Spec` -/

/-- Certified fixed-point approximation to `logScalar ℓ_m P₁ σ₂` at precision `2^(-P₂)`. -/
def logScalarApprox (ℓ_m P₁ : ℕ) (σ₂ : LogTupleRaw) (P₂ : ℕ) : IntPair :=
  let g := P₁ + (natEnc ℓ_m).length + 24
  let B := P₂ + g
  let common := logCommonFactorFixed P₁ σ₂.1 σ₂.2 B
  let ls := logSumFixed ℓ_m P₁ σ₂.1 B
  roundWeight g (cMulFixed B common ls)

/-- Certified error bound for `logScalarApprox`: within `2^(-P₂)` of `logScalar ℓ_m P₁ σ₂`. -/
theorem logScalarApprox_err {ℓ_m P₁ : ℕ} (hP : 16 ≤ P₁) (σ₂ : LogTuple P₁) (P₂ : ℕ) :
    ‖roundedWeightOfPair P₂ (logScalarApprox ℓ_m P₁ (logTupleToRaw σ₂) P₂) -
      logScalar ℓ_m P₁ σ₂‖ ≤ (2 : ℝ) ^ (-(P₂ : ℤ)) := by
  set g := P₁ + (natEnc ℓ_m).length + 24
  set B := P₂ + g
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have hcm := logCommonFactorFixed_err (B := B) hP σ₂.1.isLt σ₂.2.isLt (by omega)
  have hls := logSumFixed_err (ℓ := ℓ_m) (B := B) (by omega : 1 ≤ P₁) σ₂.1.isLt
  set φ : ℂ := (cauchyAngle P₁ σ₂.1.val : ℂ)
  set z₂ : ℂ := (3 / 2 : ℂ) + Complex.exp (Complex.I * φ)
  set common_ex : ℂ := (1 / (cauchyL1 P₁ : ℂ)) * (laplaceEta P₁ : ℂ) * (laplaceNode P₁ σ₂.2.val : ℂ) *
    Complex.exp (-(laplaceNode P₁ σ₂.2.val : ℂ) * Complex.exp (-Complex.I * φ) * (z₂ - 1))
  set L_ex : ℂ := (ℓ_m : ℂ) * (Real.log 2 : ℂ) + Complex.log z₂
  have hlogSc_eq : logScalar ℓ_m P₁ σ₂ = common_ex * L_ex := by
    unfold logScalar; dsimp only [common_ex, L_ex, φ, z₂]; ring
  set cm_i := logCommonFactorFixed P₁ σ₂.1.val σ₂.2.val B
  set ls_i := logSumFixed ℓ_m P₁ σ₂.1.val B
  have hmul := cMulFixed_err B cm_i ls_i
  have hprod_err : ‖roundedWeightOfPair B cm_i * roundedWeightOfPair B ls_i - common_ex * L_ex‖ ≤
      ((1334 * (P₁ : ℝ) + 148) * ((ℓ_m : ℝ) + 6)) / (2 : ℝ) ^ B := by
    have hsp : roundedWeightOfPair B cm_i * roundedWeightOfPair B ls_i - common_ex * L_ex =
        roundedWeightOfPair B cm_i * (roundedWeightOfPair B ls_i - L_ex) +
        (roundedWeightOfPair B cm_i - common_ex) * L_ex := by ring
    rw [hsp]
    calc ‖_ + _‖ ≤ ‖roundedWeightOfPair B cm_i * (roundedWeightOfPair B ls_i - L_ex)‖ +
          ‖(roundedWeightOfPair B cm_i - common_ex) * L_ex‖ := norm_add_le _ _
      _ = ‖roundedWeightOfPair B cm_i‖ * ‖roundedWeightOfPair B ls_i - L_ex‖ +
          ‖roundedWeightOfPair B cm_i - common_ex‖ * ‖L_ex‖ := by rw [norm_mul, norm_mul]
      _ ≤ 7 * (((ℓ_m : ℝ) + 6) / (2 : ℝ) ^ B) + ((1334 * (P₁ : ℝ) + 141) / (2 : ℝ) ^ B) * ((ℓ_m : ℝ) + 6) :=
          add_le_add (mul_le_mul hcm.2.1 hls.1 (norm_nonneg _) (by norm_num))
            (mul_le_mul hcm.1 hls.2 (norm_nonneg _) (by positivity))
      _ = ((1334 * (P₁ : ℝ) + 148) * ((ℓ_m : ℝ) + 6)) / (2 : ℝ) ^ B := by ring
  have hpre : ‖roundedWeightOfPair (P₂ + g) (cMulFixed B cm_i ls_i) - logScalar ℓ_m P₁ σ₂‖ ≤
      (2 : ℝ) ^ (-((P₂ + 3 : ℕ) : ℤ)) := by
    rw [hlogSc_eq]
    have htri := norm_sub_le_norm_sub_add_norm_sub (roundedWeightOfPair B (cMulFixed B cm_i ls_i))
      (roundedWeightOfPair B cm_i * roundedWeightOfPair B ls_i) (common_ex * L_ex)
    have hPpow : (P₁ : ℝ) ≤ (2 : ℝ) ^ P₁ := by exact_mod_cast le_of_lt Nat.lt_two_pow_self
    have hLpow : (ℓ_m : ℝ) ≤ (2 : ℝ) ^ (natEnc ℓ_m).length := by
      exact_mod_cast le_of_lt (lt_two_pow_natEnc_length ℓ_m)
    have h1L : (1 : ℝ) ≤ (2 : ℝ) ^ (natEnc ℓ_m).length := one_le_pow₀ (by norm_num)
    have h1P : (1 : ℝ) ≤ (2 : ℝ) ^ P₁ := one_le_pow₀ (by norm_num)
    have hnum : 2 + (1334 * (P₁ : ℝ) + 148) * ((ℓ_m : ℝ) + 6) ≤ (2 : ℝ) ^ (g - 3) := by
      have hg : g - 3 = P₁ + (natEnc ℓ_m).length + 21 := by omega
      rw [hg, pow_add, pow_add]
      have h21 : (2 : ℝ) ^ 21 = 2097152 := by norm_num
      have h1 : 1334 * (P₁ : ℝ) + 148 ≤ 1500 * (2 : ℝ) ^ P₁ := by linarith only [hPpow, h1P]
      have h2 : (ℓ_m : ℝ) + 6 ≤ 7 * (2 : ℝ) ^ (natEnc ℓ_m).length := by linarith only [hLpow, h1L]
      have hmul2 : (1334 * (P₁ : ℝ) + 148) * ((ℓ_m : ℝ) + 6) ≤
          (1500 * (2 : ℝ) ^ P₁) * (7 * (2 : ℝ) ^ (natEnc ℓ_m).length) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      have hprod1 : (1 : ℝ) ≤ (2 : ℝ) ^ P₁ * (2 : ℝ) ^ (natEnc ℓ_m).length := by nlinarith only [h1P, h1L]
      nlinarith only [hmul2, hprod1, h21]
    have hpow_rhs : (2 : ℝ) ^ (g - 3) / (2 : ℝ) ^ B = (2 : ℝ) ^ (-((P₂ + 3 : ℕ) : ℤ)) := by
      rw [zpow_neg, zpow_natCast, show B = (P₂ + 3) + (g - 3) by omega, pow_add]
      field_simp [ne_of_gt (by positivity : (0 : ℝ) < (2 : ℝ) ^ (g - 3)),
        ne_of_gt (by positivity : (0 : ℝ) < (2 : ℝ) ^ (P₂ + 3))]
    have hsum : 2 / (2 : ℝ) ^ B + ((1334 * (P₁ : ℝ) + 148) * ((ℓ_m : ℝ) + 6)) / (2 : ℝ) ^ B =
        (2 + (1334 * (P₁ : ℝ) + 148) * ((ℓ_m : ℝ) + 6)) / (2 : ℝ) ^ B := by ring
    calc ‖roundedWeightOfPair B (cMulFixed B cm_i ls_i) - common_ex * L_ex‖
        ≤ (2 + (1334 * (P₁ : ℝ) + 148) * ((ℓ_m : ℝ) + 6)) / (2 : ℝ) ^ B := by linarith only [htri, hmul, hprod_err, hsum]
      _ ≤ (2 : ℝ) ^ (g - 3) / (2 : ℝ) ^ B := div_le_div_of_nonneg_right hnum (le_of_lt h2pos)
      _ = (2 : ℝ) ^ (-((P₂ + 3 : ℕ) : ℤ)) := hpow_rhs
  have hdef : logScalarApprox ℓ_m P₁ (logTupleToRaw σ₂) P₂ = roundWeight g (cMulFixed B cm_i ls_i) := rfl
  rw [hdef]
  exact (roundWeight_five_eighths P₂ g (cMulFixed B cm_i ls_i) (logScalar ℓ_m P₁ σ₂) hpre).2.2

/-- Certified fixed-point approximation to `invLogScalar ℓ_y P₁ σ₃` at precision `2^(-P₂)`. -/
def invLogScalarApprox (ℓ_y P₁ : ℕ) (σ₃ : LogTupleRaw) (P₂ : ℕ) : IntPair :=
  let g := P₁ + (natEnc ℓ_y).length + 24
  let B := P₂ + g
  let common := logCommonFactorFixed P₁ σ₃.1 σ₃.2 B
  let invLs := cInvFixed B (logSumFixed ℓ_y P₁ σ₃.1 B)
  roundWeight g (cMulFixed B common invLs)

/-- Certified error bound for `invLogScalarApprox`: within `2^(-P₂)` of `invLogScalar ℓ_y P₁ σ₃`
whenever `16 ≤ P₁` and `2 ≤ ℓ_y`. -/
theorem invLogScalarApprox_err {ℓ_y P₁ : ℕ} (hP : 16 ≤ P₁) (hℓy : 2 ≤ ℓ_y) (σ₃ : LogTuple P₁) (P₂ : ℕ) :
    ‖roundedWeightOfPair P₂ (invLogScalarApprox ℓ_y P₁ (logTupleToRaw σ₃) P₂) -
      invLogScalar ℓ_y P₁ σ₃‖ ≤ (2 : ℝ) ^ (-(P₂ : ℤ)) := by
  set g := P₁ + (natEnc ℓ_y).length + 24
  set B := P₂ + g
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have hcm := logCommonFactorFixed_err (B := B) hP σ₃.1.isLt σ₃.2.isLt (by omega)
  have hls := logSumFixed_err (ℓ := ℓ_y) (B := B) (by omega : 1 ≤ P₁) σ₃.1.isLt
  set φ : ℂ := (cauchyAngle P₁ σ₃.1.val : ℂ)
  set z₃ : ℂ := (3 / 2 : ℂ) + Complex.exp (Complex.I * φ)
  set common_ex : ℂ := (1 / (cauchyL1 P₁ : ℂ)) * (laplaceEta P₁ : ℂ) * (laplaceNode P₁ σ₃.2.val : ℂ) *
    Complex.exp (-(laplaceNode P₁ σ₃.2.val : ℂ) * Complex.exp (-Complex.I * φ) * (z₃ - 1))
  set L_ex : ℂ := (ℓ_y : ℂ) * (Real.log 2 : ℂ) + Complex.log z₃
  have hinvSc_eq : invLogScalar ℓ_y P₁ σ₃ = common_ex * L_ex⁻¹ := by
    unfold invLogScalar; dsimp only [common_ex, L_ex, φ, z₃]; ring
  -- Lower bound 2/7 ≤ ‖L_ex‖ (from LogFactors.lean)
  have hL_ge : (2 / 7 : ℝ) ≤ ‖L_ex‖ := by
    have hz₃_re : (1 / 2 : ℝ) ≤ z₃.re := by
      have hcos : (Complex.exp (Complex.I * φ)).re = Real.cos (cauchyAngle P₁ σ₃.1.val) := by
        dsimp only [φ]; rw [mul_comm, Complex.exp_mul_I]; simp [Complex.cos_ofReal_re]
      dsimp only [z₃]; simp [hcos]; linarith [Real.neg_one_le_cos (cauchyAngle P₁ σ₃.1.val)]
    have hnorm_ge : (1 / 2 : ℝ) ≤ ‖z₃‖ := le_trans hz₃_re (Complex.re_le_norm z₃)
    have h2pow : (4 : ℝ) ≤ (2 : ℝ) ^ ℓ_y := by
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ ℓ_y := pow_le_pow_right₀ (by norm_num) hℓy
    have hre_eq : L_ex.re = Real.log ((2 : ℝ) ^ ℓ_y * ‖z₃‖) := by
      dsimp only [L_ex]
      rw [Complex.add_re, Complex.log_re, Real.log_mul (by positivity) (by linarith), Real.log_pow,
        Complex.mul_re, Complex.natCast_re, Complex.natCast_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have h75 : (7 / 5 : ℝ) ≤ (2 : ℝ) ^ ℓ_y * ‖z₃‖ := by nlinarith
    have hlog75 : (2 / 7 : ℝ) ≤ Real.log (7 / 5) := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 7 / 5)
      norm_num at this; linarith
    exact le_trans (le_trans hlog75 (Real.log_le_log (by norm_num) h75)) (hre_eq ▸ Complex.re_le_norm L_ex)
  have hL_ne : L_ex ≠ 0 := fun h0 => by rw [h0, norm_zero] at hL_ge; norm_num at hL_ge
  have hLinv_le : ‖L_ex⁻¹‖ ≤ 7 / 2 := by
    rw [norm_inv, inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  -- Lower bound 1/7 ≤ ‖roundedWeightOfPair B ls_i‖
  set ls_i := logSumFixed ℓ_y P₁ σ₃.1.val B
  have hPpow : (P₁ : ℝ) ≤ (2 : ℝ) ^ P₁ := by exact_mod_cast le_of_lt Nat.lt_two_pow_self
  have hLpow : (ℓ_y : ℝ) ≤ (2 : ℝ) ^ (natEnc ℓ_y).length := by
    exact_mod_cast le_of_lt (lt_two_pow_natEnc_length ℓ_y)
  have h1L : (1 : ℝ) ≤ (2 : ℝ) ^ (natEnc ℓ_y).length := one_le_pow₀ (by norm_num)
  have h1P : (1 : ℝ) ≤ (2 : ℝ) ^ P₁ := one_le_pow₀ (by norm_num)
  have h2B_ge : (2 : ℝ) ^ 24 * ((2 : ℝ) ^ P₁ * (2 : ℝ) ^ (natEnc ℓ_y).length) ≤ (2 : ℝ) ^ B := by
    have h1 : P₁ + (natEnc ℓ_y).length + 24 ≤ B := by omega
    calc (2 : ℝ) ^ 24 * ((2 : ℝ) ^ P₁ * (2 : ℝ) ^ (natEnc ℓ_y).length)
        = (2 : ℝ) ^ (P₁ + (natEnc ℓ_y).length + 24) := by rw [← pow_add, ← pow_add]; ring_nf
      _ ≤ (2 : ℝ) ^ B := pow_le_pow_right₀ (by norm_num) h1
  have hls_small : ((ℓ_y : ℝ) + 6) / (2 : ℝ) ^ B ≤ 1 / 7 := by
    rw [div_le_iff₀ h2pos]
    have h24 : (2 : ℝ) ^ 24 = 16777216 := by norm_num
    have h2 : (ℓ_y : ℝ) + 6 ≤ 7 * (2 : ℝ) ^ (natEnc ℓ_y).length := by linarith only [hLpow, h1L]
    nlinarith only [h2, h1P, h1L, h2B_ge, h24]
  have hls_hat_ge : (1 / 7 : ℝ) ≤ ‖roundedWeightOfPair B ls_i‖ := by
    have ht := norm_sub_norm_le L_ex (roundedWeightOfPair B ls_i)
    rw [norm_sub_rev] at ht
    linarith only [ht, hls.1, hL_ge, hls_small]
  have hls_hat_ne : roundedWeightOfPair B ls_i ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at hls_hat_ge; norm_num at hls_hat_ge
  have hls_sq_ne : ls_i.1 * ls_i.1 + ls_i.2 * ls_i.2 ≠ 0 := by
    intro h0
    have hsq1 : 0 ≤ ls_i.1 * ls_i.1 := mul_self_nonneg ls_i.1
    have hsq2 : 0 ≤ ls_i.2 * ls_i.2 := mul_self_nonneg ls_i.2
    have h1 : ls_i.1 = 0 := mul_self_eq_zero.mp (by omega)
    have h2 : ls_i.2 = 0 := mul_self_eq_zero.mp (by omega)
    apply hls_hat_ne; apply Complex.ext
    · rw [roundedWeightOfPair_re, h1]; simp
    · rw [roundedWeightOfPair_im, h2]; simp
  -- Error of cInvFixed B ls_i
  set inv_i := cInvFixed B ls_i
  have hinv_err : ‖roundedWeightOfPair B inv_i - L_ex⁻¹‖ ≤ (25 * ((ℓ_y : ℝ) + 6) + 2) / (2 : ℝ) ^ B := by
    have h1 := cInvFixed_err B ls_i hls_sq_ne
    have h2 : ‖(roundedWeightOfPair B ls_i)⁻¹ - L_ex⁻¹‖ ≤ 25 * ((ℓ_y : ℝ) + 6) / (2 : ℝ) ^ B := by
      have hdiff : (roundedWeightOfPair B ls_i)⁻¹ - L_ex⁻¹ =
          (L_ex - roundedWeightOfPair B ls_i) / (roundedWeightOfPair B ls_i * L_ex) := by
        field_simp [hls_hat_ne, hL_ne]
      rw [hdiff, norm_div, norm_mul, norm_sub_rev]
      have hden : (2 / 49 : ℝ) ≤ ‖roundedWeightOfPair B ls_i‖ * ‖L_ex‖ := by
        calc (2 / 49 : ℝ) = (1 / 7) * (2 / 7) := by norm_num
          _ ≤ ‖roundedWeightOfPair B ls_i‖ * ‖L_ex‖ := mul_le_mul hls_hat_ge hL_ge (by norm_num) (norm_nonneg _)
      calc ‖roundedWeightOfPair B ls_i - L_ex‖ / (‖roundedWeightOfPair B ls_i‖ * ‖L_ex‖)
          ≤ (((ℓ_y : ℝ) + 6) / (2 : ℝ) ^ B) / (2 / 49) :=
            div_le_div₀ (by positivity) hls.1 (by norm_num) hden
        _ = (49 / 2) * ((ℓ_y : ℝ) + 6) / (2 : ℝ) ^ B := by ring
        _ ≤ 25 * ((ℓ_y : ℝ) + 6) / (2 : ℝ) ^ B := div_le_div_of_nonneg_right (by linarith) (le_of_lt h2pos)
    have htri := norm_sub_le_norm_sub_add_norm_sub (roundedWeightOfPair B inv_i)
      (roundedWeightOfPair B ls_i)⁻¹ L_ex⁻¹
    have hsum : 2 / (2 : ℝ) ^ B + 25 * ((ℓ_y : ℝ) + 6) / (2 : ℝ) ^ B =
        (25 * ((ℓ_y : ℝ) + 6) + 2) / (2 : ℝ) ^ B := by ring
    linarith only [h1, h2, htri, hsum]
  -- Product with logCommonFactorFixed
  set cm_i := logCommonFactorFixed P₁ σ₃.1.val σ₃.2.val B
  have hmul := cMulFixed_err B cm_i inv_i
  have hprod_err : ‖roundedWeightOfPair B cm_i * roundedWeightOfPair B inv_i - common_ex * L_ex⁻¹‖ ≤
      (175 * ((ℓ_y : ℝ) + 6) + 4669 * (P₁ : ℝ) + 510) / (2 : ℝ) ^ B := by
    have hsp : roundedWeightOfPair B cm_i * roundedWeightOfPair B inv_i - common_ex * L_ex⁻¹ =
        roundedWeightOfPair B cm_i * (roundedWeightOfPair B inv_i - L_ex⁻¹) +
        (roundedWeightOfPair B cm_i - common_ex) * L_ex⁻¹ := by ring
    rw [hsp]
    calc ‖_ + _‖ ≤ ‖roundedWeightOfPair B cm_i * (roundedWeightOfPair B inv_i - L_ex⁻¹)‖ +
          ‖(roundedWeightOfPair B cm_i - common_ex) * L_ex⁻¹‖ := norm_add_le _ _
      _ = ‖roundedWeightOfPair B cm_i‖ * ‖roundedWeightOfPair B inv_i - L_ex⁻¹‖ +
          ‖roundedWeightOfPair B cm_i - common_ex‖ * ‖L_ex⁻¹‖ := by rw [norm_mul, norm_mul]
      _ ≤ 7 * ((25 * ((ℓ_y : ℝ) + 6) + 2) / (2 : ℝ) ^ B) +
          ((1334 * (P₁ : ℝ) + 141) / (2 : ℝ) ^ B) * (7 / 2) :=
          add_le_add (mul_le_mul hcm.2.1 hinv_err (norm_nonneg _) (by norm_num))
            (mul_le_mul hcm.1 hLinv_le (norm_nonneg _) (by positivity))
      _ = (175 * ((ℓ_y : ℝ) + 6) + 4669 * (P₁ : ℝ) + 1015 / 2) / (2 : ℝ) ^ B := by ring
      _ ≤ (175 * ((ℓ_y : ℝ) + 6) + 4669 * (P₁ : ℝ) + 510) / (2 : ℝ) ^ B :=
          div_le_div_of_nonneg_right (by linarith) (le_of_lt h2pos)
  have hpre : ‖roundedWeightOfPair (P₂ + g) (cMulFixed B cm_i inv_i) - invLogScalar ℓ_y P₁ σ₃‖ ≤
      (2 : ℝ) ^ (-((P₂ + 3 : ℕ) : ℤ)) := by
    rw [hinvSc_eq]
    have htri := norm_sub_le_norm_sub_add_norm_sub (roundedWeightOfPair B (cMulFixed B cm_i inv_i))
      (roundedWeightOfPair B cm_i * roundedWeightOfPair B inv_i) (common_ex * L_ex⁻¹)
    have hnum : 2 + (175 * ((ℓ_y : ℝ) + 6) + 4669 * (P₁ : ℝ) + 510) ≤ (2 : ℝ) ^ (g - 3) := by
      have hg : g - 3 = P₁ + (natEnc ℓ_y).length + 21 := by omega
      rw [hg, pow_add, pow_add]
      have h21 : (2 : ℝ) ^ 21 = 2097152 := by norm_num
      have hprod1 : (1 : ℝ) ≤ (2 : ℝ) ^ P₁ * (2 : ℝ) ^ (natEnc ℓ_y).length := by nlinarith only [h1P, h1L]
      have hPprod : (P₁ : ℝ) ≤ (2 : ℝ) ^ P₁ * (2 : ℝ) ^ (natEnc ℓ_y).length := by nlinarith only [hPpow, h1L]
      have hLprod : (ℓ_y : ℝ) ≤ (2 : ℝ) ^ P₁ * (2 : ℝ) ^ (natEnc ℓ_y).length := by nlinarith only [hLpow, h1P]
      nlinarith only [hprod1, hPprod, hLprod, h21]
    have hpow_rhs : (2 : ℝ) ^ (g - 3) / (2 : ℝ) ^ B = (2 : ℝ) ^ (-((P₂ + 3 : ℕ) : ℤ)) := by
      rw [zpow_neg, zpow_natCast, show B = (P₂ + 3) + (g - 3) by omega, pow_add]
      field_simp [ne_of_gt (by positivity : (0 : ℝ) < (2 : ℝ) ^ (g - 3)),
        ne_of_gt (by positivity : (0 : ℝ) < (2 : ℝ) ^ (P₂ + 3))]
    have hsum : 2 / (2 : ℝ) ^ B + (175 * ((ℓ_y : ℝ) + 6) + 4669 * (P₁ : ℝ) + 510) / (2 : ℝ) ^ B =
        (2 + (175 * ((ℓ_y : ℝ) + 6) + 4669 * (P₁ : ℝ) + 510)) / (2 : ℝ) ^ B := by ring
    calc ‖roundedWeightOfPair B (cMulFixed B cm_i inv_i) - common_ex * L_ex⁻¹‖
        ≤ (2 + (175 * ((ℓ_y : ℝ) + 6) + 4669 * (P₁ : ℝ) + 510)) / (2 : ℝ) ^ B := by
            linarith only [htri, hmul, hprod_err, hsum]
      _ ≤ (2 : ℝ) ^ (g - 3) / (2 : ℝ) ^ B := div_le_div_of_nonneg_right hnum (le_of_lt h2pos)
      _ = (2 : ℝ) ^ (-((P₂ + 3 : ℕ) : ℤ)) := hpow_rhs
  have hdef : invLogScalarApprox ℓ_y P₁ (logTupleToRaw σ₃) P₂ = roundWeight g (cMulFixed B cm_i inv_i) := rfl
  rw [hdef]
  exact (roundWeight_five_eighths P₂ g (cMulFixed B cm_i inv_i) (invLogScalar ℓ_y P₁ σ₃) hpre).2.2

/-- Input type `(ℓ, (P₁, (σ, P₂)))` for `tmLogScalarApprox` and `tmInvLogScalarApprox`. -/
abbrev LogScalarIn := ℕ × (ℕ × (LogTupleRaw × ℕ))
abbrev logScalarInEnc : LogScalarIn → List Bool :=
  pairBitEnc natEnc (pairBitEnc natEnc (pairBitEnc logTupleRawEnc natEnc))

def logScalarApproxPad (inp : LogScalarIn) (pad : List Bool) : IntPair :=
  let ℓ := inp.1; let P₁ := inp.2.1; let σ := inp.2.2.1; let P₂ := inp.2.2.2
  let g := P₁ + (natEnc ℓ).length + 24
  let B := P₂ + g
  let cm := logCommonFactorFixedPad P₁ σ.1 σ.2 B pad
  let ls := logSumFixedPad ℓ P₁ σ.1 B pad
  roundWeightPad g (cMulFixed B cm ls) pad

def logScalarPadLen (inp : LogScalarIn) : ℕ :=
  inp.2.2.2 + 12 * inp.2.1 + (natEnc inp.1).length + 40

lemma logScalarApproxPad_eq {ℓ_m P₁ : ℕ} (hP : 16 ≤ P₁) (σ₂ : LogTuple P₁) (P₂ : ℕ)
    {pad : List Bool} (hpad : logScalarPadLen (ℓ_m, (P₁, (logTupleToRaw σ₂, P₂))) ≤ pad.length) :
    logScalarApproxPad (ℓ_m, (P₁, (logTupleToRaw σ₂, P₂))) pad =
      logScalarApprox ℓ_m P₁ (logTupleToRaw σ₂) P₂ := by
  dsimp only [logScalarPadLen] at hpad
  unfold logScalarApproxPad logScalarApprox logTupleToRaw
  dsimp only
  rw [logCommonFactorFixedPad_eq hP σ₂.1.isLt σ₂.2.isLt (by omega) (by omega),
    logSumFixedPad_eq (by omega), roundWeightPad_eq (by omega)]

private noncomputable def ptmLogScalarApproxPadRaw :
    PTM2 (pairBitEnc logScalarInEnc boolListBitEnc) intPairEnc
      (fun p => logScalarApproxPad p.1 p.2) :=
  let mIn := PTM2.fst logScalarInEnc boolListBitEnc
  let mPad := PTM2.snd logScalarInEnc boolListBitEnc
  let mL := mIn.comp (PTM2.fst natEnc (pairBitEnc natEnc (pairBitEnc logTupleRawEnc natEnc)))
  let mRest := mIn.comp (PTM2.snd natEnc (pairBitEnc natEnc (pairBitEnc logTupleRawEnc natEnc)))
  let mP1 := mRest.comp (PTM2.fst natEnc (pairBitEnc logTupleRawEnc natEnc))
  let mSP := mRest.comp (PTM2.snd natEnc (pairBitEnc logTupleRawEnc natEnc))
  let mSig := mSP.comp (PTM2.fst logTupleRawEnc natEnc)
  let mP2 := mSP.comp (PTM2.snd logTupleRawEnc natEnc)
  let mN := mSig.comp (PTM2.fst natEnc natEnc)
  let mNu := mSig.comp (PTM2.snd natEnc natEnc)
  let mG := ((mP1.pair (mL.comp PTM2.natBitLen)).comp PTM2.natAdd).comp (PTM2.addConst 24)
  let mB := (mP2.pair mG).comp PTM2.natAdd
  let mCM := (((mP1.pair mN).pair (mNu.pair mB)).pair mPad).comp ptmLogCommonFactorFixedPad
  let mLS := (((mL.pair mP1).pair (mN.pair mB)).pair mPad).comp ptmLogSumFixedPad
  let mProd := (mB.pair (mCM.pair mLS)).comp ptmCMulFixed
  (((mG.pair mProd).pair mPad).comp ptmRoundWeightPad).weaken (fun _ => rfl)

noncomputable def tmLogScalarApproxPad := ptmLogScalarApproxPadRaw.spec
theorem polyTM2_logScalarApproxPad : PolyTM2 tmLogScalarApproxPad := ptmLogScalarApproxPadRaw.poly
attribute [irreducible] tmLogScalarApproxPad
noncomputable def ptmLogScalarApproxPad :
    PTM2 (pairBitEnc logScalarInEnc boolListBitEnc) intPairEnc
      (fun p => logScalarApproxPad p.1 p.2) :=
  ⟨tmLogScalarApproxPad, polyTM2_logScalarApproxPad⟩

private noncomputable def ptmLogScalarPadLen : PTM2 logScalarInEnc natEnc logScalarPadLen :=
  let mL := PTM2.fst natEnc (pairBitEnc natEnc (pairBitEnc logTupleRawEnc natEnc))
  let mRest := PTM2.snd natEnc (pairBitEnc natEnc (pairBitEnc logTupleRawEnc natEnc))
  let mP1 := mRest.comp (PTM2.fst natEnc (pairBitEnc logTupleRawEnc natEnc))
  let mP2 := (mRest.comp (PTM2.snd natEnc (pairBitEnc logTupleRawEnc natEnc))).comp (PTM2.snd logTupleRawEnc natEnc)
  let m12P1 := ((PTM2.const logScalarInEnc natEnc 12).pair mP1).comp PTM2.natMul
  ((((mP2.pair m12P1).comp PTM2.natAdd).pair (mL.comp PTM2.natBitLen)).comp PTM2.natAdd |>.comp
    (PTM2.addConst 40)).weaken (fun _ => rfl)

noncomputable def tmLogScalarApprox :
    TM2Spec logScalarInEnc intPairEnc
      (fun inp => logScalarApproxPad inp (List.replicate (logScalarPadLen inp) false)) :=
  unpadTM2 ptmLogScalarPadLen ptmLogScalarApproxPad

theorem tmLogScalarApprox_fn_eq {ℓ_m P₁ : ℕ} (hP : 16 ≤ P₁) (σ₂ : LogTuple P₁) (P₂ : ℕ) :
    logScalarApproxPad (ℓ_m, (P₁, (logTupleToRaw σ₂, P₂)))
      (List.replicate (logScalarPadLen (ℓ_m, (P₁, (logTupleToRaw σ₂, P₂)))) false) =
      logScalarApprox ℓ_m P₁ (logTupleToRaw σ₂) P₂ :=
  logScalarApproxPad_eq hP σ₂ P₂ (by simp)

theorem tmLogScalarApprox_cost :
    ∃ C d : ℕ, ∀ inp : LogScalarIn,
      tmLogScalarApprox.timeOf inp ≤ C * ((logScalarInEnc inp).length + logScalarPadLen inp + 1) ^ d ∧
      tmLogScalarApprox.spaceOf inp ≤ C * ((logScalarInEnc inp).length + logScalarPadLen inp + 1) ^ d :=
  unpadTM2_cost ptmLogScalarPadLen ptmLogScalarApproxPad

attribute [irreducible] tmLogScalarApprox

def invLogScalarApproxPad (inp : LogScalarIn) (pad : List Bool) : IntPair :=
  let ℓ := inp.1; let P₁ := inp.2.1; let σ := inp.2.2.1; let P₂ := inp.2.2.2
  let g := P₁ + (natEnc ℓ).length + 24
  let B := P₂ + g
  let cm := logCommonFactorFixedPad P₁ σ.1 σ.2 B pad
  let invLs := cInvFixedPad B (logSumFixedPad ℓ P₁ σ.1 B pad) pad
  roundWeightPad g (cMulFixed B cm invLs) pad

def invLogScalarPadLen (inp : LogScalarIn) : ℕ :=
  2 * inp.2.2.2 + 14 * inp.2.1 + 2 * (natEnc inp.1).length + 88

lemma invLogScalarApproxPad_eq {ℓ_y P₁ : ℕ} (hP : 16 ≤ P₁) (σ₃ : LogTuple P₁) (P₂ : ℕ)
    {pad : List Bool} (hpad : invLogScalarPadLen (ℓ_y, (P₁, (logTupleToRaw σ₃, P₂))) ≤ pad.length) :
    invLogScalarApproxPad (ℓ_y, (P₁, (logTupleToRaw σ₃, P₂))) pad =
      invLogScalarApprox ℓ_y P₁ (logTupleToRaw σ₃) P₂ := by
  dsimp only [invLogScalarPadLen] at hpad
  unfold invLogScalarApproxPad invLogScalarApprox logTupleToRaw
  dsimp only
  rw [logCommonFactorFixedPad_eq hP σ₃.1.isLt σ₃.2.isLt (by omega) (by omega),
    logSumFixedPad_eq (by omega), cInvFixedPad_eq (by omega), roundWeightPad_eq (by omega)]

private noncomputable def ptmInvLogScalarApproxPadRaw :
    PTM2 (pairBitEnc logScalarInEnc boolListBitEnc) intPairEnc
      (fun p => invLogScalarApproxPad p.1 p.2) :=
  let mIn := PTM2.fst logScalarInEnc boolListBitEnc
  let mPad := PTM2.snd logScalarInEnc boolListBitEnc
  let mL := mIn.comp (PTM2.fst natEnc (pairBitEnc natEnc (pairBitEnc logTupleRawEnc natEnc)))
  let mRest := mIn.comp (PTM2.snd natEnc (pairBitEnc natEnc (pairBitEnc logTupleRawEnc natEnc)))
  let mP1 := mRest.comp (PTM2.fst natEnc (pairBitEnc logTupleRawEnc natEnc))
  let mSP := mRest.comp (PTM2.snd natEnc (pairBitEnc logTupleRawEnc natEnc))
  let mSig := mSP.comp (PTM2.fst logTupleRawEnc natEnc)
  let mP2 := mSP.comp (PTM2.snd logTupleRawEnc natEnc)
  let mN := mSig.comp (PTM2.fst natEnc natEnc)
  let mNu := mSig.comp (PTM2.snd natEnc natEnc)
  let mG := ((mP1.pair (mL.comp PTM2.natBitLen)).comp PTM2.natAdd).comp (PTM2.addConst 24)
  let mB := (mP2.pair mG).comp PTM2.natAdd
  let mCM := (((mP1.pair mN).pair (mNu.pair mB)).pair mPad).comp ptmLogCommonFactorFixedPad
  let mLS := (((mL.pair mP1).pair (mN.pair mB)).pair mPad).comp ptmLogSumFixedPad
  let mInvLS := ((mB.pair mLS).pair mPad).comp ptmCInvFixedPad
  let mProd := (mB.pair (mCM.pair mInvLS)).comp ptmCMulFixed
  (((mG.pair mProd).pair mPad).comp ptmRoundWeightPad).weaken (fun _ => rfl)

noncomputable def tmInvLogScalarApproxPad := ptmInvLogScalarApproxPadRaw.spec
theorem polyTM2_invLogScalarApproxPad : PolyTM2 tmInvLogScalarApproxPad := ptmInvLogScalarApproxPadRaw.poly
attribute [irreducible] tmInvLogScalarApproxPad
noncomputable def ptmInvLogScalarApproxPad :
    PTM2 (pairBitEnc logScalarInEnc boolListBitEnc) intPairEnc
      (fun p => invLogScalarApproxPad p.1 p.2) :=
  ⟨tmInvLogScalarApproxPad, polyTM2_invLogScalarApproxPad⟩

private noncomputable def ptmInvLogScalarPadLen : PTM2 logScalarInEnc natEnc invLogScalarPadLen :=
  let mL := PTM2.fst natEnc (pairBitEnc natEnc (pairBitEnc logTupleRawEnc natEnc))
  let mRest := PTM2.snd natEnc (pairBitEnc natEnc (pairBitEnc logTupleRawEnc natEnc))
  let mP1 := mRest.comp (PTM2.fst natEnc (pairBitEnc logTupleRawEnc natEnc))
  let mP2 := (mRest.comp (PTM2.snd natEnc (pairBitEnc logTupleRawEnc natEnc))).comp (PTM2.snd logTupleRawEnc natEnc)
  let m2P2 := mP2.comp PTM2.natShiftL1
  let m14P1 := ((PTM2.const logScalarInEnc natEnc 14).pair mP1).comp PTM2.natMul
  let m2Len := (mL.comp PTM2.natBitLen).comp PTM2.natShiftL1
  ((((m2P2.pair m14P1).comp PTM2.natAdd).pair m2Len).comp PTM2.natAdd |>.comp
    (PTM2.addConst 88)).weaken (fun _ => rfl)

noncomputable def tmInvLogScalarApprox :
    TM2Spec logScalarInEnc intPairEnc
      (fun inp => invLogScalarApproxPad inp (List.replicate (invLogScalarPadLen inp) false)) :=
  unpadTM2 ptmInvLogScalarPadLen ptmInvLogScalarApproxPad

theorem tmInvLogScalarApprox_fn_eq {ℓ_y P₁ : ℕ} (hP : 16 ≤ P₁) (σ₃ : LogTuple P₁) (P₂ : ℕ) :
    invLogScalarApproxPad (ℓ_y, (P₁, (logTupleToRaw σ₃, P₂)))
      (List.replicate (invLogScalarPadLen (ℓ_y, (P₁, (logTupleToRaw σ₃, P₂)))) false) =
      invLogScalarApprox ℓ_y P₁ (logTupleToRaw σ₃) P₂ :=
  invLogScalarApproxPad_eq hP σ₃ P₂ (by simp)

theorem tmInvLogScalarApprox_cost :
    ∃ C d : ℕ, ∀ inp : LogScalarIn,
      tmInvLogScalarApprox.timeOf inp ≤ C * ((logScalarInEnc inp).length + invLogScalarPadLen inp + 1) ^ d ∧
      tmInvLogScalarApprox.spaceOf inp ≤ C * ((logScalarInEnc inp).length + invLogScalarPadLen inp + 1) ^ d :=
  unpadTM2_cost ptmInvLogScalarPadLen ptmInvLogScalarApproxPad

attribute [irreducible] tmInvLogScalarApprox

/-! ## Section 3: `logWeightsApprox` — Certified `M` Bitwise Weights for `logFactorM/Y` & `TM2Spec` -/

/-- Certified `M`-element list of rounded bitwise weights for `logFactorM` / `invLogFactorY`
at precision `2^(-P₀)`. -/
def logWeightsApprox (ℓ M P₁ : ℕ) (σ : LogTupleRaw) (P₀ : ℕ) : List IntPair :=
  let g := 11 * P₁ + 24
  let B := P₀ + g
  let w := posRotExpArgFixed P₁ σ.1 σ.2 B
  bitExpWeightsList ((ℓ, (P₀, g)), (w, (true, 0))) M

theorem logWeightsApprox_length (ℓ M P₁ : ℕ) (σ : LogTupleRaw) (P₀ : ℕ) :
    (logWeightsApprox ℓ M P₁ σ P₀).length = M := by
  unfold logWeightsApprox; exact bitExpWeightsList_length _ M

/-- Exact `5/8` coordinate rounding certificate for every bit `j : Fin M` of `logFactorM`
(and identically `invLogFactorY`). -/
theorem logWeightsApprox_hRound {ℓ M P₁ : ℕ} (hP : 16 ≤ P₁) (σ : LogTuple P₁) (P₀ : ℕ)
    (j : Fin M) :
    let uv := (logWeightsApprox ℓ M P₁ (logTupleToRaw σ) P₀)[j.val]'(by
      rw [logWeightsApprox_length]; exact j.isLt)
    let w := logFactorM ℓ P₁ σ j.val
    |(uv.1 : ℝ) - (2 : ℝ) ^ P₀ * w.re| ≤ 5 / 8 ∧
    |(uv.2 : ℝ) - (2 : ℝ) ^ P₀ * w.im| ≤ 5 / 8 := by
  set g := 11 * P₁ + 24
  set B := P₀ + g
  have hB8 : 8 ≤ B := by omega
  have hbud := bitExp_budget_le hP
  have hget : (logWeightsApprox ℓ M P₁ (logTupleToRaw σ) P₀)[j.val]'(by
      rw [logWeightsApprox_length]; exact j.isLt) =
      bitExpWeightAt ((ℓ, (P₀, g)), (posRotExpArgFixed P₁ σ.1.val σ.2.val B, (true, 0))) j.val := by
    unfold logWeightsApprox; rw [bitExpWeightsList_getElem _ _ _ j.isLt]; rfl
  have hw_err : ‖roundedWeightOfPair (P₀ + g) (posRotExpArgFixed P₁ σ.1.val σ.2.val B) -
      posRotExpArg P₁ σ.1.val σ.2.val‖ ≤ (132 * (P₁ : ℝ) + 6) / (2 : ℝ) ^ (P₀ + g) :=
    posRotExpArgFixed_err hP σ.1.isLt σ.2.isLt (by omega)
  have hre_exact : (posRotExpArg P₁ σ.1.val σ.2.val).re ≤ 6 * (P₁ : ℝ) + 1 := by
    rw [(posRotExpArg_re_im P₁ σ.1.val σ.2.val).1]
    have ht_pos := laplaceNode_pos P₁ σ.2.val
    have ht_le := le_of_lt (laplaceNode_lt hP σ.2.isLt)
    nlinarith [Real.cos_le_one (cauchyAngle P₁ σ.1.val)]
  have hre_hat : ((posRotExpArgFixed P₁ σ.1.val σ.2.val B).1 : ℝ) / (2 : ℝ) ^ (P₀ + g) ≤
      6 * (P₁ : ℝ) + 1 := by
    have h1 := (posRotExpArgFixed_re_bounds (B := B) hP σ.1.isLt σ.2.isLt hB8).1
    have hB24 : (2 : ℝ) ^ 24 * (2 : ℝ) ^ P₁ ≤ (2 : ℝ) ^ B := by
      calc (2 : ℝ) ^ 24 * (2 : ℝ) ^ P₁ = (2 : ℝ) ^ (P₁ + 24) := by rw [← pow_add, add_comm]
        _ ≤ (2 : ℝ) ^ B := pow_le_pow_right₀ (by norm_num) (by omega)
    have hPpow : (P₁ : ℝ) ≤ (2 : ℝ) ^ P₁ := by exact_mod_cast le_of_lt Nat.lt_two_pow_self
    have hP16 : (16 : ℝ) ≤ (P₁ : ℝ) := by exact_mod_cast hP
    have hle1 : (132 * (P₁ : ℝ) + 6) / (2 : ℝ) ^ B ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h24 : (2 : ℝ) ^ 24 = 16777216 := by norm_num
      nlinarith only [hP16, hPpow, hB24, h24]
    linarith only [h1, hle1]
  have h58 := bitExpWeightAt_hRound (ℓ := ℓ) (P₀ := P₀) (g := g)
    (w := posRotExpArgFixed P₁ σ.1.val σ.2.val B) (strictLt := true)
    (negIdxOpt := 0) (j := j.val)
    (wExact := posRotExpArg P₁ σ.1.val σ.2.val) (E := 132 * (P₁ : ℝ) + 6) (R := 6 * (P₁ : ℝ) + 1)
    (by positivity) (by positivity) hw_err hre_exact hre_hat (by omega) hbud
  have htarg : (if (if true = true then j.val < ℓ else j.val ≤ ℓ) then
      let base := Complex.exp (posRotExpArg P₁ σ.1.val σ.2.val * (2 : ℂ) ^ ((j.val : ℤ) - (ℓ : ℤ)))
      if 0 = j.val + 1 then -base else base else 1) =
      logFactorM ℓ P₁ σ j.val := by
    unfold logFactorM posRotExpArg; simp
  dsimp only; rw [hget, ← htarg]; exact h58

/-- Input type `((ℓ, M), (P₁, (σ, P₀)))` for `tmLogWeightsApprox`. -/
abbrev LogWeightsIn := (ℕ × ℕ) × (ℕ × (LogTupleRaw × ℕ))
abbrev logWeightsInEnc : LogWeightsIn → List Bool :=
  pairBitEnc nat2Enc (pairBitEnc natEnc (pairBitEnc logTupleRawEnc natEnc))

def logWeightsApproxPad (inp : LogWeightsIn) (pad : List Bool) : List IntPair :=
  let ℓ := inp.1.1; let M := inp.1.2; let P₁ := inp.2.1; let σ := inp.2.2.1; let P₀ := inp.2.2.2
  let g := 11 * P₁ + 24
  let B := P₀ + g
  let w := posRotExpArgFixedPad P₁ σ.1 σ.2 B pad
  bitExpWeightsListPad ((ℓ, (P₀, g)), (w, (true, 0))) M pad

def logWeightsPadLen (inp : LogWeightsIn) : ℕ :=
  inp.1.2 + inp.2.2.2 + 22 * inp.2.1 + 40

lemma logWeightsApproxPad_eq {ℓ M P₁ : ℕ} (hP : 16 ≤ P₁) (σ : LogTuple P₁) (P₀ : ℕ)
    {pad : List Bool} (hpad : logWeightsPadLen ((ℓ, M), (P₁, (logTupleToRaw σ, P₀))) ≤ pad.length) :
    logWeightsApproxPad ((ℓ, M), (P₁, (logTupleToRaw σ, P₀))) pad =
      logWeightsApprox ℓ M P₁ (logTupleToRaw σ) P₀ := by
  dsimp only [logWeightsPadLen] at hpad
  unfold logWeightsApproxPad logWeightsApprox logTupleToRaw
  dsimp only
  set g := 11 * P₁ + 24; set B := P₀ + g
  have hB8 : 8 ≤ B := by omega
  rw [posRotExpArgFixedPad_eq hP σ.2.isLt (by omega)]
  have hExp := (posRotExpArgFixed_re_bounds (B := B) hP σ.1.isLt σ.2.isLt hB8).2
  dsimp only [B] at hExp ⊢
  exact bitExpWeightsListPad_eq (by omega) (by dsimp only; omega)

private noncomputable def ptmLogWeightsApproxPadRaw :
    PTM2 (pairBitEnc logWeightsInEnc boolListBitEnc) intPairListEnc
      (fun p => logWeightsApproxPad p.1 p.2) :=
  let pe := pairBitEnc logWeightsInEnc boolListBitEnc
  let mIn := PTM2.fst logWeightsInEnc boolListBitEnc
  let mPad := PTM2.snd logWeightsInEnc boolListBitEnc
  let mLM := mIn.comp (PTM2.fst nat2Enc (pairBitEnc natEnc (pairBitEnc logTupleRawEnc natEnc)))
  let mRest := mIn.comp (PTM2.snd nat2Enc (pairBitEnc natEnc (pairBitEnc logTupleRawEnc natEnc)))
  let mL := mLM.comp (PTM2.fst natEnc natEnc)
  let mM := mLM.comp (PTM2.snd natEnc natEnc)
  let mP1 := mRest.comp (PTM2.fst natEnc (pairBitEnc logTupleRawEnc natEnc))
  let mSP := mRest.comp (PTM2.snd natEnc (pairBitEnc logTupleRawEnc natEnc))
  let mSig := mSP.comp (PTM2.fst logTupleRawEnc natEnc)
  let mP0 := mSP.comp (PTM2.snd logTupleRawEnc natEnc)
  let mN := mSig.comp (PTM2.fst natEnc natEnc)
  let mNu := mSig.comp (PTM2.snd natEnc natEnc)
  let mG := (((PTM2.const pe natEnc 11).pair mP1).comp PTM2.natMul).comp (PTM2.addConst 24)
  let mB := (mP0.pair mG).comp PTM2.natAdd
  let mW := (((mP1.pair mN).pair (mNu.pair mB)).pair mPad).comp ptmPosRotExpArgFixedPad
  let mCfg := (mL.pair (mP0.pair mG)).pair (mW.pair ((PTM2.const pe boolBitEnc true).pair (PTM2.const pe natEnc 0)))
  (((mCfg.pair mM).pair mPad).comp ptmBitExpWeightsListPad).weaken (fun _ => rfl)

noncomputable def tmLogWeightsApproxPad := ptmLogWeightsApproxPadRaw.spec
theorem polyTM2_logWeightsApproxPad : PolyTM2 tmLogWeightsApproxPad := ptmLogWeightsApproxPadRaw.poly
attribute [irreducible] tmLogWeightsApproxPad
noncomputable def ptmLogWeightsApproxPad :
    PTM2 (pairBitEnc logWeightsInEnc boolListBitEnc) intPairListEnc
      (fun p => logWeightsApproxPad p.1 p.2) :=
  ⟨tmLogWeightsApproxPad, polyTM2_logWeightsApproxPad⟩

private noncomputable def ptmLogWeightsPadLen : PTM2 logWeightsInEnc natEnc logWeightsPadLen :=
  let mM := (PTM2.fst nat2Enc (pairBitEnc natEnc (pairBitEnc logTupleRawEnc natEnc))).comp (PTM2.snd natEnc natEnc)
  let mRest := PTM2.snd nat2Enc (pairBitEnc natEnc (pairBitEnc logTupleRawEnc natEnc))
  let mP1 := mRest.comp (PTM2.fst natEnc (pairBitEnc logTupleRawEnc natEnc))
  let mP0 := (mRest.comp (PTM2.snd natEnc (pairBitEnc logTupleRawEnc natEnc))).comp (PTM2.snd logTupleRawEnc natEnc)
  let m22P1 := ((PTM2.const logWeightsInEnc natEnc 22).pair mP1).comp PTM2.natMul
  ((((mM.pair mP0).comp PTM2.natAdd).pair m22P1).comp PTM2.natAdd |>.comp (PTM2.addConst 40)).weaken (fun p => by
    unfold logWeightsPadLen; omega)

noncomputable def tmLogWeightsApprox :
    TM2Spec logWeightsInEnc intPairListEnc
      (fun inp => logWeightsApproxPad inp (List.replicate (logWeightsPadLen inp) false)) :=
  unpadTM2 ptmLogWeightsPadLen ptmLogWeightsApproxPad

theorem tmLogWeightsApprox_fn_eq {ℓ M P₁ : ℕ} (hP : 16 ≤ P₁) (σ : LogTuple P₁) (P₀ : ℕ) :
    logWeightsApproxPad ((ℓ, M), (P₁, (logTupleToRaw σ, P₀)))
      (List.replicate (logWeightsPadLen ((ℓ, M), (P₁, (logTupleToRaw σ, P₀)))) false) =
      logWeightsApprox ℓ M P₁ (logTupleToRaw σ) P₀ :=
  logWeightsApproxPad_eq hP σ P₀ (by simp)

theorem tmLogWeightsApprox_cost :
    ∃ C d : ℕ, ∀ inp : LogWeightsIn,
      tmLogWeightsApprox.timeOf inp ≤ C * ((logWeightsInEnc inp).length + logWeightsPadLen inp + 1) ^ d ∧
      tmLogWeightsApprox.spaceOf inp ≤ C * ((logWeightsInEnc inp).length + logWeightsPadLen inp + 1) ^ d :=
  unpadTM2_cost ptmLogWeightsPadLen ptmLogWeightsApproxPad

attribute [irreducible] tmLogWeightsApprox

end PrimeDirichletTM2.TM2.BTNEngine
