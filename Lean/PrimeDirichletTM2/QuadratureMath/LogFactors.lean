import PrimeDirichletTM2.QuadratureMath.PhaseFactor

/-!
# Factors 2 and 3: Rotated Laplace–Cauchy Decompositions of `log m` and `(log y)⁻¹`

Formalizes Paper Lemma 5, Parts (a) and (c) for the logarithmic factors:
- **Factor 2 (`W_log_quad`)**: `log m` on `|z₂ - 3/2| = 1`, `|Im φ| ≤ log(5/4)`, with top-bit
  separation, partial-product bound `exp(6 P₁)`, and error `≤ 122 P₁ · 2^(-4 P₁)`.
- **Factor 3 (`W_invLog_quad`)**: `(log y)⁻¹` on `|z₃ - 3/2| = 1`, `|Im ψ| ≤ log(1.15)` for
  `ℓ_y ≥ 2`, with top-bit separation, partial-product bound `exp(6 P₁)`, and error
  `≤ 204 · 2^(-4 P₁)`.
-/

namespace PrimeDirichletTM2.QuadratureMath

open Finset BigOperators PrimeDirichletTM2.Model

/-- Shared quadrature index tuple `(n, ν)` for Factors 2 and 3. -/
abbrev LogTuple (P₁ : ℕ) := Fin (cauchyL1 P₁) × Fin (laplaceL0 P₁)

/-- Outer scalar for Factor 2 (`log m`), including the top-bit factor `exp(-t e^{-i φ} (z₂ - 1))`. -/
noncomputable def logScalar (ℓ_m P₁ : ℕ) (σ : LogTuple P₁) : ℂ :=
  let φ : ℂ := (cauchyAngle P₁ σ.1.val : ℂ)
  let z₂ : ℂ := (3 / 2 : ℂ) + Complex.exp (Complex.I * φ)
  (1 / (cauchyL1 P₁ : ℂ)) * ((ℓ_m : ℂ) * (Real.log 2 : ℂ) + Complex.log z₂) *
    (laplaceEta P₁ : ℂ) * (laplaceNode P₁ σ.2.val : ℂ) *
    Complex.exp (-(laplaceNode P₁ σ.2.val : ℂ) * Complex.exp (-Complex.I * φ) * (z₂ - 1))

/-- Bitwise factor `α^{(m)}_{σ, j}` for `m` (top bit `ℓ_m` absorbed into `logScalar`). -/
noncomputable def logFactorM (ℓ_m P₁ : ℕ) (σ : LogTuple P₁) (j : ℕ) : ℂ :=
  if j < ℓ_m then
    let φ : ℂ := (cauchyAngle P₁ σ.1.val : ℂ)
    Complex.exp ((laplaceNode P₁ σ.2.val : ℂ) *
      Complex.exp (-Complex.I * φ) * (2 : ℂ) ^ ((j : ℤ) - (ℓ_m : ℤ)))
  else 1

/-- Bit-separable quadrature approximation for `log m`. -/
noncomputable def W_log_quad (ℓ_m M P₁ m : ℕ) : ℂ :=
  ∑ σ : LogTuple P₁,
    logScalar ℓ_m P₁ σ *
      ∏ j ∈ Finset.range M, if m.testBit j then logFactorM ℓ_m P₁ σ j else 1

/-- Outer scalar for Factor 3 (`1 / log y`), including the top-bit factor `exp(-t e^{-i ψ} (z₃ - 1))`. -/
noncomputable def invLogScalar (ℓ_y P₁ : ℕ) (σ : LogTuple P₁) : ℂ :=
  let ψ : ℂ := (cauchyAngle P₁ σ.1.val : ℂ)
  let z₃ : ℂ := (3 / 2 : ℂ) + Complex.exp (Complex.I * ψ)
  (1 / (cauchyL1 P₁ : ℂ)) * ((ℓ_y : ℂ) * (Real.log 2 : ℂ) + Complex.log z₃)⁻¹ *
    (laplaceEta P₁ : ℂ) * (laplaceNode P₁ σ.2.val : ℂ) *
    Complex.exp (-(laplaceNode P₁ σ.2.val : ℂ) * Complex.exp (-Complex.I * ψ) * (z₃ - 1))

/-- Bitwise factor `α^{(y)}_{σ, j}` for `y`. -/
noncomputable def invLogFactorY (ℓ_y P₁ : ℕ) (σ : LogTuple P₁) (j : ℕ) : ℂ :=
  logFactorM ℓ_y P₁ σ j

/-- Bit-separable quadrature approximation for `1 / log y`. -/
noncomputable def W_invLog_quad (ℓ_y M P₁ y : ℕ) : ℂ :=
  ∑ σ : LogTuple P₁,
    invLogScalar ℓ_y P₁ σ *
      ∏ j ∈ Finset.range M, if y.testBit j then invLogFactorY ℓ_y P₁ σ j else 1

/-- Top-bit outer exponential factor has norm `≤ 1` (Paper Lemma 5, Part (c)). -/
theorem norm_top_bit_exp_le_one (t φ : ℝ) (ht : 0 < t) :
    ‖Complex.exp (-(t : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) *
      (((3 / 2 : ℂ) + Complex.exp (Complex.I * (φ : ℂ))) - 1))‖ ≤ 1 := by
  rw [Complex.norm_exp]
  refine Real.exp_le_one_iff.mpr ?_
  have hexp_inv : Complex.exp (-Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  have h1 : -(t : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) *
      (((3 / 2 : ℂ) + Complex.exp (Complex.I * (φ : ℂ))) - 1) =
      -(t : ℂ) * (1 + (1 / 2 : ℂ) * Complex.exp (-Complex.I * (φ : ℂ))) := by
    calc _ = -(t : ℂ) * (Complex.exp (-Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ)) +
              (1 / 2 : ℂ) * Complex.exp (-Complex.I * (φ : ℂ))) := by ring
      _ = _ := by rw [hexp_inv]
  rw [h1]
  have hcos : (Complex.exp (-(Complex.I * (φ : ℂ)))).re = Real.cos φ := by
    rw [show -(Complex.I * (φ : ℂ)) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    simp [Complex.cos_ofReal_re]
  have hre : (-(t : ℂ) * (1 + (1 / 2 : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)))).re =
      -t * (1 + (1 / 2 : ℝ) * Real.cos φ) := by
    rw [neg_mul Complex.I (φ : ℂ)]
    simp [Complex.mul_re, hcos]
  rw [hre]
  nlinarith [Real.neg_one_le_cos φ]

/-- Partial-product bound for `m` or `y` (Paper Lemma 5, Part (c)): `≤ exp(6 P₁)`. -/
theorem logFactorM_partial_prod_le {ℓ M P₁ : ℕ} (hP : 16 ≤ P₁) (σ : LogTuple P₁) :
    ∏ j ∈ Finset.range M, max 1 ‖logFactorM ℓ P₁ σ j‖ ≤ Real.exp (6 * (P₁ : ℝ)) := by
  set t := laplaceNode P₁ σ.2.val
  have ht_pos : 0 < t := laplaceNode_pos _ _
  have ht_le : t ≤ 6 * (P₁ : ℝ) := le_of_lt (laplaceNode_lt hP σ.2.isLt)
  set φ : ℝ := cauchyAngle P₁ σ.1.val
  have hE : ‖Complex.exp (-Complex.I * (φ : ℂ))‖ = 1 := by rw [Complex.norm_exp]; simp
  have hterm : ∀ j : ℕ, max 1 ‖logFactorM ℓ P₁ σ j‖ ≤
      Real.exp (if j < ℓ then t * (2 : ℝ) ^ ((j : ℤ) - (ℓ : ℤ)) else 0) := by
    intro j
    by_cases hj : j < ℓ
    · simp only [hj, ite_true]
      refine max_le (Real.one_le_exp (by positivity)) ?_
      unfold logFactorM
      simp only [hj, ite_true, Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      have hre_le := Complex.re_le_norm ((t : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) *
        (2 : ℂ) ^ ((j : ℤ) - (ℓ : ℤ)))
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht_pos), hE, mul_one,
        show ‖(2 : ℂ) ^ ((j : ℤ) - (ℓ : ℤ))‖ = (2 : ℝ) ^ ((j : ℤ) - (ℓ : ℤ)) by
          rw [norm_zpow, Complex.norm_ofNat]] at hre_le
      exact hre_le
    · unfold logFactorM; simp [hj]
  have hprod_le : ∏ j ∈ Finset.range M, max 1 ‖logFactorM ℓ P₁ σ j‖ ≤
      Real.exp (∑ j ∈ Finset.range M, if j < ℓ then t * (2 : ℝ) ^ ((j : ℤ) - (ℓ : ℤ)) else 0) := by
    rw [Real.exp_sum]
    exact real_prod_le_prod (fun _ _ => by positivity) (fun j _ => hterm j)
  refine le_trans hprod_le (Real.exp_le_exp.mpr ?_)
  have hsub : ∑ j ∈ Finset.range M, (if j < ℓ then t * (2 : ℝ) ^ ((j : ℤ) - (ℓ : ℤ)) else 0) ≤
      ∑ j ∈ Finset.range ℓ, t * (2 : ℝ) ^ ((j : ℤ) - (ℓ : ℤ)) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro j hj; simp only [mem_filter, mem_range] at hj ⊢; exact hj.2
  calc _ ≤ ∑ j ∈ Finset.range ℓ, t * (2 : ℝ) ^ ((j : ℤ) - (ℓ : ℤ)) := hsub
    _ = t * ∑ j ∈ Finset.range ℓ, (2 : ℝ) ^ ((j : ℤ) - (ℓ : ℤ)) := by rw [← Finset.mul_sum]
    _ ≤ (6 * (P₁ : ℝ)) * 1 := mul_le_mul ht_le (sum_two_zpow_le_one ℓ)
        (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    _ = 6 * (P₁ : ℝ) := mul_one _

theorem logScalar_norm_le {ℓ_m P₁ : ℕ} (hP : 16 ≤ P₁) (σ : LogTuple P₁) :
    ‖logScalar ℓ_m P₁ σ‖ ≤ 6 * ((ℓ_m : ℝ) + 6) := by
  unfold logScalar
  set φ : ℝ := cauchyAngle P₁ σ.1.val
  set z₂ : ℂ := (3 / 2 : ℂ) + Complex.exp (Complex.I * (φ : ℂ))
  have hz₂_re : (1 / 4 : ℝ) ≤ z₂.re := by
    have hcos : (Complex.exp (Complex.I * (φ : ℂ))).re = Real.cos φ := by
      rw [mul_comm, Complex.exp_mul_I]; simp [Complex.cos_ofReal_re]
    dsimp only [z₂]; simp [hcos]; linarith [Real.neg_one_le_cos φ]
  have hz₂_norm : ‖z₂‖ ≤ 11 / 4 := by
    calc ‖z₂‖ ≤ ‖(3 / 2 : ℂ)‖ + ‖Complex.exp (Complex.I * (φ : ℂ))‖ := norm_add_le _ _
      _ = 3 / 2 + 1 := by rw [Complex.norm_exp]; norm_num
      _ ≤ 11 / 4 := by norm_num
  have hlog_bd : ‖(ℓ_m : ℂ) * (Real.log 2 : ℂ) + Complex.log z₂‖ ≤ (ℓ_m : ℝ) + 6 := by
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc ‖(ℓ_m : ℂ) * (Real.log 2 : ℂ) + Complex.log z₂‖
        ≤ ‖(ℓ_m : ℂ) * (Real.log 2 : ℂ)‖ + ‖Complex.log z₂‖ := norm_add_le _ _
      _ = (ℓ_m : ℝ) * Real.log 2 + ‖Complex.log z₂‖ := by
          rw [norm_mul, Complex.norm_natCast, Complex.norm_real,
            Real.norm_of_nonneg (le_of_lt (Real.log_pos (by norm_num)))]
      _ ≤ (ℓ_m : ℝ) * 1 + 6 := add_le_add (mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _))
          (norm_complex_log_le_six hz₂_re hz₂_norm)
      _ = (ℓ_m : ℝ) + 6 := by ring
  have hL1 : ‖(1 / (cauchyL1 P₁ : ℂ))‖ ≤ 1 := by
    rw [norm_div, norm_one, Complex.norm_natCast]
    exact div_le_one_of_le₀ (by exact_mod_cast cauchyL1_pos hP) (by positivity)
  have hηt : laplaceEta P₁ * laplaceNode P₁ σ.2.val ≤ 6 := by
    have hP_pos : (0 : ℝ) < (P₁ : ℝ) := by exact_mod_cast (by omega : 0 < P₁)
    calc laplaceEta P₁ * laplaceNode P₁ σ.2.val
        ≤ (1 / (P₁ : ℝ)) * (6 * (P₁ : ℝ)) :=
          mul_le_mul (laplaceEta_bounds hP).2 (le_of_lt (laplaceNode_lt hP σ.2.isLt))
            (le_of_lt (laplaceNode_pos _ _)) (by positivity)
      _ = 6 := by field_simp [ne_of_gt hP_pos]
  have htop := norm_top_bit_exp_le_one (laplaceNode P₁ σ.2.val) φ (laplaceNode_pos _ _)
  rw [norm_mul, norm_mul, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (le_of_lt (laplaceEta_pos hP)),
    Complex.norm_real, Real.norm_of_nonneg (le_of_lt (laplaceNode_pos _ _))]
  have h1 : ‖(1 / (cauchyL1 P₁ : ℂ))‖ * ‖(ℓ_m : ℂ) * (Real.log 2 : ℂ) + Complex.log z₂‖ ≤
      1 * ((ℓ_m : ℝ) + 6) := mul_le_mul hL1 hlog_bd (norm_nonneg _) zero_le_one
  have h2 := mul_le_mul h1 hηt
    (mul_nonneg (le_of_lt (laplaceEta_pos hP)) (le_of_lt (laplaceNode_pos _ _))) (by positivity)
  have h3 := mul_le_mul h2 htop (norm_nonneg _) (by positivity)
  linarith

theorem invLogScalar_norm_le {ℓ_y P₁ : ℕ} (hP : 16 ≤ P₁) (hℓy : 2 ≤ ℓ_y) (σ : LogTuple P₁) :
    ‖invLogScalar ℓ_y P₁ σ‖ ≤ 21 := by
  unfold invLogScalar
  set φ : ℝ := cauchyAngle P₁ σ.1.val
  set z₃ : ℂ := (3 / 2 : ℂ) + Complex.exp (Complex.I * (φ : ℂ))
  have hz₃_re : (1 / 2 : ℝ) ≤ z₃.re := by
    have hcos : (Complex.exp (Complex.I * (φ : ℂ))).re = Real.cos φ := by
      rw [mul_comm, Complex.exp_mul_I]; simp [Complex.cos_ofReal_re]
    dsimp only [z₃]; simp [hcos]; linarith [Real.neg_one_le_cos φ]
  have hre_log : (2 / 7 : ℝ) ≤ ((ℓ_y : ℂ) * (Real.log 2 : ℂ) + Complex.log z₃).re := by
    have hnorm_ge : (1 / 2 : ℝ) ≤ ‖z₃‖ := le_trans hz₃_re (Complex.re_le_norm z₃)
    have h2pow : (4 : ℝ) ≤ (2 : ℝ) ^ ℓ_y := by
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ ℓ_y := pow_le_pow_right₀ (by norm_num) hℓy
    have hre_eq : ((ℓ_y : ℂ) * (Real.log 2 : ℂ) + Complex.log z₃).re = Real.log ((2 : ℝ) ^ ℓ_y * ‖z₃‖) := by
      rw [Complex.add_re, Complex.log_re, Real.log_mul (by positivity) (by linarith), Real.log_pow,
        Complex.mul_re, Complex.natCast_re, Complex.natCast_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hre_eq]
    have h75 : (7 / 5 : ℝ) ≤ (2 : ℝ) ^ ℓ_y * ‖z₃‖ := by nlinarith
    have hlog75 : (2 / 7 : ℝ) ≤ Real.log (7 / 5) := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 7 / 5)
      norm_num at this; linarith
    exact le_trans hlog75 (Real.log_le_log (by norm_num) h75)
  have hinv_bd : ‖((ℓ_y : ℂ) * (Real.log 2 : ℂ) + Complex.log z₃)⁻¹‖ ≤ 7 / 2 := by
    rw [norm_inv]
    have hge : (2 / 7 : ℝ) ≤ ‖(ℓ_y : ℂ) * (Real.log 2 : ℂ) + Complex.log z₃‖ :=
      le_trans hre_log (Complex.re_le_norm _)
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hL1 : ‖(1 / (cauchyL1 P₁ : ℂ))‖ ≤ 1 := by
    rw [norm_div, norm_one, Complex.norm_natCast]
    exact div_le_one_of_le₀ (by exact_mod_cast cauchyL1_pos hP) (by positivity)
  have hηt : laplaceEta P₁ * laplaceNode P₁ σ.2.val ≤ 6 := by
    have hP_pos : (0 : ℝ) < (P₁ : ℝ) := by exact_mod_cast (by omega : 0 < P₁)
    calc laplaceEta P₁ * laplaceNode P₁ σ.2.val
        ≤ (1 / (P₁ : ℝ)) * (6 * (P₁ : ℝ)) :=
          mul_le_mul (laplaceEta_bounds hP).2 (le_of_lt (laplaceNode_lt hP σ.2.isLt))
            (le_of_lt (laplaceNode_pos _ _)) (by positivity)
      _ = 6 := by field_simp [ne_of_gt hP_pos]
  have htop := norm_top_bit_exp_le_one (laplaceNode P₁ σ.2.val) φ (laplaceNode_pos _ _)
  rw [norm_mul, norm_mul, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (le_of_lt (laplaceEta_pos hP)),
    Complex.norm_real, Real.norm_of_nonneg (le_of_lt (laplaceNode_pos _ _))]
  have h1 : ‖(1 / (cauchyL1 P₁ : ℂ))‖ * ‖((ℓ_y : ℂ) * (Real.log 2 : ℂ) + Complex.log z₃)⁻¹‖ ≤
      1 * (7 / 2) := mul_le_mul hL1 hinv_bd (norm_nonneg _) zero_le_one
  have h2 := mul_le_mul h1 hηt
    (mul_nonneg (le_of_lt (laplaceEta_pos hP)) (le_of_lt (laplaceNode_pos _ _))) (by positivity)
  have h3 := mul_le_mul h2 htop (norm_nonneg _) (by positivity)
  linarith

/-- Shared algebraic identity for Factors 2 and 3: bitwise product equals rotated Laplace exponential. -/
theorem top_bit_laplace_prod_eq {ℓ M P₁ m : ℕ} (hℓM : ℓ < M) (hm1 : 2 ^ ℓ ≤ m) (hm2 : m < 2 ^ (ℓ + 1))
    (σ : LogTuple P₁) :
    let φ : ℂ := (cauchyAngle P₁ σ.1.val : ℂ)
    let z : ℂ := (3 / 2 : ℂ) + Complex.exp (Complex.I * φ)
    let u : ℂ := Complex.exp (-Complex.I * φ) * (z - (m : ℂ) / (2 : ℂ) ^ ℓ)
    Complex.exp (-(laplaceNode P₁ σ.2.val : ℂ) * Complex.exp (-Complex.I * φ) * (z - 1)) *
      (∏ j ∈ Finset.range M, if m.testBit j then logFactorM ℓ P₁ σ j else 1) =
    Complex.exp (-(laplaceNode P₁ σ.2.val : ℂ) * u) := by
  intro φ z u
  set t : ℂ := (laplaceNode P₁ σ.2.val : ℂ)
  have hsplit : Finset.range M = Finset.range ℓ ∪ Finset.Ico ℓ M := by
    ext j; simp only [mem_range, mem_union, mem_Ico]; omega
  have hdisj : Disjoint (Finset.range ℓ) (Finset.Ico ℓ M) := by
    rw [Finset.disjoint_left]; intro j h1 h2; simp only [mem_range, mem_Ico] at h1 h2; omega
  have htail1 : ∏ j ∈ Finset.Ico ℓ M, (if m.testBit j then logFactorM ℓ P₁ σ j else 1) = 1 := by
    refine Finset.prod_eq_one fun j hj => ?_
    have hge : ¬ j < ℓ := by simp only [mem_Ico] at hj; omega
    unfold logFactorM; simp [hge]
  rw [hsplit, Finset.prod_union hdisj, htail1, mul_one]
  have hprod : ∏ j ∈ Finset.range ℓ, (if m.testBit j then logFactorM ℓ P₁ σ j else 1) =
      Complex.exp (t * Complex.exp (-Complex.I * φ) *
        ∑ j ∈ Finset.range ℓ, if m.testBit j then (2 : ℂ) ^ ((j : ℤ) - (ℓ : ℤ)) else 0) := by
    rw [Finset.mul_sum]
    have h1 : ∑ j ∈ Finset.range ℓ,
        t * Complex.exp (-Complex.I * φ) *
          (if m.testBit j then (2 : ℂ) ^ ((j : ℤ) - (ℓ : ℤ)) else 0) =
        ∑ j ∈ Finset.range ℓ,
          if m.testBit j then t * Complex.exp (-Complex.I * φ) * (2 : ℂ) ^ ((j : ℤ) - (ℓ : ℤ)) else 0 :=
      Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    rw [h1, exp_sum_bits]
    refine Finset.prod_congr rfl fun j hj => ?_
    unfold logFactorM; simp [mem_range.mp hj, t, φ]
  rw [hprod, ← Complex.exp_add]
  congr 1
  have hm_exp := dyadic_top_bit_expansion hm1 hm2
  have hsub : (m : ℂ) / (2 : ℂ) ^ ℓ - 1 =
      ∑ j ∈ Finset.range ℓ, if m.testBit j then (2 : ℂ) ^ ((j : ℤ) - (ℓ : ℤ)) else 0 := by
    rw [hm_exp]; ring
  rw [← hsub]
  dsimp only [u]; ring

/-- Shared per-node rotated Laplace error on `|z - 3/2| = 1`. -/
private theorem circle_32_laplace_node_err (hTW : TrefethenWeidemanInterface)
    {F : ℂ → ℂ} {B₀ : ℝ} {ℓ P₁ m : ℕ} (hP : 16 ≤ P₁) (hm1 : 2 ^ ℓ ≤ m) (hm2 : m < 2 ^ (ℓ + 1))
    (hB₀ : 0 ≤ B₀) {n : ℕ}
    (hF_real : ‖F ((3 / 2 : ℂ) + Complex.exp (Complex.I * (cauchyAngle P₁ n : ℂ)))‖ ≤ B₀) :
    let φ : ℂ := (cauchyAngle P₁ n : ℂ)
    let z : ℂ := (3 / 2 : ℂ) + Complex.exp (Complex.I * φ)
    let u : ℂ := Complex.exp (-Complex.I * φ) * (z - (m : ℂ) / (2 : ℂ) ^ ℓ)
    ‖F z * (∑ ν ∈ Finset.range (laplaceL0 P₁),
        (laplaceEta P₁ : ℂ) * (laplaceNode P₁ ν : ℂ) * Complex.exp (-(laplaceNode P₁ ν : ℂ) * u)) -
      F z * Complex.exp (Complex.I * φ) / (z - (m : ℂ) / (2 : ℂ) ^ ℓ)‖ ≤
      41 * B₀ * (2 : ℝ) ^ (-(4 * (P₁ : ℤ))) := by
  intro φ z u
  set mT : ℝ := (m : ℝ) / (2 : ℝ) ^ ℓ
  have hmT1 : 1 ≤ mT := by dsimp only [mT]; rw [one_le_div (by positivity)]; exact_mod_cast hm1
  have hmT2 : mT < 2 := by
    dsimp only [mT]; rw [div_lt_iff₀ (by positivity)]
    have : (m : ℝ) < (2 : ℝ) ^ (ℓ + 1) := by exact_mod_cast hm2
    linarith [pow_succ (2 : ℝ) ℓ]
  have hmT_cast : (mT : ℂ) = (m : ℂ) / (2 : ℂ) ^ ℓ := by dsimp only [mT]; push_cast; rfl
  set ζ : ℂ := Complex.exp (-Complex.I * φ) * ((3 / 2 - mT : ℝ) : ℂ)
  have hζ : ‖ζ‖ ≤ 1 / 2 := by
    dsimp only [ζ]
    rw [norm_mul, Complex.norm_exp, show (-Complex.I * φ).re = 0 by simp [φ], Real.exp_zero, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hu_eq : u = (1 : ℝ) * (1 + ζ) := by
    have hexp_inv : Complex.exp (-Complex.I * φ) * Complex.exp (Complex.I * φ) = 1 := by
      rw [← Complex.exp_add]; simp
    dsimp only [u, z, ζ]; rw [← hmT_cast]; push_cast
    calc _ = Complex.exp (-Complex.I * φ) * Complex.exp (Complex.I * φ) +
            Complex.exp (-Complex.I * φ) * ((3 / 2 : ℂ) - (mT : ℂ)) := by ring
      _ = _ := by rw [hexp_inv]; ring
  have hlap := rotated_laplace_approx hTW hP (le_refl (1 : ℝ)) hζ
  rw [← hu_eq] at hlap
  have hterm_eq : F z * Complex.exp (Complex.I * φ) / (z - (m : ℂ) / (2 : ℂ) ^ ℓ) = F z * u⁻¹ := by
    have hinv_e : (Complex.exp (-Complex.I * φ))⁻¹ = Complex.exp (Complex.I * φ) := by
      rw [← Complex.exp_neg, neg_mul, neg_neg]
    dsimp only [u]; rw [mul_inv, hinv_e, div_eq_mul_inv]; ring
  rw [hterm_eq, ← mul_sub, norm_mul]
  calc ‖F z‖ * ‖_‖ ≤ B₀ * (41 * (2 : ℝ) ^ (-(4 * (P₁ : ℤ)))) :=
        mul_le_mul hF_real hlap (norm_nonneg _) hB₀
    _ = 41 * B₀ * (2 : ℝ) ^ (-(4 * (P₁ : ℤ))) := by ring

/-- Shared rotated-Laplace + Cauchy error theorem for `F(z) / (z - m̃)` on `|z - 3/2| = 1`. -/
theorem circle_32_laplace_error (hTW : TrefethenWeidemanInterface)
    {F : ℂ → ℂ} {a B B₀ : ℝ} {ℓ M P₁ m : ℕ}
    (hP : 16 ≤ P₁) (hℓM : ℓ < M) (hm1 : 2 ^ ℓ ≤ m) (hm2 : m < 2 ^ (ℓ + 1))
    (ha : 3 / 23 ≤ a) (hB : 0 ≤ B) (hB₀ : 0 ≤ B₀)
    (hF : DiffContOnCl ℂ F (Metric.ball (3 / 2 : ℂ) 1))
    (hdiff : DifferentiableOn ℂ
      (fun z : ℂ => F ((3 / 2 : ℂ) + Complex.exp (Complex.I * z)) * Complex.exp (Complex.I * z) /
        ((3 / 2 : ℂ) + Complex.exp (Complex.I * z) - (m : ℂ) / (2 : ℂ) ^ ℓ)) {z : ℂ | |z.im| < a})
    (hbdd : ∀ z : ℂ, |z.im| ≤ a →
      ‖F ((3 / 2 : ℂ) + Complex.exp (Complex.I * z)) * Complex.exp (Complex.I * z) /
        ((3 / 2 : ℂ) + Complex.exp (Complex.I * z) - (m : ℂ) / (2 : ℂ) ^ ℓ)‖ ≤ B)
    (hF_real : ∀ n ∈ Finset.range (cauchyL1 P₁),
      ‖F ((3 / 2 : ℂ) + Complex.exp (Complex.I * (cauchyAngle P₁ n : ℂ)))‖ ≤ B₀) :
    ‖(∑ σ : LogTuple P₁,
        (1 / (cauchyL1 P₁ : ℂ)) * F ((3 / 2 : ℂ) + Complex.exp (Complex.I * (cauchyAngle P₁ σ.1.val : ℂ))) *
          (laplaceEta P₁ : ℂ) * (laplaceNode P₁ σ.2.val : ℂ) *
          Complex.exp (-(laplaceNode P₁ σ.2.val : ℂ) * Complex.exp (-Complex.I * (cauchyAngle P₁ σ.1.val : ℂ)) *
            (((3 / 2 : ℂ) + Complex.exp (Complex.I * (cauchyAngle P₁ σ.1.val : ℂ))) - 1)) *
          (∏ j ∈ Finset.range M, if m.testBit j then logFactorM ℓ P₁ σ j else 1)) -
      F ((m : ℂ) / (2 : ℂ) ^ ℓ)‖ ≤ (4 * B + 41 * B₀) * (2 : ℝ) ^ (-(4 * (P₁ : ℤ))) := by
  set mT : ℝ := (m : ℝ) / (2 : ℝ) ^ ℓ
  have hmT1 : 1 ≤ mT := by dsimp only [mT]; rw [one_le_div (by positivity)]; exact_mod_cast hm1
  have hmT2 : mT < 2 := by
    dsimp only [mT]; rw [div_lt_iff₀ (by positivity)]
    have : (m : ℝ) < (2 : ℝ) ^ (ℓ + 1) := by exact_mod_cast hm2
    linarith [pow_succ (2 : ℝ) ℓ]
  have hw_ball : (m : ℂ) / (2 : ℂ) ^ ℓ ∈ Metric.ball (3 / 2 : ℂ) 1 := by
    rw [Metric.mem_ball, Complex.dist_eq]
    have hcast : (m : ℂ) / (2 : ℂ) ^ ℓ - (3 / 2 : ℂ) = ((mT - 3 / 2 : ℝ) : ℂ) := by
      dsimp only [mT]; push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith
  set S_cauchy : ℂ := (1 / (cauchyL1 P₁ : ℂ)) * ∑ n ∈ Finset.range (cauchyL1 P₁),
      F ((3 / 2 : ℂ) + Complex.exp (Complex.I * (cauchyAngle P₁ n : ℂ))) *
        Complex.exp (Complex.I * (cauchyAngle P₁ n : ℂ)) /
        ((3 / 2 : ℂ) + Complex.exp (Complex.I * (cauchyAngle P₁ n : ℂ)) - (m : ℂ) / (2 : ℂ) ^ ℓ)
  have hcauchy_err : ‖S_cauchy - F ((m : ℂ) / (2 : ℂ) ^ ℓ)‖ ≤ 4 * B * (2 : ℝ) ^ (-(4 * (P₁ : ℤ))) :=
    le_trans (cauchy_circle_trap hTW (by linarith : 0 < a) hB (cauchyL1_pos hP) hF hw_ball hdiff hbdd)
      (cauchy_strip_err_le ha hB hP)
  set S_dbl : ℂ := (1 / (cauchyL1 P₁ : ℂ)) * ∑ n ∈ Finset.range (cauchyL1 P₁),
      let φ : ℂ := (cauchyAngle P₁ n : ℂ)
      let z : ℂ := (3 / 2 : ℂ) + Complex.exp (Complex.I * φ)
      let u : ℂ := Complex.exp (-Complex.I * φ) * (z - (m : ℂ) / (2 : ℂ) ^ ℓ)
      F z * ∑ ν ∈ Finset.range (laplaceL0 P₁),
        (laplaceEta P₁ : ℂ) * (laplaceNode P₁ ν : ℂ) * Complex.exp (-(laplaceNode P₁ ν : ℂ) * u)
  rw [show (∑ σ : LogTuple P₁,
      (1 / (cauchyL1 P₁ : ℂ)) * F ((3 / 2 : ℂ) + Complex.exp (Complex.I * (cauchyAngle P₁ σ.1.val : ℂ))) *
        (laplaceEta P₁ : ℂ) * (laplaceNode P₁ σ.2.val : ℂ) *
        Complex.exp (-(laplaceNode P₁ σ.2.val : ℂ) * Complex.exp (-Complex.I * (cauchyAngle P₁ σ.1.val : ℂ)) *
          (((3 / 2 : ℂ) + Complex.exp (Complex.I * (cauchyAngle P₁ σ.1.val : ℂ))) - 1)) *
        (∏ j ∈ Finset.range M, if m.testBit j then logFactorM ℓ P₁ σ j else 1)) = S_dbl by
    dsimp only [S_dbl]
    rw [Fintype.sum_prod_type, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only; rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    have hprod := top_bit_laplace_prod_eq hℓM hm1 hm2 (n, ν)
    dsimp only at hprod
    calc _ = (1 / (cauchyL1 P₁ : ℂ)) * F ((3 / 2 : ℂ) + Complex.exp (Complex.I * (cauchyAngle P₁ n.val : ℂ))) *
            ((laplaceEta P₁ : ℂ) * (laplaceNode P₁ ν.val : ℂ)) *
            (Complex.exp (-(laplaceNode P₁ ν.val : ℂ) * Complex.exp (-Complex.I * (cauchyAngle P₁ n.val : ℂ)) *
              (((3 / 2 : ℂ) + Complex.exp (Complex.I * (cauchyAngle P₁ n.val : ℂ))) - 1)) *
              ∏ j ∈ Finset.range M, if m.testBit j then logFactorM ℓ P₁ (n, ν) j else 1) := by ring
      _ = _ := by rw [hprod]; ring]
  have hdiff_lap : ‖S_dbl - S_cauchy‖ ≤ 41 * B₀ * (2 : ℝ) ^ (-(4 * (P₁ : ℤ))) := by
    dsimp only [S_dbl, S_cauchy]
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_div, norm_one, Complex.norm_natCast]
    have hL1_pos : (0 : ℝ) < (cauchyL1 P₁ : ℝ) := by exact_mod_cast cauchyL1_pos hP
    calc (1 / (cauchyL1 P₁ : ℝ)) * ‖∑ n ∈ Finset.range (cauchyL1 P₁), _‖
        ≤ (1 / (cauchyL1 P₁ : ℝ)) * ∑ n ∈ Finset.range (cauchyL1 P₁), ‖_‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (1 / (cauchyL1 P₁ : ℝ)) * ∑ _n ∈ Finset.range (cauchyL1 P₁), (41 * B₀ * (2 : ℝ) ^ (-(4 * (P₁ : ℤ)))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n hn =>
            circle_32_laplace_node_err hTW hP hm1 hm2 hB₀ (hF_real n hn)) (by positivity)
      _ = 41 * B₀ * (2 : ℝ) ^ (-(4 * (P₁ : ℤ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [ne_of_gt hL1_pos]
  have htri := norm_sub_le_norm_sub_add_norm_sub S_dbl S_cauchy (F ((m : ℂ) / (2 : ℂ) ^ ℓ))
  calc _ ≤ 41 * B₀ * (2 : ℝ) ^ (-(4 * (P₁ : ℤ))) + 4 * B * (2 : ℝ) ^ (-(4 * (P₁ : ℤ))) :=
        le_trans htri (add_le_add hdiff_lap hcauchy_err)
    _ = (4 * B + 41 * B₀) * (2 : ℝ) ^ (-(4 * (P₁ : ℤ))) := by ring

/-- Shared distance bound `‖3/2 + e^{i z} - m / 2^ℓ‖ ≥ 3/10` on `|Im z| ≤ log r` (`1 < r ≤ 5/4`). -/
private theorem circle_32_strip_dist {r : ℝ} {ℓ m : ℕ} {z : ℂ}
    (hr1 : 1 < r) (hr2 : r ≤ 5 / 4) (hm1 : 2 ^ ℓ ≤ m) (hm2 : m < 2 ^ (ℓ + 1))
    (hz : |z.im| ≤ Real.log r) :
    (3 / 10 : ℝ) ≤ ‖(3 / 2 : ℂ) + Complex.exp (Complex.I * z) - (m : ℂ) / (2 : ℂ) ^ ℓ‖ := by
  have hnb := norm_exp_I_mul_bounds hr1 hz
  have hinv : (4 / 5 : ℝ) ≤ r⁻¹ := by rw [le_inv_comm₀ (by norm_num) (by linarith)]; linarith
  set mT : ℝ := (m : ℝ) / (2 : ℝ) ^ ℓ
  have hmT1 : 1 ≤ mT := by dsimp only [mT]; rw [one_le_div (by positivity)]; exact_mod_cast hm1
  have hmT2 : mT < 2 := by
    dsimp only [mT]; rw [div_lt_iff₀ (by positivity)]
    have : (m : ℝ) < (2 : ℝ) ^ (ℓ + 1) := by exact_mod_cast hm2
    linarith [pow_succ (2 : ℝ) ℓ]
  have h32 : ‖(m : ℂ) / (2 : ℂ) ^ ℓ - (3 / 2 : ℂ)‖ ≤ 1 / 2 := by
    have hcast : (m : ℂ) / (2 : ℂ) ^ ℓ - (3 / 2 : ℂ) = ((mT - 3 / 2 : ℝ) : ℂ) := by
      dsimp only [mT]; push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have hrew : (3 / 2 : ℂ) + Complex.exp (Complex.I * z) - (m : ℂ) / (2 : ℂ) ^ ℓ =
      Complex.exp (Complex.I * z) - ((m : ℂ) / (2 : ℂ) ^ ℓ - (3 / 2 : ℂ)) := by ring
  rw [hrew]
  linarith [norm_sub_norm_le (Complex.exp (Complex.I * z)) ((m : ℂ) / (2 : ℂ) ^ ℓ - (3 / 2 : ℂ)), hnb.1]

/-- **Factor 2 Quadrature Error (`log m`)**: `≤ 122 P₁ · 2^(-4 P₁)` for `ℓ_m ≤ P₁`, `P₁ ≥ 16`. -/
theorem log_quad_error (hTW : TrefethenWeidemanInterface)
    {ℓ_m M P₁ m : ℕ} (hP : 16 ≤ P₁) (hℓM : ℓ_m < M) (hℓP : ℓ_m ≤ P₁)
    (hm1 : 2 ^ ℓ_m ≤ m) (hm2 : m < 2 ^ (ℓ_m + 1)) :
    ‖W_log_quad ℓ_m M P₁ m - Complex.log (m : ℂ)‖ ≤ 122 * (P₁ : ℝ) * (2 : ℝ) ^ (-(4 * (P₁ : ℤ))) := by
  let F₂ : ℂ → ℂ := fun z => (ℓ_m : ℂ) * (Real.log 2 : ℂ) + Complex.log z
  have hm_pos : 0 < m := lt_of_lt_of_le (by positivity) hm1
  have hF₂_val : F₂ ((m : ℂ) / (2 : ℂ) ^ ℓ_m) = Complex.log (m : ℂ) := by
    dsimp only [F₂]
    have hcast : (m : ℂ) / (2 : ℂ) ^ ℓ_m = (((m : ℝ) / (2 : ℝ) ^ ℓ_m : ℝ) : ℂ) := by push_cast; rfl
    have hm_cast : (m : ℂ) = ((m : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, hm_cast, ← Complex.ofReal_log (by positivity), ← Complex.ofReal_log (Nat.cast_nonneg m)]
    have hreal : (ℓ_m : ℝ) * Real.log 2 + Real.log ((m : ℝ) / (2 : ℝ) ^ ℓ_m) = Real.log (m : ℝ) := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow]; ring
    exact_mod_cast hreal
  have hF₂ : DiffContOnCl ℂ F₂ (Metric.ball (3 / 2 : ℂ) 1) := by
    have hdiff_cl : DifferentiableOn ℂ F₂ (Metric.closedBall (3 / 2 : ℂ) 1) := fun z hz => by
      rw [Metric.mem_closedBall, Complex.dist_eq] at hz
      have h1 := (abs_le.mp (le_trans (Complex.abs_re_le_norm (z - (3 / 2 : ℂ))) hz)).1
      rw [Complex.sub_re] at h1; norm_num at h1
      exact ((Complex.differentiableAt_log (Or.inl (by linarith))).const_add _).differentiableWithinAt
    exact ⟨hdiff_cl.mono Metric.ball_subset_closedBall, by
      rw [closure_ball (3 / 2 : ℂ) one_ne_zero]; exact hdiff_cl.continuousOn⟩
  have hstrip_re : ∀ z : ℂ, |z.im| ≤ Real.log (5 / 4) →
      (1 / 4 : ℝ) ≤ ((3 / 2 : ℂ) + Complex.exp (Complex.I * z)).re ∧
      ‖(3 / 2 : ℂ) + Complex.exp (Complex.I * z)‖ ≤ 11 / 4 := by
    intro z hz
    have hnb := norm_exp_I_mul_bounds (by norm_num : (1 : ℝ) < 5 / 4) hz
    have h1 := (abs_le.mp (le_trans (Complex.abs_re_le_norm _) hnb.2)).1
    exact ⟨by simp; linarith, by
      calc _ ≤ ‖(3 / 2 : ℂ)‖ + ‖Complex.exp (Complex.I * z)‖ := norm_add_le _ _
        _ ≤ 3 / 2 + 5 / 4 := by norm_num; linarith [hnb.2]
        _ = 11 / 4 := by norm_num⟩
  have hdiff₂ : DifferentiableOn ℂ
      (fun z : ℂ => F₂ ((3 / 2 : ℂ) + Complex.exp (Complex.I * z)) * Complex.exp (Complex.I * z) /
        ((3 / 2 : ℂ) + Complex.exp (Complex.I * z) - (m : ℂ) / (2 : ℂ) ^ ℓ_m))
      {z : ℂ | |z.im| < Real.log (5 / 4)} := by
    intro z hz
    have hre := (hstrip_re z (le_of_lt hz)).1
    have hdist := circle_32_strip_dist (by norm_num) le_rfl hm1 hm2 (le_of_lt hz)
    have hne : (3 / 2 : ℂ) + Complex.exp (Complex.I * z) - (m : ℂ) / (2 : ℂ) ^ ℓ_m ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hdist; linarith
    have he : DifferentiableAt ℂ (fun ζ => Complex.exp (Complex.I * ζ)) z :=
      (differentiableAt_id.const_mul Complex.I).cexp
    have hlog : DifferentiableAt ℂ (fun ζ => F₂ ((3 / 2 : ℂ) + Complex.exp (Complex.I * ζ))) z :=
      ((Complex.differentiableAt_log (Or.inl (by linarith))).comp z (he.const_add _)).const_add _
    exact ((hlog.mul he).div ((he.const_add _).sub_const _) hne).differentiableWithinAt
  have hF₂_bd : ∀ z : ℂ, |z.im| ≤ Real.log (5 / 4) →
      ‖F₂ ((3 / 2 : ℂ) + Complex.exp (Complex.I * z))‖ ≤ (ℓ_m : ℝ) + 6 := by
    intro z hz
    obtain ⟨hre, hnorm⟩ := hstrip_re z hz
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc ‖F₂ ((3 / 2 : ℂ) + Complex.exp (Complex.I * z))‖
        ≤ ‖(ℓ_m : ℂ) * (Real.log 2 : ℂ)‖ + ‖Complex.log ((3 / 2 : ℂ) + Complex.exp (Complex.I * z))‖ := norm_add_le _ _
      _ = (ℓ_m : ℝ) * Real.log 2 + ‖Complex.log ((3 / 2 : ℂ) + Complex.exp (Complex.I * z))‖ := by
          rw [norm_mul, Complex.norm_natCast, Complex.norm_real,
            Real.norm_of_nonneg (le_of_lt (Real.log_pos (by norm_num)))]
      _ ≤ (ℓ_m : ℝ) * 1 + 6 := add_le_add (mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _))
          (norm_complex_log_le_six hre hnorm)
      _ = (ℓ_m : ℝ) + 6 := by ring
  have hbdd₂ : ∀ z : ℂ, |z.im| ≤ Real.log (5 / 4) →
      ‖F₂ ((3 / 2 : ℂ) + Complex.exp (Complex.I * z)) * Complex.exp (Complex.I * z) /
        ((3 / 2 : ℂ) + Complex.exp (Complex.I * z) - (m : ℂ) / (2 : ℂ) ^ ℓ_m)‖ ≤
      5 * ((ℓ_m : ℝ) + 6) := by
    intro z hz
    have hnb := norm_exp_I_mul_bounds (by norm_num : (1 : ℝ) < 5 / 4) hz
    rw [norm_div, norm_mul]
    calc _ ≤ (((ℓ_m : ℝ) + 6) * (5 / 4)) / (3 / 10) :=
          div_le_div₀ (by positivity) (mul_le_mul (hF₂_bd z hz) hnb.2 (norm_nonneg _) (by positivity))
            (by norm_num) (circle_32_strip_dist (by norm_num) le_rfl hm1 hm2 hz)
      _ ≤ 5 * ((ℓ_m : ℝ) + 6) := by linarith [Nat.cast_nonneg (α := ℝ) ℓ_m]
  have ha₂ : (3 / 23 : ℝ) ≤ Real.log (5 / 4) := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 5 / 4); norm_num at this; linarith
  have hmain := circle_32_laplace_error hTW hP hℓM hm1 hm2 ha₂ (by positivity) (by positivity)
    hF₂ hdiff₂ hbdd₂ (fun n _ => hF₂_bd _ (by simp; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 5 / 4)]))
  rw [hF₂_val] at hmain
  have hcoeff : 4 * (5 * ((ℓ_m : ℝ) + 6)) + 41 * ((ℓ_m : ℝ) + 6) ≤ 122 * (P₁ : ℝ) := by
    have h1 : (ℓ_m : ℝ) ≤ (P₁ : ℝ) := by exact_mod_cast hℓP
    have h2 : (16 : ℝ) ≤ (P₁ : ℝ) := by exact_mod_cast hP
    linarith
  exact le_trans hmain (mul_le_mul_of_nonneg_right hcoeff (by positivity))

/-- **Factor 3 Quadrature Error (`1 / log y`)**: `≤ 204 · 2^(-4 P₁)` for `2 ≤ ℓ_y < M`, `P₁ ≥ 16`. -/
theorem invLog_quad_error (hTW : TrefethenWeidemanInterface)
    {ℓ_y M P₁ y : ℕ} (hP : 16 ≤ P₁) (hℓy : 2 ≤ ℓ_y) (hℓM : ℓ_y < M)
    (hy1 : 2 ^ ℓ_y ≤ y) (hy2 : y < 2 ^ (ℓ_y + 1)) :
    ‖W_invLog_quad ℓ_y M P₁ y - (Complex.log (y : ℂ))⁻¹‖ ≤ 204 * (2 : ℝ) ^ (-(4 * (P₁ : ℤ))) := by
  let F₃ : ℂ → ℂ := fun z => ((ℓ_y : ℂ) * (Real.log 2 : ℂ) + Complex.log z)⁻¹
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy1
  have hF₃_val : F₃ ((y : ℂ) / (2 : ℂ) ^ ℓ_y) = (Complex.log (y : ℂ))⁻¹ := by
    dsimp only [F₃]; congr 1
    have hcast : (y : ℂ) / (2 : ℂ) ^ ℓ_y = (((y : ℝ) / (2 : ℝ) ^ ℓ_y : ℝ) : ℂ) := by push_cast; rfl
    have hy_cast : (y : ℂ) = ((y : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, hy_cast, ← Complex.ofReal_log (by positivity), ← Complex.ofReal_log (Nat.cast_nonneg y)]
    have hreal : (ℓ_y : ℝ) * Real.log 2 + Real.log ((y : ℝ) / (2 : ℝ) ^ ℓ_y) = Real.log (y : ℝ) := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow]; ring
    exact_mod_cast hreal
  have hre_lower : ∀ z : ℂ, (7 / 20 : ℝ) ≤ z.re →
      (2 / 7 : ℝ) ≤ ((ℓ_y : ℂ) * (Real.log 2 : ℂ) + Complex.log z).re := by
    intro z hz
    have hnorm_ge : (7 / 20 : ℝ) ≤ ‖z‖ := le_trans hz (Complex.re_le_norm z)
    have h2pow : (4 : ℝ) ≤ (2 : ℝ) ^ ℓ_y := by
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ ℓ_y := pow_le_pow_right₀ (by norm_num) hℓy
    have hre_eq : ((ℓ_y : ℂ) * (Real.log 2 : ℂ) + Complex.log z).re = Real.log ((2 : ℝ) ^ ℓ_y * ‖z‖) := by
      rw [Complex.add_re, Complex.log_re, Real.log_mul (by positivity) (by linarith), Real.log_pow,
        Complex.mul_re, Complex.natCast_re, Complex.natCast_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [hre_eq]
    have hlog75 : (2 / 7 : ℝ) ≤ Real.log (7 / 5) := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 7 / 5); norm_num at this; linarith
    exact le_trans hlog75 (Real.log_le_log (by norm_num) (by nlinarith))
  have hF₃ : DiffContOnCl ℂ F₃ (Metric.ball (3 / 2 : ℂ) 1) := by
    have hdiff_cl : DifferentiableOn ℂ F₃ (Metric.closedBall (3 / 2 : ℂ) 1) := fun z hz => by
      rw [Metric.mem_closedBall, Complex.dist_eq] at hz
      have h1 := (abs_le.mp (le_trans (Complex.abs_re_le_norm (z - (3 / 2 : ℂ))) hz)).1
      rw [Complex.sub_re] at h1; norm_num at h1
      have hne : (ℓ_y : ℂ) * (Real.log 2 : ℂ) + Complex.log z ≠ 0 := by
        intro h0; have := hre_lower z (by linarith); rw [h0, Complex.zero_re] at this; linarith
      exact (((Complex.differentiableAt_log (Or.inl (by linarith))).const_add _).inv hne).differentiableWithinAt
    exact ⟨hdiff_cl.mono Metric.ball_subset_closedBall, by
      rw [closure_ball (3 / 2 : ℂ) one_ne_zero]; exact hdiff_cl.continuousOn⟩
  have hstrip_re : ∀ z : ℂ, |z.im| ≤ Real.log (23 / 20) →
      (7 / 20 : ℝ) ≤ ((3 / 2 : ℂ) + Complex.exp (Complex.I * z)).re := by
    intro z hz
    have hnb := norm_exp_I_mul_bounds (by norm_num : (1 : ℝ) < 23 / 20) hz
    have h1 := (abs_le.mp (le_trans (Complex.abs_re_le_norm _) hnb.2)).1
    simp; linarith
  have hdiff₃ : DifferentiableOn ℂ
      (fun z : ℂ => F₃ ((3 / 2 : ℂ) + Complex.exp (Complex.I * z)) * Complex.exp (Complex.I * z) /
        ((3 / 2 : ℂ) + Complex.exp (Complex.I * z) - (y : ℂ) / (2 : ℂ) ^ ℓ_y))
      {z : ℂ | |z.im| < Real.log (23 / 20)} := by
    intro z hz
    have hre := hstrip_re z (le_of_lt hz)
    have hdist := circle_32_strip_dist (by norm_num) (by norm_num) hy1 hy2 (le_of_lt hz)
    have hne : (3 / 2 : ℂ) + Complex.exp (Complex.I * z) - (y : ℂ) / (2 : ℂ) ^ ℓ_y ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hdist; linarith
    have hlog_ne : (ℓ_y : ℂ) * (Real.log 2 : ℂ) + Complex.log ((3 / 2 : ℂ) + Complex.exp (Complex.I * z)) ≠ 0 := by
      intro h0; have := hre_lower _ hre; rw [h0, Complex.zero_re] at this; linarith
    have he : DifferentiableAt ℂ (fun ζ => Complex.exp (Complex.I * ζ)) z :=
      (differentiableAt_id.const_mul Complex.I).cexp
    have hF : DifferentiableAt ℂ (fun ζ => F₃ ((3 / 2 : ℂ) + Complex.exp (Complex.I * ζ))) z :=
      (((Complex.differentiableAt_log (Or.inl (by linarith))).comp z (he.const_add _)).const_add _).inv hlog_ne
    exact ((hF.mul he).div ((he.const_add _).sub_const _) hne).differentiableWithinAt
  have hF₃_bd : ∀ z : ℂ, |z.im| ≤ Real.log (23 / 20) →
      ‖F₃ ((3 / 2 : ℂ) + Complex.exp (Complex.I * z))‖ ≤ 7 / 2 := by
    intro z hz; dsimp only [F₃]; rw [norm_inv]
    have hge := le_trans (hre_lower _ (hstrip_re z hz)) (Complex.re_le_norm _)
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hbdd₃ : ∀ z : ℂ, |z.im| ≤ Real.log (23 / 20) →
      ‖F₃ ((3 / 2 : ℂ) + Complex.exp (Complex.I * z)) * Complex.exp (Complex.I * z) /
        ((3 / 2 : ℂ) + Complex.exp (Complex.I * z) - (y : ℂ) / (2 : ℂ) ^ ℓ_y)‖ ≤ 15 := by
    intro z hz
    have hnb := norm_exp_I_mul_bounds (by norm_num : (1 : ℝ) < 23 / 20) hz
    rw [norm_div, norm_mul]
    calc _ ≤ ((7 / 2 : ℝ) * (23 / 20)) / (3 / 10) :=
          div_le_div₀ (by norm_num) (mul_le_mul (hF₃_bd z hz) hnb.2 (norm_nonneg _) (by norm_num))
            (by norm_num) (circle_32_strip_dist (by norm_num) (by norm_num) hy1 hy2 hz)
      _ ≤ 15 := by norm_num
  have ha₃ : (3 / 23 : ℝ) ≤ Real.log (23 / 20) := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 23 / 20); norm_num at this; linarith
  have hmain := circle_32_laplace_error hTW hP hℓM hy1 hy2 ha₃ (by norm_num) (by norm_num)
    hF₃ hdiff₃ hbdd₃ (fun n _ => hF₃_bd _ (by simp; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 23 / 20)]))
  rw [hF₃_val] at hmain
  have hcoeff : 4 * (15 : ℝ) + 41 * (7 / 2 : ℝ) ≤ 204 := by norm_num
  exact le_trans hmain (mul_le_mul_of_nonneg_right hcoeff (by positivity))

end PrimeDirichletTM2.QuadratureMath
