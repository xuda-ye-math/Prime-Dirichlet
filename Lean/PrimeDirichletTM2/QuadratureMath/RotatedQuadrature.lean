import PrimeDirichletTM2.QuadratureMath.LogFactors

/-!
# Rotated Laplace–Cauchy Quadrature Decomposition (Definition 3 & Lemma 5)

Assembles the three single-factor decompositions (`PhaseFactor`, `LogFactors`) into Paper
**Definition 3 (`def:quad-weight`)** and **Lemma 5 (`lem:quad-decomp`)**, together with:
1. **`W_exact`** and bit-separable **`W_quad`** over `QuadTuple ℓ_d P₁`;
2. **`rotatedQuadrature_card_le`**: `|QuadTuple ℓ_d P₁| ≤ 1769472 * M * P₁^9 = O(M P₁^9)`;
3. **`rotatedQuadrature_scalar_le`**: `‖quadScalar‖ ≤ 756 * exp(2π) * (M + 6) = O(M)`;
4. **`rotatedQuadrature_partial_prod_le`**: `∏_j max(1, |α_j^(d)|) max(1, |α_j^(h)|) max(1, |α_j^(m)|) max(1, |α_j^(y)|) ≤ exp(42 P₁)`;
5. **`rotatedQuadrature_error`**: uniform error `‖W_quad - W_exact‖ ≤ 2^(-P₁)` under
   `TrefethenWeidemanInterface`;
6. **`W_phase_error`**: Remark 1 phase-only specialization (`e^{2πi h / d}` without log factors);
7. **`rotatedQuadrature_rform_error`**: Lemma 11 coupled `r`-form product error `≤ 2^(-P₁)`.
-/

namespace PrimeDirichletTM2.QuadratureMath

open Finset BigOperators PrimeDirichletTM2.Model

/-! ## Section 1: Definition 3 (`def:quad-weight`) — Dyadic Box and Exact Weight -/

/-- Paper Definition 3, Eq. (5.5): dyadic box `(d, h, m, y)` for triple `(ℓ_d, ℓ_m, ℓ_y)`. -/
def InDyadicBox (ℓ_d ℓ_m ℓ_y d h m y : ℕ) : Prop :=
  2 ^ ℓ_d ≤ d ∧ d < 2 ^ (ℓ_d + 1) ∧
  1 ≤ h ∧ h < d ∧
  2 ^ ℓ_m ≤ m ∧ m < 2 ^ (ℓ_m + 1) ∧
  2 ^ ℓ_y ≤ y ∧ y < 2 ^ (ℓ_y + 1)

/-- Paper Definition 3, Eq. (5.6): single-coordinate weight `W(d, h, m, y) := e^{2πi h / d} (log m / log y)`. -/
noncomputable def W_exact (d h m y : ℕ) : ℂ :=
  W_phase_exact d h * (Complex.log (m : ℂ) / Complex.log (y : ℂ))

/-! ## Section 2: Lemma 5 (`lem:quad-decomp`) — Full Bit-Separable Quadrature -/

/-- Cartesian product of the three quadrature tuple sets `Q(ℓ)`. -/
abbrev QuadTuple (ℓ_d P₁ : ℕ) :=
  PhaseTuple ℓ_d P₁ × LogTuple P₁ × LogTuple P₁

/-- Combined outer scalar `λ_σ`. -/
noncomputable def quadScalar (ℓ_d ℓ_m ℓ_y P₁ : ℕ) (σ : QuadTuple ℓ_d P₁) : ℂ :=
  phaseScalar ℓ_d P₁ σ.1 * logScalar ℓ_m P₁ σ.2.1 * invLogScalar ℓ_y P₁ σ.2.2

/-- Combined bitwise factors `α^{(d)}_{σ, j}`, `α^{(h)}_{σ, j}`, `α^{(m)}_{σ, j}`, `α^{(y)}_{σ, j}`. -/
noncomputable def quadFactorD (ℓ_d P₁ : ℕ) (σ : QuadTuple ℓ_d P₁) (j : ℕ) : ℂ :=
  phaseFactorD ℓ_d P₁ σ.1 j

noncomputable def quadFactorH (ℓ_d P₁ : ℕ) (σ : QuadTuple ℓ_d P₁) (j : ℕ) : ℂ :=
  phaseFactorH ℓ_d P₁ σ.1 j

noncomputable def quadFactorM (ℓ_d ℓ_m P₁ : ℕ) (σ : QuadTuple ℓ_d P₁) (j : ℕ) : ℂ :=
  logFactorM ℓ_m P₁ σ.2.1 j

noncomputable def quadFactorY (ℓ_d ℓ_y P₁ : ℕ) (σ : QuadTuple ℓ_d P₁) (j : ℕ) : ℂ :=
  invLogFactorY ℓ_y P₁ σ.2.2 j

/-- Paper Lemma 5, Eq. (5.7): bit-separable quadrature approximation `W_quad` to `W_exact`. -/
noncomputable def W_quad (ℓ_d ℓ_m ℓ_y M P₁ d h m y : ℕ) : ℂ :=
  ∑ σ : QuadTuple ℓ_d P₁,
    quadScalar ℓ_d ℓ_m ℓ_y P₁ σ *
      ∏ j ∈ Finset.range M,
        (if d.testBit j then quadFactorD ℓ_d P₁ σ j else 1) *
        (if h.testBit j then quadFactorH ℓ_d P₁ σ j else 1) *
        (if m.testBit j then quadFactorM ℓ_d ℓ_m P₁ σ j else 1) *
        (if y.testBit j then quadFactorY ℓ_d ℓ_y P₁ σ j else 1)

/-- Factorization `W_quad = W_phase_quad * W_log_quad * W_invLog_quad`. -/
theorem W_quad_eq_prod (ℓ_d ℓ_m ℓ_y M P₁ d h m y : ℕ) :
    W_quad ℓ_d ℓ_m ℓ_y M P₁ d h m y =
      W_phase_quad ℓ_d M P₁ d h * W_log_quad ℓ_m M P₁ m * W_invLog_quad ℓ_y M P₁ y := by
  let f : PhaseTuple ℓ_d P₁ → ℂ := fun σ₁ =>
    phaseScalar ℓ_d P₁ σ₁ *
      ∏ j ∈ Finset.range M,
        (if d.testBit j then phaseFactorD ℓ_d P₁ σ₁ j else 1) *
        (if h.testBit j then phaseFactorH ℓ_d P₁ σ₁ j else 1)
  let g : LogTuple P₁ → ℂ := fun σ₂ =>
    logScalar ℓ_m P₁ σ₂ *
      ∏ j ∈ Finset.range M, if m.testBit j then logFactorM ℓ_m P₁ σ₂ j else 1
  let k : LogTuple P₁ → ℂ := fun σ₃ =>
    invLogScalar ℓ_y P₁ σ₃ *
      ∏ j ∈ Finset.range M, if y.testBit j then invLogFactorY ℓ_y P₁ σ₃ j else 1
  have hterm : ∀ σ : QuadTuple ℓ_d P₁,
      quadScalar ℓ_d ℓ_m ℓ_y P₁ σ *
        (∏ j ∈ Finset.range M,
          (if d.testBit j then quadFactorD ℓ_d P₁ σ j else 1) *
          (if h.testBit j then quadFactorH ℓ_d P₁ σ j else 1) *
          (if m.testBit j then quadFactorM ℓ_d ℓ_m P₁ σ j else 1) *
          (if y.testBit j then quadFactorY ℓ_d ℓ_y P₁ σ j else 1)) =
      f σ.1 * g σ.2.1 * k σ.2.2 := by
    intro σ
    dsimp only [f, g, k]
    unfold quadScalar quadFactorD quadFactorH quadFactorM quadFactorY
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    ring
  change (∑ σ : QuadTuple ℓ_d P₁, _) = (∑ σ₁, f σ₁) * (∑ σ₂, g σ₂) * (∑ σ₃, k σ₃)
  simp_rw [hterm]
  rw [Fintype.sum_prod_type]
  conv_lhs =>
    arg 2; ext σ₁
    rw [Fintype.sum_prod_type]
  have hrhs : (∑ σ₁ : PhaseTuple ℓ_d P₁, f σ₁) * (∑ σ₂ : LogTuple P₁, g σ₂) * (∑ σ₃ : LogTuple P₁, k σ₃) =
      ∑ σ₁ : PhaseTuple ℓ_d P₁, ∑ σ₂ : LogTuple P₁, ∑ σ₃ : LogTuple P₁, f σ₁ * g σ₂ * k σ₃ := by
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ₁ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ₂ _ => ?_
    rw [Finset.mul_sum]
  exact hrhs.symm

/-- **Lemma 5 cardinality bound**: `|Q(ℓ)| ≤ 1769472 * M * P₁^9 = O(M P₁^9)`. -/
theorem rotatedQuadrature_card_le {ℓ_d M P₁ : ℕ} (hℓM : ℓ_d < M) (hM : 1 ≤ M) :
    Fintype.card (QuadTuple ℓ_d P₁) ≤ 1769472 * M * P₁ ^ 9 := by
  simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
  unfold cauchyL1 laplaceL0
  have hℓ : ℓ_d + 1 + 1 ≤ 2 * M := by omega
  have hcalc : (24 * P₁) * ((ℓ_d + 1 + 1) * (4 * P₁ ^ 2)) *
      ((24 * P₁ * (4 * P₁ ^ 2)) * (24 * P₁ * (4 * P₁ ^ 2))) =
      884736 * (ℓ_d + 1 + 1) * P₁ ^ 9 := by ring
  rw [hcalc]
  calc 884736 * (ℓ_d + 1 + 1) * P₁ ^ 9
      ≤ 884736 * (2 * M) * P₁ ^ 9 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hℓ)
    _ = 1769472 * M * P₁ ^ 9 := by ring

/-- **Lemma 5 outer-scalar bound**: `‖λ_σ‖ ≤ 756 * exp(2π) * (M + 6) = O(M)`. -/
theorem rotatedQuadrature_scalar_le {ℓ_d ℓ_m ℓ_y M P₁ : ℕ}
    (hP : 16 ≤ P₁) (hℓm : ℓ_m < M) (hℓy : 2 ≤ ℓ_y) (σ : QuadTuple ℓ_d P₁) :
    ‖quadScalar ℓ_d ℓ_m ℓ_y P₁ σ‖ ≤ 756 * Real.exp (2 * Real.pi) * ((M : ℝ) + 6) := by
  unfold quadScalar
  rw [norm_mul, norm_mul]
  have h1 := phaseScalar_norm_le hP σ.1
  have h2 : ‖logScalar ℓ_m P₁ σ.2.1‖ ≤ 6 * ((M : ℝ) + 6) := by
    refine le_trans (logScalar_norm_le hP σ.2.1) ?_
    have hlt : (ℓ_m : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_of_lt hℓm
    linarith
  have h3 := invLogScalar_norm_le hP hℓy σ.2.2
  have h12 : ‖phaseScalar ℓ_d P₁ σ.1‖ * ‖logScalar ℓ_m P₁ σ.2.1‖ ≤
      (6 * Real.exp (2 * Real.pi)) * (6 * ((M : ℝ) + 6)) :=
    mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
  have h123 := mul_le_mul h12 h3 (norm_nonneg _) (by positivity)
  linarith

/-- **Lemma 5 partial-product bound (Eq. (5.8))**:
`∏_j max(1, |α^{(d)}|) max(1, |α^{(h)}|) max(1, |α^{(m)}|) max(1, |α^{(y)}|) ≤ exp(42 P₁)`. -/
theorem rotatedQuadrature_partial_prod_le {ℓ_d ℓ_m ℓ_y M P₁ : ℕ}
    (hP : 16 ≤ P₁) (σ : QuadTuple ℓ_d P₁) :
    ∏ j ∈ Finset.range M,
      max 1 ‖quadFactorD ℓ_d P₁ σ j‖ *
      max 1 ‖quadFactorH ℓ_d P₁ σ j‖ *
      max 1 ‖quadFactorM ℓ_d ℓ_m P₁ σ j‖ *
      max 1 ‖quadFactorY ℓ_d ℓ_y P₁ σ j‖ ≤
      Real.exp (42 * (P₁ : ℝ)) := by
  unfold quadFactorD quadFactorH quadFactorM quadFactorY invLogFactorY
  simp_rw [Finset.prod_mul_distrib]
  have hdh : (∏ j ∈ Finset.range M, max 1 ‖phaseFactorD ℓ_d P₁ σ.1 j‖) *
      (∏ j ∈ Finset.range M, max 1 ‖phaseFactorH ℓ_d P₁ σ.1 j‖) ≤ Real.exp (30 * (P₁ : ℝ)) := by
    rw [← Finset.prod_mul_distrib]
    exact phase_partial_prod_le hP σ.1
  have hm := logFactorM_partial_prod_le (ℓ := ℓ_m) (M := M) hP σ.2.1
  have hy := logFactorM_partial_prod_le (ℓ := ℓ_y) (M := M) hP σ.2.2
  have hnn : ∀ (f : ℕ → ℝ), (∀ j, 0 ≤ f j) → 0 ≤ ∏ j ∈ Finset.range M, f j :=
    fun _ hf => Finset.prod_nonneg fun j _ => hf j
  have h1 : (∏ j ∈ Finset.range M, max 1 ‖phaseFactorD ℓ_d P₁ σ.1 j‖) *
      (∏ j ∈ Finset.range M, max 1 ‖phaseFactorH ℓ_d P₁ σ.1 j‖) *
      (∏ j ∈ Finset.range M, max 1 ‖logFactorM ℓ_m P₁ σ.2.1 j‖) ≤
      Real.exp (30 * (P₁ : ℝ)) * Real.exp (6 * (P₁ : ℝ)) :=
    mul_le_mul hdh hm (hnn _ fun _ => le_trans zero_le_one (le_max_left _ _)) (by positivity)
  have h2 := mul_le_mul h1 hy (hnn _ fun _ => le_trans zero_le_one (le_max_left _ _)) (by positivity)
  calc _ ≤ Real.exp (30 * (P₁ : ℝ)) * Real.exp (6 * (P₁ : ℝ)) * Real.exp (6 * (P₁ : ℝ)) := h2
    _ = Real.exp (42 * (P₁ : ℝ)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-! ## Section 3: Main Uniform Error Theorems (Lemma 5, Remark 1, and Lemma 11) -/

/-- **Remark 1 Phase-Only Specialization**: `‖W_phase_quad ℓ_d M P₁ d h - e^{2πi h / d}‖ ≤ 2^(-P₁)`. -/
theorem W_phase_error (hTW : TrefethenWeidemanInterface)
    {ℓ_d M P₁ d h : ℕ} (hP : 16 ≤ P₁) (hℓM : ℓ_d < M)
    (hd1 : 2 ^ ℓ_d ≤ d) (hd2 : d < 2 ^ (ℓ_d + 1)) (hh1 : 1 ≤ h) (hh2 : h < d) :
    ‖W_phase_quad ℓ_d M P₁ d h - W_phase_exact d h‖ ≤ (2 : ℝ) ^ (-(P₁ : ℤ)) := by
  refine le_trans (phase_quad_error hTW hP hℓM hd1 hd2 hh1 hh2) ?_
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- Exact norm bound on `W_exact d h m y` on a dyadic box: `‖W_exact d h m y‖ ≤ ℓ_m + 1`. -/
theorem W_exact_norm_le {ℓ_d ℓ_m ℓ_y d h m y : ℕ} (hℓy : 2 ≤ ℓ_y)
    (hbox : InDyadicBox ℓ_d ℓ_m ℓ_y d h m y) :
    ‖W_exact d h m y‖ ≤ (ℓ_m : ℝ) + 1 := by
  rcases hbox with ⟨_, _, _, _, hm1, hm2, hy1, _⟩
  unfold W_exact W_phase_exact
  rw [norm_mul, norm_div]
  have hphase : ‖Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) / (d : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    have hre : (2 * (Real.pi : ℂ) * Complex.I * (h : ℂ) / (d : ℂ)).re = 0 := by
      have h1 : 2 * (Real.pi : ℂ) * Complex.I * (h : ℂ) / (d : ℂ) =
          (((2 * Real.pi * (h : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [h1]; simp
    rw [hre, Real.exp_zero]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : 1 ≤ m := le_trans (Nat.one_le_pow ℓ_m 2 (by omega)) hm1
    exact_mod_cast this
  have hlogm : ‖Complex.log (m : ℂ)‖ ≤ (ℓ_m : ℝ) + 1 := by
    have h1 : (m : ℂ) = ((m : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, ← Complex.ofReal_log (le_of_lt hm_pos), Complex.norm_real,
      Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast le_trans (Nat.one_le_pow ℓ_m 2 (by omega)) hm1))]
    have hlt : (m : ℝ) < (2 : ℝ) ^ (ℓ_m + 1) := by exact_mod_cast hm2
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc Real.log (m : ℝ) ≤ Real.log ((2 : ℝ) ^ (ℓ_m + 1)) := Real.log_le_log hm_pos (le_of_lt hlt)
      _ = ((ℓ_m + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (ℓ_m + 1)
      _ ≤ ((ℓ_m + 1 : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
      _ = (ℓ_m : ℝ) + 1 := by push_cast; ring
  have hy4 : (4 : ℝ) ≤ (y : ℝ) := by
    have h4 : 2 ^ 2 ≤ 2 ^ ℓ_y := Nat.pow_le_pow_right (by omega) hℓy
    have : 4 ≤ y := le_trans (by omega : 4 ≤ 2 ^ ℓ_y) hy1
    exact_mod_cast this
  have hlogy : (1 : ℝ) ≤ ‖Complex.log (y : ℂ)‖ := by
    have h1 : (y : ℂ) = ((y : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, ← Complex.ofReal_log (by linarith), Complex.norm_real,
      Real.norm_of_nonneg (Real.log_nonneg (by linarith))]
    have he4 : Real.exp 1 ≤ (y : ℝ) := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) he4
    rwa [Real.log_exp] at this
  rw [hphase, one_mul]
  exact div_le_of_le_mul₀ (by linarith) (by positivity) (by nlinarith)

/-- Elementary norm bounds on the three exact factors `e^{2πi h/d}`, `log m`, `(log y)⁻¹`. -/
private theorem quad_exact_factor_norms {ℓ_m ℓ_y P₁ d h m y : ℕ}
    (hP : 16 ≤ P₁) (hℓmP : ℓ_m ≤ P₁) (hℓy2 : 2 ≤ ℓ_y)
    (hm1 : 2 ^ ℓ_m ≤ m) (hm2 : m < 2 ^ (ℓ_m + 1)) (hy1 : 2 ^ ℓ_y ≤ y) :
    ‖W_phase_exact d h‖ = 1 ∧ ‖Complex.log (m : ℂ)‖ ≤ 2 * (P₁ : ℝ) ∧
      ‖(Complex.log (y : ℂ))⁻¹‖ ≤ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold W_phase_exact; rw [Complex.norm_exp]
    have h1 : 2 * (Real.pi : ℂ) * Complex.I * (h : ℂ) / (d : ℂ) =
        (((2 * Real.pi * (h : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [h1]; simp
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by
      exact_mod_cast le_trans (Nat.one_le_pow ℓ_m 2 (by omega)) hm1
    have h1 : (m : ℂ) = ((m : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, ← Complex.ofReal_log (le_of_lt hm_pos), Complex.norm_real,
      Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast le_trans (Nat.one_le_pow ℓ_m 2 (by omega)) hm1))]
    have hlt : (m : ℝ) < (2 : ℝ) ^ (ℓ_m + 1) := by exact_mod_cast hm2
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hP16 : (16 : ℝ) ≤ (P₁ : ℝ) := by exact_mod_cast hP
    have hℓmP' : (ℓ_m : ℝ) ≤ (P₁ : ℝ) := by exact_mod_cast hℓmP
    calc Real.log (m : ℝ) ≤ Real.log ((2 : ℝ) ^ (ℓ_m + 1)) := Real.log_le_log hm_pos (le_of_lt hlt)
      _ = ((ℓ_m + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (ℓ_m + 1)
      _ ≤ ((ℓ_m + 1 : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
      _ ≤ 2 * (P₁ : ℝ) := by push_cast; linarith
  · have hy4 : (4 : ℝ) ≤ (y : ℝ) := by
      have h4 : 2 ^ 2 ≤ 2 ^ ℓ_y := Nat.pow_le_pow_right (by omega) hℓy2
      have : 4 ≤ y := le_trans (by omega : 4 ≤ 2 ^ ℓ_y) hy1
      exact_mod_cast this
    have hlogy : (1 : ℝ) ≤ ‖Complex.log (y : ℂ)‖ := by
      have h1 : (y : ℂ) = ((y : ℝ) : ℂ) := by push_cast; rfl
      rw [h1, ← Complex.ofReal_log (by linarith), Complex.norm_real,
        Real.norm_of_nonneg (Real.log_nonneg (by linarith))]
      have := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ (y : ℝ))
      rwa [Real.log_exp] at this
    rw [norm_inv]; exact inv_le_one_of_one_le₀ hlogy

/-- **Main Quadrature Theorem (Paper Lemma 5, Eq. (5.7))**:
Assuming `TrefethenWeidemanInterface`, for every dyadic box `1 ≤ ℓ_d, ℓ_m < M`, `2 ≤ ℓ_y < M`,
every precision `P₁ ≥ 16` with `ℓ_m ≤ P₁`, and every `(d, h, m, y)` in the dyadic box:
`‖W_quad ℓ_d ℓ_m ℓ_y M P₁ d h m y - W_exact d h m y‖ ≤ 2^(-P₁)`. -/
theorem rotatedQuadrature_error (hTW : TrefethenWeidemanInterface)
    {ℓ_d ℓ_m ℓ_y M P₁ d h m y : ℕ}
    (hP : 16 ≤ P₁) (hℓd : ℓ_d < M) (hℓm : ℓ_m < M) (hℓmP : ℓ_m ≤ P₁)
    (hℓy2 : 2 ≤ ℓ_y) (hℓy : ℓ_y < M)
    (hbox : InDyadicBox ℓ_d ℓ_m ℓ_y d h m y) :
    ‖W_quad ℓ_d ℓ_m ℓ_y M P₁ d h m y - W_exact d h m y‖ ≤ (2 : ℝ) ^ (-(P₁ : ℤ)) := by
  rcases hbox with ⟨hd1, hd2, hh1, hh2, hm1, hm2, hy1, hy2⟩
  rw [W_quad_eq_prod]
  set A₁ := W_phase_quad ℓ_d M P₁ d h
  set A₂ := W_log_quad ℓ_m M P₁ m
  set A₃ := W_invLog_quad ℓ_y M P₁ y
  set E₁ := W_phase_exact d h
  set E₂ := Complex.log (m : ℂ)
  set E₃ := (Complex.log (y : ℂ))⁻¹
  have hW_eq : W_exact d h m y = E₁ * E₂ * E₃ := by
    unfold W_exact; dsimp only [E₁, E₂, E₃]; rw [div_eq_mul_inv, mul_assoc]
  rw [hW_eq]
  have he₁ := phase_quad_error hTW hP hℓd hd1 hd2 hh1 hh2
  have he₂ := log_quad_error hTW hP hℓm hℓmP hm1 hm2
  have he₃ := invLog_quad_error hTW hP hℓy2 hℓy hy1 hy2
  obtain ⟨hE₁, hE₂, hE₃⟩ := quad_exact_factor_norms (d := d) (h := h) hP hℓmP hℓy2 hm1 hm2 hy1
  have h2pow_small : (2 : ℝ) ^ (23 - 4 * (P₁ : ℤ)) ≤ 1 :=
    zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have hA₁ : ‖A₁‖ ≤ 2 := by linarith [norm_sub_norm_le A₁ E₁, he₁, hE₁, h2pow_small]
  have hP_lt_pow : (P₁ : ℝ) ≤ (2 : ℝ) ^ P₁ := by
    exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := P₁))
  have h2neg : (2 : ℝ) ^ (-(4 * (P₁ : ℤ))) ≤ (2 : ℝ) ^ (-(64 : ℤ)) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hA₂ : ‖A₂‖ ≤ 3 * (P₁ : ℝ) := by
    have h122 : 122 * (P₁ : ℝ) * (2 : ℝ) ^ (-(4 * (P₁ : ℤ))) ≤ (P₁ : ℝ) := by
      have h2_inv : (2 : ℝ) ^ (-(64 : ℤ)) ≤ (1 / 122 : ℝ) := by norm_num
      calc 122 * (P₁ : ℝ) * (2 : ℝ) ^ (-(4 * (P₁ : ℤ)))
          ≤ 122 * (P₁ : ℝ) * (1 / 122 : ℝ) := mul_le_mul_of_nonneg_left (le_trans h2neg h2_inv) (by positivity)
        _ = (P₁ : ℝ) := by ring
    linarith [norm_sub_norm_le A₂ E₂, he₂, hE₂, h122]
  have htelesc : A₁ * A₂ * A₃ - E₁ * E₂ * E₃ =
      (A₁ - E₁) * E₂ * E₃ + A₁ * (A₂ - E₂) * E₃ + A₁ * A₂ * (A₃ - E₃) := by ring
  rw [htelesc]
  have h1 : ‖(A₁ - E₁) * E₂ * E₃‖ ≤ (2 : ℝ) ^ 24 * (P₁ : ℝ) * (2 : ℝ) ^ (-(4 * (P₁ : ℤ))) := by
    rw [norm_mul, norm_mul]
    have he₁' : ‖A₁ - E₁‖ ≤ (2 : ℝ) ^ 23 * (2 : ℝ) ^ (-(4 * (P₁ : ℤ))) := by
      refine le_trans he₁ ?_
      rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    have h123 := mul_le_mul (mul_le_mul he₁' hE₂ (norm_nonneg _) (by positivity)) hE₃ (norm_nonneg _) (by positivity)
    linarith
  have h2 : ‖A₁ * (A₂ - E₂) * E₃‖ ≤ 244 * (P₁ : ℝ) * (2 : ℝ) ^ (-(4 * (P₁ : ℤ))) := by
    rw [norm_mul, norm_mul]
    have h123 := mul_le_mul (mul_le_mul hA₁ he₂ (norm_nonneg _) (by norm_num)) hE₃ (norm_nonneg _) (by positivity)
    linarith
  have h3 : ‖A₁ * A₂ * (A₃ - E₃)‖ ≤ 1224 * (P₁ : ℝ) * (2 : ℝ) ^ (-(4 * (P₁ : ℤ))) := by
    rw [norm_mul, norm_mul]
    have h123 := mul_le_mul (mul_le_mul hA₁ hA₂ (norm_nonneg _) (by norm_num)) he₃ (norm_nonneg _) (by positivity)
    linarith
  have htot : ‖(A₁ - E₁) * E₂ * E₃ + A₁ * (A₂ - E₂) * E₃ + A₁ * A₂ * (A₃ - E₃)‖ ≤
      (2 : ℝ) ^ 25 * (P₁ : ℝ) * (2 : ℝ) ^ (-(4 * (P₁ : ℤ))) := by
    have htri : ‖(A₁ - E₁) * E₂ * E₃ + A₁ * (A₂ - E₂) * E₃ + A₁ * A₂ * (A₃ - E₃)‖ ≤
        ‖(A₁ - E₁) * E₂ * E₃‖ + ‖A₁ * (A₂ - E₂) * E₃‖ + ‖A₁ * A₂ * (A₃ - E₃)‖ :=
      le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)
    have hcoeff : ((2 : ℝ) ^ 24 + 244 + 1224 : ℝ) ≤ (2 : ℝ) ^ 25 := by norm_num
    have hnn : 0 ≤ (P₁ : ℝ) * (2 : ℝ) ^ (-(4 * (P₁ : ℤ))) := by positivity
    calc _ ≤ ‖(A₁ - E₁) * E₂ * E₃‖ + ‖A₁ * (A₂ - E₂) * E₃‖ + ‖A₁ * A₂ * (A₃ - E₃)‖ := htri
      _ ≤ ((2 : ℝ) ^ 24 + 244 + 1224) * ((P₁ : ℝ) * (2 : ℝ) ^ (-(4 * (P₁ : ℤ)))) := by linarith
      _ ≤ (2 : ℝ) ^ 25 * ((P₁ : ℝ) * (2 : ℝ) ^ (-(4 * (P₁ : ℤ)))) := mul_le_mul_of_nonneg_right hcoeff hnn
      _ = (2 : ℝ) ^ 25 * (P₁ : ℝ) * (2 : ℝ) ^ (-(4 * (P₁ : ℤ))) := by ring
  refine le_trans htot ?_
  calc (2 : ℝ) ^ 25 * (P₁ : ℝ) * (2 : ℝ) ^ (-(4 * (P₁ : ℤ)))
      ≤ (2 : ℝ) ^ 25 * (2 : ℝ) ^ P₁ * (2 : ℝ) ^ (-(4 * (P₁ : ℤ))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP_lt_pow (by positivity)) (by positivity)
    _ = (2 : ℝ) ^ (25 - 3 * (P₁ : ℤ)) := by
        rw [← zpow_natCast (2 : ℝ) 25, ← zpow_natCast (2 : ℝ) P₁,
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; ring
    _ ≤ (2 : ℝ) ^ (-(P₁ : ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- **Coupled `r`-form Product Corollary (Paper Lemma 11)**:
multiplying `r` independent `W_quad` factors at individual precision `P₁' ≥ max 16 (max M (P₁ + 2 * r * M))`
approximates `∏_{i=1}^r W_exact(d_i, h_i, m_i, y_i)` within `2^(-P₁)`. -/
theorem rotatedQuadrature_rform_error (hTW : TrefethenWeidemanInterface)
    {r M P₁ P₁' : ℕ} (hr : 1 ≤ r) (hM : 2 ≤ M)
    (hP16 : 16 ≤ P₁') (hPM : M ≤ P₁') (hPshift : P₁ + 2 * r * M ≤ P₁')
    {ℓ_d ℓ_m ℓ_y d h m y : Fin r → ℕ}
    (hℓd : ∀ i, ℓ_d i < M) (hℓm : ∀ i, ℓ_m i < M)
    (hℓy2 : ∀ i, 2 ≤ ℓ_y i) (hℓy : ∀ i, ℓ_y i < M)
    (hbox : ∀ i, InDyadicBox (ℓ_d i) (ℓ_m i) (ℓ_y i) (d i) (h i) (m i) (y i)) :
    ‖(∏ i : Fin r, W_quad (ℓ_d i) (ℓ_m i) (ℓ_y i) M P₁' (d i) (h i) (m i) (y i)) -
      (∏ i : Fin r, W_exact (d i) (h i) (m i) (y i))‖ ≤ (2 : ℝ) ^ (-(P₁ : ℤ)) := by
  have heach : ∀ i : Fin r,
      ‖W_quad (ℓ_d i) (ℓ_m i) (ℓ_y i) M P₁' (d i) (h i) (m i) (y i) -
        W_exact (d i) (h i) (m i) (y i)‖ ≤ (2 : ℝ) ^ (-(P₁' : ℤ)) := fun i =>
    rotatedQuadrature_error hTW hP16 (hℓd i) (hℓm i) (le_trans (le_of_lt (hℓm i)) hPM)
      (hℓy2 i) (hℓy i) (hbox i)
  have hE_bd : ∀ i : Fin r, ‖W_exact (d i) (h i) (m i) (y i)‖ ≤ (M : ℝ) + 1 := fun i => by
    have h1 := W_exact_norm_le (hℓy2 i) (hbox i)
    have hlt : (ℓ_m i : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_of_lt (hℓm i)
    linarith
  have hA_bd : ∀ i : Fin r,
      ‖W_quad (ℓ_d i) (ℓ_m i) (ℓ_y i) M P₁' (d i) (h i) (m i) (y i)‖ ≤ (M : ℝ) + 1 := fun i => by
    have h1 := W_exact_norm_le (hℓy2 i) (hbox i)
    have hlt : (ℓ_m i : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hℓm i
    have h2 : (2 : ℝ) ^ (-(P₁' : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    have := norm_sub_norm_le (W_quad (ℓ_d i) (ℓ_m i) (ℓ_y i) M P₁' (d i) (h i) (m i) (y i))
      (W_exact (d i) (h i) (m i) (y i))
    linarith [heach i]
  have hprod := norm_prod_sub_prod_le (C := (M : ℝ) + 1) (ε := (2 : ℝ) ^ (-(P₁' : ℤ)))
    (by positivity) (by positivity) hA_bd hE_bd heach
  refine le_trans hprod ?_
  have hr_le : (r : ℝ) ≤ (2 : ℝ) ^ (r * M) := by
    have h1 : r < 2 ^ r := Nat.lt_two_pow_self
    have h2 : 2 ^ r ≤ 2 ^ (r * M) := Nat.pow_le_pow_right (by decide) (by nlinarith)
    exact_mod_cast le_trans (le_of_lt h1) h2
  have hM1 : (M : ℝ) + 1 ≤ (2 : ℝ) ^ M := by
    have h1 : M + 1 ≤ 2 ^ M := by
      have : M < 2 ^ M := Nat.lt_two_pow_self
      omega
    exact_mod_cast h1
  have hpowC : ((M : ℝ) + 1) ^ (r - 1) ≤ (2 : ℝ) ^ (r * M) := by
    calc ((M : ℝ) + 1) ^ (r - 1)
        ≤ ((2 : ℝ) ^ M) ^ (r - 1) := pow_le_pow_left₀ (by positivity) hM1 _
      _ = (2 : ℝ) ^ (M * (r - 1)) := by rw [← pow_mul]
      _ ≤ (2 : ℝ) ^ (r * M) := pow_le_pow_right₀ (by norm_num) (by
          rw [mul_comm M (r - 1)]; exact Nat.mul_le_mul_right M (Nat.sub_le r 1))
  calc (r : ℝ) * ((M : ℝ) + 1) ^ (r - 1) * (2 : ℝ) ^ (-(P₁' : ℤ))
      ≤ (2 : ℝ) ^ (r * M) * (2 : ℝ) ^ (r * M) * (2 : ℝ) ^ (-(P₁' : ℤ)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hr_le hpowC (by positivity) (by positivity)) (by positivity)
    _ = (2 : ℝ) ^ ((2 * r * M : ℕ) - (P₁' : ℤ)) := by
        rw [← zpow_natCast (2 : ℝ) (r * M), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; push_cast; ring
    _ ≤ (2 : ℝ) ^ (-(P₁ : ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by omega)

end PrimeDirichletTM2.QuadratureMath
