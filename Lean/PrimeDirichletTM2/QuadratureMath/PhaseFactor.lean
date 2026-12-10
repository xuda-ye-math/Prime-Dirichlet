import PrimeDirichletTM2.QuadratureMath.RotatedQuadratureCore

/-!
# Common Cauchy Grid and Factor 1: Rotated Laplace–Cauchy Phase `e^{2πi h / d}`

Formalizes the common Cauchy grid (`cauchyL1`, `cauchyAngle`), strip/logarithm/geometric
helpers, and Factor 1 of Paper Lemma 5 (`W_phase_quad`, `phase_quad_error`,
`phase_partial_prod_le`, `phaseScalar_norm_le`), which also serves as the phase-only quadrature
for Remark 1 (`mertensSum`, `squarefreeCount`).
-/

namespace PrimeDirichletTM2.QuadratureMath

open Finset BigOperators PrimeDirichletTM2.Model

/-! ## Section 1: Common Cauchy Grid and Contour Helpers -/

/-- Monotonicity of finite products of non-negative reals. -/
theorem real_prod_le_prod {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    have ha0 : 0 ≤ f a := hf a (mem_cons_self a s)
    have hfa : f a ≤ g a := hfg a (mem_cons_self a s)
    have hga : 0 ≤ g a := le_trans ha0 hfa
    have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (mem_cons_of_mem hi)
    have hih := ih (fun i hi => hf i (mem_cons_of_mem hi)) (fun i hi => hfg i (mem_cons_of_mem hi))
    exact mul_le_mul hfa hih hs0 hga

/-- Common Cauchy node count `L₁(P₁) := 24 P₁` (`= Θ(P₁)`). -/
def cauchyL1 (P : ℕ) : ℕ := 24 * P

/-- Equispaced Cauchy angle `θ_n := 2 π n / L₁(P₁)`. -/
noncomputable def cauchyAngle (P n : ℕ) : ℝ :=
  2 * Real.pi * (n : ℝ) / (cauchyL1 P : ℝ)

theorem cauchyL1_pos {P : ℕ} (hP : 16 ≤ P) : 1 ≤ cauchyL1 P := by
  unfold cauchyL1; omega

/-- Strip error conversion: whenever `a ≥ 3 / 23` and `P ≥ 16`,
`2 B / (exp(a * L₁(P)) - 1) ≤ 4 B · 2^(-4 P)`. -/
theorem cauchy_strip_err_le {a B : ℝ} {P : ℕ} (ha : 3 / 23 ≤ a) (hB : 0 ≤ B) (hP : 16 ≤ P) :
    2 * B / (Real.exp (a * (cauchyL1 P : ℝ)) - 1) ≤ 4 * B * (2 : ℝ) ^ (-(4 * (P : ℤ))) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have harg : 3 * (P : ℝ) ≤ a * (cauchyL1 P : ℝ) := by
    unfold cauchyL1; push_cast
    have h1 : (3 / 23 : ℝ) * (24 * (P : ℝ)) ≤ a * (24 * (P : ℝ)) :=
      mul_le_mul_of_nonneg_right ha (by positivity)
    linarith
  have hexp_ge : 2 ≤ Real.exp (3 * (P : ℝ)) := by
    have h16 : (16 : ℝ) ≤ (Real.exp 3) ^ P := by
      calc (16 : ℝ) ≤ (16 : ℝ) ^ P := le_self_pow₀ (by norm_num) (by omega)
        _ ≤ (Real.exp 3) ^ P := pow_le_pow_left₀ (by norm_num) (le_of_lt exp_three_gt_sixteen) P
    rw [← Real.exp_nat_mul, mul_comm (P : ℝ) 3] at h16
    linarith
  have hden : Real.exp (3 * (P : ℝ)) / 2 ≤ Real.exp (a * (cauchyL1 P : ℝ)) - 1 := by
    have hmono : Real.exp (3 * (P : ℝ)) ≤ Real.exp (a * (cauchyL1 P : ℝ)) :=
      Real.exp_le_exp.mpr harg
    linarith
  have hpos_half : 0 < Real.exp (3 * (P : ℝ)) / 2 := by positivity
  calc 2 * B / (Real.exp (a * (cauchyL1 P : ℝ)) - 1)
      ≤ 2 * B / (Real.exp (3 * (P : ℝ)) / 2) :=
        div_le_div_of_nonneg_left (by linarith) hpos_half hden
    _ = 4 * B * Real.exp (-(3 * (P : ℝ))) := by
        rw [Real.exp_neg]; field_simp [ne_of_gt (Real.exp_pos (3 * (P : ℝ)))]; ring
    _ ≤ 4 * B * (2 : ℝ) ^ (-(4 * (P : ℤ))) :=
        mul_le_mul_of_nonneg_left (exp_neg_three_mul_le P) (by linarith)

/-- Bounds on `‖exp(I * z)‖ = exp(-z.im)` on the strip `|z.im| ≤ log r`. -/
theorem norm_exp_I_mul_bounds {z : ℂ} {r : ℝ} (hr : 1 < r) (hz : |z.im| ≤ Real.log r) :
    r⁻¹ ≤ ‖Complex.exp (Complex.I * z)‖ ∧ ‖Complex.exp (Complex.I * z)‖ ≤ r := by
  have hr_pos : 0 < r := by linarith
  have hnorm : ‖Complex.exp (Complex.I * z)‖ = Real.exp (-z.im) := by
    rw [Complex.norm_exp]; simp
  rw [hnorm]
  have habs := abs_le.mp hz
  constructor
  · rw [← Real.exp_log hr_pos, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  · rw [← Real.exp_log hr_pos]
    exact Real.exp_le_exp.mpr (by linarith)

/-- Norm bound `‖Complex.log z‖ ≤ 6` whenever `1/4 ≤ z.re` and `‖z‖ ≤ 11/4`. -/
theorem norm_complex_log_le_six {z : ℂ} (hre : (1 / 4 : ℝ) ≤ z.re) (hnorm : ‖z‖ ≤ 11 / 4) :
    ‖Complex.log z‖ ≤ 6 := by
  have hz_ge : (1 / 4 : ℝ) ≤ ‖z‖ := le_trans hre (Complex.re_le_norm z)
  have hlog4_le : Real.log 4 ≤ 2 := by
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; linarith
  have habs_log : |Real.log ‖z‖| ≤ 2 := by
    rw [abs_le]
    constructor
    · have h1 : Real.log (1 / 4 : ℝ) ≤ Real.log ‖z‖ := Real.log_le_log (by norm_num) hz_ge
      rw [one_div, Real.log_inv] at h1; linarith
    · have h2 : Real.log ‖z‖ ≤ Real.log 4 := Real.log_le_log (by linarith) (by linarith)
      linarith
  have harg : |Complex.arg z| ≤ 4 := le_trans (Complex.abs_arg_le_pi z) (le_of_lt Real.pi_lt_four)
  have h1 := Complex.norm_le_abs_re_add_abs_im (Complex.log z)
  rw [Complex.log_re, Complex.log_im] at h1
  linarith

/-- Geometric partial sum `∑_{j < K} 2^(j - ℓ) ≤ 2` when `K ≤ ℓ + 1`. -/
theorem sum_two_zpow_le_two (K ℓ : ℕ) (hK : K ≤ ℓ + 1) :
    ∑ j ∈ Finset.range K, (2 : ℝ) ^ ((j : ℤ) - (ℓ : ℤ)) ≤ 2 := by
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have hrew : ∑ j ∈ Finset.range K, (2 : ℝ) ^ ((j : ℤ) - (ℓ : ℤ)) =
      (2 : ℝ) ^ (-(ℓ : ℤ)) * ∑ j ∈ Finset.range K, (2 : ℝ) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← zpow_natCast (2 : ℝ) j, ← zpow_add₀ h2ne]
    congr 1; ring
  rw [hrew, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
  have hsub : ((2 : ℝ) ^ K - 1) / (2 - 1) = (2 : ℝ) ^ K - 1 := by norm_num
  rw [hsub]
  have hle : (2 : ℝ) ^ K - 1 ≤ (2 : ℝ) ^ (ℓ + 1) := by
    have hpow : (2 : ℝ) ^ K ≤ (2 : ℝ) ^ (ℓ + 1) := pow_le_pow_right₀ (by norm_num) hK
    linarith
  calc (2 : ℝ) ^ (-(ℓ : ℤ)) * ((2 : ℝ) ^ K - 1)
      ≤ (2 : ℝ) ^ (-(ℓ : ℤ)) * (2 : ℝ) ^ (ℓ + 1) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 2 := by
        rw [← zpow_natCast (2 : ℝ) (ℓ + 1), ← zpow_add₀ h2ne]
        push_cast; simp

theorem sum_two_zpow_le_one (ℓ : ℕ) :
    ∑ j ∈ Finset.range ℓ, (2 : ℝ) ^ ((j : ℤ) - (ℓ : ℤ)) ≤ 1 := by
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have hrew : ∑ j ∈ Finset.range ℓ, (2 : ℝ) ^ ((j : ℤ) - (ℓ : ℤ)) =
      (2 : ℝ) ^ (-(ℓ : ℤ)) * ∑ j ∈ Finset.range ℓ, (2 : ℝ) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← zpow_natCast (2 : ℝ) j, ← zpow_add₀ h2ne]
    congr 1; ring
  rw [hrew, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
  have hsub : ((2 : ℝ) ^ ℓ - 1) / (2 - 1) = (2 : ℝ) ^ ℓ - 1 := by norm_num
  rw [hsub]
  calc (2 : ℝ) ^ (-(ℓ : ℤ)) * ((2 : ℝ) ^ ℓ - 1)
      ≤ (2 : ℝ) ^ (-(ℓ : ℤ)) * (2 : ℝ) ^ ℓ :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 1 := by
        rw [← zpow_natCast (2 : ℝ) ℓ, ← zpow_add₀ h2ne]
        simp

/-! ## Section 2: Factor 1 — Phase `e^{2πi h / d}` (Also Remark 1 Phase-Only Quadrature) -/

/-- Exact phase weight `e^{2πi h / d}`. -/
noncomputable def W_phase_exact (d h : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) / (d : ℂ))

/-- Quadrature index tuple for Factor 1: `(n₁, kOpt, ν₁)`. -/
abbrev PhaseTuple (ℓ_d P₁ : ℕ) :=
  Fin (cauchyL1 P₁) × Option (Fin (ℓ_d + 1)) × Fin (laplaceL0 P₁)

/-- Signed coefficient `c_k` in the `d̃` bitwise expansion (Paper Eq. (5.9)). -/
noncomputable def dExpandCoeff (ℓ_d : ℕ) : Option (Fin (ℓ_d + 1)) → ℂ
  | none => 1 - (2 : ℂ) ^ (-(ℓ_d + 1 : ℤ))
  | some k => -((2 : ℂ) ^ ((k.val : ℤ) - (ℓ_d + 1 : ℤ)))

theorem norm_dExpandCoeff_le_one (ℓ_d : ℕ) (kOpt : Option (Fin (ℓ_d + 1))) :
    ‖dExpandCoeff ℓ_d kOpt‖ ≤ 1 := by
  cases kOpt with
  | none =>
    simp only [dExpandCoeff]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(ℓ_d + 1 : ℤ)) := by positivity
    have hle : (2 : ℝ) ^ (-(ℓ_d + 1 : ℤ)) ≤ 1 :=
      zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    have hcast : (1 : ℂ) - (2 : ℂ) ^ (-(ℓ_d + 1 : ℤ)) = ((1 - (2 : ℝ) ^ (-(ℓ_d + 1 : ℤ)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  | some k =>
    simp only [dExpandCoeff, norm_neg]
    have hcast : (2 : ℂ) ^ ((k.val : ℤ) - (ℓ_d + 1 : ℤ)) =
        (((2 : ℝ) ^ ((k.val : ℤ) - (ℓ_d + 1 : ℤ)) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)

/-- Outer scalar for Factor 1. -/
noncomputable def phaseScalar (ℓ_d P₁ : ℕ) (σ : PhaseTuple ℓ_d P₁) : ℂ :=
  let θ : ℂ := (cauchyAngle P₁ σ.1.val : ℂ)
  let z₁ : ℂ := (1 / 2 : ℂ) + Complex.exp (Complex.I * θ)
  (1 / (cauchyL1 P₁ : ℂ)) * Complex.exp (2 * Real.pi * Complex.I * z₁) *
    dExpandCoeff ℓ_d σ.2.1 * (laplaceEta P₁ : ℂ) * (laplaceNode P₁ σ.2.2.val : ℂ)

/-- Bitwise factor `α^{(d)}_{σ, j}` for `d` (negated at `j = k` in sub-term `some k`). -/
noncomputable def phaseFactorD (ℓ_d P₁ : ℕ) (σ : PhaseTuple ℓ_d P₁) (j : ℕ) : ℂ :=
  if j ≤ ℓ_d then
    let θ : ℂ := (cauchyAngle P₁ σ.1.val : ℂ)
    let z₁ : ℂ := (1 / 2 : ℂ) + Complex.exp (Complex.I * θ)
    let base := Complex.exp (-(laplaceNode P₁ σ.2.2.val : ℂ) *
      Complex.exp (-Complex.I * θ) * z₁ * (2 : ℂ) ^ ((j : ℤ) - (ℓ_d : ℤ)))
    match σ.2.1 with
    | some k => if k.val = j then -base else base
    | none => base
  else 1

/-- Bitwise factor `α^{(h)}_{σ, j}` for `h`. -/
noncomputable def phaseFactorH (ℓ_d P₁ : ℕ) (σ : PhaseTuple ℓ_d P₁) (j : ℕ) : ℂ :=
  if j ≤ ℓ_d then
    let θ : ℂ := (cauchyAngle P₁ σ.1.val : ℂ)
    Complex.exp ((laplaceNode P₁ σ.2.2.val : ℂ) *
      Complex.exp (-Complex.I * θ) * (2 : ℂ) ^ ((j : ℤ) - (ℓ_d : ℤ)))
  else 1

/-- Bit-separable quadrature approximation for `W_phase_exact d h`. -/
noncomputable def W_phase_quad (ℓ_d M P₁ d h : ℕ) : ℂ :=
  ∑ σ : PhaseTuple ℓ_d P₁,
    phaseScalar ℓ_d P₁ σ *
      ∏ j ∈ Finset.range M,
        (if d.testBit j then phaseFactorD ℓ_d P₁ σ j else 1) *
        (if h.testBit j then phaseFactorH ℓ_d P₁ σ j else 1)

theorem phaseScalar_norm_le {ℓ_d P₁ : ℕ} (hP : 16 ≤ P₁) (σ : PhaseTuple ℓ_d P₁) :
    ‖phaseScalar ℓ_d P₁ σ‖ ≤ 6 * Real.exp (2 * Real.pi) := by
  unfold phaseScalar
  set θ : ℝ := cauchyAngle P₁ σ.1.val
  have hexp : ‖Complex.exp (2 * Real.pi * Complex.I * ((1 / 2 : ℂ) + Complex.exp (Complex.I * (θ : ℂ))))‖ ≤
      Real.exp (2 * Real.pi) := by
    rw [Complex.norm_exp]
    have hre : (2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℂ) + Complex.exp (Complex.I * (θ : ℂ)))).re =
        -(2 * Real.pi * Real.sin θ) := by
      have h1 : Complex.exp (Complex.I * (θ : ℂ)) = Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I := by
        rw [mul_comm, Complex.exp_mul_I]
      rw [h1]
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im]
    rw [hre]
    exact Real.exp_le_exp.mpr (by nlinarith [Real.neg_one_le_sin θ, Real.pi_pos])
  have hηt : laplaceEta P₁ * laplaceNode P₁ σ.2.2.val ≤ 6 := by
    have hη := (laplaceEta_bounds hP).2
    have ht := le_of_lt (laplaceNode_lt hP σ.2.2.isLt)
    have hP_pos : (0 : ℝ) < (P₁ : ℝ) := by exact_mod_cast (by omega : 0 < P₁)
    calc laplaceEta P₁ * laplaceNode P₁ σ.2.2.val
        ≤ (1 / (P₁ : ℝ)) * (6 * (P₁ : ℝ)) :=
          mul_le_mul hη ht (le_of_lt (laplaceNode_pos _ _)) (by positivity)
      _ = 6 := by field_simp [ne_of_gt hP_pos]
  have hL1 : ‖(1 / (cauchyL1 P₁ : ℂ))‖ ≤ 1 := by
    rw [norm_div, norm_one, Complex.norm_natCast]
    exact div_le_one_of_le₀ (by exact_mod_cast cauchyL1_pos hP) (by positivity)
  rw [norm_mul, norm_mul, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (le_of_lt (laplaceEta_pos hP)),
    Complex.norm_real, Real.norm_of_nonneg (le_of_lt (laplaceNode_pos _ _))]
  have hc := norm_dExpandCoeff_le_one ℓ_d σ.2.1
  have h1 : ‖(1 / (cauchyL1 P₁ : ℂ))‖ *
      ‖Complex.exp (2 * Real.pi * Complex.I * ((1 / 2 : ℂ) + Complex.exp (Complex.I * (θ : ℂ))))‖ ≤
      1 * Real.exp (2 * Real.pi) :=
    mul_le_mul hL1 hexp (norm_nonneg _) zero_le_one
  have h2 : ‖(1 / (cauchyL1 P₁ : ℂ))‖ *
      ‖Complex.exp (2 * Real.pi * Complex.I * ((1 / 2 : ℂ) + Complex.exp (Complex.I * (θ : ℂ))))‖ *
      ‖dExpandCoeff ℓ_d σ.2.1‖ ≤ 1 * Real.exp (2 * Real.pi) * 1 :=
    mul_le_mul h1 hc (norm_nonneg _) (by positivity)
  have h3 := mul_le_mul h2 hηt
    (mul_nonneg (le_of_lt (laplaceEta_pos hP)) (le_of_lt (laplaceNode_pos _ _))) (by positivity)
  linarith

/-- Partial-product bound for `(d, h)` (Paper Eq. (5.13)): `≤ exp(30 P₁)`. -/
theorem phase_partial_prod_le {ℓ_d M P₁ : ℕ} (hP : 16 ≤ P₁) (σ : PhaseTuple ℓ_d P₁) :
    ∏ j ∈ Finset.range M,
      max 1 ‖phaseFactorD ℓ_d P₁ σ j‖ * max 1 ‖phaseFactorH ℓ_d P₁ σ j‖ ≤
      Real.exp (30 * (P₁ : ℝ)) := by
  set t := laplaceNode P₁ σ.2.2.val
  have ht_pos : 0 < t := laplaceNode_pos _ _
  have ht_le : t ≤ 6 * (P₁ : ℝ) := le_of_lt (laplaceNode_lt hP σ.2.2.isLt)
  set θ : ℝ := cauchyAngle P₁ σ.1.val
  have hE : ‖Complex.exp (-Complex.I * (θ : ℂ))‖ = 1 := by rw [Complex.norm_exp]; simp
  have hz₁ : ‖(1 / 2 : ℂ) + Complex.exp (Complex.I * (θ : ℂ))‖ ≤ 3 / 2 := by
    calc ‖(1 / 2 : ℂ) + Complex.exp (Complex.I * (θ : ℂ))‖
        ≤ ‖(1 / 2 : ℂ)‖ + ‖Complex.exp (Complex.I * (θ : ℂ))‖ := norm_add_le _ _
      _ = 1 / 2 + 1 := by rw [Complex.norm_exp]; norm_num
      _ = 3 / 2 := by norm_num
  have hterm : ∀ j : ℕ,
      max 1 ‖phaseFactorD ℓ_d P₁ σ j‖ * max 1 ‖phaseFactorH ℓ_d P₁ σ j‖ ≤
      Real.exp (if j ≤ ℓ_d then t * (5 / 2 : ℝ) * (2 : ℝ) ^ ((j : ℤ) - (ℓ_d : ℤ)) else 0) := by
    intro j
    by_cases hj : j ≤ ℓ_d
    · simp only [hj, ite_true]
      have hD : ‖phaseFactorD ℓ_d P₁ σ j‖ ≤
          Real.exp (t * (3 / 2 : ℝ) * (2 : ℝ) ^ ((j : ℤ) - (ℓ_d : ℤ))) := by
        unfold phaseFactorD
        simp only [hj, ite_true]
        have hnorm_eq :
            ‖match σ.2.1 with
              | some k => if k.val = j then
                  -Complex.exp (-(t : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) *
                    ((1 / 2 : ℂ) + Complex.exp (Complex.I * (θ : ℂ))) * (2 : ℂ) ^ ((j : ℤ) - (ℓ_d : ℤ)))
                else Complex.exp (-(t : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) *
                    ((1 / 2 : ℂ) + Complex.exp (Complex.I * (θ : ℂ))) * (2 : ℂ) ^ ((j : ℤ) - (ℓ_d : ℤ)))
              | none => Complex.exp (-(t : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) *
                    ((1 / 2 : ℂ) + Complex.exp (Complex.I * (θ : ℂ))) * (2 : ℂ) ^ ((j : ℤ) - (ℓ_d : ℤ)))‖ =
            ‖Complex.exp (-(t : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) *
              ((1 / 2 : ℂ) + Complex.exp (Complex.I * (θ : ℂ))) * (2 : ℂ) ^ ((j : ℤ) - (ℓ_d : ℤ)))‖ := by
          cases σ.2.1 with
          | none => rfl
          | some k => by_cases hk : k.val = j <;> simp [hk]
        rw [hnorm_eq, Complex.norm_exp]
        refine Real.exp_le_exp.mpr ?_
        have hre_le := Complex.re_le_norm (-(t : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) *
          ((1 / 2 : ℂ) + Complex.exp (Complex.I * (θ : ℂ))) * (2 : ℂ) ^ ((j : ℤ) - (ℓ_d : ℤ)))
        rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt ht_pos), hE, mul_one,
          show ‖(2 : ℂ) ^ ((j : ℤ) - (ℓ_d : ℤ))‖ = (2 : ℝ) ^ ((j : ℤ) - (ℓ_d : ℤ)) by
            rw [norm_zpow, Complex.norm_ofNat]] at hre_le
        calc _ ≤ t * ‖(1 / 2 : ℂ) + Complex.exp (Complex.I * (θ : ℂ))‖ *
                (2 : ℝ) ^ ((j : ℤ) - (ℓ_d : ℤ)) := hre_le
          _ ≤ t * (3 / 2 : ℝ) * (2 : ℝ) ^ ((j : ℤ) - (ℓ_d : ℤ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz₁ (le_of_lt ht_pos)) (by positivity)
      have hH : ‖phaseFactorH ℓ_d P₁ σ j‖ ≤ Real.exp (t * (2 : ℝ) ^ ((j : ℤ) - (ℓ_d : ℤ))) := by
        unfold phaseFactorH
        simp only [hj, ite_true, Complex.norm_exp]
        refine Real.exp_le_exp.mpr ?_
        have hre_le := Complex.re_le_norm ((t : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) *
          (2 : ℂ) ^ ((j : ℤ) - (ℓ_d : ℤ)))
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht_pos), hE, mul_one,
          show ‖(2 : ℂ) ^ ((j : ℤ) - (ℓ_d : ℤ))‖ = (2 : ℝ) ^ ((j : ℤ) - (ℓ_d : ℤ)) by
            rw [norm_zpow, Complex.norm_ofNat]] at hre_le
        exact hre_le
      calc max 1 ‖phaseFactorD ℓ_d P₁ σ j‖ * max 1 ‖phaseFactorH ℓ_d P₁ σ j‖
          ≤ Real.exp (t * (3 / 2 : ℝ) * (2 : ℝ) ^ ((j : ℤ) - (ℓ_d : ℤ))) *
            Real.exp (t * (2 : ℝ) ^ ((j : ℤ) - (ℓ_d : ℤ))) :=
            mul_le_mul (max_le (Real.one_le_exp (by positivity)) hD)
              (max_le (Real.one_le_exp (by positivity)) hH)
              (le_trans zero_le_one (le_max_left _ _)) (by positivity)
        _ = Real.exp (t * (5 / 2 : ℝ) * (2 : ℝ) ^ ((j : ℤ) - (ℓ_d : ℤ))) := by
            rw [← Real.exp_add]; congr 1; ring
    · unfold phaseFactorD phaseFactorH; simp [hj]
  have hprod_le :
      ∏ j ∈ Finset.range M, max 1 ‖phaseFactorD ℓ_d P₁ σ j‖ * max 1 ‖phaseFactorH ℓ_d P₁ σ j‖ ≤
      Real.exp (∑ j ∈ Finset.range M,
        if j ≤ ℓ_d then t * (5 / 2 : ℝ) * (2 : ℝ) ^ ((j : ℤ) - (ℓ_d : ℤ)) else 0) := by
    rw [Real.exp_sum]
    exact real_prod_le_prod (fun j _ => by positivity) (fun j _ => hterm j)
  refine le_trans hprod_le (Real.exp_le_exp.mpr ?_)
  have hsub_sum :
      ∑ j ∈ Finset.range M, (if j ≤ ℓ_d then t * (5 / 2 : ℝ) * (2 : ℝ) ^ ((j : ℤ) - (ℓ_d : ℤ)) else 0) ≤
      ∑ j ∈ Finset.range (ℓ_d + 1), t * (5 / 2 : ℝ) * (2 : ℝ) ^ ((j : ℤ) - (ℓ_d : ℤ)) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro j hj; simp only [mem_filter, mem_range] at hj ⊢; omega
  calc _ ≤ ∑ j ∈ Finset.range (ℓ_d + 1), t * (5 / 2 : ℝ) * (2 : ℝ) ^ ((j : ℤ) - (ℓ_d : ℤ)) := hsub_sum
    _ = t * (5 / 2 : ℝ) * ∑ j ∈ Finset.range (ℓ_d + 1), (2 : ℝ) ^ ((j : ℤ) - (ℓ_d : ℤ)) := by
        rw [← Finset.mul_sum]
    _ ≤ (6 * (P₁ : ℝ)) * (5 / 2 : ℝ) * 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_right ht_le (by norm_num))
          (sum_two_zpow_le_two (ℓ_d + 1) ℓ_d le_rfl) (Finset.sum_nonneg fun _ _ => by positivity)
          (by positivity)
    _ = 30 * (P₁ : ℝ) := by ring

/-- Single-tuple bitwise product evaluation for Factor 1. -/
private theorem phase_prod_eval {ℓ_d M P₁ d h : ℕ}
    (hℓM : ℓ_d < M) (hd : d < 2 ^ (ℓ_d + 1)) (hh : h < d) (σ : PhaseTuple ℓ_d P₁) :
    ∏ j ∈ Finset.range M,
      (if d.testBit j then phaseFactorD ℓ_d P₁ σ j else 1) *
      (if h.testBit j then phaseFactorH ℓ_d P₁ σ j else 1) =
    (match σ.2.1 with | none => 1 | some k => if d.testBit k.val then (-1 : ℂ) else 1) *
    Complex.exp (-(laplaceNode P₁ σ.2.2.val : ℂ) *
      (Complex.exp (-Complex.I * (cauchyAngle P₁ σ.1.val : ℂ)) *
        (((1 / 2 : ℂ) + Complex.exp (Complex.I * (cauchyAngle P₁ σ.1.val : ℂ))) *
          ((d : ℂ) / (2 : ℂ) ^ ℓ_d) - (h : ℂ) / (2 : ℂ) ^ ℓ_d))) := by
  have hbits : ∀ x : ℕ, x < 2 ^ (ℓ_d + 1) → (x : ℂ) / (2 : ℂ) ^ ℓ_d =
      ∑ j ∈ Finset.range (ℓ_d + 1), if x.testBit j then (2 : ℂ) ^ ((j : ℤ) - (ℓ_d : ℤ)) else 0 := by
    intro x hx
    have h1 := congrArg (Nat.cast (R := ℂ)) (nat_eq_sum_testBit x (ℓ_d + 1) hx)
    rw [Nat.cast_sum] at h1; rw [h1, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast (2 : ℂ) j, ← zpow_natCast (2 : ℂ) ℓ_d,
        ← zpow_sub₀ (by norm_num : (2 : ℂ) ≠ 0)]
    · simp
  set θ : ℂ := (cauchyAngle P₁ σ.1.val : ℂ)
  set z₁ : ℂ := (1 / 2 : ℂ) + Complex.exp (Complex.I * θ)
  set t : ℂ := (laplaceNode P₁ σ.2.2.val : ℂ)
  have hsplit : Finset.range M = Finset.range (ℓ_d + 1) ∪ Finset.Ico (ℓ_d + 1) M := by
    ext j; simp only [mem_range, mem_union, mem_Ico]; omega
  have hdisj : Disjoint (Finset.range (ℓ_d + 1)) (Finset.Ico (ℓ_d + 1) M) := by
    rw [Finset.disjoint_left]; intro j h1 h2; simp only [mem_range, mem_Ico] at h1 h2; omega
  have htail1 : ∏ j ∈ Finset.Ico (ℓ_d + 1) M,
      (if d.testBit j then phaseFactorD ℓ_d P₁ σ j else 1) *
      (if h.testBit j then phaseFactorH ℓ_d P₁ σ j else 1) = 1 := by
    refine Finset.prod_eq_one fun j hj => ?_
    have hgt : ¬ j ≤ ℓ_d := by simp only [mem_Ico] at hj; omega
    unfold phaseFactorD phaseFactorH; simp [hgt]
  rw [hsplit, Finset.prod_union hdisj, htail1, mul_one, Finset.prod_mul_distrib]
  have hHprod : ∏ j ∈ Finset.range (ℓ_d + 1), (if h.testBit j then phaseFactorH ℓ_d P₁ σ j else 1) =
      Complex.exp (t * Complex.exp (-Complex.I * θ) * ((h : ℂ) / (2 : ℂ) ^ ℓ_d)) := by
    rw [hbits h (lt_trans hh hd), Finset.mul_sum]
    have h1 : ∑ j ∈ Finset.range (ℓ_d + 1),
        t * Complex.exp (-Complex.I * θ) * (if h.testBit j then (2 : ℂ) ^ ((j : ℤ) - (ℓ_d : ℤ)) else 0) =
        ∑ j ∈ Finset.range (ℓ_d + 1),
          if h.testBit j then t * Complex.exp (-Complex.I * θ) * (2 : ℂ) ^ ((j : ℤ) - (ℓ_d : ℤ)) else 0 :=
      Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    rw [h1, exp_sum_bits]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hjle : j ≤ ℓ_d := Nat.lt_succ_iff.mp (mem_range.mp hj)
    unfold phaseFactorH; simp [hjle, t, θ]
  have hDprod : ∏ j ∈ Finset.range (ℓ_d + 1), (if d.testBit j then phaseFactorD ℓ_d P₁ σ j else 1) =
      (match σ.2.1 with | none => 1 | some k => if d.testBit k.val then (-1 : ℂ) else 1) *
      Complex.exp (-t * Complex.exp (-Complex.I * θ) * z₁ * ((d : ℂ) / (2 : ℂ) ^ ℓ_d)) := by
    have hexpD : Complex.exp (-t * Complex.exp (-Complex.I * θ) * z₁ * ((d : ℂ) / (2 : ℂ) ^ ℓ_d)) =
        ∏ j ∈ Finset.range (ℓ_d + 1),
          if d.testBit j then Complex.exp (-t * Complex.exp (-Complex.I * θ) * z₁ * (2 : ℂ) ^ ((j : ℤ) - (ℓ_d : ℤ))) else 1 := by
      rw [hbits d hd, Finset.mul_sum]
      have h1 : ∑ j ∈ Finset.range (ℓ_d + 1),
          -t * Complex.exp (-Complex.I * θ) * z₁ * (if d.testBit j then (2 : ℂ) ^ ((j : ℤ) - (ℓ_d : ℤ)) else 0) =
          ∑ j ∈ Finset.range (ℓ_d + 1),
            if d.testBit j then -t * Complex.exp (-Complex.I * θ) * z₁ * (2 : ℂ) ^ ((j : ℤ) - (ℓ_d : ℤ)) else 0 :=
        Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
      rw [h1, exp_sum_bits]
    rw [hexpD]
    cases hkOpt : σ.2.1 with
    | none =>
      rw [one_mul]; refine Finset.prod_congr rfl fun j hj => ?_
      have hjle : j ≤ ℓ_d := Nat.lt_succ_iff.mp (mem_range.mp hj)
      unfold phaseFactorD; simp [hjle, hkOpt, t, θ, z₁]
    | some k =>
      have hkmem : k.val ∈ Finset.range (ℓ_d + 1) := mem_range.mpr k.isLt
      rw [← Finset.mul_prod_erase _ _ hkmem, ← Finset.mul_prod_erase _ _ hkmem]
      have hrest :
          ∏ j ∈ (Finset.range (ℓ_d + 1)).erase k.val, (if d.testBit j then phaseFactorD ℓ_d P₁ σ j else 1) =
          ∏ j ∈ (Finset.range (ℓ_d + 1)).erase k.val,
            if d.testBit j then Complex.exp (-t * Complex.exp (-Complex.I * θ) * z₁ * (2 : ℂ) ^ ((j : ℤ) - (ℓ_d : ℤ))) else 1 := by
        refine Finset.prod_congr rfl fun j hj => ?_
        have hne : k.val ≠ j := (mem_erase.mp hj).1.symm
        have hjle : j ≤ ℓ_d := Nat.lt_succ_iff.mp (mem_range.mp (mem_erase.mp hj).2)
        unfold phaseFactorD; simp [hjle, hkOpt, hne, t, θ, z₁]
      rw [hrest, ← mul_assoc]; congr 1
      have hkle : k.val ≤ ℓ_d := Nat.lt_succ_iff.mp k.isLt
      unfold phaseFactorD
      by_cases hbit : d.testBit k.val <;> simp [hkle, hkOpt, hbit, t, θ, z₁]
  rw [hDprod, hHprod, mul_assoc, ← Complex.exp_add]; congr 2; ring

/-- Algebraic identity equating the bitwise sum `W_phase_quad` with the double Cauchy–Laplace sum. -/
private theorem W_phase_quad_eq_double_sum {ℓ_d M P₁ d h : ℕ}
    (hℓM : ℓ_d < M) (hd : d < 2 ^ (ℓ_d + 1)) (hh : h < d) :
    W_phase_quad ℓ_d M P₁ d h =
      (1 / (cauchyL1 P₁ : ℂ)) * ∑ n₁ ∈ Finset.range (cauchyL1 P₁),
        let θ : ℂ := (cauchyAngle P₁ n₁ : ℂ)
        let z₁ : ℂ := (1 / 2 : ℂ) + Complex.exp (Complex.I * θ)
        let u₁ : ℂ := Complex.exp (-Complex.I * θ) * (z₁ * ((d : ℂ) / (2 : ℂ) ^ ℓ_d) - (h : ℂ) / (2 : ℂ) ^ ℓ_d)
        Complex.exp (2 * Real.pi * Complex.I * z₁) * ((d : ℂ) / (2 : ℂ) ^ ℓ_d) *
          ∑ ν₁ ∈ Finset.range (laplaceL0 P₁),
            (laplaceEta P₁ : ℂ) * (laplaceNode P₁ ν₁ : ℂ) * Complex.exp (-(laplaceNode P₁ ν₁ : ℂ) * u₁) := by
  unfold W_phase_quad
  simp_rw [phase_prod_eval hℓM hd hh]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun n₁ _ => ?_
  rw [Finset.sum_comm, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν₁ _ => ?_
  have hd_exp : ∑ kOpt : Option (Fin (ℓ_d + 1)),
      dExpandCoeff ℓ_d kOpt * (match kOpt with | none => 1 | some k => if d.testBit k.val then (-1 : ℂ) else 1) =
      (d : ℂ) / (2 : ℂ) ^ ℓ_d := by
    rw [Fintype.sum_option, d_tilde_bit_expansion hd]
    simp only [dExpandCoeff, mul_one, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
    congr 1; congr 1
    exact Fin.sum_univ_eq_sum_range
      (fun j => (2 : ℂ) ^ ((j : ℤ) + -((ℓ_d : ℤ) + 1)) * if d.testBit j then (-1 : ℂ) else 1) (ℓ_d + 1)
  calc ∑ kOpt : Option (Fin (ℓ_d + 1)),
        phaseScalar ℓ_d P₁ (n₁, kOpt, ν₁) *
          ((match kOpt with | none => 1 | some k => if d.testBit k.val then (-1 : ℂ) else 1) *
            Complex.exp (-(laplaceNode P₁ ν₁.val : ℂ) *
              (Complex.exp (-Complex.I * (cauchyAngle P₁ n₁.val : ℂ)) *
                (((1 / 2 : ℂ) + Complex.exp (Complex.I * (cauchyAngle P₁ n₁.val : ℂ))) *
                  ((d : ℂ) / (2 : ℂ) ^ ℓ_d) - (h : ℂ) / (2 : ℂ) ^ ℓ_d))))
      = (∑ kOpt : Option (Fin (ℓ_d + 1)),
          dExpandCoeff ℓ_d kOpt * (match kOpt with | none => 1 | some k => if d.testBit k.val then (-1 : ℂ) else 1)) *
        ((1 / (cauchyL1 P₁ : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((1 / 2 : ℂ) + Complex.exp (Complex.I * (cauchyAngle P₁ n₁.val : ℂ)))) *
          (laplaceEta P₁ : ℂ) * (laplaceNode P₁ ν₁.val : ℂ) *
          Complex.exp (-(laplaceNode P₁ ν₁.val : ℂ) *
            (Complex.exp (-Complex.I * (cauchyAngle P₁ n₁.val : ℂ)) *
              (((1 / 2 : ℂ) + Complex.exp (Complex.I * (cauchyAngle P₁ n₁.val : ℂ))) *
                ((d : ℂ) / (2 : ℂ) ^ ℓ_d) - (h : ℂ) / (2 : ℂ) ^ ℓ_d)))) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun kOpt _ => ?_; unfold phaseScalar; ring
    _ = _ := by rw [hd_exp]; ring

/-- Cauchy discretization error on `|z₁ - 1/2| = 1` for `e^{2πi h / d}`. -/
private theorem phase_cauchy_err (hTW : TrefethenWeidemanInterface)
    {P₁ d h : ℕ} (hP : 16 ≤ P₁) (hh1 : 1 ≤ h) (hh2 : h < d) :
    let F₁ : ℂ → ℂ := fun z => Complex.exp (2 * Real.pi * Complex.I * z)
    let w₁ : ℂ := (((h : ℝ) / (d : ℝ) : ℝ) : ℂ)
    ‖(1 / (cauchyL1 P₁ : ℂ)) * ∑ n₁ ∈ Finset.range (cauchyL1 P₁),
        F₁ ((1 / 2 : ℂ) + Complex.exp (Complex.I * (cauchyAngle P₁ n₁ : ℂ))) *
          Complex.exp (Complex.I * (cauchyAngle P₁ n₁ : ℂ)) /
          ((1 / 2 : ℂ) + Complex.exp (Complex.I * (cauchyAngle P₁ n₁ : ℂ)) - w₁) -
      W_phase_exact d h‖ ≤ (2 : ℝ) ^ 22 * (2 : ℝ) ^ (-(4 * (P₁ : ℤ))) := by
  intro F₁ w₁
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hr_bounds : 0 < (h : ℝ) / (d : ℝ) ∧ (h : ℝ) / (d : ℝ) < 1 :=
    ⟨div_pos (by exact_mod_cast hh1) hd_pos, (div_lt_one hd_pos).mpr (by exact_mod_cast hh2)⟩
  have hw₁_sub : w₁ - (1 / 2 : ℂ) = (((h : ℝ) / (d : ℝ) - 1 / 2 : ℝ) : ℂ) := by
    dsimp only [w₁]; push_cast; ring
  have hw₁_ball : w₁ ∈ Metric.ball (1 / 2 : ℂ) 1 := by
    rw [Metric.mem_ball, Complex.dist_eq, hw₁_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [hr_bounds.1, hr_bounds.2]
  have hF₁ : DiffContOnCl ℂ F₁ (Metric.ball (1 / 2 : ℂ) 1) :=
    (Complex.differentiable_exp.comp (differentiable_id.const_mul _)).diffContOnCl
  have hstrip_dist : ∀ z : ℂ, |z.im| ≤ Real.log (3 / 2) →
      (1 / 6 : ℝ) ≤ ‖(1 / 2 : ℂ) + Complex.exp (Complex.I * z) - w₁‖ := by
    intro z hz
    have hnb := norm_exp_I_mul_bounds (by norm_num : (1 : ℝ) < 3 / 2) hz
    have h12 : ‖w₁ - (1 / 2 : ℂ)‖ ≤ 1 / 2 := by
      rw [hw₁_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hr_bounds.1, hr_bounds.2]
    have hrew : (1 / 2 : ℂ) + Complex.exp (Complex.I * z) - w₁ =
        Complex.exp (Complex.I * z) - (w₁ - (1 / 2 : ℂ)) := by ring
    rw [hrew]; linarith [norm_sub_norm_le (Complex.exp (Complex.I * z)) (w₁ - (1 / 2 : ℂ)), hnb.1]
  have hdiff₁ : DifferentiableOn ℂ
      (fun z : ℂ => F₁ ((1 / 2 : ℂ) + Complex.exp (Complex.I * z)) * Complex.exp (Complex.I * z) /
        ((1 / 2 : ℂ) + Complex.exp (Complex.I * z) - w₁)) {z : ℂ | |z.im| < Real.log (3 / 2)} := by
    intro z hz
    have hne : (1 / 2 : ℂ) + Complex.exp (Complex.I * z) - w₁ ≠ 0 := by
      intro h0; have := hstrip_dist z (le_of_lt hz); rw [h0, norm_zero] at this; linarith
    have he : DifferentiableAt ℂ (fun ζ => Complex.exp (Complex.I * ζ)) z :=
      (differentiableAt_id.const_mul Complex.I).cexp
    have hnum : DifferentiableAt ℂ
        (fun ζ => F₁ ((1 / 2 : ℂ) + Complex.exp (Complex.I * ζ)) * Complex.exp (Complex.I * ζ)) z :=
      ((he.const_add (1 / 2 : ℂ)).const_mul _).cexp.mul he
    exact (hnum.div ((he.const_add (1 / 2 : ℂ)).sub_const w₁) hne).differentiableWithinAt
  have hbdd₁ : ∀ z : ℂ, |z.im| ≤ Real.log (3 / 2) →
      ‖F₁ ((1 / 2 : ℂ) + Complex.exp (Complex.I * z)) * Complex.exp (Complex.I * z) /
        ((1 / 2 : ℂ) + Complex.exp (Complex.I * z) - w₁)‖ ≤ 9 * Real.exp (3 * Real.pi) := by
    intro z hz
    have hnb := norm_exp_I_mul_bounds (by norm_num : (1 : ℝ) < 3 / 2) hz
    have hFnorm : ‖F₁ ((1 / 2 : ℂ) + Complex.exp (Complex.I * z))‖ ≤ Real.exp (3 * Real.pi) := by
      dsimp only [F₁]; rw [Complex.norm_exp]
      have hre : (2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℂ) + Complex.exp (Complex.I * z))).re =
          -(2 * Real.pi * (Complex.exp (Complex.I * z)).im) := by
        simp [mul_assoc, Complex.mul_re, Complex.mul_im]
      rw [hre]
      have him : |(Complex.exp (Complex.I * z)).im| ≤ 3 / 2 := le_trans (Complex.abs_im_le_norm _) hnb.2
      exact Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp him).1, Real.pi_pos])
    rw [norm_div, norm_mul]
    calc _ ≤ (Real.exp (3 * Real.pi) * (3 / 2)) / (1 / 6) :=
          div_le_div₀ (by positivity) (mul_le_mul hFnorm hnb.2 (norm_nonneg _) (le_of_lt (Real.exp_pos _)))
            (by norm_num) (hstrip_dist z hz)
      _ = 9 * Real.exp (3 * Real.pi) := by ring
  have h1 := cauchy_circle_trap hTW (Real.log_pos (by norm_num : (1 : ℝ) < 3 / 2))
    (by positivity) (cauchyL1_pos hP) hF₁ hw₁_ball hdiff₁ hbdd₁
  have hFw₁ : F₁ w₁ = W_phase_exact d h := by
    dsimp only [F₁, w₁, W_phase_exact]; congr 1; push_cast; ring
  rw [hFw₁] at h1
  have ha₁ : (3 / 23 : ℝ) ≤ Real.log (3 / 2) := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
    norm_num at this; linarith
  refine le_trans h1 (le_trans (cauchy_strip_err_le ha₁ (by positivity) hP) ?_)
  exact mul_le_mul_of_nonneg_right (by linarith [exp_three_pi_lt]) (by positivity)

/-- Per-node rotated Laplace discretization error for Factor 1. -/
private theorem phase_laplace_node_err (hTW : TrefethenWeidemanInterface)
    {ℓ_d P₁ d h : ℕ} (hP : 16 ≤ P₁) (hd1 : 2 ^ ℓ_d ≤ d) (hd2 : d < 2 ^ (ℓ_d + 1))
    (hh1 : 1 ≤ h) (hh2 : h < d) (n₁ : ℕ) :
    let θ : ℂ := (cauchyAngle P₁ n₁ : ℂ)
    let z₁ : ℂ := (1 / 2 : ℂ) + Complex.exp (Complex.I * θ)
    let u₁ : ℂ := Complex.exp (-Complex.I * θ) * (z₁ * ((d : ℂ) / (2 : ℂ) ^ ℓ_d) - (h : ℂ) / (2 : ℂ) ^ ℓ_d)
    ‖Complex.exp (2 * Real.pi * Complex.I * z₁) * ((d : ℂ) / (2 : ℂ) ^ ℓ_d) *
        (∑ ν₁ ∈ Finset.range (laplaceL0 P₁),
          (laplaceEta P₁ : ℂ) * (laplaceNode P₁ ν₁ : ℂ) * Complex.exp (-(laplaceNode P₁ ν₁ : ℂ) * u₁)) -
      Complex.exp (2 * Real.pi * Complex.I * z₁) * Complex.exp (Complex.I * θ) /
        (z₁ - (((h : ℝ) / (d : ℝ) : ℝ) : ℂ))‖ ≤
      (2 : ℝ) ^ 20 * (2 : ℝ) ^ (-(4 * (P₁ : ℤ))) := by
  intro θ z₁ u₁
  set θr : ℝ := cauchyAngle P₁ n₁
  set dT : ℝ := (d : ℝ) / (2 : ℝ) ^ ℓ_d
  set hT : ℝ := (h : ℝ) / (2 : ℝ) ^ ℓ_d
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hdT1 : 1 ≤ dT := by dsimp only [dT]; rw [one_le_div (by positivity)]; exact_mod_cast hd1
  have hdT2 : dT < 2 := by
    dsimp only [dT]; rw [div_lt_iff₀ (by positivity)]
    have : (d : ℝ) < (2 : ℝ) ^ (ℓ_d + 1) := by exact_mod_cast hd2
    linarith [pow_succ (2 : ℝ) ℓ_d]
  have hhd_eq : hT / dT = (h : ℝ) / (d : ℝ) := by
    dsimp only [dT, hT]; field_simp [ne_of_gt (pow_pos (by norm_num : (0 : ℝ) < 2) ℓ_d)]
  have hr_bounds : 0 < (h : ℝ) / (d : ℝ) ∧ (h : ℝ) / (d : ℝ) < 1 :=
    ⟨div_pos (by exact_mod_cast hh1) hd_pos, (div_lt_one hd_pos).mpr (by exact_mod_cast hh2)⟩
  set ζ : ℂ := Complex.exp (-Complex.I * θ) * ((1 / 2 - (h : ℝ) / (d : ℝ) : ℝ) : ℂ)
  have hζ : ‖ζ‖ ≤ 1 / 2 := by
    dsimp only [ζ]
    rw [norm_mul, Complex.norm_exp, show (-Complex.I * θ).re = 0 by simp [θ], Real.exp_zero, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hr_bounds.1, hr_bounds.2]
  have hdt : (dT : ℂ) = (d : ℂ) / (2 : ℂ) ^ ℓ_d := by dsimp only [dT]; push_cast; rfl
  have hht : (hT : ℂ) = (h : ℂ) / (2 : ℂ) ^ ℓ_d := by dsimp only [hT]; push_cast; rfl
  have hdt_ne : (dT : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hu_eq : u₁ = (dT : ℂ) * (1 + ζ) := by
    have hexp_inv : Complex.exp (-Complex.I * θ) * Complex.exp (Complex.I * θ) = 1 := by
      rw [← Complex.exp_add]; simp
    dsimp only [u₁, z₁, ζ]; rw [← hdt, ← hht, ← hhd_eq]; push_cast
    have h1 : Complex.exp (-Complex.I * θ) * (((1 / 2 : ℂ) + Complex.exp (Complex.I * θ)) * (dT : ℂ) - (hT : ℂ)) =
        (dT : ℂ) * (Complex.exp (-Complex.I * θ) * Complex.exp (Complex.I * θ)) +
        Complex.exp (-Complex.I * θ) * ((1 / 2 : ℂ) * (dT : ℂ) - (hT : ℂ)) := by ring
    rw [h1, hexp_inv, mul_one]; field_simp [hdt_ne]
  have hlap := rotated_laplace_approx hTW hP hdT1 hζ
  rw [← hu_eq] at hlap
  have hterm_eq : Complex.exp (2 * Real.pi * Complex.I * z₁) * Complex.exp (Complex.I * θ) /
      (z₁ - (((h : ℝ) / (d : ℝ) : ℝ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * z₁) * ((d : ℂ) / (2 : ℂ) ^ ℓ_d) * u₁⁻¹ := by
    have hz_ne : z₁ - (((h : ℝ) / (d : ℝ) : ℝ) : ℂ) ≠ 0 := by
      intro h0
      have h1 : ‖Complex.exp (Complex.I * θ)‖ = 1 := by rw [Complex.norm_exp]; simp [θ]
      have h2 : ‖(((h : ℝ) / (d : ℝ) - 1 / 2 : ℝ) : ℂ)‖ ≤ 1 / 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith [hr_bounds.1, hr_bounds.2]
      have h3 : z₁ - (((h : ℝ) / (d : ℝ) : ℝ) : ℂ) =
          Complex.exp (Complex.I * θ) - (((h : ℝ) / (d : ℝ) - 1 / 2 : ℝ) : ℂ) := by
        dsimp only [z₁]; push_cast; ring
      have := norm_sub_norm_le (Complex.exp (Complex.I * θ)) (((h : ℝ) / (d : ℝ) - 1 / 2 : ℝ) : ℂ)
      rw [← h3, h0, norm_zero, h1] at this; linarith
    have hinv_e : (Complex.exp (-Complex.I * θ))⁻¹ = Complex.exp (Complex.I * θ) := by
      rw [← Complex.exp_neg, neg_mul, neg_neg]
    dsimp only [u₁]; rw [← hdt, ← hht, mul_inv, hinv_e]
    have hnum_eq : z₁ * (dT : ℂ) - (hT : ℂ) = (dT : ℂ) * (z₁ - (((h : ℝ) / (d : ℝ) : ℝ) : ℂ)) := by
      rw [← hhd_eq]; push_cast; field_simp [hdt_ne]
    rw [hnum_eq, mul_inv]; field_simp [hdt_ne, hz_ne]
  rw [hterm_eq, ← mul_sub, norm_mul, norm_mul]
  have hexp_bd : ‖Complex.exp (2 * Real.pi * Complex.I * z₁)‖ ≤ Real.exp (2 * Real.pi) := by
    rw [Complex.norm_exp]
    have hre : (2 * (Real.pi : ℂ) * Complex.I * z₁).re = -(2 * Real.pi * Real.sin θr) := by
      dsimp only [z₁, θ]
      rw [show Complex.exp (Complex.I * (θr : ℂ)) = Complex.cos (θr : ℂ) + Complex.sin (θr : ℂ) * Complex.I by
        rw [mul_comm, Complex.exp_mul_I]]
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im]
    rw [hre]; exact Real.exp_le_exp.mpr (by nlinarith [Real.neg_one_le_sin θr, Real.pi_pos])
  have hd_bd : ‖(d : ℂ) / (2 : ℂ) ^ ℓ_d‖ ≤ 2 := by
    rw [← hdt, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
  have hprod_bd : ‖Complex.exp (2 * Real.pi * Complex.I * z₁)‖ * ‖(d : ℂ) / (2 : ℂ) ^ ℓ_d‖ ≤ (2 : ℝ) ^ 13 := by
    calc _ ≤ Real.exp (2 * Real.pi) * 2 := mul_le_mul hexp_bd hd_bd (norm_nonneg _) (by positivity)
      _ ≤ (2 : ℝ) ^ 12 * 2 := by linarith [exp_two_pi_lt]
      _ = (2 : ℝ) ^ 13 := by norm_num
  calc _ ≤ (2 : ℝ) ^ 13 * (41 * (2 : ℝ) ^ (-(4 * (P₁ : ℤ)))) :=
        mul_le_mul hprod_bd hlap (norm_nonneg _) (by positivity)
    _ ≤ (2 : ℝ) ^ 20 * (2 : ℝ) ^ (-(4 * (P₁ : ℤ))) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- **Factor 1 Quadrature Error (Paper Lemma 5, Part (a)–(b))**:
`‖W_phase_quad ℓ_d M P₁ d h - e^{2πi h / d}‖ ≤ 2^(23 - 4 P₁)`. -/
theorem phase_quad_error (hTW : TrefethenWeidemanInterface)
    {ℓ_d M P₁ d h : ℕ} (hP : 16 ≤ P₁) (hℓM : ℓ_d < M)
    (hd1 : 2 ^ ℓ_d ≤ d) (hd2 : d < 2 ^ (ℓ_d + 1)) (hh1 : 1 ≤ h) (hh2 : h < d) :
    ‖W_phase_quad ℓ_d M P₁ d h - W_phase_exact d h‖ ≤ (2 : ℝ) ^ (23 - 4 * (P₁ : ℤ)) := by
  rw [W_phase_quad_eq_double_sum hℓM hd2 hh2]
  set S_cauchy : ℂ := (1 / (cauchyL1 P₁ : ℂ)) * ∑ n₁ ∈ Finset.range (cauchyL1 P₁),
      Complex.exp (2 * Real.pi * Complex.I * ((1 / 2 : ℂ) + Complex.exp (Complex.I * (cauchyAngle P₁ n₁ : ℂ)))) *
        Complex.exp (Complex.I * (cauchyAngle P₁ n₁ : ℂ)) /
        ((1 / 2 : ℂ) + Complex.exp (Complex.I * (cauchyAngle P₁ n₁ : ℂ)) - (((h : ℝ) / (d : ℝ) : ℝ) : ℂ))
  set S_dbl : ℂ := (1 / (cauchyL1 P₁ : ℂ)) * ∑ n₁ ∈ Finset.range (cauchyL1 P₁),
      let θ : ℂ := (cauchyAngle P₁ n₁ : ℂ)
      let z₁ : ℂ := (1 / 2 : ℂ) + Complex.exp (Complex.I * θ)
      let u₁ : ℂ := Complex.exp (-Complex.I * θ) * (z₁ * ((d : ℂ) / (2 : ℂ) ^ ℓ_d) - (h : ℂ) / (2 : ℂ) ^ ℓ_d)
      Complex.exp (2 * Real.pi * Complex.I * z₁) * ((d : ℂ) / (2 : ℂ) ^ ℓ_d) *
        ∑ ν₁ ∈ Finset.range (laplaceL0 P₁),
          (laplaceEta P₁ : ℂ) * (laplaceNode P₁ ν₁ : ℂ) * Complex.exp (-(laplaceNode P₁ ν₁ : ℂ) * u₁)
  have hdiff_lap : ‖S_dbl - S_cauchy‖ ≤ (2 : ℝ) ^ 20 * (2 : ℝ) ^ (-(4 * (P₁ : ℤ))) := by
    dsimp only [S_dbl, S_cauchy]
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_div, norm_one, Complex.norm_natCast]
    have hL1_pos : (0 : ℝ) < (cauchyL1 P₁ : ℝ) := by exact_mod_cast cauchyL1_pos hP
    calc (1 / (cauchyL1 P₁ : ℝ)) * ‖∑ n₁ ∈ Finset.range (cauchyL1 P₁), _‖
        ≤ (1 / (cauchyL1 P₁ : ℝ)) * ∑ n₁ ∈ Finset.range (cauchyL1 P₁), ‖_‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (1 / (cauchyL1 P₁ : ℝ)) * ∑ _n₁ ∈ Finset.range (cauchyL1 P₁), ((2 : ℝ) ^ 20 * (2 : ℝ) ^ (-(4 * (P₁ : ℤ)))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n₁ _ => phase_laplace_node_err hTW hP hd1 hd2 hh1 hh2 n₁) (by positivity)
      _ = (2 : ℝ) ^ 20 * (2 : ℝ) ^ (-(4 * (P₁ : ℤ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [ne_of_gt hL1_pos]
  have htri := norm_sub_le_norm_sub_add_norm_sub S_dbl S_cauchy (W_phase_exact d h)
  have hsum_err : (2 : ℝ) ^ 20 * (2 : ℝ) ^ (-(4 * (P₁ : ℤ))) +
      (2 : ℝ) ^ 22 * (2 : ℝ) ^ (-(4 * (P₁ : ℤ))) ≤ (2 : ℝ) ^ (23 - 4 * (P₁ : ℤ)) := by
    rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(4 * (P₁ : ℤ))) := by positivity
    nlinarith [show (2 : ℝ) ^ (23 : ℤ) = (2 : ℝ) ^ 23 by norm_num]
  exact le_trans htri (le_trans (add_le_add hdiff_lap (phase_cauchy_err hTW hP hh1 hh2)) hsum_err)

end PrimeDirichletTM2.QuadratureMath
