import PrimeDirichletTM2.AffineCounting.GoldbachEvalCore

/-!
# Goldbach `r = 2` Quadrature Error Analysis & Exact Integer Rounding (`GoldbachEvalError`)

Defines the fixed-point integer evaluators matching the Stage B2b `FinTM2` machines and proves
that deterministic half-upward rounding recovers `(L_M x.M)^2 * PiGoldbach_rat x.N x.N₀ j₁ j₂`
exactly:

1. **`gbScalarFn`, `gbTermInt`, `gbBoxAccInt`, `gbSubsetAccInt`, `gbTotalAccInt`**:
   exact fixed-point integer accumulators on the common binary denominator `2^(gbShiftE M')`.
2. **Per-node, per-box, and per-subset error bounds**:
   - `W_exact_norm_le_one_of_mul`: sharp `‖W_exact d h m y‖ ≤ 1` on `d * m = y` (`d, m ≥ 2`).
   - `gbTerm_complex_err`: per-node error `≤ 2^(-36 * M' + 2)`.
   - `gbBox_error_bound`: per-box real-part error `≤ 2^(-11 * M' + 3)`.
   - `gbSubset_error_bound`: per-subset real-part error `≤ 2^(-5 * M' + 3)`.
3. **Exact rounding theorem (`gb_round_eq_exact`)**:
   proves that `roundHalfUp (gbTotalAccInt * (L_M x.M)^2) (gbShiftE M') + smallRootPeelGoldbach +
   (L_M x.M)^2 * |goldbachEmptySet|` equals `((L_M x.M)^2 : ℚ) * PiGoldbach_rat x.N x.N₀ j₁ j₂`.
-/

open scoped Classical BigOperators
open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory PrimeDirichletTM2.QuadratureMath
open PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines PrimeDirichletTM2.TM2.BTNEngine
open PrimeDirichletTM2.TM2.ArithSubroutines
open PrimeDirichletTM2.BTNMath

namespace PrimeDirichletTM2.TM2.AffineCounting

set_option Elab.async false

/-! ## Section 1: Fixed-Point Scalar, Per-Node Term, and Integer Accumulators -/

/-- Exact Gaussian-integer product `(a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)`. -/
def gbGaussMul (a b : IntPair) : IntPair :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

/-- Common-denominator fixed-point scalar for Goldbach box `a` and quadrature node `idx`:
- When `mask₁ = true ∧ mask₂ = true`: exact Gaussian product of two `2740 * M'` scalars (scale `2^(-5480 * M')`).
- When `|I| = 1`: single active scalar at precision `gbPscal1 a.M'` (scale `2^(-gbPscal1 a.M')`). -/
def gbScalarFn {M₀ : ℕ} (a : GoldbachBoxInstance M₀) (idx : ℕ) : IntPair :=
  let s₁ := quadScalarApprox a.ℓd₁ a.ℓm₁ a.ℓy₁ (16 * a.M')
    (quadTupleRawOfIdx a.ℓd₁ (16 * a.M') (gbQuadIdx₁ a idx))
    (if a.mask₂ then 2740 * a.M' else gbPscal1 a.M')
  let s₂ := quadScalarApprox a.ℓd₂ a.ℓm₂ a.ℓy₂ (16 * a.M')
    (quadTupleRawOfIdx a.ℓd₂ (16 * a.M') (gbQuadIdx₂ a idx))
    (if a.mask₁ then 2740 * a.M' else gbPscal1 a.M')
  if a.mask₁ then
    if a.mask₂ then gbGaussMul s₁ s₂ else s₁
  else s₂

/-- Exact integer real-part contribution of node `idx` in box `a` at common scale `2^(-gbShiftE a.M')`. -/
noncomputable def gbTermInt {M₀ : ℕ} (a : GoldbachBoxInstance M₀) (idx : ℕ) : ℤ :=
  let D := goldbachBoxCircuitDesc a
  let ws := goldbachBoxDesignatedWires a
  let P₀ := gbP0 a.M' ws.length
  let uvs := gbUvsFn a idx
  let z₀ := matrixChainZ0 D P₀ ws uvs
  let z₁ := matrixChainZ1 D P₀ ws uvs
  let sc := gbScalarFn a idx
  z₀ * sc.1 - z₁ * sc.2

/-- Integer accumulator summing `gbTermInt a idx` over all quadrature nodes `idx < gbQuadCard a`. -/
noncomputable def gbBoxAccInt {M₀ : ℕ} (a : GoldbachBoxInstance M₀) : ℤ :=
  ∑ idx ∈ Finset.range (gbQuadCard a), gbTermInt a idx

/-- Integer accumulator summing `gbBoxAccInt` over all dyadic boxes for subset `(mask₁, mask₂)`. -/
noncomputable def gbSubsetAccInt (M₀ : ℕ) (hM₀ : 16 ≤ M₀) (mask₁ mask₂ : Bool)
    (hMask : mask₁ = true ∨ mask₂ = true) (p : GoldbachEvalInput) : ℤ :=
  ∑ bIdx : Fin (gbBoxCount mask₁ mask₂ (gbM' M₀ p)),
    gbBoxAccInt (gbBoxOfFlatIdx M₀ hM₀ mask₁ mask₂ hMask p bIdx)

/-- Total non-empty subset integer accumulator on the common denominator `2^(gbShiftE (gbM' M₀ p))`. -/
noncomputable def gbTotalAccInt (M₀ : ℕ) (hM₀ : 16 ≤ M₀) (p : GoldbachEvalInput) : ℤ :=
  gbSubsetAccInt M₀ hM₀ true false (Or.inl rfl) p +
  gbSubsetAccInt M₀ hM₀ false true (Or.inr rfl) p +
  gbSubsetAccInt M₀ hM₀ true true (Or.inl rfl) p

/-- Exact complex scalar at quadrature node `idx` for box `a`. -/
private noncomputable def gbExactScalar {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : GoldbachBoxInstance M₀)
    (idx : ℕ) (hIdx : idx < gbQuadCard a) : ℂ :=
  (if hm1 : a.mask₁ = true then
    quadScalar a.ℓd₁ a.ℓm₁ a.ℓy₁ (16 * a.M')
      (quadTupleEquivIdx a.ℓd₁ (16 * a.M') ⟨gbQuadIdx₁ a idx, gbQuadIdx₁_lt hM₀ hIdx hm1⟩)
  else 1) *
  (if hm2 : a.mask₂ = true then
    quadScalar a.ℓd₂ a.ℓm₂ a.ℓy₂ (16 * a.M')
      (quadTupleEquivIdx a.ℓd₂ (16 * a.M') ⟨gbQuadIdx₂ a idx, gbQuadIdx₂_lt hM₀ idx hm2⟩)
  else 1)

/-- Scalar precision exponent `E_s`: `5480 * M'` for `|I| = 2`, `gbPscal1 M'` for `|I| = 1`. -/
private def gbScalarShift {M₀ : ℕ} (a : GoldbachBoxInstance M₀) : ℕ :=
  if a.mask₁ && a.mask₂ then 5480 * a.M' else gbPscal1 a.M'

/-! ## Section 2: Elementary Norm, Scalar, and Per-Node Error Bounds -/

/-- Sharp witness-weight norm bound: when `d ≥ 2, m ≥ 2` and `d * m = y`, `‖W_exact d h m y‖ ≤ 1`. -/
lemma W_exact_norm_le_one_of_mul {d h m y : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m) (hdm : d * m = y) :
    ‖W_exact d h m y‖ ≤ 1 := by
  unfold W_exact W_phase_exact
  rw [norm_mul, norm_div]
  have hphase : ‖Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) / (d : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    have hre : (2 * (Real.pi : ℂ) * Complex.I * (h : ℂ) / (d : ℂ)).re = 0 := by
      have h1 : 2 * (Real.pi : ℂ) * Complex.I * (h : ℂ) / (d : ℂ) =
          (((2 * Real.pi * (h : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [h1]; simp
    rw [hre, Real.exp_zero]
  have hm_le_y : m ≤ y := by rw [← hdm]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hy2 : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (by omega : 2 ≤ y)
  have hlm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1
  have hly_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by linarith)
  have hlm_eq : ‖Complex.log (m : ℂ)‖ = Real.log (m : ℝ) := by
    have h1 : (m : ℂ) = ((m : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, ← Complex.ofReal_log (by linarith), Complex.norm_real, Real.norm_of_nonneg hlm_nn]
  have hly_eq : ‖Complex.log (y : ℂ)‖ = Real.log (y : ℝ) := by
    have h1 : (y : ℂ) = ((y : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, ← Complex.ofReal_log (by linarith), Complex.norm_real, Real.norm_of_nonneg (le_of_lt hly_pos)]
  rw [hphase, one_mul, hlm_eq, hly_eq, div_le_one hly_pos]
  exact Real.log_le_log (by linarith) (by exact_mod_cast hm_le_y)

private lemma gb_quadScalar_norm_le {ℓd ℓm ℓy M' : ℕ} (hM' : 1024 ≤ M')
    (hℓm : ℓm < M') (hℓy : 2 ≤ ℓy) (σ : QuadTuple ℓd (16 * M')) :
    ‖quadScalar ℓd ℓm ℓy (16 * M') σ‖ ≤ (2 : ℝ) ^ (2 * M') := by
  have h1 := rotatedQuadrature_scalar_le (M := M') (by omega : 16 ≤ 16 * M') hℓm hℓy σ
  have hexp : Real.exp (2 * Real.pi) ≤ 2187 := by
    have h2pi : 2 * Real.pi ≤ 7 := by linarith [Real.pi_lt_d2]
    calc Real.exp (2 * Real.pi) ≤ Real.exp 7 := Real.exp_le_exp.mpr h2pi
      _ = (Real.exp 1) ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ (3 : ℝ) ^ 7 := pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) (by linarith [Real.exp_one_lt_d9]) 7
      _ = 2187 := by norm_num
  have hMlt : (M' : ℝ) ≤ (2 : ℝ) ^ M' := by exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := M'))
  have h22 : (2 : ℝ) ^ 22 ≤ (2 : ℝ) ^ M' := pow_le_pow_right₀ (by norm_num) (by omega)
  have hM6 : (M' : ℝ) + 6 ≤ 2 * (M' : ℝ) := by
    have : (1024 : ℝ) ≤ (M' : ℝ) := by exact_mod_cast hM'
    linarith
  have hcoef : (756 : ℝ) * Real.exp (2 * Real.pi) * ((M' : ℝ) + 6) ≤ (2 : ℝ) ^ 22 * (M' : ℝ) := by
    have h756 : 756 * Real.exp (2 * Real.pi) ≤ 756 * 2187 := by linarith
    have hpos : (0 : ℝ) ≤ (M' : ℝ) + 6 := by positivity
    have hnum : (756 : ℝ) * 2187 * 2 ≤ (2 : ℝ) ^ 22 := by norm_num
    nlinarith
  calc ‖quadScalar ℓd ℓm ℓy (16 * M') σ‖
      ≤ 756 * Real.exp (2 * Real.pi) * ((M' : ℝ) + 6) := h1
    _ ≤ (2 : ℝ) ^ 22 * (M' : ℝ) := hcoef
    _ ≤ (2 : ℝ) ^ M' * (2 : ℝ) ^ M' := mul_le_mul h22 hMlt (by positivity) (by positivity)
    _ = (2 : ℝ) ^ (2 * M') := by rw [← pow_add]; congr 1; omega

private lemma roundedWeightOfPair_gaussMul (P : ℕ) (a b : IntPair) :
    roundedWeightOfPair (2 * P) (gbGaussMul a b) =
      roundedWeightOfPair P a * roundedWeightOfPair P b := by
  unfold roundedWeightOfPair gbGaussMul
  have hpow : ((2 : ℝ) ^ (2 * P) : ℂ) = ((2 : ℝ) ^ P : ℂ) * ((2 : ℝ) ^ P : ℂ) := by
    norm_cast; rw [← pow_add]; congr 1; omega
  rw [hpow, div_mul_div_comm]
  congr 1; push_cast
  linear_combination -Complex.I_sq * (a.2 : ℂ) * (b.2 : ℂ)

private lemma gbShiftE_eq_mc_add_scalar {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : GoldbachBoxInstance M₀) :
    (goldbachBoxDesignatedWires a).length * gbP0 a.M' (goldbachBoxDesignatedWires a).length +
      gbScalarShift a = gbShiftE a.M' := by
  have hlen := (goldbachBoxDesignatedWires_bounds (by omega) a).1
  unfold goldbachActiveCount at hlen
  unfold gbScalarShift
  by_cases hm1 : a.mask₁ = true
  · by_cases hm2 : a.mask₂ = true
    · simp only [hm1, hm2, Bool.and_self, ↓reduceIte] at hlen ⊢
      rw [hlen, show 4 * (1 + 1) * a.M' = 8 * a.M' by ring]; rfl
    · have hm2f : a.mask₂ = false := Bool.eq_false_iff.mpr hm2
      simp only [hm1, hm2f, Bool.false_eq_true, Bool.and_false, ↓reduceIte] at hlen ⊢
      rw [hlen, show 4 * (1 + 0) * a.M' = 4 * a.M' by ring]
      exact gbShiftE_eq_one a.M'
  · have hm2 : a.mask₂ = true := by rcases a.hMaskNonempty with h | h; exact absurd h hm1; exact h
    have hm1f : a.mask₁ = false := Bool.eq_false_iff.mpr hm1
    simp only [hm1f, hm2, Bool.false_eq_true, Bool.false_and, ↓reduceIte] at hlen ⊢
    rw [hlen, show 4 * (0 + 1) * a.M' = 4 * a.M' by ring]
    exact gbShiftE_eq_one a.M'

private lemma gb_scalar_err_and_norm {M₀ : ℕ} (hM₀ : 1024 ≤ M₀) (a : GoldbachBoxInstance M₀)
    (idx : ℕ) (hIdx : idx < gbQuadCard a) :
    ‖roundedWeightOfPair (gbScalarShift a) (gbScalarFn a idx) - gbExactScalar (by omega) a idx hIdx‖ ≤
      (2 : ℝ) ^ (-(2736 * a.M' : ℤ)) ∧
    ‖roundedWeightOfPair (gbScalarShift a) (gbScalarFn a idx)‖ ≤ (2 : ℝ) ^ (4 * a.M' + 1) := by
  have hM' : 1024 ≤ a.M' := le_trans hM₀ a.hM'
  have hP16 : 16 ≤ 16 * a.M' := by omega
  have h1le2M : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * a.M') := one_le_pow₀ (by norm_num)
  by_cases hm1 : a.mask₁ = true
  · set σ₁ := quadTupleEquivIdx a.ℓd₁ (16 * a.M') ⟨gbQuadIdx₁ a idx, gbQuadIdx₁_lt (by omega) hIdx hm1⟩
    have hraw₁ : quadTupleRawOfIdx a.ℓd₁ (16 * a.M') (gbQuadIdx₁ a idx) = quadTupleToRaw σ₁ :=
      (quadTupleToRaw_ofIdx a.ℓd₁ (16 * a.M') ⟨gbQuadIdx₁ a idx, gbQuadIdx₁_lt (by omega) hIdx hm1⟩).symm
    have hl1_bd : ‖quadScalar a.ℓd₁ a.ℓm₁ a.ℓy₁ (16 * a.M') σ₁‖ ≤ (2 : ℝ) ^ (2 * a.M') :=
      gb_quadScalar_norm_le hM' a.hℓm₁_lt (a.hℓ1_lo hm1).2.2 σ₁
    by_cases hm2 : a.mask₂ = true
    · set σ₂ := quadTupleEquivIdx a.ℓd₂ (16 * a.M') ⟨gbQuadIdx₂ a idx, gbQuadIdx₂_lt (by omega) idx hm2⟩
      have hraw₂ : quadTupleRawOfIdx a.ℓd₂ (16 * a.M') (gbQuadIdx₂ a idx) = quadTupleToRaw σ₂ :=
        (quadTupleToRaw_ofIdx a.ℓd₂ (16 * a.M') ⟨gbQuadIdx₂ a idx, gbQuadIdx₂_lt (by omega) idx hm2⟩).symm
      have hl2_bd : ‖quadScalar a.ℓd₂ a.ℓm₂ a.ℓy₂ (16 * a.M') σ₂‖ ≤ (2 : ℝ) ^ (2 * a.M') :=
        gb_quadScalar_norm_le hM' a.hℓm₂_lt (a.hℓ2_lo hm2).2.2 σ₂
      set P := 2740 * a.M'
      set s₁ := quadScalarApprox a.ℓd₁ a.ℓm₁ a.ℓy₁ (16 * a.M') (quadTupleToRaw σ₁) P
      set s₂ := quadScalarApprox a.ℓd₂ a.ℓm₂ a.ℓy₂ (16 * a.M') (quadTupleToRaw σ₂) P
      have hs1_err : ‖roundedWeightOfPair P s₁ - quadScalar a.ℓd₁ a.ℓm₁ a.ℓy₁ (16 * a.M') σ₁‖ ≤
          (2 : ℝ) ^ (-(P : ℤ)) := quadScalarApprox_err hP16 (a.hℓ1_lo hm1).2.2 σ₁ P
      have hs2_err : ‖roundedWeightOfPair P s₂ - quadScalar a.ℓd₂ a.ℓm₂ a.ℓy₂ (16 * a.M') σ₂‖ ≤
          (2 : ℝ) ^ (-(P : ℤ)) := quadScalarApprox_err hP16 (a.hℓ2_lo hm2).2.2 σ₂ P
      have h2neg1 : (2 : ℝ) ^ (-(P : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
      have hs1_bd : ‖roundedWeightOfPair P s₁‖ ≤ (2 : ℝ) ^ (2 * a.M') + 1 := by
        linarith [norm_sub_norm_le (roundedWeightOfPair P s₁) (quadScalar a.ℓd₁ a.ℓm₁ a.ℓy₁ (16 * a.M') σ₁)]
      have hs2_bd : ‖roundedWeightOfPair P s₂‖ ≤ (2 : ℝ) ^ (2 * a.M') + 1 := by
        linarith [norm_sub_norm_le (roundedWeightOfPair P s₂) (quadScalar a.ℓd₂ a.ℓm₂ a.ℓy₂ (16 * a.M') σ₂)]
      have hEq : roundedWeightOfPair (gbScalarShift a) (gbScalarFn a idx) =
          roundedWeightOfPair P s₁ * roundedWeightOfPair P s₂ := by
        have hsh : gbScalarShift a = 2 * P := by unfold gbScalarShift; simp [hm1, hm2, P]; ring
        rw [hsh]
        have hfn : gbScalarFn a idx = gbGaussMul s₁ s₂ := by
          unfold gbScalarFn; simp only [hm1, hm2, ↓reduceIte, hraw₁, hraw₂, s₁, s₂, P]
        rw [hfn, roundedWeightOfPair_gaussMul]
      have hEx : gbExactScalar (by omega) a idx hIdx =
          quadScalar a.ℓd₁ a.ℓm₁ a.ℓy₁ (16 * a.M') σ₁ * quadScalar a.ℓd₂ a.ℓm₂ a.ℓy₂ (16 * a.M') σ₂ := by
        unfold gbExactScalar; simp only [hm1, hm2, ↓reduceDIte, σ₁, σ₂]
      rw [hEq, hEx]
      constructor
      · have hsp : roundedWeightOfPair P s₁ * roundedWeightOfPair P s₂ -
            quadScalar a.ℓd₁ a.ℓm₁ a.ℓy₁ (16 * a.M') σ₁ * quadScalar a.ℓd₂ a.ℓm₂ a.ℓy₂ (16 * a.M') σ₂ =
            roundedWeightOfPair P s₁ * (roundedWeightOfPair P s₂ - quadScalar a.ℓd₂ a.ℓm₂ a.ℓy₂ (16 * a.M') σ₂) +
            (roundedWeightOfPair P s₁ - quadScalar a.ℓd₁ a.ℓm₁ a.ℓy₁ (16 * a.M') σ₁) *
              quadScalar a.ℓd₂ a.ℓm₂ a.ℓy₂ (16 * a.M') σ₂ := by ring
        rw [hsp]
        have htri := norm_add_le
          (roundedWeightOfPair P s₁ * (roundedWeightOfPair P s₂ - quadScalar a.ℓd₂ a.ℓm₂ a.ℓy₂ (16 * a.M') σ₂))
          ((roundedWeightOfPair P s₁ - quadScalar a.ℓd₁ a.ℓm₁ a.ℓy₁ (16 * a.M') σ₁) *
            quadScalar a.ℓd₂ a.ℓm₂ a.ℓy₂ (16 * a.M') σ₂)
        rw [norm_mul, norm_mul] at htri
        have h1 := mul_le_mul hs1_bd hs2_err (norm_nonneg _) (by positivity)
        have h2 := mul_le_mul hs1_err hl2_bd (norm_nonneg _) (by positivity)
        have hcomb : ((2 : ℝ) ^ (2 * a.M') + 1) * (2 : ℝ) ^ (-(P : ℤ)) +
            (2 : ℝ) ^ (-(P : ℤ)) * (2 : ℝ) ^ (2 * a.M') ≤ (2 : ℝ) ^ (2 * a.M' + 2) * (2 : ℝ) ^ (-(P : ℤ)) := by
          have : (2 : ℝ) ^ (2 * a.M' + 2) = 4 * (2 : ℝ) ^ (2 * a.M') := by rw [pow_add]; ring
          have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (-(P : ℤ)) := by positivity
          nlinarith
        have hpow : (2 : ℝ) ^ (2 * a.M' + 2) * (2 : ℝ) ^ (-(P : ℤ)) ≤ (2 : ℝ) ^ (-(2736 * a.M' : ℤ)) := by
          rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          exact zpow_le_zpow_right₀ (by norm_num) (by dsimp only [P]; omega)
        linarith
      · rw [norm_mul]
        calc ‖roundedWeightOfPair P s₁‖ * ‖roundedWeightOfPair P s₂‖
            ≤ ((2 : ℝ) ^ (2 * a.M') + 1) * ((2 : ℝ) ^ (2 * a.M') + 1) :=
              mul_le_mul hs1_bd hs2_bd (norm_nonneg _) (by positivity)
          _ ≤ (2 : ℝ) ^ (4 * a.M' + 1) := by
              have h4 : (2 : ℝ) ^ (4 * a.M' + 1) = 2 * ((2 : ℝ) ^ (2 * a.M')) ^ 2 := by
                rw [pow_succ', ← pow_mul, show 2 * a.M' * 2 = 4 * a.M' by ring]
              have hsq : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * a.M') := by
                calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
                  _ ≤ (2 : ℝ) ^ (2 * a.M') := pow_le_pow_right₀ (by norm_num) (by omega)
              nlinarith
    · have hm2f : a.mask₂ = false := Bool.eq_false_iff.mpr hm2
      have hsh : gbScalarShift a = gbPscal1 a.M' := by unfold gbScalarShift; simp [hm1, hm2f]
      have hfn : gbScalarFn a idx =
          quadScalarApprox a.ℓd₁ a.ℓm₁ a.ℓy₁ (16 * a.M') (quadTupleToRaw σ₁) (gbPscal1 a.M') := by
        unfold gbScalarFn; simp [hm1, hm2f, hraw₁]
      have hEx : gbExactScalar (by omega) a idx hIdx = quadScalar a.ℓd₁ a.ℓm₁ a.ℓy₁ (16 * a.M') σ₁ := by
        unfold gbExactScalar; simp only [hm1, hm2f, Bool.false_eq_true, ↓reduceDIte, mul_one, σ₁]
      rw [hsh, hfn, hEx]
      have herr := quadScalarApprox_err (ℓ_m := a.ℓm₁) hP16 (a.hℓ1_lo hm1).2.2 σ₁ (gbPscal1 a.M')
      have hPge : 2736 * a.M' ≤ gbPscal1 a.M' := le_trans (by omega) (gbPscal1_ge a.M')
      have herr' : ‖roundedWeightOfPair (gbPscal1 a.M')
          (quadScalarApprox a.ℓd₁ a.ℓm₁ a.ℓy₁ (16 * a.M') (quadTupleToRaw σ₁) (gbPscal1 a.M')) -
          quadScalar a.ℓd₁ a.ℓm₁ a.ℓy₁ (16 * a.M') σ₁‖ ≤ (2 : ℝ) ^ (-(2736 * a.M' : ℤ)) :=
        le_trans herr (zpow_le_zpow_right₀ (by norm_num) (by omega))
      refine ⟨herr', ?_⟩
      have h2le1 : (2 : ℝ) ^ (-(2736 * a.M' : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
      have hpow : (2 : ℝ) ^ (2 * a.M') + 1 ≤ (2 : ℝ) ^ (4 * a.M' + 1) := by
        have h1 : (2 : ℝ) ^ (2 * a.M') ≤ (2 : ℝ) ^ (4 * a.M') := pow_le_pow_right₀ (by norm_num) (by omega)
        rw [pow_succ]; linarith
      linarith [norm_sub_norm_le (roundedWeightOfPair (gbPscal1 a.M')
        (quadScalarApprox a.ℓd₁ a.ℓm₁ a.ℓy₁ (16 * a.M') (quadTupleToRaw σ₁) (gbPscal1 a.M')))
        (quadScalar a.ℓd₁ a.ℓm₁ a.ℓy₁ (16 * a.M') σ₁)]
  · have hm2 : a.mask₂ = true := by rcases a.hMaskNonempty with h | h; exact absurd h hm1; exact h
    have hm1f : a.mask₁ = false := Bool.eq_false_iff.mpr hm1
    set σ₂ := quadTupleEquivIdx a.ℓd₂ (16 * a.M') ⟨gbQuadIdx₂ a idx, gbQuadIdx₂_lt (by omega) idx hm2⟩
    have hraw₂ : quadTupleRawOfIdx a.ℓd₂ (16 * a.M') (gbQuadIdx₂ a idx) = quadTupleToRaw σ₂ :=
      (quadTupleToRaw_ofIdx a.ℓd₂ (16 * a.M') ⟨gbQuadIdx₂ a idx, gbQuadIdx₂_lt (by omega) idx hm2⟩).symm
    have hl2_bd : ‖quadScalar a.ℓd₂ a.ℓm₂ a.ℓy₂ (16 * a.M') σ₂‖ ≤ (2 : ℝ) ^ (2 * a.M') :=
      gb_quadScalar_norm_le hM' a.hℓm₂_lt (a.hℓ2_lo hm2).2.2 σ₂
    have hsh : gbScalarShift a = gbPscal1 a.M' := by unfold gbScalarShift; simp [hm1f, hm2]
    have hfn : gbScalarFn a idx =
        quadScalarApprox a.ℓd₂ a.ℓm₂ a.ℓy₂ (16 * a.M') (quadTupleToRaw σ₂) (gbPscal1 a.M') := by
      unfold gbScalarFn; simp [hm1f, hraw₂]
    have hEx : gbExactScalar (by omega) a idx hIdx = quadScalar a.ℓd₂ a.ℓm₂ a.ℓy₂ (16 * a.M') σ₂ := by
      unfold gbExactScalar; simp only [hm1f, hm2, Bool.false_eq_true, ↓reduceDIte, one_mul, σ₂]
    rw [hsh, hfn, hEx]
    have herr := quadScalarApprox_err (ℓ_m := a.ℓm₂) hP16 (a.hℓ2_lo hm2).2.2 σ₂ (gbPscal1 a.M')
    have hPge : 2736 * a.M' ≤ gbPscal1 a.M' := le_trans (by omega) (gbPscal1_ge a.M')
    have herr' : ‖roundedWeightOfPair (gbPscal1 a.M')
        (quadScalarApprox a.ℓd₂ a.ℓm₂ a.ℓy₂ (16 * a.M') (quadTupleToRaw σ₂) (gbPscal1 a.M')) -
        quadScalar a.ℓd₂ a.ℓm₂ a.ℓy₂ (16 * a.M') σ₂‖ ≤ (2 : ℝ) ^ (-(2736 * a.M' : ℤ)) :=
      le_trans herr (zpow_le_zpow_right₀ (by norm_num) (by omega))
    refine ⟨herr', ?_⟩
    have h2le1 : (2 : ℝ) ^ (-(2736 * a.M' : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    have hpow : (2 : ℝ) ^ (2 * a.M') + 1 ≤ (2 : ℝ) ^ (4 * a.M' + 1) := by
      have h1 : (2 : ℝ) ^ (2 * a.M') ≤ (2 : ℝ) ^ (4 * a.M') := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [pow_succ]; linarith
    linarith [norm_sub_norm_le (roundedWeightOfPair (gbPscal1 a.M')
      (quadScalarApprox a.ℓd₂ a.ℓm₂ a.ℓy₂ (16 * a.M') (quadTupleToRaw σ₂) (gbPscal1 a.M')))
      (quadScalar a.ℓd₂ a.ℓm₂ a.ℓy₂ (16 * a.M') σ₂)]

private lemma gb_matrixChain_err (hL : Model.UnconditionalLinnik5) {M₀ : ℕ} (hM₀ : 16 ≤ M₀)
    (a : GoldbachBoxInstance M₀) (idx : ℕ) (hIdx : idx < gbQuadCard a) :
    let D := goldbachBoxCircuitDesc a
    let ws := goldbachBoxDesignatedWires a
    let P₀ := gbP0 a.M' ws.length
    let uvs := gbUvsFn a idx
    let z₀ := matrixChainZ0 D P₀ ws uvs
    let z₁ := matrixChainZ1 D P₀ ws uvs
    ‖((z₀ : ℂ) + Complex.I * (z₁ : ℂ)) * (2 : ℂ) ^ (-(ws.length * P₀ : ℤ)) -
      ∑ w ∈ baseSupport D, ∏ t : Fin ws.length,
        if extendWire D w (ws[t.val]'t.isLt) then gbTrueWeight hM₀ a idx hIdx t else 1‖ ≤
      (2 : ℝ) ^ (-(40 * a.M' : ℤ)) := by
  intro D ws P₀ uvs z₀ z₁
  set P_rec := mcPRec 2 3 672 a.M' ws.length (40 * a.M')
  set qs := ArithSubroutines.firstKPrimes (P_rec + 1)
  have hqpos : ∀ q ∈ qs, 0 < q := fun q hq => (ArithSubroutines.firstKPrimes_prime _ hq).pos
  have hmod : ∀ (z : ℤ) (i : ℕ) (hi : i < qs.length),
      z % (qs[i] : ℤ) = (((z % (qs[i] : ℤ)).toNat : ℕ) : ℤ) := fun z i hi => by
    have hq0 : (0 : ℤ) < (qs[i] : ℤ) := by exact_mod_cast hqpos _ (List.getElem_mem hi)
    exact (Int.toNat_of_nonneg (Int.emod_nonneg z (ne_of_gt hq0))).symm
  have hcard : (baseSupport D).card ≤ 2 ^ (3 * 2 * a.M') := by
    simpa [show 3 * 2 * a.M' = 6 * a.M' by ring] using
      (goldbachBox_bijection_and_support_card hL hM₀ a).2.2.2.1
  have hK : 1 ≤ ws.length := by
    have h := (goldbachBoxDesignatedWires_bounds (by omega) a).1
    have ha : 1 ≤ goldbachActiveCount a := by
      unfold goldbachActiveCount; rcases a.hMaskNonempty with h1 | h2 <;> [simp [h1]; (by_cases h1 : a.mask₁ = true <;> simp [h1, h2])]
    have hM1 : 1 ≤ a.M' := by have := le_trans hM₀ a.hM'; omega
    rw [h]; nlinarith
  have h := matrixChain_error_and_crt_eq D (r := 2) (M := a.M') (C₁ := 3) (C₂ := 672) (P₁ := 40 * a.M')
    (by decide) (le_trans hM₀ a.hM') (by decide) (by decide)
    ws uvs (gbUvsFn_length a idx).symm hK hcard (gbTrueWeight hM₀ a idx hIdx)
    (goldbachBox_trueWeight_prod_norm_le hM₀ a idx hIdx)
    (gbUvsFn_hRound hM₀ a idx hIdx)
    (qs.map (fun q : ℕ => (z₀ % (q : ℤ)).toNat))
    (qs.map (fun q : ℕ => (z₁ % (q : ℤ)).toNat))
    (List.length_map _) (List.length_map _)
    (fun i hi => by
      have hg : (qs.map (fun q : ℕ => (z₀ % (q : ℤ)).toNat))[i]'(by simp; exact hi) = (z₀ % (qs[i] : ℤ)).toNat :=
        List.getElem_map _
      change z₀ % (qs[i] : ℤ) = _; rw [hg]; exact hmod z₀ i hi)
    (fun i hi => by
      have hg : (qs.map (fun q : ℕ => (z₁ % (q : ℤ)).toNat))[i]'(by simp; exact hi) = (z₁ % (qs[i] : ℤ)).toNat :=
        List.getElem_map _
      change z₁ % (qs[i] : ℤ) = _; rw [hg]; exact hmod z₁ i hi)
  exact h.2.2

private lemma gbTerm_complex_err (hL : Model.UnconditionalLinnik5) {M₀ : ℕ} (hM₀ : 1024 ≤ M₀)
    (a : GoldbachBoxInstance M₀) (idx : ℕ) (hIdx : idx < gbQuadCard a) :
    let D := goldbachBoxCircuitDesc a
    let ws := goldbachBoxDesignatedWires a
    let V := ∑ w ∈ baseSupport D, ∏ t : Fin ws.length,
      if extendWire D w (ws[t.val]'t.isLt) then gbTrueWeight (by omega) a idx hIdx t else 1
    let P₀ := gbP0 a.M' ws.length
    let z₀ := matrixChainZ0 D P₀ ws (gbUvsFn a idx)
    let z₁ := matrixChainZ1 D P₀ ws (gbUvsFn a idx)
    let Zs := ((z₀ : ℂ) + Complex.I * (z₁ : ℂ)) * (2 : ℂ) ^ (-(ws.length * P₀ : ℤ))
    let Ss := roundedWeightOfPair (gbScalarShift a) (gbScalarFn a idx)
    (gbTermInt a idx : ℝ) * (2 : ℝ) ^ (-(gbShiftE a.M' : ℤ)) = (Zs * Ss).re ∧
    ‖Zs * Ss - V * gbExactScalar (by omega) a idx hIdx‖ ≤ (2 : ℝ) ^ (-(36 * a.M' : ℤ) + 2) := by
  intro D ws V P₀ z₀ z₁ Zs Ss
  have hM16 : 16 ≤ M₀ := by omega
  have hM' : 1024 ≤ a.M' := le_trans hM₀ a.hM'
  have hsh := gbShiftE_eq_mc_add_scalar hM16 a
  constructor
  · have hZsSs : Zs * Ss = (((z₀ : ℂ) + Complex.I * (z₁ : ℂ)) *
        (((gbScalarFn a idx).1 : ℂ) + Complex.I * ((gbScalarFn a idx).2 : ℂ))) *
        (((2 : ℝ) ^ (-(gbShiftE a.M' : ℤ)) : ℝ) : ℂ) := by
      unfold Zs Ss roundedWeightOfPair
      have hpow : (2 : ℂ) ^ (-(ws.length * P₀ : ℤ)) * (((2 : ℝ) ^ (gbScalarShift a) : ℂ)⁻¹) =
          (((2 : ℝ) ^ (-(gbShiftE a.M' : ℤ)) : ℝ) : ℂ) := by
        rw [← hsh]
        have h1 : ((2 : ℝ) ^ (gbScalarShift a) : ℂ)⁻¹ = (2 : ℂ) ^ (-(gbScalarShift a : ℤ)) := by
          rw [zpow_neg, zpow_natCast]; push_cast; rfl
        have h2 : (((2 : ℝ) ^ (-((ws.length * P₀ + gbScalarShift a : ℕ) : ℤ)) : ℝ) : ℂ) =
            (2 : ℂ) ^ (-((ws.length * P₀ + gbScalarShift a : ℕ) : ℤ)) := by
          simp only [Complex.ofReal_zpow, Complex.ofReal_ofNat]
        rw [h1, h2, ← zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0)]
        congr 1; push_cast; ring
      rw [div_eq_mul_inv]
      calc (((z₀ : ℂ) + Complex.I * (z₁ : ℂ)) * (2 : ℂ) ^ (-(ws.length * P₀ : ℤ))) *
            ((((gbScalarFn a idx).1 : ℂ) + ((gbScalarFn a idx).2 : ℂ) * Complex.I) *
              ((2 : ℝ) ^ (gbScalarShift a) : ℂ)⁻¹)
          = (((z₀ : ℂ) + Complex.I * (z₁ : ℂ)) *
              (((gbScalarFn a idx).1 : ℂ) + Complex.I * ((gbScalarFn a idx).2 : ℂ))) *
              ((2 : ℂ) ^ (-(ws.length * P₀ : ℤ)) * ((2 : ℝ) ^ (gbScalarShift a) : ℂ)⁻¹) := by ring
        _ = _ := by rw [hpow]
    rw [hZsSs, mul_comm (_ * _), Complex.re_ofReal_mul]
    unfold gbTermInt; dsimp only [D, ws, P₀, z₀, z₁]
    simp [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im]; ring
  · have hZerr := gb_matrixChain_err hL hM16 a idx hIdx
    obtain ⟨hSerr, hSbd⟩ := gb_scalar_err_and_norm hM₀ a idx hIdx
    have hVbd : ‖V‖ ≤ (2 : ℝ) ^ (2693 * a.M') := by
      have hcard : (baseSupport D).card ≤ 2 ^ (5 * a.M') :=
        (goldbachBox_bijection_and_support_card hL hM16 a).2.2.1
      have hterm : ∀ w ∈ baseSupport D,
          ‖∏ t : Fin ws.length,
            if extendWire D w (ws[t.val]'t.isLt) then gbTrueWeight hM16 a idx hIdx t else 1‖ ≤
          (2 : ℝ) ^ (2688 * a.M') := fun w _ => by
        rw [norm_prod]
        have hpt : ∀ t : Fin ws.length,
            ‖if extendWire D w (ws[t.val]'t.isLt) then gbTrueWeight hM16 a idx hIdx t else 1‖ ≤
            max 1 ‖gbTrueWeight hM16 a idx hIdx t‖ := fun t => by
          split_ifs
          · exact le_max_right _ _
          · simp
        have hle_prod : ∏ t : Fin ws.length,
            ‖if extendWire D w (ws[t.val]'t.isLt) then gbTrueWeight hM16 a idx hIdx t else 1‖ ≤
            ∏ t : Fin ws.length, max 1 ‖gbTrueWeight hM16 a idx hIdx t‖ := by
          induction (Finset.univ : Finset (Fin ws.length)) using Finset.cons_induction with
          | empty => simp
          | cons t s _ ih =>
            rw [Finset.prod_cons, Finset.prod_cons]
            exact mul_le_mul (hpt t) ih (Finset.prod_nonneg fun _ _ => norm_nonneg _)
              (le_trans zero_le_one (le_max_left _ _))
        calc ∏ t : Fin ws.length, ‖if extendWire D w (ws[t.val]'t.isLt) then gbTrueWeight hM16 a idx hIdx t else 1‖
            ≤ ∏ t : Fin ws.length, max 1 ‖gbTrueWeight hM16 a idx hIdx t‖ := hle_prod
          _ ≤ (2 : ℝ) ^ (672 * 2 ^ 2 * a.M') := goldbachBox_trueWeight_prod_norm_le hM16 a idx hIdx
          _ = (2 : ℝ) ^ (2688 * a.M') := by rfl
      calc ‖V‖ ≤ ∑ w ∈ baseSupport D,
            ‖∏ t : Fin ws.length,
              if extendWire D w (ws[t.val]'t.isLt) then gbTrueWeight hM16 a idx hIdx t else 1‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _w ∈ baseSupport D, (2 : ℝ) ^ (2688 * a.M') := Finset.sum_le_sum hterm
        _ = ((baseSupport D).card : ℝ) * (2 : ℝ) ^ (2688 * a.M') := by simp
        _ ≤ (2 : ℝ) ^ (5 * a.M') * (2 : ℝ) ^ (2688 * a.M') :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        _ = (2 : ℝ) ^ (2693 * a.M') := by rw [← pow_add]; congr 1; omega
    have hsp : Zs * Ss - V * gbExactScalar hM16 a idx hIdx =
        (Zs - V) * Ss + V * (Ss - gbExactScalar hM16 a idx hIdx) := by ring
    rw [hsp]
    have htri := norm_add_le ((Zs - V) * Ss) (V * (Ss - gbExactScalar hM16 a idx hIdx))
    rw [norm_mul, norm_mul] at htri
    have h1 : ‖Zs - V‖ * ‖Ss‖ ≤ (2 : ℝ) ^ (-(36 * a.M' : ℤ) + 1) := by
      calc ‖Zs - V‖ * ‖Ss‖ ≤ (2 : ℝ) ^ (-(40 * a.M' : ℤ)) * (2 : ℝ) ^ (4 * a.M' + 1) :=
            mul_le_mul hZerr hSbd (norm_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ (-(36 * a.M' : ℤ) + 1) := by
            rw [← zpow_natCast (2 : ℝ) (4 * a.M' + 1), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            congr 1; push_cast; ring
    have h2 : ‖V‖ * ‖Ss - gbExactScalar hM16 a idx hIdx‖ ≤ (2 : ℝ) ^ (-(36 * a.M' : ℤ) + 1) := by
      calc ‖V‖ * ‖Ss - gbExactScalar hM16 a idx hIdx‖
          ≤ (2 : ℝ) ^ (2693 * a.M') * (2 : ℝ) ^ (-(2736 * a.M' : ℤ)) :=
            mul_le_mul hVbd hSerr (norm_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ (-(43 * a.M' : ℤ)) := by
            rw [← zpow_natCast (2 : ℝ) (2693 * a.M'), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            congr 1; push_cast; ring
        _ ≤ (2 : ℝ) ^ (-(36 * a.M' : ℤ) + 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hsum : (2 : ℝ) ^ (-(36 * a.M' : ℤ) + 1) + (2 : ℝ) ^ (-(36 * a.M' : ℤ) + 1) =
        (2 : ℝ) ^ (-(36 * a.M' : ℤ) + 2) := by
      have hsub : (-(36 * a.M' : ℤ) + 2) = (-(36 * a.M' : ℤ) + 1) + 1 := by omega
      conv_rhs => rw [hsub, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
      ring
    linarith

/-! ## Section 3: Box-Level, Subset-Level, and Global Exact-Rounding Theorems -/

private lemma gbBox_quad_sum_swap (hL : Model.UnconditionalLinnik5) {M₀ : ℕ} (hM₀ : 16 ≤ M₀)
    (a : GoldbachBoxInstance M₀) :
    (∑ idx : Fin (gbQuadCard a),
      (∑ w ∈ baseSupport (goldbachBoxCircuitDesc a),
        ∏ t : Fin (goldbachBoxDesignatedWires a).length,
          if extendWire (goldbachBoxCircuitDesc a) w ((goldbachBoxDesignatedWires a)[t.val]'t.isLt)
          then gbTrueWeight hM₀ a idx.val idx.isLt t else 1) *
      gbExactScalar hM₀ a idx.val idx.isLt) =
    ∑ t ∈ goldbachBoxWitnesses a,
      (if a.mask₁ then W_quad a.ℓd₁ a.ℓm₁ a.ℓy₁ a.M' (16 * a.M') t.2.1.1 t.2.1.2.1 t.2.1.2.2.1 t.2.1.2.2.2.1 else 1) *
      (if a.mask₂ then W_quad a.ℓd₂ a.ℓm₂ a.ℓy₂ a.M' (16 * a.M') t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 else 1) := by
  have hrew : ∀ idx : Fin (gbQuadCard a),
      (∑ w ∈ baseSupport (goldbachBoxCircuitDesc a),
        ∏ t : Fin (goldbachBoxDesignatedWires a).length,
          if extendWire (goldbachBoxCircuitDesc a) w ((goldbachBoxDesignatedWires a)[t.val]'t.isLt)
          then gbTrueWeight hM₀ a idx.val idx.isLt t else 1) *
        gbExactScalar hM₀ a idx.val idx.isLt =
      ∑ t ∈ goldbachBoxWitnesses a,
        (if hm1 : a.mask₁ = true then
          let σ₁ := quadTupleEquivIdx a.ℓd₁ (16 * a.M') ⟨gbQuadIdx₁ a idx.val, gbQuadIdx₁_lt hM₀ idx.isLt hm1⟩
          quadScalar a.ℓd₁ a.ℓm₁ a.ℓy₁ (16 * a.M') σ₁ *
            quadCoordProd a.ℓd₁ a.ℓm₁ a.ℓy₁ a.M' (16 * a.M') σ₁ t.2.1.1 t.2.1.2.1 t.2.1.2.2.1 t.2.1.2.2.2.1
        else 1) *
        (if hm2 : a.mask₂ = true then
          let σ₂ := quadTupleEquivIdx a.ℓd₂ (16 * a.M') ⟨gbQuadIdx₂ a idx.val, gbQuadIdx₂_lt hM₀ idx.val hm2⟩
          quadScalar a.ℓd₂ a.ℓm₂ a.ℓy₂ (16 * a.M') σ₂ *
            quadCoordProd a.ℓd₂ a.ℓm₂ a.ℓy₂ a.M' (16 * a.M') σ₂ t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
        else 1) := fun idx => by
    have hprod := fun w => goldbachBox_prod_eq_quad hM₀ a idx.val idx.isLt w
    have hsum := goldbachBox_baseSupport_sum_eq hL hM₀ a (fun c₁ c₂ =>
      (if hm1 : a.mask₁ = true then
        quadCoordProd a.ℓd₁ a.ℓm₁ a.ℓy₁ a.M' (16 * a.M')
          (quadTupleEquivIdx a.ℓd₁ (16 * a.M') ⟨gbQuadIdx₁ a idx.val, gbQuadIdx₁_lt hM₀ idx.isLt hm1⟩)
          c₁.1 c₁.2.1 c₁.2.2.1 c₁.2.2.2
      else 1) *
      (if hm2 : a.mask₂ = true then
        quadCoordProd a.ℓd₂ a.ℓm₂ a.ℓy₂ a.M' (16 * a.M')
          (quadTupleEquivIdx a.ℓd₂ (16 * a.M') ⟨gbQuadIdx₂ a idx.val, gbQuadIdx₂_lt hM₀ idx.val hm2⟩)
          c₂.1 c₂.2.1 c₂.2.2.1 c₂.2.2.2
      else 1))
    rw [Finset.sum_congr rfl (fun w _ => hprod w), hsum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold gbExactScalar
    by_cases hm1 : a.mask₁ = true <;> by_cases hm2 : a.mask₂ = true
    · simp only [hm1, hm2, ↓reduceDIte]; ring
    · have hm2f : a.mask₂ = false := Bool.eq_false_iff.mpr hm2
      simp only [hm1, hm2f, Bool.false_eq_true, ↓reduceDIte, mul_one]; ring
    · have hm1f : a.mask₁ = false := Bool.eq_false_iff.mpr hm1
      simp only [hm1f, hm2, Bool.false_eq_true, ↓reduceDIte, one_mul]; ring
    · rcases a.hMaskNonempty with h | h <;> [exact absurd h hm1; exact absurd h hm2]
  simp_rw [hrew]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  let f1 : QuadTuple a.ℓd₁ (16 * a.M') → ℂ := fun σ₁ =>
    quadScalar a.ℓd₁ a.ℓm₁ a.ℓy₁ (16 * a.M') σ₁ *
      quadCoordProd a.ℓd₁ a.ℓm₁ a.ℓy₁ a.M' (16 * a.M') σ₁ t.2.1.1 t.2.1.2.1 t.2.1.2.2.1 t.2.1.2.2.2.1
  let f2 : QuadTuple a.ℓd₂ (16 * a.M') → ℂ := fun σ₂ =>
    quadScalar a.ℓd₂ a.ℓm₂ a.ℓy₂ (16 * a.M') σ₂ *
      quadCoordProd a.ℓd₂ a.ℓm₂ a.ℓy₂ a.M' (16 * a.M') σ₂ t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
  have hWq1 : ∑ i : Fin (quadTupleCard a.ℓd₁ (16 * a.M')), f1 (quadTupleEquivIdx a.ℓd₁ (16 * a.M') i) =
      W_quad a.ℓd₁ a.ℓm₁ a.ℓy₁ a.M' (16 * a.M') t.2.1.1 t.2.1.2.1 t.2.1.2.2.1 t.2.1.2.2.2.1 :=
    Equiv.sum_comp (quadTupleEquivIdx a.ℓd₁ (16 * a.M')) f1
  have hWq2 : ∑ j : Fin (quadTupleCard a.ℓd₂ (16 * a.M')), f2 (quadTupleEquivIdx a.ℓd₂ (16 * a.M') j) =
      W_quad a.ℓd₂ a.ℓm₂ a.ℓy₂ a.M' (16 * a.M') t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 :=
    Equiv.sum_comp (quadTupleEquivIdx a.ℓd₂ (16 * a.M')) f2
  by_cases hm1 : a.mask₁ = true
  · by_cases hm2 : a.mask₂ = true
    · simp only [hm1, hm2, ↓reduceDIte, ↓reduceIte]
      rw [← hWq1, ← hWq2, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
      set c₁ := quadTupleCard a.ℓd₁ (16 * a.M')
      set c₂ := quadTupleCard a.ℓd₂ (16 * a.M')
      have hc₂_pos : 0 < c₂ := quadTupleCard16_pos (by have := le_trans hM₀ a.hM'; omega)
      have hcard_eq : gbQuadCard a = c₁ * c₂ := by unfold gbQuadCard gbQuadStride₂; simp [hm1, hm2, c₁, c₂]
      refine Finset.sum_bij
        (fun (idx : Fin (gbQuadCard a)) _ =>
          (⟨gbQuadIdx₁ a idx.val, gbQuadIdx₁_lt hM₀ idx.isLt hm1⟩,
           ⟨gbQuadIdx₂ a idx.val, gbQuadIdx₂_lt hM₀ idx.val hm2⟩))
        (fun _ _ => Finset.mem_univ _)
        (fun i₁ _ i₂ _ heq => by
          have h1 : i₁.val / c₂ = i₂.val / c₂ := by
            have := congrArg (fun z : Fin c₁ × Fin c₂ => z.1.val) heq
            simpa [gbQuadIdx₁, gbQuadStride₂, hm2, c₂] using this
          have h2 : i₁.val % c₂ = i₂.val % c₂ := by
            have := congrArg (fun z : Fin c₁ × Fin c₂ => z.2.val) heq
            simpa [gbQuadIdx₂, gbQuadStride₂, hm2, c₂] using this
          ext; have a1 := Nat.div_add_mod i₁.val c₂; have a2 := Nat.div_add_mod i₂.val c₂; nlinarith)
        (fun ⟨i₁, i₂⟩ _ => by
          have hlt : i₁.val * c₂ + i₂.val < gbQuadCard a := by
            rw [hcard_eq]
            have h1 : (i₁.val + 1) * c₂ ≤ c₁ * c₂ := Nat.mul_le_mul_right c₂ i₁.isLt
            have h2 : (i₁.val + 1) * c₂ = i₁.val * c₂ + c₂ := by ring
            omega
          refine ⟨⟨i₁.val * c₂ + i₂.val, hlt⟩, Finset.mem_univ _, Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
          · simp only [gbQuadIdx₁, gbQuadStride₂, hm2, ↓reduceIte, c₂]
            rw [Nat.mul_comm i₁.val, Nat.mul_add_div hc₂_pos, Nat.div_eq_of_lt i₂.isLt, add_zero]
          · simp only [gbQuadIdx₂, gbQuadStride₂, hm2, ↓reduceIte, c₂]
            rw [Nat.mul_comm i₁.val, Nat.mul_add_mod, Nat.mod_eq_of_lt i₂.isLt])
        (fun _ _ => rfl)
    · have hm2f : a.mask₂ = false := Bool.eq_false_iff.mpr hm2
      simp only [hm1, hm2f, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, mul_one]
      rw [← hWq1]
      have hcard_eq : gbQuadCard a = quadTupleCard a.ℓd₁ (16 * a.M') := by
        unfold gbQuadCard gbQuadStride₂; simp [hm1, hm2f]
      refine Finset.sum_bij (fun idx _ => ⟨idx.val, hcard_eq ▸ idx.isLt⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun i _ => ⟨⟨i.val, hcard_eq.symm ▸ i.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun idx _ => by
          have h1 : gbQuadIdx₁ a idx.val = idx.val := by unfold gbQuadIdx₁ gbQuadStride₂; simp [hm2f]
          simp only [f1, h1])
  · have hm2 : a.mask₂ = true := by rcases a.hMaskNonempty with h | h; exact absurd h hm1; exact h
    have hm1f : a.mask₁ = false := Bool.eq_false_iff.mpr hm1
    simp only [hm1f, hm2, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, one_mul]
    rw [← hWq2]
    have hcard_eq : gbQuadCard a = quadTupleCard a.ℓd₂ (16 * a.M') := by
      unfold gbQuadCard gbQuadStride₂; simp [hm1f, hm2]
    refine Finset.sum_bij (fun idx _ => ⟨idx.val, hcard_eq ▸ idx.isLt⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun i _ => ⟨⟨i.val, hcard_eq.symm ▸ i.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun idx _ => by
        have h2 : gbQuadIdx₂ a idx.val = idx.val := by
          unfold gbQuadIdx₂ gbQuadStride₂; simp only [hm2, ↓reduceIte]
          exact Nat.mod_eq_of_lt (hcard_eq ▸ idx.isLt)
        simp only [f2, h2])

/-- Per-box real-part error bound:
`|(gbBoxAccInt a : ℝ) * 2^(-gbShiftE a.M') - (∑ t ∈ goldbachBoxWitnesses a, gbWitnessWeight a t).re| ≤ 2^(-11 * M' + 3)`. -/
theorem gbBox_error_bound (hL : Model.UnconditionalLinnik5) (hTW : Model.TrefethenWeidemanInterface)
    {M₀ : ℕ} (hM₀ : 1024 ≤ M₀) (a : GoldbachBoxInstance M₀) :
    |(gbBoxAccInt a : ℝ) * (2 : ℝ) ^ (-(gbShiftE a.M' : ℤ)) -
      (∑ t ∈ goldbachBoxWitnesses a, gbWitnessWeight a t).re| ≤
      (2 : ℝ) ^ (-(11 * a.M' : ℤ) + 3) := by
  have hM16 : 16 ≤ M₀ := by omega
  have hM' : 1024 ≤ a.M' := le_trans hM₀ a.hM'
  let D := goldbachBoxCircuitDesc a
  let ws := goldbachBoxDesignatedWires a
  let P₀ := gbP0 a.M' ws.length
  let V : Fin (gbQuadCard a) → ℂ := fun idx =>
    ∑ w ∈ baseSupport D, ∏ t : Fin ws.length,
      if extendWire D w (ws[t.val]'t.isLt) then gbTrueWeight hM16 a idx.val idx.isLt t else 1
  let Zs : Fin (gbQuadCard a) → ℂ := fun idx =>
    ((matrixChainZ0 D P₀ ws (gbUvsFn a idx.val) : ℂ) +
      Complex.I * (matrixChainZ1 D P₀ ws (gbUvsFn a idx.val) : ℂ)) *
      (2 : ℂ) ^ (-(ws.length * P₀ : ℤ))
  let Ss : Fin (gbQuadCard a) → ℂ := fun idx =>
    roundedWeightOfPair (gbScalarShift a) (gbScalarFn a idx.val)
  have hAccRe : (gbBoxAccInt a : ℝ) * (2 : ℝ) ^ (-(gbShiftE a.M' : ℤ)) =
      (∑ idx : Fin (gbQuadCard a), Zs idx * Ss idx).re := by
    unfold gbBoxAccInt
    rw [Int.cast_sum, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range, Complex.re_sum]
    refine Finset.sum_congr rfl fun idx _ => (gbTerm_complex_err hL hM₀ a idx.val idx.isLt).1
  have hMC_err : ‖(∑ idx : Fin (gbQuadCard a), Zs idx * Ss idx) -
      (∑ idx : Fin (gbQuadCard a), V idx * gbExactScalar hM16 a idx.val idx.isLt)‖ ≤
      (2 : ℝ) ^ (-(14 * a.M' : ℤ) + 2) := by
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ idx : Fin (gbQuadCard a), (Zs idx * Ss idx - V idx * gbExactScalar hM16 a idx.val idx.isLt)‖
        ≤ ∑ idx : Fin (gbQuadCard a), ‖Zs idx * Ss idx - V idx * gbExactScalar hM16 a idx.val idx.isLt‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _idx : Fin (gbQuadCard a), (2 : ℝ) ^ (-(36 * a.M' : ℤ) + 2) :=
          Finset.sum_le_sum fun idx _ => (gbTerm_complex_err hL hM₀ a idx.val idx.isLt).2
      _ = ((gbQuadCard a : ℕ) : ℝ) * (2 : ℝ) ^ (-(36 * a.M' : ℤ) + 2) := by simp
      _ ≤ (2 : ℝ) ^ (22 * a.M') * (2 : ℝ) ^ (-(36 * a.M' : ℤ) + 2) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast gbQuadCard_le_two_pow hM₀ a) (by positivity)
      _ = (2 : ℝ) ^ (-(14 * a.M' : ℤ) + 2) := by
          rw [← zpow_natCast (2 : ℝ) (22 * a.M'), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1; push_cast; ring
  have hQuad_err : ‖(∑ idx : Fin (gbQuadCard a), V idx * gbExactScalar hM16 a idx.val idx.isLt) -
      (∑ t ∈ goldbachBoxWitnesses a, gbWitnessWeight a t)‖ ≤
      (2 : ℝ) ^ (-(11 * a.M' : ℤ) + 2) := by
    rw [gbBox_quad_sum_swap hL hM16 a, ← Finset.sum_sub_distrib]
    have hcoord_err : ∀ (mask : Bool) (ℓd ℓm ℓy : ℕ) (c : CoordTuple),
        (mask = true → ℓd < a.M' ∧ ℓm < a.M' ∧ 2 ≤ ℓy ∧ ℓy < a.M') →
        IsGoldbachCoordBox a.x.N mask ℓd ℓm ℓy c →
        ‖(if mask then W_quad ℓd ℓm ℓy a.M' (16 * a.M') c.1 c.2.1 c.2.2.1 c.2.2.2.1 else 1) -
          (if mask then W_exact c.1 c.2.1 c.2.2.1 c.2.2.2.1 else 1)‖ ≤ (2 : ℝ) ^ (-(16 * a.M' : ℤ)) ∧
        ‖if mask then W_exact c.1 c.2.1 c.2.2.1 c.2.2.2.1 else 1‖ ≤ 1 := by
      intro mask ℓd ℓm ℓy c hℓ hc
      cases mask
      · simp; positivity
      · simp only [↓reduceIte]
        obtain ⟨hℓd, hℓm, hℓy2, hℓy⟩ := hℓ rfl
        unfold IsGoldbachCoordBox at hc; simp only [↓reduceIte] at hc
        rcases hc with ⟨hd2, _, hdlo, hdhi, hm2, _, hmlo, hmhi, hylo, hyhi, hdm, hh1, hhd, _⟩
        refine ⟨rotatedQuadrature_error hTW (by omega) hℓd hℓm (by omega) hℓy2 hℓy
          ⟨hdlo, hdhi, hh1, hhd, hmlo, hmhi, hylo, hyhi⟩, W_exact_norm_le_one_of_mul hd2 hm2 hdm⟩
    have hterm : ∀ t ∈ goldbachBoxWitnesses a,
        ‖(if a.mask₁ then W_quad a.ℓd₁ a.ℓm₁ a.ℓy₁ a.M' (16 * a.M') t.2.1.1 t.2.1.2.1 t.2.1.2.2.1 t.2.1.2.2.2.1 else 1) *
          (if a.mask₂ then W_quad a.ℓd₂ a.ℓm₂ a.ℓy₂ a.M' (16 * a.M') t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 else 1) -
          gbWitnessWeight a t‖ ≤ (2 : ℝ) ^ (-(16 * a.M' : ℤ) + 2) := fun t ht => by
      have hW := (Finset.mem_filter.mp ht).2
      obtain ⟨he1, hn1⟩ := hcoord_err a.mask₁ a.ℓd₁ a.ℓm₁ a.ℓy₁ t.2.1
        (fun hm => ⟨a.hℓd₁_lt, a.hℓm₁_lt, (a.hℓ1_lo hm).2.2, a.hℓy₁_lt⟩) hW.2.2.2.2.2.2.2.2.2.1
      obtain ⟨he2, hn2⟩ := hcoord_err a.mask₂ a.ℓd₂ a.ℓm₂ a.ℓy₂ t.2.2
        (fun hm => ⟨a.hℓd₂_lt, a.hℓm₂_lt, (a.hℓ2_lo hm).2.2, a.hℓy₂_lt⟩) hW.2.2.2.2.2.2.2.2.2.2
      set q1 := if a.mask₁ then W_quad a.ℓd₁ a.ℓm₁ a.ℓy₁ a.M' (16 * a.M') t.2.1.1 t.2.1.2.1 t.2.1.2.2.1 t.2.1.2.2.2.1 else 1
      set q2 := if a.mask₂ then W_quad a.ℓd₂ a.ℓm₂ a.ℓy₂ a.M' (16 * a.M') t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 else 1
      set e1 := if a.mask₁ then W_exact t.2.1.1 t.2.1.2.1 t.2.1.2.2.1 t.2.1.2.2.2.1 else 1
      set e2 := if a.mask₂ then W_exact t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 else 1
      have h2le1 : (2 : ℝ) ^ (-(16 * a.M' : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
      have hq1_bd : ‖q1‖ ≤ 2 := by linarith [norm_sub_norm_le q1 e1]
      have hsp : q1 * q2 - e1 * e2 = q1 * (q2 - e2) + (q1 - e1) * e2 := by ring
      change ‖q1 * q2 - e1 * e2‖ ≤ _
      rw [hsp]
      have htri := norm_add_le (q1 * (q2 - e2)) ((q1 - e1) * e2)
      rw [norm_mul, norm_mul] at htri
      have h1 := mul_le_mul hq1_bd he2 (norm_nonneg _) (by positivity)
      have h2 := mul_le_mul he1 hn2 (norm_nonneg _) (by positivity)
      have h4 : (2 : ℝ) ^ (-(16 * a.M' : ℤ) + 2) = 4 * (2 : ℝ) ^ (-(16 * a.M' : ℤ)) := by
        rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
      have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (-(16 * a.M' : ℤ)) := by positivity
      linarith
    have hcard : (goldbachBoxWitnesses a).card ≤ 2 ^ (5 * a.M') := by
      have h := goldbachBox_bijection_and_support_card hL hM16 a
      rw [← h.1]; exact h.2.2.1
    calc ‖∑ t ∈ goldbachBoxWitnesses a,
          ((if a.mask₁ then W_quad a.ℓd₁ a.ℓm₁ a.ℓy₁ a.M' (16 * a.M') t.2.1.1 t.2.1.2.1 t.2.1.2.2.1 t.2.1.2.2.2.1 else 1) *
            (if a.mask₂ then W_quad a.ℓd₂ a.ℓm₂ a.ℓy₂ a.M' (16 * a.M') t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 else 1) -
            gbWitnessWeight a t)‖
        ≤ ∑ t ∈ goldbachBoxWitnesses a,
            ‖(if a.mask₁ then W_quad a.ℓd₁ a.ℓm₁ a.ℓy₁ a.M' (16 * a.M') t.2.1.1 t.2.1.2.1 t.2.1.2.2.1 t.2.1.2.2.2.1 else 1) *
              (if a.mask₂ then W_quad a.ℓd₂ a.ℓm₂ a.ℓy₂ a.M' (16 * a.M') t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 else 1) -
              gbWitnessWeight a t‖ := norm_sum_le _ _
      _ ≤ ∑ _t ∈ goldbachBoxWitnesses a, (2 : ℝ) ^ (-(16 * a.M' : ℤ) + 2) := Finset.sum_le_sum hterm
      _ = ((goldbachBoxWitnesses a).card : ℝ) * (2 : ℝ) ^ (-(16 * a.M' : ℤ) + 2) := by simp
      _ ≤ (2 : ℝ) ^ (5 * a.M') * (2 : ℝ) ^ (-(16 * a.M' : ℤ) + 2) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = (2 : ℝ) ^ (-(11 * a.M' : ℤ) + 2) := by
          rw [← zpow_natCast (2 : ℝ) (5 * a.M'), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1; push_cast; ring
  rw [hAccRe, ← Complex.sub_re]
  refine le_trans (Complex.abs_re_le_norm _) ?_
  have htri := norm_sub_le_norm_sub_add_norm_sub (∑ idx : Fin (gbQuadCard a), Zs idx * Ss idx)
    (∑ idx : Fin (gbQuadCard a), V idx * gbExactScalar hM16 a idx.val idx.isLt)
    (∑ t ∈ goldbachBoxWitnesses a, gbWitnessWeight a t)
  have h14le11 : (2 : ℝ) ^ (-(14 * a.M' : ℤ) + 2) ≤ (2 : ℝ) ^ (-(11 * a.M' : ℤ) + 2) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h2sum : (2 : ℝ) ^ (-(11 * a.M' : ℤ) + 2) + (2 : ℝ) ^ (-(11 * a.M' : ℤ) + 2) =
      (2 : ℝ) ^ (-(11 * a.M' : ℤ) + 3) := by
    have hsub : (-(11 * a.M' : ℤ) + 3) = (-(11 * a.M' : ℤ) + 2) + 1 := by omega
    rw [hsub, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
  linarith

/-- Per-subset real-part error bound: `≤ 2^(-5 * M' + 3)`. -/
theorem gbSubset_error_bound (hL : Model.UnconditionalLinnik5) (hTW : Model.TrefethenWeidemanInterface)
    {M₀ : ℕ} (hM₀ : 1024 ≤ M₀) (mask₁ mask₂ : Bool) (hMask : mask₁ = true ∨ mask₂ = true)
    (p : GoldbachEvalInput) :
    |(gbSubsetAccInt M₀ (by omega) mask₁ mask₂ hMask p : ℝ) * (2 : ℝ) ^ (-(gbShiftE (gbM' M₀ p) : ℤ)) -
      (gbExactSubsetSum M₀ (by omega) mask₁ mask₂ hMask p).re| ≤
      (2 : ℝ) ^ (-(5 * gbM' M₀ p : ℤ) + 3) := by
  set M' := gbM' M₀ p
  have hM' : 1024 ≤ M' := by unfold M' gbM'; omega
  unfold gbSubsetAccInt gbExactSubsetSum
  rw [Int.cast_sum, Finset.sum_mul, Complex.re_sum, ← Finset.sum_sub_distrib]
  calc |∑ bIdx : Fin (gbBoxCount mask₁ mask₂ M'),
          ((gbBoxAccInt (gbBoxOfFlatIdx M₀ (by omega) mask₁ mask₂ hMask p bIdx) : ℝ) *
            (2 : ℝ) ^ (-(gbShiftE M' : ℤ)) -
          (∑ t ∈ goldbachBoxWitnesses (gbBoxOfFlatIdx M₀ (by omega) mask₁ mask₂ hMask p bIdx),
            gbWitnessWeight (gbBoxOfFlatIdx M₀ (by omega) mask₁ mask₂ hMask p bIdx) t).re)|
      ≤ ∑ bIdx : Fin (gbBoxCount mask₁ mask₂ M'),
          |(gbBoxAccInt (gbBoxOfFlatIdx M₀ (by omega) mask₁ mask₂ hMask p bIdx) : ℝ) *
            (2 : ℝ) ^ (-(gbShiftE M' : ℤ)) -
          (∑ t ∈ goldbachBoxWitnesses (gbBoxOfFlatIdx M₀ (by omega) mask₁ mask₂ hMask p bIdx),
            gbWitnessWeight (gbBoxOfFlatIdx M₀ (by omega) mask₁ mask₂ hMask p bIdx) t).re| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _bIdx : Fin (gbBoxCount mask₁ mask₂ M'), (2 : ℝ) ^ (-(11 * M' : ℤ) + 3) :=
        Finset.sum_le_sum fun bIdx _ => gbBox_error_bound hL hTW hM₀ (gbBoxOfFlatIdx M₀ (by omega) mask₁ mask₂ hMask p bIdx)
    _ = ((gbBoxCount mask₁ mask₂ M' : ℕ) : ℝ) * (2 : ℝ) ^ (-(11 * M' : ℤ) + 3) := by simp
    _ ≤ (2 : ℝ) ^ (6 * M') * (2 : ℝ) ^ (-(11 * M' : ℤ) + 3) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast gbBoxCount_le_two_pow (by omega) mask₁ mask₂) (by positivity)
    _ = (2 : ℝ) ^ (-(5 * M' : ℤ) + 3) := by
        rw [← zpow_natCast (2 : ℝ) (6 * M'), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; push_cast; ring

/-- **Main Exact-Rounding Theorem for Goldbach `r = 2`**:
For every `M₀ ≥ 1024` and every `p : GoldbachEvalInput`, deterministic half-upward rounding
of `gbTotalAccInt M₀ _ p * (L_M x.M)^2` at shift `gbShiftE (gbM' M₀ p)` added to
`smallRootPeelGoldbach` and `(L_M x.M)^2 * |goldbachEmptySet|` recovers the exact numerator
`((L_M x.M)^2 : ℚ) * PiGoldbach_rat x.N x.N₀ j₁ j₂`. -/
theorem gb_round_eq_exact (hL : Model.UnconditionalLinnik5) (hTW : Model.TrefethenWeidemanInterface)
    {M₀ : ℕ} (hM₀ : 1024 ≤ M₀) (p : GoldbachEvalInput) :
    let x := p.val.1; let j₁ := p.val.2.1; let j₂ := p.val.2.2
    let M' := gbM' M₀ p
    let Lsq := (L_M x.M) ^ 2
    let zNum : ℤ :=
      roundHalfUp (gbTotalAccInt M₀ (by omega) p * (Lsq : ℤ)) (gbShiftE M') +
      (smallRootPeelGoldbach (L_M x.M) x.N x.N₀ j₁ j₂ : ℤ) +
      (Lsq : ℤ) * ((goldbachEmptySet x j₁ j₂).card : ℤ)
    (zNum : ℚ) = (Lsq : ℚ) * PiGoldbach_rat x.N x.N₀ j₁ j₂ := by
  intro x j₁ j₂ M' Lsq zNum
  have hM16 : 16 ≤ M₀ := by omega
  have hM' : 1024 ≤ M' := by unfold M' gbM'; omega
  have hN_le : x.N ≤ 2 ^ x.M := le_of_lt (goldbachPrefixInput_N_lt_two_pow x)
  have hN0_le : x.N₀ ≤ x.N := le_trans x.hN₀_hi (Nat.div_le_self x.N 2)
  obtain ⟨zTot, hzTot⟩ := L_M_sq_mul_PiGoldbach_rat_isInt hN_le hN0_le p.property.1 p.property.2.2.1
  have hzTot' : (Lsq : ℚ) * PiGoldbach_rat x.N x.N₀ j₁ j₂ = (zTot : ℚ) := by
    dsimp only [Lsq]; push_cast; exact hzTot
  have hPeel := smallRootPeelGoldbach_cast_rat hN_le hN0_le p.property.1 p.property.2.2.1
  let zSig : ℤ := zTot - (smallRootPeelGoldbach (L_M x.M) x.N x.N₀ j₁ j₂ : ℤ) -
    (Lsq : ℤ) * ((goldbachEmptySet x j₁ j₂).card : ℤ)
  have hDecomp := congrArg Complex.re (piGoldbach_complex_eq_s0_add_empty_add_subsets hM16 p)
  simp only [Complex.add_re, Complex.ratCast_re, Complex.natCast_re] at hDecomp
  have hzSig_real : (zSig : ℝ) = (Lsq : ℝ) *
      ((gbExactSubsetSum M₀ hM16 true false (Or.inl rfl) p).re +
       (gbExactSubsetSum M₀ hM16 false true (Or.inr rfl) p).re +
       (gbExactSubsetSum M₀ hM16 true true (Or.inl rfl) p).re) := by
    have hzTotR : (zTot : ℝ) = (Lsq : ℝ) * ((PiGoldbach_rat x.N x.N₀ j₁ j₂ : ℚ) : ℝ) := by
      exact_mod_cast hzTot'.symm
    have hPeelR : (smallRootPeelGoldbach (L_M x.M) x.N x.N₀ j₁ j₂ : ℝ) =
        (Lsq : ℝ) * ((PiGoldbach_S0_rat x.N x.N₀ j₁ j₂ : ℚ) : ℝ) := by
      dsimp only [Lsq]; exact_mod_cast hPeel
    dsimp only [zSig]; push_cast
    rw [hzTotR, hPeelR, hDecomp]; ring
  have he10 := gbSubset_error_bound hL hTW hM₀ true false (Or.inl rfl) p
  have he01 := gbSubset_error_bound hL hTW hM₀ false true (Or.inr rfl) p
  have he11 := gbSubset_error_bound hL hTW hM₀ true true (Or.inl rfl) p
  have hTotErr : |(gbTotalAccInt M₀ hM16 p : ℝ) * (2 : ℝ) ^ (-(gbShiftE M' : ℤ)) -
      ((gbExactSubsetSum M₀ hM16 true false (Or.inl rfl) p).re +
       (gbExactSubsetSum M₀ hM16 false true (Or.inr rfl) p).re +
       (gbExactSubsetSum M₀ hM16 true true (Or.inl rfl) p).re)| ≤
      (2 : ℝ) ^ (-(4 * M' + 3 : ℤ)) := by
    unfold gbTotalAccInt
    push_cast
    have hsp : ((gbSubsetAccInt M₀ hM16 true false (Or.inl rfl) p : ℝ) +
          (gbSubsetAccInt M₀ hM16 false true (Or.inr rfl) p : ℝ) +
          (gbSubsetAccInt M₀ hM16 true true (Or.inl rfl) p : ℝ)) * (2 : ℝ) ^ (-(gbShiftE M' : ℤ)) -
        ((gbExactSubsetSum M₀ hM16 true false (Or.inl rfl) p).re +
         (gbExactSubsetSum M₀ hM16 false true (Or.inr rfl) p).re +
         (gbExactSubsetSum M₀ hM16 true true (Or.inl rfl) p).re) =
        ((gbSubsetAccInt M₀ hM16 true false (Or.inl rfl) p : ℝ) * (2 : ℝ) ^ (-(gbShiftE M' : ℤ)) -
          (gbExactSubsetSum M₀ hM16 true false (Or.inl rfl) p).re) +
        ((gbSubsetAccInt M₀ hM16 false true (Or.inr rfl) p : ℝ) * (2 : ℝ) ^ (-(gbShiftE M' : ℤ)) -
          (gbExactSubsetSum M₀ hM16 false true (Or.inr rfl) p).re) +
        ((gbSubsetAccInt M₀ hM16 true true (Or.inl rfl) p : ℝ) * (2 : ℝ) ^ (-(gbShiftE M' : ℤ)) -
          (gbExactSubsetSum M₀ hM16 true true (Or.inl rfl) p).re) := by ring
    rw [hsp]
    have htri : ∀ u v w : ℝ, |u + v + w| ≤ |u| + |v| + |w| := fun u v w => by
      linarith [abs_add_le (u + v) w, abs_add_le u v]
    have h3le4 : 3 * (2 : ℝ) ^ (-(5 * M' : ℤ) + 3) ≤ (2 : ℝ) ^ (-(5 * M' : ℤ) + 5) := by
      have h4 : (2 : ℝ) ^ (-(5 * M' : ℤ) + 5) = 4 * (2 : ℝ) ^ (-(5 * M' : ℤ) + 3) := by
        rw [show (-(5 * M' : ℤ) + 5) = (-(5 * M' : ℤ) + 3) + 2 by omega,
          zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
      have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (-(5 * M' : ℤ) + 3) := by positivity
      linarith
    have h5to4 : (2 : ℝ) ^ (-(5 * M' : ℤ) + 5) ≤ (2 : ℝ) ^ (-(4 * M' + 3 : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith [htri
      ((gbSubsetAccInt M₀ hM16 true false (Or.inl rfl) p : ℝ) * (2 : ℝ) ^ (-(gbShiftE M' : ℤ)) -
        (gbExactSubsetSum M₀ hM16 true false (Or.inl rfl) p).re)
      ((gbSubsetAccInt M₀ hM16 false true (Or.inr rfl) p : ℝ) * (2 : ℝ) ^ (-(gbShiftE M' : ℤ)) -
        (gbExactSubsetSum M₀ hM16 false true (Or.inr rfl) p).re)
      ((gbSubsetAccInt M₀ hM16 true true (Or.inl rfl) p : ℝ) * (2 : ℝ) ^ (-(gbShiftE M' : ℤ)) -
        (gbExactSubsetSum M₀ hM16 true true (Or.inl rfl) p).re)]
  have hLsq_le : (Lsq : ℝ) ≤ (2 : ℝ) ^ (4 * M') := by
    have h1 : Lsq ≤ 2 ^ (4 * x.M) := by
      calc (L_M x.M) ^ 2 ≤ (2 ^ (2 * x.M)) ^ 2 := Nat.pow_le_pow_left (L_M_le_two_pow_two_mul x.M) 2
        _ = 2 ^ (4 * x.M) := by rw [← pow_mul]; congr 1; ring
    have h2 : 2 ^ (4 * x.M) ≤ 2 ^ (4 * M') := Nat.pow_le_pow_right (by decide) (by dsimp only [x, M']; unfold gbM'; omega)
    exact_mod_cast le_trans h1 h2
  have hScaledErr : |((gbTotalAccInt M₀ hM16 p * (Lsq : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ (gbShiftE M') - (zSig : ℝ)| ≤ 1 / 8 := by
    have hrew : ((gbTotalAccInt M₀ hM16 p * (Lsq : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ (gbShiftE M') - (zSig : ℝ) =
        (Lsq : ℝ) * ((gbTotalAccInt M₀ hM16 p : ℝ) * (2 : ℝ) ^ (-(gbShiftE M' : ℤ)) -
          ((gbExactSubsetSum M₀ hM16 true false (Or.inl rfl) p).re +
           (gbExactSubsetSum M₀ hM16 false true (Or.inr rfl) p).re +
           (gbExactSubsetSum M₀ hM16 true true (Or.inl rfl) p).re)) := by
      rw [hzSig_real, zpow_neg, zpow_natCast]; push_cast; ring
    rw [hrew, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    calc (Lsq : ℝ) * |(gbTotalAccInt M₀ hM16 p : ℝ) * (2 : ℝ) ^ (-(gbShiftE M' : ℤ)) - _|
        ≤ (2 : ℝ) ^ (4 * M') * (2 : ℝ) ^ (-(4 * M' + 3 : ℤ)) :=
          mul_le_mul hLsq_le hTotErr (abs_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ (-(3 : ℤ)) := by
          rw [← zpow_natCast (2 : ℝ) (4 * M'), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1; push_cast; ring
      _ = 1 / 8 := by norm_num
  have hRnd := roundHalfUp_abs_sub_le (gbTotalAccInt M₀ hM16 p * (Lsq : ℤ)) (gbShiftE M')
  have hDiff : |(roundHalfUp (gbTotalAccInt M₀ hM16 p * (Lsq : ℤ)) (gbShiftE M') : ℝ) - (zSig : ℝ)| < 1 := by
    have htri := abs_sub_le (roundHalfUp (gbTotalAccInt M₀ hM16 p * (Lsq : ℤ)) (gbShiftE M') : ℝ)
      (((gbTotalAccInt M₀ hM16 p * (Lsq : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ (gbShiftE M')) (zSig : ℝ)
    linarith
  have hRndEq : roundHalfUp (gbTotalAccInt M₀ hM16 p * (Lsq : ℤ)) (gbShiftE M') = zSig := by
    have habs : |((roundHalfUp (gbTotalAccInt M₀ hM16 p * (Lsq : ℤ)) (gbShiftE M') - zSig : ℤ) : ℝ)| < 1 := by
      simpa using hDiff
    have hcast : ((|roundHalfUp (gbTotalAccInt M₀ hM16 p * (Lsq : ℤ)) (gbShiftE M') - zSig| : ℤ) : ℝ) < (1 : ℤ) := by
      simpa [Int.cast_abs] using habs
    have hlt : |roundHalfUp (gbTotalAccInt M₀ hM16 p * (Lsq : ℤ)) (gbShiftE M') - zSig| < 1 := by
      exact_mod_cast hcast
    have ⟨hlo, hhi⟩ := abs_lt.mp hlt
    omega
  have hzNumEq : zNum = zTot := by dsimp only [zNum]; rw [hRndEq]; dsimp only [zSig]; ring
  rw [hzNumEq, hzTot']

end PrimeDirichletTM2.TM2.AffineCounting
