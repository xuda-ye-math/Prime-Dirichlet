import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import PrimeDirichletTM2.Model.Oracles

/-!
# Core Analytic Engines for Rotated Laplace–Cauchy Quadrature (Lemma 5)

Pure-Mathlib analytic foundations for Paper Definition 3 & Lemma 5 (`lem:quad-decomp`):
1. Elementary exponential, logarithmic, and power bounds (`exp_three_gt_sixteen`,
   `exp_neg_three_mul_le`, `six_mul_le_exp`).
2. Binary bit-decomposition identities (`nat_eq_sum_testBit`, `d_tilde_bit_expansion`,
   `dyadic_top_bit_expansion`, `exp_sum_bits`).
3. Unit-circle Cauchy integral formula combined with `TrefethenWeidemanInterface.periodic_trap`
   (`cauchy_circle_trap`).
4. Rotated Laplace integral `∫ exp(x - e^x u) dx = u⁻¹` combined with
   `TrefethenWeidemanInterface.real_line_trap` and explicit half-open truncation
   `τ ∈ [-3 P₁, log(6 P₁))` on `L₀ = 4 P₁²` nodes (`rotated_laplace_approx`).
5. Multi-factor telescoping product error bound (`norm_prod_sub_prod_le`).
-/

namespace PrimeDirichletTM2.QuadratureMath

open Finset BigOperators MeasureTheory Filter Topology PrimeDirichletTM2.Model

/-! ## Section 1: Elementary Exponential, Logarithmic, and Geometric Bounds -/

theorem exp_three_gt_sixteen : (16 : ℝ) < Real.exp 3 := by
  have h1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h3 : (2.7 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
    pow_lt_pow_left₀ h1 (by norm_num) (by decide)
  rw [← Real.exp_nat_mul] at h3
  norm_num at h3
  linarith

theorem exp_neg_three_mul_le (P : ℕ) :
    Real.exp (-(3 * (P : ℝ))) ≤ (2 : ℝ) ^ (-(4 * (P : ℤ))) := by
  have h16 : (16 : ℝ) ^ P ≤ (Real.exp 3) ^ P :=
    pow_le_pow_left₀ (by norm_num) (le_of_lt exp_three_gt_sixteen) P
  rw [← Real.exp_nat_mul] at h16
  have h16_eq : (16 : ℝ) ^ P = (2 : ℝ) ^ (4 * P) := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_mul]
  rw [h16_eq] at h16
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (4 * P) := by positivity
  have hinv : (Real.exp ((P : ℝ) * 3))⁻¹ ≤ ((2 : ℝ) ^ (4 * P))⁻¹ :=
    inv_anti₀ hpos h16
  rw [← Real.exp_neg] at hinv
  have hpow_z : ((2 : ℝ) ^ (4 * P))⁻¹ = (2 : ℝ) ^ (-(4 * (P : ℤ))) := by
    rw [zpow_neg, show (4 * (P : ℤ)) = ((4 * P : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  rw [hpow_z] at hinv
  simpa [mul_comm] using hinv

theorem six_mul_le_two_pow {P : ℕ} (hP : 16 ≤ P) : 6 * P ≤ 2 ^ P := by
  induction P, hP using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega

theorem six_mul_le_exp {P : ℕ} (hP : 16 ≤ P) : (6 * (P : ℝ)) ≤ Real.exp (P : ℝ) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : (2 : ℝ) ^ P ≤ (Real.exp 1) ^ P := pow_le_pow_left₀ (by norm_num) h2 P
  rw [← Real.exp_nat_mul, mul_one] at hpow
  have hnat : (6 * (P : ℝ)) ≤ (2 : ℝ) ^ P := by exact_mod_cast six_mul_le_two_pow hP
  exact le_trans hnat hpow

theorem log_six_mul_le {P : ℕ} (hP : 16 ≤ P) : Real.log (6 * (P : ℝ)) ≤ (P : ℝ) := by
  have hpos : (0 : ℝ) < 6 * (P : ℝ) := by positivity
  have := Real.log_le_log hpos (six_mul_le_exp hP)
  rwa [Real.log_exp] at this

theorem exp_two_pi_lt : Real.exp (2 * Real.pi) < (2 : ℝ) ^ 12 := by
  have hpi : 2 * Real.pi < 7 := by linarith [Real.pi_lt_d2]
  have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  calc Real.exp (2 * Real.pi) < Real.exp 7 := Real.exp_lt_exp.mpr hpi
    _ = (Real.exp 1) ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
    _ < (3 : ℝ) ^ 7 := pow_lt_pow_left₀ he (le_of_lt (Real.exp_pos 1)) (by decide)
    _ < (2 : ℝ) ^ 12 := by norm_num

theorem exp_three_pi_lt : Real.exp (3 * Real.pi) < (2 : ℝ) ^ 16 := by
  have hpi : 3 * Real.pi < 10 := by linarith [Real.pi_lt_d2]
  have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  calc Real.exp (3 * Real.pi) < Real.exp 10 := Real.exp_lt_exp.mpr hpi
    _ = (Real.exp 1) ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
    _ < (3 : ℝ) ^ 10 := pow_lt_pow_left₀ he (le_of_lt (Real.exp_pos 1)) (by decide)
    _ < (2 : ℝ) ^ 16 := by norm_num

/-! ## Section 2: Binary Bit-Decomposition Identities -/

theorem nat_eq_sum_testBit (n K : ℕ) (h : n < 2 ^ K) :
    n = ∑ j ∈ Finset.range K, if n.testBit j then 2 ^ j else 0 := by
  induction K generalizing n with
  | zero =>
    have hn0 : n = 0 := by omega
    simp [hn0]
  | succ K ih =>
    rw [Finset.sum_range_succ']
    have hdiv_lt : n / 2 < 2 ^ K := by
      have : 2 ^ (K + 1) = 2 * 2 ^ K := by ring
      omega
    have hih := ih (n / 2) hdiv_lt
    have hshift : ∀ j, (n / 2).testBit j = n.testBit (j + 1) := by
      intro j
      rw [Nat.testBit_div_two]
    have hsum : ∑ j ∈ Finset.range K, (if n.testBit (j + 1) then 2 ^ (j + 1) else 0) =
        2 * ∑ j ∈ Finset.range K, (if (n / 2).testBit j then 2 ^ j else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hshift j]
      split_ifs <;> ring
    rw [hsum, ← hih]
    have hbit0 : (if n.testBit 0 then 2 ^ 0 else 0) = n % 2 := by
      simp only [Nat.testBit_zero, pow_zero]
      rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hbit0]
    omega

/-- Paper Eq. (5.9): expanding `d / 2^ℓ` into `ℓ + 2` bitwise signed terms via `d_j = (1 - (-1)^{d_j}) / 2`. -/
theorem d_tilde_bit_expansion {d ℓ : ℕ} (hd : d < 2 ^ (ℓ + 1)) :
    (d : ℂ) / (2 : ℂ) ^ ℓ =
      (1 - (2 : ℂ) ^ (-(ℓ + 1 : ℤ))) -
        ∑ k ∈ Finset.range (ℓ + 1),
          (2 : ℂ) ^ ((k : ℤ) - (ℓ + 1 : ℤ)) * (if d.testBit k then (-1 : ℂ) else 1) := by
  have hd_sum : (d : ℂ) = ∑ k ∈ Finset.range (ℓ + 1), if d.testBit k then (2 : ℂ) ^ k else 0 := by
    have hnat := nat_eq_sum_testBit d (ℓ + 1) hd
    have hcast : (d : ℂ) = ((∑ k ∈ Finset.range (ℓ + 1), if d.testBit k then 2 ^ k else 0 : ℕ) : ℂ) :=
      congrArg (Nat.cast (R := ℂ)) hnat
    rw [hcast, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  have hdiv : (d : ℂ) / (2 : ℂ) ^ ℓ =
      ∑ k ∈ Finset.range (ℓ + 1),
        ((2 : ℂ) ^ ((k : ℤ) - (ℓ + 1 : ℤ)) -
         (2 : ℂ) ^ ((k : ℤ) - (ℓ + 1 : ℤ)) * (if d.testBit k then (-1 : ℂ) else 1)) := by
    rw [hd_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpow_eq : (2 : ℂ) ^ k / (2 : ℂ) ^ ℓ = 2 * (2 : ℂ) ^ ((k : ℤ) - (ℓ + 1 : ℤ)) := by
      rw [← zpow_natCast (2 : ℂ) k, ← zpow_natCast (2 : ℂ) ℓ, ← zpow_sub₀ h2ne,
        show (2 : ℂ) * (2 : ℂ) ^ ((k : ℤ) - (ℓ + 1 : ℤ)) =
          (2 : ℂ) ^ (1 : ℤ) * (2 : ℂ) ^ ((k : ℤ) - (ℓ + 1 : ℤ)) by simp,
        ← zpow_add₀ h2ne]
      congr 1; ring
    by_cases hb : d.testBit k
    · simp only [hb, ite_true, hpow_eq]; ring
    · simp only [hb, Bool.false_eq_true, ite_false, zero_div]; ring
  rw [hdiv, Finset.sum_sub_distrib]
  congr 1
  have hgeom : ∑ k ∈ Finset.range (ℓ + 1), (2 : ℂ) ^ ((k : ℤ) - (ℓ + 1 : ℤ)) =
      (2 : ℂ) ^ (-(ℓ + 1 : ℤ)) * ∑ k ∈ Finset.range (ℓ + 1), (2 : ℂ) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← zpow_natCast (2 : ℂ) k, ← zpow_add₀ h2ne]
    congr 1
  rw [hgeom, geom_sum_eq (by norm_num : (2 : ℂ) ≠ 1)]
  have hinv : (2 : ℂ) ^ (-(ℓ + 1 : ℤ)) * (2 : ℂ) ^ (ℓ + 1) = 1 := by
    rw [← zpow_natCast (2 : ℂ) (ℓ + 1), ← zpow_add₀ h2ne]
    push_cast
    simp
  have hsub : ((2 : ℂ) ^ (ℓ + 1) - 1) / (2 - 1) = (2 : ℂ) ^ (ℓ + 1) - 1 := by norm_num
  rw [hsub, mul_sub, hinv, mul_one]

/-- Top-bit separation for `2^ℓ ≤ m < 2^(ℓ + 1)`: `m / 2^ℓ = 1 + ∑_{j < ℓ} m_j * 2^(j - ℓ)`. -/
theorem dyadic_top_bit_expansion {m ℓ : ℕ} (hm1 : 2 ^ ℓ ≤ m) (hm2 : m < 2 ^ (ℓ + 1)) :
    (m : ℂ) / (2 : ℂ) ^ ℓ =
      1 + ∑ j ∈ Finset.range ℓ, if m.testBit j then (2 : ℂ) ^ ((j : ℤ) - (ℓ : ℤ)) else 0 := by
  have hbit_top : m.testBit ℓ = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hdiv : m / 2 ^ ℓ = 1 := by
      have h1 : 1 ≤ m / 2 ^ ℓ := Nat.div_pos hm1 (by positivity)
      have h2 : m / 2 ^ ℓ < 2 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        simpa [pow_succ, mul_comm] using hm2
      omega
    simp [hdiv]
  have hm_sum := nat_eq_sum_testBit m (ℓ + 1) hm2
  rw [Finset.sum_range_succ] at hm_sum
  simp only [hbit_top, ite_true] at hm_sum
  have hcast : (m : ℂ) =
      (∑ j ∈ Finset.range ℓ, if m.testBit j then (2 : ℂ) ^ j else 0) + (2 : ℂ) ^ ℓ := by
    have h1 := congrArg (Nat.cast (R := ℂ)) hm_sum
    rw [Nat.cast_add, Nat.cast_sum, Nat.cast_pow] at h1
    rw [h1]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  have h2pne : (2 : ℂ) ^ ℓ ≠ 0 := pow_ne_zero ℓ h2ne
  rw [hcast, add_div, div_self h2pne, add_comm, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [← zpow_natCast (2 : ℂ) j, ← zpow_natCast (2 : ℂ) ℓ, ← zpow_sub₀ h2ne]
  · simp

theorem exp_sum_bits (n K : ℕ) (f : ℕ → ℂ) :
    Complex.exp (∑ j ∈ Finset.range K, if n.testBit j then f j else 0) =
      ∏ j ∈ Finset.range K, if n.testBit j then Complex.exp (f j) else 1 := by
  rw [Complex.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-! ## Section 3: Cauchy Integral Formula + Periodic Trapezoidal Rule -/

/-- Exact unit-circle Cauchy representation in angular form `θ ∈ [0, 2π]`. -/
theorem cauchy_circle_integral_eq {F : ℂ → ℂ} {c w : ℂ}
    (hF : DiffContOnCl ℂ F (Metric.ball c 1)) (hw : w ∈ Metric.ball c 1) :
    F w = (1 / (2 * Real.pi : ℂ)) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        F (c + Complex.exp (Complex.I * (θ : ℂ))) * Complex.exp (Complex.I * (θ : ℂ)) /
          (c + Complex.exp (Complex.I * (θ : ℂ)) - w) := by
  have hcauchy := hF.circleIntegral_sub_inv_smul hw
  rw [circleIntegral] at hcauchy
  have hI_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
    exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos))
  have hint_eq :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (circleMap c 1) θ • (circleMap c 1 θ - w)⁻¹ • F (circleMap c 1 θ)) =
      Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        F (c + Complex.exp (Complex.I * (θ : ℂ))) * Complex.exp (Complex.I * (θ : ℂ)) /
          (c + Complex.exp (Complex.I * (θ : ℂ)) - w) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [deriv_circleMap, circleMap, smul_eq_mul, Complex.ofReal_one, one_mul, mul_comm (θ : ℂ) Complex.I]
    ring
  rw [hint_eq, smul_eq_mul] at hcauchy
  have hmul : (2 * (Real.pi : ℂ)) * F w =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        F (c + Complex.exp (Complex.I * (θ : ℂ))) * Complex.exp (Complex.I * (θ : ℂ)) /
          (c + Complex.exp (Complex.I * (θ : ℂ)) - w) := by
    have h1 : Complex.I * ((2 * (Real.pi : ℂ)) * F w) =
        Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          F (c + Complex.exp (Complex.I * (θ : ℂ))) * Complex.exp (Complex.I * (θ : ℂ)) /
            (c + Complex.exp (Complex.I * (θ : ℂ)) - w) := by
      calc Complex.I * ((2 * (Real.pi : ℂ)) * F w) = (2 * (Real.pi : ℂ) * Complex.I) * F w := by ring
        _ = _ := hcauchy.symm
    exact mul_left_cancel₀ Complex.I_ne_zero h1
  rw [← hmul]
  field_simp [h2pi_ne]

/-- Unit-circle Cauchy integral discretized by `L`-node periodic trapezoidal rule via
`TrefethenWeidemanInterface.periodic_trap`. -/
theorem cauchy_circle_trap (hTW : TrefethenWeidemanInterface)
    {F : ℂ → ℂ} {c w : ℂ} {a B : ℝ} {L : ℕ}
    (ha : 0 < a) (hB : 0 ≤ B) (hL : 1 ≤ L)
    (hF : DiffContOnCl ℂ F (Metric.ball c 1)) (hw : w ∈ Metric.ball c 1)
    (hdiff : DifferentiableOn ℂ
      (fun z : ℂ => F (c + Complex.exp (Complex.I * z)) * Complex.exp (Complex.I * z) /
        (c + Complex.exp (Complex.I * z) - w)) {z : ℂ | |z.im| < a})
    (hbdd : ∀ z : ℂ, |z.im| ≤ a →
      ‖F (c + Complex.exp (Complex.I * z)) * Complex.exp (Complex.I * z) /
        (c + Complex.exp (Complex.I * z) - w)‖ ≤ B) :
    ‖(1 / (L : ℂ)) * ∑ n ∈ Finset.range L,
        F (c + Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) / (L : ℝ) : ℝ) : ℂ))) *
          Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) / (L : ℝ) : ℝ) : ℂ)) /
          (c + Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) / (L : ℝ) : ℝ) : ℂ)) - w) -
      F w‖ ≤ 2 * B / (Real.exp (a * (L : ℝ)) - 1) := by
  let g : ℂ → ℂ := fun z =>
    F (c + Complex.exp (Complex.I * z)) * Complex.exp (Complex.I * z) /
      (c + Complex.exp (Complex.I * z) - w)
  have hper : ∀ z : ℂ, g (z + (2 * Real.pi : ℂ)) = g z := by
    intro z
    dsimp only [g]
    have hexp : Complex.exp (Complex.I * (z + (2 * Real.pi : ℂ))) = Complex.exp (Complex.I * z) := by
      rw [mul_add, Complex.exp_add, show Complex.I * (2 * (Real.pi : ℂ)) = 2 * Real.pi * Complex.I by ring,
        Complex.exp_two_pi_mul_I, mul_one]
    rw [hexp]
  have htrap := hTW.periodic_trap ha hB hL hper hdiff hbdd
  have hEq := cauchy_circle_integral_eq hF hw
  simpa [g, hEq] using htrap

/-! ## Section 4: Rotated Laplace Integral and Truncated Real-Line Trapezoidal Rule -/

/-- Laplace node count `L₀(P₁) := 4 P₁²` (Paper Lemma 5, `L₀ = Θ(P₁²)`). -/
def laplaceL0 (P : ℕ) : ℕ := 4 * P ^ 2

/-- Laplace mesh step `η(P₁) := (3 P₁ + log(6 P₁)) / L₀(P₁)` on `τ ∈ [-3 P₁, log(6 P₁))`. -/
noncomputable def laplaceEta (P : ℕ) : ℝ :=
  (3 * (P : ℝ) + Real.log (6 * (P : ℝ))) / (laplaceL0 P : ℝ)

/-- Mesh point `τ_ν := -3 P₁ + ν η`. -/
noncomputable def laplaceTau (P : ℕ) (ν : ℕ) : ℝ :=
  -(3 * (P : ℝ)) + (ν : ℝ) * laplaceEta P

/-- Exponential quadrature node `t_ν := exp(τ_ν) ∈ (0, 6 P₁)`. -/
noncomputable def laplaceNode (P : ℕ) (ν : ℕ) : ℝ :=
  Real.exp (laplaceTau P ν)

theorem laplaceEta_bounds {P : ℕ} (hP : 16 ≤ P) :
    3 / (4 * (P : ℝ)) ≤ laplaceEta P ∧ laplaceEta P ≤ 1 / (P : ℝ) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hL0_pos : (0 : ℝ) < (laplaceL0 P : ℝ) := by
    unfold laplaceL0; positivity
  have hlog_pos : 0 < Real.log (6 * (P : ℝ)) := by
    apply Real.log_pos
    have : (16 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
    linarith
  have hlog_le : Real.log (6 * (P : ℝ)) ≤ (P : ℝ) := log_six_mul_le hP
  unfold laplaceEta laplaceL0
  push_cast
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · rw [div_le_div_iff₀ (by positivity) hP_pos]
    nlinarith

theorem laplaceEta_pos {P : ℕ} (hP : 16 ≤ P) : 0 < laplaceEta P := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  exact lt_of_lt_of_le (by positivity) (laplaceEta_bounds hP).1

theorem laplaceNode_pos (P ν : ℕ) : 0 < laplaceNode P ν :=
  Real.exp_pos _

theorem laplaceNode_lt {P ν : ℕ} (hP : 16 ≤ P) (hν : ν < laplaceL0 P) :
    laplaceNode P ν < 6 * (P : ℝ) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hL0_ne : (laplaceL0 P : ℝ) ≠ 0 := by
    unfold laplaceL0; positivity
  have hη_pos : 0 < laplaceEta P := laplaceEta_pos hP
  have hν_lt : (ν : ℝ) < (laplaceL0 P : ℝ) := by exact_mod_cast hν
  have htau_lt : laplaceTau P ν < Real.log (6 * (P : ℝ)) := by
    unfold laplaceTau
    have hmul : (ν : ℝ) * laplaceEta P < (laplaceL0 P : ℝ) * laplaceEta P :=
      mul_lt_mul_of_pos_right hν_lt hη_pos
    have htop : (laplaceL0 P : ℝ) * laplaceEta P = 3 * (P : ℝ) + Real.log (6 * (P : ℝ)) := by
      unfold laplaceEta
      field_simp [hL0_ne]
    linarith
  unfold laplaceNode
  calc Real.exp (laplaceTau P ν) < Real.exp (Real.log (6 * (P : ℝ))) := Real.exp_lt_exp.mpr htau_lt
    _ = 6 * (P : ℝ) := Real.exp_log (by positivity)

/-- Dominating function `h_dom(x) = e^x exp(-e^x / 5)` on the strip `|Im τ| ≤ π/4`. -/
noncomputable def laplaceDom (x : ℝ) : ℝ :=
  Real.exp x * Real.exp (-(1 / 5 : ℝ) * Real.exp x)

theorem laplaceDom_nonneg (x : ℝ) : 0 ≤ laplaceDom x := by
  unfold laplaceDom; positivity

theorem hasDerivAt_neg_five_exp (x : ℝ) :
    HasDerivAt (fun t : ℝ => -(5 : ℝ) * Real.exp (-(1 / 5 : ℝ) * Real.exp t)) (laplaceDom x) x := by
  have h1 : HasDerivAt (fun t : ℝ => -(1 / 5 : ℝ) * Real.exp t) (-(1 / 5 : ℝ) * Real.exp x) x :=
    (Real.hasDerivAt_exp x).const_mul (-(1 / 5 : ℝ))
  have h2 := h1.exp
  have h3 := h2.const_mul (-(5 : ℝ))
  convert h3 using 1
  unfold laplaceDom
  ring

theorem laplaceDom_integrable : Integrable laplaceDom := by
  have hcont : Continuous laplaceDom :=
    Real.continuous_exp.mul (Real.continuous_exp.comp (continuous_const.mul Real.continuous_exp))
  refine MeasureTheory.integrable_of_intervalIntegral_norm_bounded (I := 5)
    (fun n : ℕ => hcont.integrableOn_Ioc) (a := fun n : ℕ => -(n : ℝ)) (b := fun n : ℕ => (n : ℝ))
    (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    tendsto_natCast_atTop_atTop
    (Filter.Eventually.of_forall fun n => ?_)
  have hle : -(n : ℝ) ≤ (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hint_eq : (∫ x in (-(n : ℝ))..(n : ℝ), ‖laplaceDom x‖) =
      (-(5 : ℝ) * Real.exp (-(1 / 5 : ℝ) * Real.exp (n : ℝ))) -
      (-(5 : ℝ) * Real.exp (-(1 / 5 : ℝ) * Real.exp (-(n : ℝ)))) := by
    have hnorm : ∀ x, ‖laplaceDom x‖ = laplaceDom x := fun x =>
      Real.norm_of_nonneg (laplaceDom_nonneg x)
    simp_rw [hnorm]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hasDerivAt_neg_five_exp x) (hcont.intervalIntegrable _ _)
  rw [hint_eq]
  have h1 : 0 < Real.exp (-(1 / 5 : ℝ) * Real.exp (n : ℝ)) := Real.exp_pos _
  have h2 : Real.exp (-(1 / 5 : ℝ) * Real.exp (-(n : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [Real.exp_pos (-(n : ℝ))])
  linarith

theorem integral_laplaceDom : (∫ x : ℝ, laplaceDom x) = 5 := by
  have hF_bot : Tendsto (fun t : ℝ => -(5 : ℝ) * Real.exp (-(1 / 5 : ℝ) * Real.exp t)) atBot (𝓝 (-(5 : ℝ))) := by
    have h0 : Tendsto (fun t : ℝ => -(1 / 5 : ℝ) * Real.exp t) atBot (𝓝 0) := by
      simpa using Real.tendsto_exp_atBot.const_mul (-(1 / 5 : ℝ))
    simpa using (Real.continuous_exp.tendsto 0 |>.comp h0).const_mul (-(5 : ℝ))
  have hF_top : Tendsto (fun t : ℝ => -(5 : ℝ) * Real.exp (-(1 / 5 : ℝ) * Real.exp t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => -(1 / 5 : ℝ) * Real.exp t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by norm_num) Real.tendsto_exp_atTop
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (-(5 : ℝ))
  have hEq := MeasureTheory.integral_of_hasDerivAt_of_tendsto
    hasDerivAt_neg_five_exp laplaceDom_integrable hF_bot hF_top
  linarith

/-- Strip lower bound: for `u = r (1 + ζ)` with `r ≥ 1`, `‖ζ‖ ≤ 1/2`, and `|Im z| ≤ π/4`,
`Re(exp z * u) ≥ (1 / 5) * exp(z.re)`. -/
theorem re_exp_mul_ge_fifth {r : ℝ} {ζ z : ℂ} (hr : 1 ≤ r) (hζ : ‖ζ‖ ≤ 1 / 2)
    (hz : |z.im| ≤ Real.pi / 4) :
    (1 / 5 : ℝ) * Real.exp z.re ≤ (Complex.exp z * ((r : ℂ) * (1 + ζ))).re := by
  have hcos : Real.sqrt 2 / 2 ≤ Real.cos z.im := by
    have h1 : |z.im| ≤ Real.pi := le_trans hz (by linarith [Real.pi_pos])
    rw [← Real.cos_abs z.im, ← Real.cos_pi_div_four]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg _, h1⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ hz
  have hsqrt : (7 / 5 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hfactor : (Complex.exp z * ((r : ℂ) * (1 + ζ))).re =
      Real.exp z.re * r * (Real.cos z.im + (Complex.exp (Complex.I * (z.im : ℂ)) * ζ).re) := by
    have hz_split : Complex.exp z = (Real.exp z.re : ℂ) * Complex.exp (Complex.I * (z.im : ℂ)) := by
      have : z = (z.re : ℂ) + Complex.I * (z.im : ℂ) := by
        apply Complex.ext <;> simp
      conv_lhs => rw [this, Complex.exp_add, ← Complex.ofReal_exp]
    rw [hz_split]
    have hmul : (Real.exp z.re : ℂ) * Complex.exp (Complex.I * (z.im : ℂ)) * ((r : ℂ) * (1 + ζ)) =
        ((Real.exp z.re * r : ℝ) : ℂ) *
          (Complex.exp (Complex.I * (z.im : ℂ)) + Complex.exp (Complex.I * (z.im : ℂ)) * ζ) := by
      push_cast; ring
    rw [hmul, Complex.re_ofReal_mul, Complex.add_re]
    have hcos_eq : (Complex.exp (Complex.I * (z.im : ℂ))).re = Real.cos z.im := by
      rw [mul_comm, Complex.exp_mul_I]
      simp [Complex.cos_ofReal_re]
    rw [hcos_eq]
  have hre_ζ : -(1 / 2 : ℝ) ≤ (Complex.exp (Complex.I * (z.im : ℂ)) * ζ).re := by
    have h1 : |(Complex.exp (Complex.I * (z.im : ℂ)) * ζ).re| ≤ 1 / 2 := by
      calc |(Complex.exp (Complex.I * (z.im : ℂ)) * ζ).re|
          ≤ ‖Complex.exp (Complex.I * (z.im : ℂ)) * ζ‖ := Complex.abs_re_le_norm _
        _ = ‖Complex.exp (Complex.I * (z.im : ℂ))‖ * ‖ζ‖ := norm_mul _ _
        _ = 1 * ‖ζ‖ := by rw [Complex.norm_exp]; simp
        _ ≤ 1 / 2 := by linarith
    linarith [(abs_le.mp h1).1]
  rw [hfactor]
  have hinner : (1 / 5 : ℝ) ≤ Real.cos z.im + (Complex.exp (Complex.I * (z.im : ℂ)) * ζ).re := by
    linarith
  have hprod : (1 / 5 : ℝ) ≤ r * (Real.cos z.im + (Complex.exp (Complex.I * (z.im : ℂ)) * ζ).re) := by
    have h1 := mul_le_mul hr hinner (by norm_num) (by linarith)
    linarith
  have hexp_pos : 0 ≤ Real.exp z.re := le_of_lt (Real.exp_pos _)
  rw [mul_assoc]
  have := mul_le_mul_of_nonneg_left hprod hexp_pos
  linarith

/-- Exact Laplace integral `∫ exp(x - e^x u) dx = u⁻¹` for `u = r (1 + ζ)` with `r ≥ 1, ‖ζ‖ ≤ 1/2`. -/
theorem integral_laplace_exact {r : ℝ} {ζ : ℂ} (hr : 1 ≤ r) (hζ : ‖ζ‖ ≤ 1 / 2) :
    (∫ x : ℝ, Complex.exp ((x : ℂ) - Complex.exp (x : ℂ) * ((r : ℂ) * (1 + ζ)))) =
      ((r : ℂ) * (1 + ζ))⁻¹ := by
  set u : ℂ := (r : ℂ) * (1 + ζ)
  have hu_re : (1 / 2 : ℝ) ≤ u.re := by
    have h1 : |ζ.re| ≤ 1 / 2 := le_trans (Complex.abs_re_le_norm ζ) hζ
    have h2 : u.re = r * (1 + ζ.re) := by simp [u]
    rw [h2]; nlinarith [(abs_le.mp h1).1]
  have hu_ne : u ≠ 0 := by
    intro h0; rw [h0] at hu_re; simp at hu_re; linarith
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ => -u⁻¹ * Complex.exp (-Complex.exp (t : ℂ) * u))
        (Complex.exp ((x : ℂ) - Complex.exp (x : ℂ) * u)) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => Complex.exp (t : ℂ)) (Complex.exp (x : ℂ)) x := by
      simpa using h1.cexp
    have h3 : HasDerivAt (fun t : ℝ => -Complex.exp (t : ℂ) * u) (-(Complex.exp (x : ℂ) * u)) x := by
      simpa [neg_mul] using (h2.neg.mul_const u)
    have h4 := h3.cexp.const_mul (-u⁻¹)
    convert h4 using 1
    rw [Complex.exp_sub]
    field_simp [hu_ne]
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hint : Integrable (fun x : ℝ => Complex.exp ((x : ℂ) - Complex.exp (x : ℂ) * u)) := by
    refine laplaceDom_integrable.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
    · exact (Complex.continuous_exp.comp
        (Complex.continuous_ofReal.sub
          ((Complex.continuous_exp.comp Complex.continuous_ofReal).mul continuous_const))).aestronglyMeasurable
    · rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re]
      have hre := re_exp_mul_ge_fifth hr hζ (z := (x : ℂ)) (by simp; linarith [Real.pi_pos])
      simp only [Complex.ofReal_re] at hre
      rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (le_of_lt (Real.exp_pos _))
  have hbot : Tendsto (fun t : ℝ => -u⁻¹ * Complex.exp (-Complex.exp (t : ℂ) * u)) atBot (𝓝 (-u⁻¹)) := by
    have h0 : Tendsto (fun t : ℝ => -Complex.exp (t : ℂ) * u) atBot (𝓝 0) := by
      have he : Tendsto (fun t : ℝ => Complex.exp (t : ℂ)) atBot (𝓝 0) := by
        have hcomp := (Complex.continuous_ofReal.tendsto 0).comp Real.tendsto_exp_atBot
        simpa only [Function.comp_def, Complex.ofReal_exp, Complex.ofReal_zero] using hcomp
      simpa using (he.neg.mul_const u)
    simpa using ((Complex.continuous_exp.tendsto 0).comp h0).const_mul (-u⁻¹)
  have htop : Tendsto (fun t : ℝ => -u⁻¹ * Complex.exp (-Complex.exp (t : ℂ) * u)) atTop (𝓝 0) := by
    have hnorm : Tendsto (fun t : ℝ => ‖Complex.exp (-Complex.exp (t : ℂ) * u)‖) atTop (𝓝 0) := by
      have heq : (fun t : ℝ => ‖Complex.exp (-Complex.exp (t : ℂ) * u)‖) =
          (fun t : ℝ => Real.exp (-(u.re) * Real.exp t)) := by
        ext t
        rw [Complex.norm_exp, neg_mul, Complex.neg_re, ← Complex.ofReal_exp, Complex.re_ofReal_mul]
        ring_nf
      rw [heq]
      exact Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (by linarith) Real.tendsto_exp_atTop)
    have hzero : Tendsto (fun t : ℝ => Complex.exp (-Complex.exp (t : ℂ) * u)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
    simpa using hzero.const_mul (-u⁻¹)
  have hEq := MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop
  simpa using hEq

private theorem laplace_real_norm_le {u : ℂ} (hu : (1 / 2 : ℝ) ≤ u.re) (x : ℝ) :
    ‖Complex.exp ((x : ℂ) - Complex.exp (x : ℂ) * u)‖ ≤
      Real.exp x * Real.exp (-(1 / 2 : ℝ) * Real.exp x) := by
  rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re, ← Complex.ofReal_exp,
    Complex.re_ofReal_mul, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (le_of_lt (Real.exp_pos _))
  nlinarith [Real.exp_pos x]

/-- Left discrete tail (`k < 0`) of the truncated Laplace trapezoidal sum. -/
private theorem laplace_left_tail {P : ℕ} (hP : 16 ≤ P) {u : ℂ} (hu : (1 / 2 : ℝ) ≤ u.re) :
    let f : ℂ → ℂ := fun z => Complex.exp (z - Complex.exp z * u)
    let η := laplaceEta P
    let shift := -(3 * (P : ℝ))
    Summable (fun m : ℕ => f ((shift + ((-(m + 1 : ℕ) : ℤ) : ℝ) * η : ℝ) : ℂ)) ∧
      η * ∑' m : ℕ, ‖f ((shift + ((-(m + 1 : ℕ) : ℤ) : ℝ) * η : ℝ) : ℂ)‖ ≤
        Real.exp (-(3 * (P : ℝ))) := by
  intro f η shift
  have hη_pos : 0 < η := laplaceEta_pos hP
  have hleft_le : ∀ m : ℕ, ‖f ((shift + ((-(m + 1 : ℕ) : ℤ) : ℝ) * η : ℝ) : ℂ)‖ ≤
      Real.exp (-(3 * (P : ℝ))) * (Real.exp (-η)) ^ (m + 1) := by
    intro m
    have h1 := laplace_real_norm_le hu (shift + ((-(m + 1 : ℕ) : ℤ) : ℝ) * η)
    have h2 : Real.exp (-(1 / 2 : ℝ) * Real.exp (shift + ((-(m + 1 : ℕ) : ℤ) : ℝ) * η)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.exp_pos (shift + ((-(m + 1 : ℕ) : ℤ) : ℝ) * η)])
    have h3 : Real.exp (shift + ((-(m + 1 : ℕ) : ℤ) : ℝ) * η) =
        Real.exp (-(3 * (P : ℝ))) * (Real.exp (-η)) ^ (m + 1) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; simp [shift]; ring
    nlinarith [Real.exp_pos (shift + ((-(m + 1 : ℕ) : ℤ) : ℝ) * η)]
  have hleft_sum : Summable (fun m : ℕ => Real.exp (-(3 * (P : ℝ))) * (Real.exp (-η)) ^ (m + 1)) := by
    have hr : Real.exp (-η) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    exact (((summable_geometric_of_lt_one (le_of_lt (Real.exp_pos _)) hr).mul_left
      (Real.exp (-η))).mul_left (Real.exp (-(3 * (P : ℝ))))).congr fun m => by rw [pow_succ']
  have hsum_norm := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hleft_le hleft_sum
  refine ⟨Summable.of_norm hsum_norm, ?_⟩
  have hle := hsum_norm.tsum_le_tsum hleft_le hleft_sum
  have hgeom : ∑' m : ℕ, Real.exp (-(3 * (P : ℝ))) * (Real.exp (-η)) ^ (m + 1) =
      Real.exp (-(3 * (P : ℝ))) * (Real.exp (-η) * (1 - Real.exp (-η))⁻¹) := by
    rw [tsum_mul_left]; congr 1
    have : (fun m : ℕ => (Real.exp (-η)) ^ (m + 1)) = (fun m : ℕ => Real.exp (-η) * (Real.exp (-η)) ^ m) := by
      ext m; rw [pow_succ']
    rw [this, tsum_mul_left, tsum_geometric_of_lt_one (le_of_lt (Real.exp_pos _))
      (Real.exp_lt_one_iff.mpr (by linarith))]
  rw [hgeom] at hle
  have hfrac : η * (Real.exp (-η) * (1 - Real.exp (-η))⁻¹) ≤ 1 := by
    have h1 : 1 + η ≤ Real.exp η := by linarith [Real.add_one_le_exp η]
    have hpos1 : 0 < 1 - Real.exp (-η) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have hmul_eq : Real.exp (-η) * Real.exp η = 1 := by rw [← Real.exp_add]; simp
    rw [← mul_assoc, ← div_eq_mul_inv, div_le_one hpos1]
    have : η * Real.exp (-η) ≤ 1 - Real.exp (-η) ↔ (1 + η) * Real.exp (-η) ≤ 1 := by
      constructor <;> intro h <;> linarith
    rw [this]
    calc (1 + η) * Real.exp (-η) ≤ Real.exp η * Real.exp (-η) :=
          mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
      _ = 1 := by rw [mul_comm, hmul_eq]
  calc η * ∑' m : ℕ, ‖f ((shift + ((-(m + 1 : ℕ) : ℤ) : ℝ) * η : ℝ) : ℂ)‖
      ≤ η * (Real.exp (-(3 * (P : ℝ))) * (Real.exp (-η) * (1 - Real.exp (-η))⁻¹)) :=
        mul_le_mul_of_nonneg_left hle (le_of_lt hη_pos)
    _ = Real.exp (-(3 * (P : ℝ))) * (η * (Real.exp (-η) * (1 - Real.exp (-η))⁻¹)) := by ring
    _ ≤ Real.exp (-(3 * (P : ℝ))) * 1 := mul_le_mul_of_nonneg_left hfrac (le_of_lt (Real.exp_pos _))
    _ = Real.exp (-(3 * (P : ℝ))) := mul_one _

/-- Pointwise geometric domination for the right discrete tail (`k = L₀ + m`). -/
private theorem laplace_right_tail_term {P : ℕ} (hP : 16 ≤ P) {u : ℂ} (hu : (1 / 2 : ℝ) ≤ u.re)
    (m : ℕ) :
    let f : ℂ → ℂ := fun z => Complex.exp (z - Complex.exp z * u)
    let η := laplaceEta P
    ‖f ((-(3 * (P : ℝ)) + ((laplaceL0 P + m : ℕ) : ℝ) * η : ℝ) : ℂ)‖ ≤
      Real.exp (-(3 * (P : ℝ))) *
        (6 * (P : ℝ) * (Real.exp (-(3 * (P : ℝ) * η))) ^ m +
          4 * (Real.exp (-((3 / 2 : ℝ) * (P : ℝ) * η))) ^ m) := by
  intro f η
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hL0_ne : (laplaceL0 P : ℝ) ≠ 0 := by unfold laplaceL0; positivity
  have htau : -(3 * (P : ℝ)) + ((laplaceL0 P + m : ℕ) : ℝ) * η = Real.log (6 * (P : ℝ)) + (m : ℝ) * η := by
    have htop : (laplaceL0 P : ℝ) * η = 3 * (P : ℝ) + Real.log (6 * (P : ℝ)) := by
      dsimp only [η]; unfold laplaceEta; field_simp [hL0_ne]
    push_cast; linarith
  have ht : Real.exp (-(3 * (P : ℝ)) + ((laplaceL0 P + m : ℕ) : ℝ) * η) =
      6 * (P : ℝ) * Real.exp ((m : ℝ) * η) := by
    rw [htau, Real.exp_add, Real.exp_log (by positivity)]
  set δ : ℝ := 6 * (P : ℝ) * (Real.exp ((m : ℝ) * η) - 1)
  have hδ_ge : 6 * (P : ℝ) * ((m : ℝ) * η) ≤ δ :=
    mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ((m : ℝ) * η)]) (by positivity)
  have hδ_nonneg : 0 ≤ δ :=
    le_trans (mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (le_of_lt (laplaceEta_pos hP)))) hδ_ge
  have ht_eq : Real.exp (-(3 * (P : ℝ)) + ((laplaceL0 P + m : ℕ) : ℝ) * η) = 6 * (P : ℝ) + δ := by
    rw [ht]; dsimp only [δ]; ring
  have h1 := laplace_real_norm_le hu (-(3 * (P : ℝ)) + ((laplaceL0 P + m : ℕ) : ℝ) * η)
  rw [ht_eq] at h1
  have hexp_split : Real.exp (-(1 / 2 : ℝ) * (6 * (P : ℝ) + δ)) =
      Real.exp (-(3 * (P : ℝ))) * Real.exp (-(δ / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_split] at h1
  have hterm1 : Real.exp (-(δ / 2)) ≤ (Real.exp (-(3 * (P : ℝ) * η))) ^ m := by
    rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by nlinarith)
  have hterm2 : δ * Real.exp (-(δ / 2)) ≤ 4 * (Real.exp (-((3 / 2 : ℝ) * (P : ℝ) * η))) ^ m := by
    have hmul4 : δ * Real.exp (-(δ / 4)) ≤ 4 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      linarith [Real.add_one_le_exp (δ / 4)]
    have hexp_half : Real.exp (-(δ / 2)) = Real.exp (-(δ / 4)) * Real.exp (-(δ / 4)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hdec : Real.exp (-(δ / 4)) ≤ (Real.exp (-((3 / 2 : ℝ) * (P : ℝ) * η))) ^ m := by
      rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by nlinarith)
    calc δ * Real.exp (-(δ / 2)) = (δ * Real.exp (-(δ / 4))) * Real.exp (-(δ / 4)) := by rw [hexp_half]; ring
      _ ≤ 4 * Real.exp (-(δ / 4)) := mul_le_mul_of_nonneg_right hmul4 (le_of_lt (Real.exp_pos _))
      _ ≤ 4 * (Real.exp (-((3 / 2 : ℝ) * (P : ℝ) * η))) ^ m := mul_le_mul_of_nonneg_left hdec (by norm_num)
  calc ‖f ((-(3 * (P : ℝ)) + ((laplaceL0 P + m : ℕ) : ℝ) * η : ℝ) : ℂ)‖
      ≤ (6 * (P : ℝ) + δ) * (Real.exp (-(3 * (P : ℝ))) * Real.exp (-(δ / 2))) := h1
    _ = Real.exp (-(3 * (P : ℝ))) * (6 * (P : ℝ) * Real.exp (-(δ / 2)) + δ * Real.exp (-(δ / 2))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hterm1 (by positivity)) hterm2)
        (le_of_lt (Real.exp_pos _))

/-- Right discrete tail (`k ≥ L₀`, including omitted endpoint `τ_{L₀} = log(6 P₁)`). -/
private theorem laplace_right_tail {P : ℕ} (hP : 16 ≤ P) {u : ℂ} (hu : (1 / 2 : ℝ) ≤ u.re) :
    let f : ℂ → ℂ := fun z => Complex.exp (z - Complex.exp z * u)
    let η := laplaceEta P
    let shift := -(3 * (P : ℝ))
    Summable (fun m : ℕ => f ((shift + ((laplaceL0 P + m : ℕ) : ℝ) * η : ℝ) : ℂ)) ∧
      η * ∑' m : ℕ, ‖f ((shift + ((laplaceL0 P + m : ℕ) : ℝ) * η : ℝ) : ℂ)‖ ≤
        20 * Real.exp (-(3 * (P : ℝ))) := by
  intro f η shift
  have hη_bounds := laplaceEta_bounds hP
  have hη_pos : 0 < η := laplaceEta_pos hP
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  set r₁ : ℝ := Real.exp (-(3 * (P : ℝ) * η))
  set r₂ : ℝ := Real.exp (-((3 / 2 : ℝ) * (P : ℝ) * η))
  have hr₂_le : r₂ ≤ 1 / 2 := by
    have h1 : 1 ≤ (3 / 2 : ℝ) * (P : ℝ) * η := by
      have hmul := mul_le_mul_of_nonneg_left hη_bounds.1 (by positivity : 0 ≤ (3 / 2 : ℝ) * (P : ℝ))
      have hsimp : (3 / 2 : ℝ) * (P : ℝ) * (3 / (4 * (P : ℝ))) = 9 / 8 := by
        field_simp [ne_of_gt hP_pos]; ring
      linarith
    have h3 : Real.exp (-((3 / 2 : ℝ) * (P : ℝ) * η)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg 1] at h3
    exact le_trans h3 (by rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith [Real.exp_one_gt_d9])
  have hr₁_le : r₁ ≤ 1 / 2 := le_trans (Real.exp_le_exp.mpr (by nlinarith)) hr₂_le
  have hsum_r₁ : Summable (fun m : ℕ => 6 * (P : ℝ) * r₁ ^ m) :=
    (summable_geometric_of_lt_one (le_of_lt (Real.exp_pos _)) (by linarith)).mul_left _
  have hsum_r₂ : Summable (fun m : ℕ => (4 : ℝ) * r₂ ^ m) :=
    (summable_geometric_of_lt_one (le_of_lt (Real.exp_pos _)) (by linarith)).mul_left _
  have hright_sum : Summable (fun m : ℕ => Real.exp (-(3 * (P : ℝ))) * (6 * (P : ℝ) * r₁ ^ m + 4 * r₂ ^ m)) :=
    (hsum_r₁.add hsum_r₂).mul_left _
  have hright_le := fun m => laplace_right_tail_term hP hu m
  have hsum_norm := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hright_le hright_sum
  refine ⟨Summable.of_norm hsum_norm, ?_⟩
  have hle := hsum_norm.tsum_le_tsum hright_le hright_sum
  have hcalc : ∑' m : ℕ, Real.exp (-(3 * (P : ℝ))) * (6 * (P : ℝ) * r₁ ^ m + 4 * r₂ ^ m) =
      Real.exp (-(3 * (P : ℝ))) * (6 * (P : ℝ) * (1 - r₁)⁻¹ + 4 * (1 - r₂)⁻¹) := by
    rw [tsum_mul_left, hsum_r₁.tsum_add hsum_r₂, tsum_mul_left, tsum_mul_left,
      tsum_geometric_of_lt_one (le_of_lt (Real.exp_pos _)) (by linarith),
      tsum_geometric_of_lt_one (le_of_lt (Real.exp_pos _)) (by linarith)]
  rw [hcalc] at hle
  have hinv₁ : (1 - r₁)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hinv₂ : (1 - r₂)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hηP : η * (6 * (P : ℝ)) ≤ 6 := by
    have := mul_le_mul_of_nonneg_right hη_bounds.2 (by positivity : 0 ≤ 6 * (P : ℝ))
    have hsimp : (1 / (P : ℝ)) * (6 * (P : ℝ)) = 6 := by field_simp [ne_of_gt hP_pos]
    linarith
  have hη4 : η * 4 ≤ 4 := by
    have : η ≤ 1 := le_trans hη_bounds.2 (by rw [div_le_one hP_pos]; exact_mod_cast (by omega : 1 ≤ P))
    linarith
  calc η * ∑' m : ℕ, ‖f ((shift + ((laplaceL0 P + m : ℕ) : ℝ) * η : ℝ) : ℂ)‖
      ≤ η * (Real.exp (-(3 * (P : ℝ))) * (6 * (P : ℝ) * (1 - r₁)⁻¹ + 4 * (1 - r₂)⁻¹)) :=
        mul_le_mul_of_nonneg_left hle (le_of_lt hη_pos)
    _ = Real.exp (-(3 * (P : ℝ))) * (η * (6 * (P : ℝ)) * (1 - r₁)⁻¹ + η * 4 * (1 - r₂)⁻¹) := by ring
    _ ≤ Real.exp (-(3 * (P : ℝ))) * (6 * 2 + 4 * 2) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul hηP hinv₁ (inv_nonneg.mpr (by linarith)) (by norm_num))
          (mul_le_mul hη4 hinv₂ (inv_nonneg.mpr (by linarith)) (by norm_num)))
          (le_of_lt (Real.exp_pos _))
    _ = 20 * Real.exp (-(3 * (P : ℝ))) := by ring

/-- Combined tail bound for the truncated real-line trapezoidal sum over `k < 0` and `k ≥ L₀`. -/
private theorem laplace_tail_bound {P : ℕ} (hP : 16 ≤ P) {u : ℂ} (hu : (1 / 2 : ℝ) ≤ u.re) :
    let f : ℂ → ℂ := fun z => Complex.exp (z - Complex.exp z * u)
    let η := laplaceEta P
    let shift := -(3 * (P : ℝ))
    ‖(η : ℂ) * (∑' k : ℤ, f ((shift + (k : ℝ) * η : ℝ) : ℂ)) -
      (η : ℂ) * ∑ ν ∈ Finset.range (laplaceL0 P), f ((shift + (ν : ℝ) * η : ℝ) : ℂ)‖ ≤
      21 * Real.exp (-(3 * (P : ℝ))) := by
  intro f η shift
  have hη_pos : 0 < η := laplaceEta_pos hP
  obtain ⟨hsum_neg, hleft_tsum⟩ := laplace_left_tail hP hu
  obtain ⟨hsum_tail, hright_tsum⟩ := laplace_right_tail hP hu
  have hsum_nat : Summable (fun n : ℕ => f ((shift + ((n : ℤ) : ℝ) * η : ℝ) : ℂ)) := by
    rw [← summable_nat_add_iff (laplaceL0 P)]
    exact hsum_tail.congr fun m => by
      change f ((shift + ((laplaceL0 P + m : ℕ) : ℝ) * η : ℝ) : ℂ) = _
      congr 1; push_cast; ring
  have htsum_int : (∑' k : ℤ, f ((shift + (k : ℝ) * η : ℝ) : ℂ)) =
      (∑' n : ℕ, f ((shift + ((n : ℤ) : ℝ) * η : ℝ) : ℂ)) +
      (∑' m : ℕ, f ((shift + ((-(m + 1 : ℕ) : ℤ) : ℝ) * η : ℝ) : ℂ)) := by
    have h := tsum_of_nat_of_neg_add_one (f := fun k : ℤ => f ((shift + (k : ℝ) * η : ℝ) : ℂ))
      hsum_nat (by dsimp only [f, η, shift]; simpa [Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one] using hsum_neg)
    simpa [Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one] using h
  have htsum_nat : (∑' n : ℕ, f ((shift + ((n : ℤ) : ℝ) * η : ℝ) : ℂ)) =
      (∑ ν ∈ Finset.range (laplaceL0 P), f ((shift + (ν : ℝ) * η : ℝ) : ℂ)) +
      (∑' m : ℕ, f ((shift + ((laplaceL0 P + m : ℕ) : ℝ) * η : ℝ) : ℂ)) := by
    rw [(hsum_nat.sum_add_tsum_nat_add (laplaceL0 P)).symm]
    congr 1; congr 1; ext m; congr 1; push_cast; ring
  have hdiff : (η : ℂ) * (∑' k : ℤ, f ((shift + (k : ℝ) * η : ℝ) : ℂ)) -
      (η : ℂ) * ∑ ν ∈ Finset.range (laplaceL0 P), f ((shift + (ν : ℝ) * η : ℝ) : ℂ) =
      (η : ℂ) * (∑' m : ℕ, f ((shift + ((laplaceL0 P + m : ℕ) : ℝ) * η : ℝ) : ℂ)) +
      (η : ℂ) * (∑' m : ℕ, f ((shift + ((-(m + 1 : ℕ) : ℤ) : ℝ) * η : ℝ) : ℂ)) := by
    rw [htsum_int, htsum_nat]; ring
  rw [hdiff]
  calc ‖(η : ℂ) * (∑' m : ℕ, f ((shift + ((laplaceL0 P + m : ℕ) : ℝ) * η : ℝ) : ℂ)) +
        (η : ℂ) * (∑' m : ℕ, f ((shift + ((-(m + 1 : ℕ) : ℤ) : ℝ) * η : ℝ) : ℂ))‖
      ≤ ‖(η : ℂ) * (∑' m : ℕ, f ((shift + ((laplaceL0 P + m : ℕ) : ℝ) * η : ℝ) : ℂ))‖ +
        ‖(η : ℂ) * (∑' m : ℕ, f ((shift + ((-(m + 1 : ℕ) : ℤ) : ℝ) * η : ℝ) : ℂ))‖ := norm_add_le _ _
    _ = η * ‖∑' m : ℕ, f ((shift + ((laplaceL0 P + m : ℕ) : ℝ) * η : ℝ) : ℂ)‖ +
        η * ‖∑' m : ℕ, f ((shift + ((-(m + 1 : ℕ) : ℤ) : ℝ) * η : ℝ) : ℂ)‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hη_pos)]
    _ ≤ η * (∑' m : ℕ, ‖f ((shift + ((laplaceL0 P + m : ℕ) : ℝ) * η : ℝ) : ℂ)‖) +
        η * (∑' m : ℕ, ‖f ((shift + ((-(m + 1 : ℕ) : ℤ) : ℝ) * η : ℝ) : ℂ)‖) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsum_tail.norm) (le_of_lt hη_pos))
            (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsum_neg.norm) (le_of_lt hη_pos))
    _ ≤ 20 * Real.exp (-(3 * (P : ℝ))) + Real.exp (-(3 * (P : ℝ))) := add_le_add hright_tsum hleft_tsum
    _ = 21 * Real.exp (-(3 * (P : ℝ))) := by ring

/-- Real-line strip error bound `10 / (exp(π² / (2 η)) - 1) ≤ 20 exp(-3 P)`. -/
private theorem laplace_strip_err_le {P : ℕ} (hP : 16 ≤ P) :
    2 * 5 / (Real.exp (2 * Real.pi * (Real.pi / 4) / laplaceEta P) - 1) ≤
      20 * Real.exp (-(3 * (P : ℝ))) := by
  have hη_pos : 0 < laplaceEta P := laplaceEta_pos hP
  have hη_le : laplaceEta P ≤ 1 / (P : ℝ) := (laplaceEta_bounds hP).2
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hexp_arg : 3 * (P : ℝ) + 1 ≤ 2 * Real.pi * (Real.pi / 4) / laplaceEta P := by
    have h1 : 9 / 2 ≤ 2 * Real.pi * (Real.pi / 4) := by nlinarith
    have h2 : (9 / 2 : ℝ) * (P : ℝ) ≤ (9 / 2 : ℝ) / laplaceEta P := by
      rw [le_div_iff₀ hη_pos]
      have := mul_le_mul_of_nonneg_left hη_le (by positivity : 0 ≤ (9 / 2 : ℝ) * (P : ℝ))
      have hsimp : (9 / 2 : ℝ) * (P : ℝ) * (1 / (P : ℝ)) = 9 / 2 := by field_simp [ne_of_gt hP_pos]
      linarith
    have h3 := div_le_div_of_nonneg_right h1 (le_of_lt hη_pos)
    have hP16 : (16 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
    linarith
  have hden_ge : Real.exp (3 * (P : ℝ)) ≤ Real.exp (2 * Real.pi * (Real.pi / 4) / laplaceEta P) - 1 := by
    have he1 : 2 * Real.exp (3 * (P : ℝ)) ≤ Real.exp (3 * (P : ℝ) + 1) := by
      rw [Real.exp_add]
      nlinarith [Real.exp_one_gt_d9, Real.exp_pos (3 * (P : ℝ))]
    have hge1 : 1 ≤ Real.exp (3 * (P : ℝ)) := Real.one_le_exp (by positivity)
    linarith [Real.exp_le_exp.mpr hexp_arg]
  calc 2 * 5 / (Real.exp (2 * Real.pi * (Real.pi / 4) / laplaceEta P) - 1)
      ≤ 10 / Real.exp (3 * (P : ℝ)) := by
        rw [show (2 : ℝ) * 5 = 10 by norm_num]
        exact div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _) hden_ge
    _ = 10 * Real.exp (-(3 * (P : ℝ))) := by rw [div_eq_mul_inv, ← Real.exp_neg]
    _ ≤ 20 * Real.exp (-(3 * (P : ℝ))) := by nlinarith [Real.exp_pos (-(3 * (P : ℝ)))]

/-- **Main Rotated Laplace Quadrature Approximation (Paper Lemma 5, Parts (b)–(c))**:
for `u = r (1 + ζ)` with `r ≥ 1`, `‖ζ‖ ≤ 1/2`, and `P ≥ 16`, the `L₀(P) = 4 P²`-node rotated
Laplace quadrature approximates `u⁻¹` to error `≤ 41 * 2^(-4 P)`. -/
theorem rotated_laplace_approx (hTW : TrefethenWeidemanInterface)
    {P : ℕ} (hP : 16 ≤ P) {r : ℝ} {ζ : ℂ} (hr : 1 ≤ r) (hζ : ‖ζ‖ ≤ 1 / 2) :
    let u : ℂ := (r : ℂ) * (1 + ζ)
    ‖(∑ ν ∈ Finset.range (laplaceL0 P),
        (laplaceEta P : ℂ) * (laplaceNode P ν : ℂ) *
          Complex.exp (-(laplaceNode P ν : ℂ) * u)) - u⁻¹‖ ≤
      41 * (2 : ℝ) ^ (-(4 * (P : ℤ))) := by
  intro u
  let f : ℂ → ℂ := fun z => Complex.exp (z - Complex.exp z * u)
  let η := laplaceEta P
  let shift := -(3 * (P : ℝ))
  have hu_re : (1 / 2 : ℝ) ≤ u.re := by
    have h1 : |ζ.re| ≤ 1 / 2 := le_trans (Complex.abs_re_le_norm ζ) hζ
    have h2 : u.re = r * (1 + ζ.re) := by simp [u]
    rw [h2]; nlinarith [(abs_le.mp h1).1]
  have hdiff : DifferentiableOn ℂ f {z : ℂ | |z.im| < Real.pi / 4} :=
    ((differentiable_id.sub (Complex.differentiable_exp.mul_const u)).cexp).differentiableOn
  have hdom : ∀ z : ℂ, |z.im| ≤ Real.pi / 4 → ‖f z‖ ≤ laplaceDom z.re := by
    intro z hz; dsimp only [f, laplaceDom]
    rw [Complex.norm_exp, Complex.sub_re, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [re_exp_mul_ge_fifth hr hζ hz]))
      (le_of_lt (Real.exp_pos _))
  have hint_f : Integrable (fun x : ℝ => f (x : ℂ)) := by
    refine laplaceDom_integrable.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
    · exact (Complex.continuous_exp.comp
        (Complex.continuous_ofReal.sub
          ((Complex.continuous_exp.comp Complex.continuous_ofReal).mul continuous_const))).aestronglyMeasurable
    · simpa using hdom (x : ℂ) (by simp; linarith [Real.pi_pos])
  have htrap := hTW.real_line_trap (f := f) (h_dom := laplaceDom)
    (a := Real.pi / 4) (M_strip := 5) (η := η) (shift := shift)
    (by linarith [Real.pi_pos]) (by norm_num) (laplaceEta_pos hP) hdiff hdom
    laplaceDom_integrable integral_laplaceDom hint_f
  rw [integral_laplace_exact hr hζ] at htrap
  have hsum_eq : (∑ ν ∈ Finset.range (laplaceL0 P),
      (laplaceEta P : ℂ) * (laplaceNode P ν : ℂ) * Complex.exp (-(laplaceNode P ν : ℂ) * u)) =
      (η : ℂ) * ∑ ν ∈ Finset.range (laplaceL0 P), f ((shift + (ν : ℝ) * η : ℝ) : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    dsimp only [f, η, shift]; unfold laplaceNode laplaceTau
    rw [Complex.exp_sub, div_eq_mul_inv, ← Complex.exp_neg, ← Complex.ofReal_exp, neg_mul]; ring
  rw [hsum_eq]
  have htri : ‖(η : ℂ) * ∑ ν ∈ Finset.range (laplaceL0 P), f ((shift + (ν : ℝ) * η : ℝ) : ℂ) - u⁻¹‖ ≤
      ‖(η : ℂ) * (∑' k : ℤ, f ((shift + (k : ℝ) * η : ℝ) : ℂ)) -
        (η : ℂ) * ∑ ν ∈ Finset.range (laplaceL0 P), f ((shift + (ν : ℝ) * η : ℝ) : ℂ)‖ +
      ‖(η : ℂ) * (∑' k : ℤ, f ((shift + (k : ℝ) * η : ℝ) : ℂ)) - u⁻¹‖ := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub
      ((η : ℂ) * ∑ ν ∈ Finset.range (laplaceL0 P), f ((shift + (ν : ℝ) * η : ℝ) : ℂ))
      ((η : ℂ) * (∑' k : ℤ, f ((shift + (k : ℝ) * η : ℝ) : ℂ))) u⁻¹
    rw [norm_sub_rev
      ((η : ℂ) * ∑ ν ∈ Finset.range (laplaceL0 P), f ((shift + (ν : ℝ) * η : ℝ) : ℂ))
      ((η : ℂ) * (∑' k : ℤ, f ((shift + (k : ℝ) * η : ℝ) : ℂ)))] at h1
    exact h1
  calc _ ≤ 21 * Real.exp (-(3 * (P : ℝ))) + 20 * Real.exp (-(3 * (P : ℝ))) :=
        le_trans htri (add_le_add (laplace_tail_bound hP hu_re) (le_trans htrap (laplace_strip_err_le hP)))
    _ = 41 * Real.exp (-(3 * (P : ℝ))) := by ring
    _ ≤ 41 * (2 : ℝ) ^ (-(4 * (P : ℤ))) :=
        mul_le_mul_of_nonneg_left (exp_neg_three_mul_le P) (by norm_num)

/-! ## Section 5: Multi-Factor Product Error Telescoping Bound -/

/-- General finite-product error bound: if `‖a i - b i‖ ≤ ε` and `‖a i‖ ≤ C`, `‖b i‖ ≤ C`
on `Fin r`, then `‖∏ a i - ∏ b i‖ ≤ r * C^(r - 1) * ε`. -/
theorem norm_prod_sub_prod_le {r : ℕ} {a b : Fin r → ℂ} {C ε : ℝ}
    (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (ha : ∀ i, ‖a i‖ ≤ C) (hb : ∀ i, ‖b i‖ ≤ C) (hdiff : ∀ i, ‖a i - b i‖ ≤ ε) :
    ‖(∏ i : Fin r, a i) - (∏ i : Fin r, b i)‖ ≤ (r : ℝ) * C ^ (r - 1) * ε := by
  induction r with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    set pa := ∏ i : Fin n, a i.castSucc
    set pb := ∏ i : Fin n, b i.castSucc
    have hsplit : pa * a (Fin.last n) - pb * b (Fin.last n) =
        (pa - pb) * a (Fin.last n) + pb * (a (Fin.last n) - b (Fin.last n)) := by ring
    rw [hsplit]
    have hih : ‖pa - pb‖ ≤ (n : ℝ) * C ^ (n - 1) * ε :=
      ih (fun i => ha i.castSucc) (fun i => hb i.castSucc) (fun i => hdiff i.castSucc)
    have hpb : ‖pb‖ ≤ C ^ n := by
      rw [norm_prod]
      have hle : ∀ (s : Finset (Fin n)), (∏ i ∈ s, ‖b i.castSucc‖) ≤ C ^ s.card := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons x s hx ihs =>
          rw [Finset.prod_cons, Finset.card_cons, pow_succ']
          exact mul_le_mul (hb x.castSucc) ihs (Finset.prod_nonneg fun _ _ => norm_nonneg _) hC
      simpa using hle Finset.univ
    have h1 : ‖(pa - pb) * a (Fin.last n)‖ ≤ (n : ℝ) * C ^ n * ε := by
      rw [norm_mul]
      rcases n with _ | m
      · simp at hih ⊢
        simp [hih]
      · simp only [Nat.add_sub_cancel] at hih
        calc ‖pa - pb‖ * ‖a (Fin.last (m + 1))‖
            ≤ (((m + 1 : ℕ) : ℝ) * C ^ m * ε) * C :=
              mul_le_mul hih (ha _) (norm_nonneg _) (by positivity)
          _ = ((m + 1 : ℕ) : ℝ) * C ^ (m + 1) * ε := by rw [pow_succ]; ring
    have h2 : ‖pb * (a (Fin.last n) - b (Fin.last n))‖ ≤ C ^ n * ε := by
      rw [norm_mul]
      exact mul_le_mul hpb (hdiff _) (norm_nonneg _) (by positivity)
    calc ‖(pa - pb) * a (Fin.last n) + pb * (a (Fin.last n) - b (Fin.last n))‖
        ≤ ‖(pa - pb) * a (Fin.last n)‖ + ‖pb * (a (Fin.last n) - b (Fin.last n))‖ := norm_add_le _ _
      _ ≤ (n : ℝ) * C ^ n * ε + C ^ n * ε := add_le_add h1 h2
      _ = ((n + 1 : ℕ) : ℝ) * C ^ n * ε := by push_cast; ring

end PrimeDirichletTM2.QuadratureMath
