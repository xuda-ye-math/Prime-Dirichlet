import PrimeDirichletTM2.ArithSubroutines.Transcendentals.ExpSinCosSpec
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Analytic Specification for Principal `Complex.log (3/2 + exp (I * φ))` (`Transcendentals.ComplexLogSpec`)

Defines `complexLogCircleFixed φ B : ℤ × ℤ` approximating
`(Re, Im)` of `Complex.log (3/2 + exp (I * (φ / 2^B)))` via the geometrically convergent
power series
`log (3/2) + ∑_{m ≥ 1} (-1)^(m-1) * (2/3)^m / m * (cos (m x) + i sin (m x))`
(ratio `2/3 < 1`, zero branch-cut crossing on the circle `|z - 3/2| = 1`), and proves
certified `≤ 2^(-B)` additive error bounds in both real and imaginary parts.
-/

open PrimeDirichletTM2.Model

namespace PrimeDirichletTM2.TM2.ArithSubroutines.Transcendentals

set_option Elab.async false

/-! ## Section 1: Parameters, Iteration & `complexLogCircleFixed` -/

/-- Guard bits `g`, working precision `B' = B + g`, and series truncation `K` for `complexLogCircleFixed`. -/
def clogG (B : ℕ) : ℕ := B + 20
def clogB' (B : ℕ) : ℕ := B + clogG B
def clogK (B : ℕ) : ℕ := 2 * B + 20

/-- Iterated `2/3` scaling in fixed point: `clogPow B' j ≈ ⌊2^B' * (2/3)^j⌋`. -/
def clogPow (B' : ℕ) : ℕ → ℕ
  | 0 => 2 ^ B'
  | j + 1 => (2 * clogPow B' j) / 3

/-- Tail-recursive loop summing `m = 1, ..., K` of `(-1)^(m-1) * (2/3)^m / m * (cos(m x), sin(m x))`. -/
def clogLoop (φ : ℤ) (g B' : ℕ) : ℕ → ℤ → ℤ → ℕ → ℕ → ℤ × ℤ
  | 0, reAcc, imAcc, _, _ => (reAcc, imAcc)
  | rem + 1, reAcc, imAcc, pm, m =>
    let sc := sinCosFixed ((m : ℤ) * φ * ((2 ^ g : ℕ) : ℤ)) B'
    let dRe := Int.fdiv (Int.fdiv ((pm : ℤ) * sc.1) ((2 ^ B' : ℕ) : ℤ)) (m : ℤ)
    let dIm := Int.fdiv (Int.fdiv ((pm : ℤ) * sc.2) ((2 ^ B' : ℕ) : ℤ)) (m : ℤ)
    let re' := if m % 2 = 1 then reAcc + dRe else reAcc - dRe
    let im' := if m % 2 = 1 then imAcc + dIm else imAcc - dIm
    clogLoop φ g B' rem re' im' ((2 * pm) / 3) (m + 1)

/-- Fixed-point `(Re, Im)` of principal `Complex.log (3/2 + exp (I * (φ / 2^B)))` to precision `2^(-B)`. -/
def complexLogCircleFixed (φ : ℤ) (B : ℕ) : ℤ × ℤ :=
  let g := clogG B
  let B' := clogB' B
  let K := clogK B
  let p1 := (2 * 2 ^ B') / 3
  let raw := clogLoop φ g B' K 0 0 p1 1
  (roundHalfUp (logThreeHalvesFixed B' + raw.1) g, roundHalfUp raw.2 g)

/-! ## Section 2: Power Series Representation of `Complex.log (3/2 + exp (I * x))` -/

private lemma clog_circle_hasSum (x : ℝ) :
    HasSum (fun k : ℕ => (-1 : ℝ) ^ k * (2 / 3 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) *
      Real.cos (((k + 1 : ℕ) : ℝ) * x))
      ((Complex.log ((3 / 2 : ℂ) + Complex.exp (Complex.I * (x : ℂ)))).re - Real.log (3 / 2)) ∧
    HasSum (fun k : ℕ => (-1 : ℝ) ^ k * (2 / 3 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) *
      Real.sin (((k + 1 : ℕ) : ℝ) * x))
      (Complex.log ((3 / 2 : ℂ) + Complex.exp (Complex.I * (x : ℂ)))).im := by
  set u : ℂ := ((3 / 2 : ℝ) : ℂ)
  set z : ℂ := -((2 / 3 : ℝ) : ℂ) * Complex.exp ((x : ℂ) * Complex.I)
  set v : ℂ := 1 - z
  have huv : u * v = (3 / 2 : ℂ) + Complex.exp (Complex.I * (x : ℂ)) := by
    dsimp only [u, v, z]; push_cast; ring_nf
  have hu0 : u ≠ 0 := by dsimp only [u]; norm_num
  have hz_norm : ‖z‖ = 2 / 3 := by
    dsimp only [z]
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3), Complex.norm_exp_ofReal_mul_I, mul_one]
  have hz_lt : ‖z‖ < 1 := by rw [hz_norm]; norm_num
  have hv0 : v ≠ 0 := by
    intro h0
    have hz1 : 1 = z := sub_eq_zero.mp h0
    have : ‖z‖ = 1 := by rw [← hz1, norm_one]
    linarith
  have hu_arg : u.arg = 0 := Complex.arg_ofReal_of_nonneg (by norm_num)
  have hlog_mul : Complex.log ((3 / 2 : ℂ) + Complex.exp (Complex.I * (x : ℂ))) =
      (Real.log (3 / 2) : ℂ) + Complex.log v := by
    rw [← huv, Complex.log_mul hu0 hv0 (by rw [hu_arg, zero_add]; exact Complex.arg_mem_Ioc v)]
    dsimp only [u]; rw [← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  have hseries0 : HasSum (fun n : ℕ => -(z ^ n / (n : ℂ))) (Complex.log v) := by
    have h := (Complex.hasSum_taylorSeries_neg_log hz_lt).neg
    simpa only [neg_neg] using h
  have hseries1 : HasSum (fun k : ℕ => -(z ^ (k + 1) / ((k + 1 : ℕ) : ℂ))) (Complex.log v) := by
    have h := (hasSum_nat_add_iff' (f := fun n : ℕ => -(z ^ n / (n : ℂ))) 1).mpr hseries0
    simpa only [Finset.sum_range_one, Nat.cast_zero, div_zero, neg_zero, sub_zero] using h
  have hterm : ∀ k : ℕ, -(z ^ (k + 1) / ((k + 1 : ℕ) : ℂ)) =
      ((-1 : ℂ) ^ k * ((2 / 3 : ℝ) : ℂ) ^ (k + 1) / ((k + 1 : ℕ) : ℂ)) *
        Complex.exp ((((k + 1 : ℕ) : ℝ) * x : ℝ) * Complex.I) := by
    intro k
    dsimp only [z]
    rw [show -((2 / 3 : ℝ) : ℂ) * Complex.exp ((x : ℂ) * Complex.I) =
        (-1 : ℂ) * (((2 / 3 : ℝ) : ℂ) * Complex.exp ((x : ℂ) * Complex.I)) by ring]
    rw [mul_pow, mul_pow, ← Complex.exp_nat_mul]
    rw [pow_succ (-1 : ℂ) k]
    push_cast
    ring_nf
  have hseries : HasSum (fun k : ℕ =>
      ((-1 : ℂ) ^ k * ((2 / 3 : ℝ) : ℂ) ^ (k + 1) / ((k + 1 : ℕ) : ℂ)) *
        Complex.exp ((((k + 1 : ℕ) : ℝ) * x : ℝ) * Complex.I)) (Complex.log v) :=
    hseries1.congr_fun (fun k => (hterm k).symm)
  have hre0 := Complex.reCLM.hasSum hseries
  have him0 := Complex.imCLM.hasSum hseries
  have hcoeff : ∀ k : ℕ, ((-1 : ℂ) ^ k * ((2 / 3 : ℝ) : ℂ) ^ (k + 1) / ((k + 1 : ℕ) : ℂ)) =
      (((-1 : ℝ) ^ k * (2 / 3 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
    intro k; push_cast; rfl
  have hre_term : ∀ k : ℕ,
      Complex.reCLM (((-1 : ℂ) ^ k * ((2 / 3 : ℝ) : ℂ) ^ (k + 1) / ((k + 1 : ℕ) : ℂ)) *
        Complex.exp ((((k + 1 : ℕ) : ℝ) * x : ℝ) * Complex.I)) =
      (-1 : ℝ) ^ k * (2 / 3 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) * Real.cos (((k + 1 : ℕ) : ℝ) * x) := by
    intro k
    rw [hcoeff k, Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
  have him_term : ∀ k : ℕ,
      Complex.imCLM (((-1 : ℂ) ^ k * ((2 / 3 : ℝ) : ℂ) ^ (k + 1) / ((k + 1 : ℕ) : ℂ)) *
        Complex.exp ((((k + 1 : ℕ) : ℝ) * x : ℝ) * Complex.I)) =
      (-1 : ℝ) ^ k * (2 / 3 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) * Real.sin (((k + 1 : ℕ) : ℝ) * x) := by
    intro k
    rw [hcoeff k, Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
  have hre_val : Complex.reCLM (Complex.log v) =
      (Complex.log ((3 / 2 : ℂ) + Complex.exp (Complex.I * (x : ℂ)))).re - Real.log (3 / 2) := by
    rw [hlog_mul, Complex.add_re, Complex.ofReal_re, Complex.reCLM_apply]; ring
  have him_val : Complex.imCLM (Complex.log v) =
      (Complex.log ((3 / 2 : ℂ) + Complex.exp (Complex.I * (x : ℂ)))).im := by
    rw [hlog_mul, Complex.add_im, Complex.ofReal_im, zero_add, Complex.imCLM_apply]
  exact ⟨by rw [← hre_val]; exact hre0.congr_fun (fun k => (hre_term k).symm),
         by rw [← him_val]; exact him0.congr_fun (fun k => (him_term k).symm)⟩

private lemma clog_tail_bound (x : ℝ) (B : ℕ) :
    let K := clogK B
    |((Complex.log ((3 / 2 : ℂ) + Complex.exp (Complex.I * (x : ℂ)))).re - Real.log (3 / 2)) -
        ∑ k ∈ Finset.range K, (-1 : ℝ) ^ k * (2 / 3 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) *
          Real.cos (((k + 1 : ℕ) : ℝ) * x)| ≤ (2 : ℝ) ^ (-(B + 9 : ℤ)) ∧
    |(Complex.log ((3 / 2 : ℂ) + Complex.exp (Complex.I * (x : ℂ)))).im -
        ∑ k ∈ Finset.range K, (-1 : ℝ) ^ k * (2 / 3 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) *
          Real.sin (((k + 1 : ℕ) : ℝ) * x)| ≤ (2 : ℝ) ^ (-(B + 9 : ℤ)) := by
  intro K
  have hhs := clog_circle_hasSum x
  have hgeom : HasSum (fun n : ℕ => ((2 / 3 : ℝ) ^ (K + 1)) * (2 / 3 : ℝ) ^ n)
      (((2 / 3 : ℝ) ^ (K + 1)) * (1 - 2 / 3)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hval : ((2 / 3 : ℝ) ^ (K + 1)) * (1 - 2 / 3)⁻¹ ≤ (2 : ℝ) ^ (-(B + 9 : ℤ)) := by
    have hKeq : K = 2 * (B + 10) := by dsimp only [K, clogK]; omega
    have h1 : ((2 / 3 : ℝ) ^ (K + 1)) * (1 - 2 / 3)⁻¹ = 2 * (2 / 3 : ℝ) ^ K := by
      rw [pow_succ]; ring
    rw [h1, hKeq, pow_mul]
    have h49 : ((2 / 3 : ℝ) ^ 2) ^ (B + 10) ≤ (1 / 2 : ℝ) ^ (B + 10) :=
      pow_le_pow_left₀ (by positivity) (by norm_num) _
    have hhalf : 2 * (1 / 2 : ℝ) ^ (B + 10) = (2 : ℝ) ^ (-(B + 9 : ℤ)) := by
      rw [one_div, inv_pow, ← zpow_natCast (2 : ℝ) (B + 10), ← zpow_neg,
        show (2 : ℝ) * (2 : ℝ) ^ (-((B + 10 : ℕ) : ℤ)) = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (-((B + 10 : ℕ) : ℤ)) by simp,
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1
    linarith
  have hpt : ∀ (f : ℝ → ℝ), (∀ t, |f t| ≤ 1) → ∀ n : ℕ,
      |(-1 : ℝ) ^ (n + K) * (2 / 3 : ℝ) ^ (n + K + 1) / ((n + K + 1 : ℕ) : ℝ) *
        f (((n + K + 1 : ℕ) : ℝ) * x)| ≤ ((2 / 3 : ℝ) ^ (K + 1)) * (2 / 3 : ℝ) ^ n := by
    intro f hf n
    rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow,
      abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3),
      abs_of_pos (by positivity : (0 : ℝ) < ((n + K + 1 : ℕ) : ℝ))]
    have hden : (1 : ℝ) ≤ ((n + K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (n + K)
    calc (2 / 3 : ℝ) ^ (n + K + 1) / ((n + K + 1 : ℕ) : ℝ) * |f (((n + K + 1 : ℕ) : ℝ) * x)|
        ≤ (2 / 3 : ℝ) ^ (n + K + 1) / ((n + K + 1 : ℕ) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left (hf _) (by positivity)
      _ ≤ (2 / 3 : ℝ) ^ (n + K + 1) := by rw [mul_one]; exact div_le_self (by positivity) hden
      _ = ((2 / 3 : ℝ) ^ (K + 1)) * (2 / 3 : ℝ) ^ n := by
          rw [show n + K + 1 = (K + 1) + n by omega, pow_add]
  constructor
  · have htail := (hasSum_nat_add_iff' (f := fun k : ℕ =>
      (-1 : ℝ) ^ k * (2 / 3 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) * Real.cos (((k + 1 : ℕ) : ℝ) * x)) K).mpr hhs.1
    have hptC := hpt Real.cos Real.abs_cos_le_one
    have hsum_abs' : Summable (fun n : ℕ =>
        |(-1 : ℝ) ^ (n + K) * (2 / 3 : ℝ) ^ (n + K + 1) / ((n + K + 1 : ℕ) : ℝ) *
          Real.cos (((n + K + 1 : ℕ) : ℝ) * x)|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hptC hgeom.summable
    have hsum_abs : Summable (fun n : ℕ =>
        ‖(-1 : ℝ) ^ (n + K) * (2 / 3 : ℝ) ^ (n + K + 1) / ((n + K + 1 : ℕ) : ℝ) *
          Real.cos (((n + K + 1 : ℕ) : ℝ) * x)‖) := by
      simpa only [Real.norm_eq_abs] using hsum_abs'
    have hle1 : |((Complex.log ((3 / 2 : ℂ) + Complex.exp (Complex.I * (x : ℂ)))).re - Real.log (3 / 2)) -
        ∑ k ∈ Finset.range K, (-1 : ℝ) ^ k * (2 / 3 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) *
          Real.cos (((k + 1 : ℕ) : ℝ) * x)| ≤
        ∑' n : ℕ, |(-1 : ℝ) ^ (n + K) * (2 / 3 : ℝ) ^ (n + K + 1) / ((n + K + 1 : ℕ) : ℝ) *
          Real.cos (((n + K + 1 : ℕ) : ℝ) * x)| := by
      rw [← htail.tsum_eq]; simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_abs
    have hle2 := hsum_abs'.tsum_le_tsum hptC hgeom.summable
    rw [hgeom.tsum_eq] at hle2
    exact le_trans hle1 (le_trans hle2 hval)
  · have htail := (hasSum_nat_add_iff' (f := fun k : ℕ =>
      (-1 : ℝ) ^ k * (2 / 3 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) * Real.sin (((k + 1 : ℕ) : ℝ) * x)) K).mpr hhs.2
    have hptS := hpt Real.sin Real.abs_sin_le_one
    have hsum_abs' : Summable (fun n : ℕ =>
        |(-1 : ℝ) ^ (n + K) * (2 / 3 : ℝ) ^ (n + K + 1) / ((n + K + 1 : ℕ) : ℝ) *
          Real.sin (((n + K + 1 : ℕ) : ℝ) * x)|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hptS hgeom.summable
    have hsum_abs : Summable (fun n : ℕ =>
        ‖(-1 : ℝ) ^ (n + K) * (2 / 3 : ℝ) ^ (n + K + 1) / ((n + K + 1 : ℕ) : ℝ) *
          Real.sin (((n + K + 1 : ℕ) : ℝ) * x)‖) := by
      simpa only [Real.norm_eq_abs] using hsum_abs'
    have hle1 : |(Complex.log ((3 / 2 : ℂ) + Complex.exp (Complex.I * (x : ℂ)))).im -
        ∑ k ∈ Finset.range K, (-1 : ℝ) ^ k * (2 / 3 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) *
          Real.sin (((k + 1 : ℕ) : ℝ) * x)| ≤
        ∑' n : ℕ, |(-1 : ℝ) ^ (n + K) * (2 / 3 : ℝ) ^ (n + K + 1) / ((n + K + 1 : ℕ) : ℝ) *
          Real.sin (((n + K + 1 : ℕ) : ℝ) * x)| := by
      rw [← htail.tsum_eq]; simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_abs
    have hle2 := hsum_abs'.tsum_le_tsum hptS hgeom.summable
    rw [hgeom.tsum_eq] at hle2
    exact le_trans hle1 (le_trans hle2 hval)

/-! ## Section 3: Fixed-Point Power & Loop Error Analysis -/

lemma clogPow_le (B' j : ℕ) : clogPow B' j ≤ 2 ^ B' := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    dsimp only [clogPow]; omega

private lemma clogPow_bounds (B' j : ℕ) :
    (clogPow B' j : ℝ) ≤ (2 : ℝ) ^ B' * (2 / 3 : ℝ) ^ j ∧
    (2 : ℝ) ^ B' * (2 / 3 : ℝ) ^ j - (clogPow B' j : ℝ) ≤ 3 := by
  induction j with
  | zero => simp [clogPow]
  | succ j ih =>
    dsimp only [clogPow]
    have hdiv_le : (((2 * clogPow B' j) / 3 : ℕ) : ℝ) ≤ (2 / 3 : ℝ) * (clogPow B' j : ℝ) := by
      have h1 : 3 * ((2 * clogPow B' j) / 3) ≤ 2 * clogPow B' j := Nat.mul_div_le _ 3
      have h1R : (3 : ℝ) * (((2 * clogPow B' j) / 3 : ℕ) : ℝ) ≤ 2 * (clogPow B' j : ℝ) := by
        exact_mod_cast h1
      linarith
    have hdiv_ge : (2 / 3 : ℝ) * (clogPow B' j : ℝ) - 1 ≤ (((2 * clogPow B' j) / 3 : ℕ) : ℝ) := by
      have h1 := Nat.div_add_mod (2 * clogPow B' j) 3
      have h2 := Nat.mod_lt (2 * clogPow B' j) (by decide : 0 < 3)
      have h3 : 2 * clogPow B' j ≤ 3 * ((2 * clogPow B' j) / 3) + 2 := by omega
      have h3R : 2 * (clogPow B' j : ℝ) ≤ 3 * (((2 * clogPow B' j) / 3 : ℕ) : ℝ) + 2 := by
        exact_mod_cast h3
      linarith
    rw [pow_succ]
    constructor
    · linarith [ih.1]
    · linarith [ih.2]

private lemma clog_step_err (φ : ℤ) (B m : ℕ) (hm : 1 ≤ m) :
    let g := clogG B
    let B' := clogB' B
    let x := (φ : ℝ) / (2 : ℝ) ^ B
    let pm := clogPow B' m
    let sc := sinCosFixed ((m : ℤ) * φ * ((2 ^ g : ℕ) : ℤ)) B'
    let dRe := Int.fdiv (Int.fdiv ((pm : ℤ) * sc.1) ((2 ^ B' : ℕ) : ℤ)) (m : ℤ)
    let dIm := Int.fdiv (Int.fdiv ((pm : ℤ) * sc.2) ((2 ^ B' : ℕ) : ℤ)) (m : ℤ)
    |(dRe : ℝ) / (2 : ℝ) ^ B' - (2 / 3 : ℝ) ^ m / (m : ℝ) * Real.cos ((m : ℝ) * x)| ≤ 9 / (2 : ℝ) ^ B' ∧
    |(dIm : ℝ) / (2 : ℝ) ^ B' - (2 / 3 : ℝ) ^ m / (m : ℝ) * Real.sin ((m : ℝ) * x)| ≤ 9 / (2 : ℝ) ^ B' := by
  intro g B' x pm sc dRe dIm
  have h2p : (0 : ℝ) < (2 : ℝ) ^ B' := by positivity
  have hmpos : 0 < m := by omega
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmRpos : (0 : ℝ) < (m : ℝ) := by linarith
  have harg : ((((m : ℤ) * φ * ((2 ^ g : ℕ) : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ B') = (m : ℝ) * x := by
    dsimp only [x, B', clogB']
    rw [pow_add]; push_cast
    have h1 : (2 : ℝ) ^ B ≠ 0 := by positivity
    have h2 : (2 : ℝ) ^ g ≠ 0 := by positivity
    field_simp [h1, h2]; rfl
  have hcos_err : |(sc.1 : ℝ) / (2 : ℝ) ^ B' - Real.cos ((m : ℝ) * x)| ≤ 1 / (2 : ℝ) ^ B' := by
    have h := sinCosFixed_cos_spec ((m : ℤ) * φ * ((2 ^ g : ℕ) : ℤ)) B'
    rw [harg, zpow_neg, zpow_natCast, inv_eq_one_div] at h; exact h
  have hsin_err : |(sc.2 : ℝ) / (2 : ℝ) ^ B' - Real.sin ((m : ℝ) * x)| ≤ 1 / (2 : ℝ) ^ B' := by
    have h := sinCosFixed_sin_spec ((m : ℤ) * φ * ((2 ^ g : ℕ) : ℤ)) B'
    rw [harg, zpow_neg, zpow_natCast, inv_eq_one_div] at h; exact h
  have hpm := clogPow_bounds B' m
  have hpm_err : |(pm : ℝ) / (2 : ℝ) ^ B' - (2 / 3 : ℝ) ^ m| ≤ 3 / (2 : ℝ) ^ B' := by
    rw [abs_le]; constructor
    · rw [show (pm : ℝ) / (2 : ℝ) ^ B' - (2 / 3 : ℝ) ^ m = -(((2 : ℝ) ^ B' * (2 / 3 : ℝ) ^ m - (pm : ℝ)) / (2 : ℝ) ^ B') by
        field_simp [ne_of_gt h2p]; ring]
      have := div_le_div_of_nonneg_right hpm.2 (le_of_lt h2p); linarith
    · rw [show (pm : ℝ) / (2 : ℝ) ^ B' - (2 / 3 : ℝ) ^ m = ((pm : ℝ) - (2 : ℝ) ^ B' * (2 / 3 : ℝ) ^ m) / (2 : ℝ) ^ B' by
        field_simp [ne_of_gt h2p]]
      have : ((pm : ℝ) - (2 : ℝ) ^ B' * (2 / 3 : ℝ) ^ m) / (2 : ℝ) ^ B' ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith [hpm.1]) (le_of_lt h2p)
      linarith [show (0 : ℝ) ≤ 3 / (2 : ℝ) ^ B' by positivity]
  have h23_le1 : (2 / 3 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hcore : ∀ (v : ℤ) (trg : ℝ), |trg| ≤ 1 → |(v : ℝ) / (2 : ℝ) ^ B' - trg| ≤ 1 / (2 : ℝ) ^ B' →
      |(Int.fdiv (Int.fdiv ((pm : ℤ) * v) ((2 ^ B' : ℕ) : ℤ)) (m : ℤ) : ℝ) / (2 : ℝ) ^ B' -
        (2 / 3 : ℝ) ^ m / (m : ℝ) * trg| ≤ 9 / (2 : ℝ) ^ B' := by
    intro v trg htrg hv
    have hv_le2 : |(v : ℝ) / (2 : ℝ) ^ B'| ≤ 2 := by
      have h1 := abs_sub_abs_le_abs_sub ((v : ℝ) / (2 : ℝ) ^ B') trg
      have h2 : 1 / (2 : ℝ) ^ B' ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (le_of_lt h2p)
      linarith
    set q1 := Int.fdiv ((pm : ℤ) * v) ((2 ^ B' : ℕ) : ℤ)
    have hq1 : |(q1 : ℝ) - (pm : ℝ) * ((v : ℝ) / (2 : ℝ) ^ B')| ≤ 1 := by
      have h := abs_intFdiv_sub_div_le_one ((pm : ℤ) * v) (by positivity : 0 < 2 ^ B')
      rwa [show (((pm : ℤ) * v : ℤ) : ℝ) / ((2 ^ B' : ℕ) : ℝ) = (pm : ℝ) * ((v : ℝ) / (2 : ℝ) ^ B') by
        push_cast; ring] at h
    have hq2 : |(Int.fdiv q1 (m : ℤ) : ℝ) - (q1 : ℝ) / (m : ℝ)| ≤ 1 := by
      simpa only [Int.cast_natCast] using abs_intFdiv_sub_div_le_one q1 hmpos
    have hq_comb : |(Int.fdiv q1 (m : ℤ) : ℝ) - (pm : ℝ) * ((v : ℝ) / (2 : ℝ) ^ B') / (m : ℝ)| ≤ 2 := by
      have h1 : |(q1 : ℝ) / (m : ℝ) - (pm : ℝ) * ((v : ℝ) / (2 : ℝ) ^ B') / (m : ℝ)| ≤ 1 := by
        rw [← sub_div, abs_div, abs_of_pos hmRpos]
        exact le_trans (div_le_div_of_nonneg_right hq1 (le_of_lt hmRpos)) (div_le_self (by norm_num) hmR)
      linarith [abs_sub_le (Int.fdiv q1 (m : ℤ) : ℝ) ((q1 : ℝ) / (m : ℝ)) ((pm : ℝ) * ((v : ℝ) / (2 : ℝ) ^ B') / (m : ℝ))]
    have hstep1 : |(Int.fdiv q1 (m : ℤ) : ℝ) / (2 : ℝ) ^ B' -
        ((pm : ℝ) / (2 : ℝ) ^ B') * ((v : ℝ) / (2 : ℝ) ^ B') / (m : ℝ)| ≤ 2 / (2 : ℝ) ^ B' := by
      rw [show (Int.fdiv q1 (m : ℤ) : ℝ) / (2 : ℝ) ^ B' -
            ((pm : ℝ) / (2 : ℝ) ^ B') * ((v : ℝ) / (2 : ℝ) ^ B') / (m : ℝ) =
          ((Int.fdiv q1 (m : ℤ) : ℝ) - (pm : ℝ) * ((v : ℝ) / (2 : ℝ) ^ B') / (m : ℝ)) / (2 : ℝ) ^ B' by
        field_simp [ne_of_gt h2p]]
      rw [abs_div, abs_of_pos h2p]; exact div_le_div_of_nonneg_right hq_comb (le_of_lt h2p)
    have hstep2 : |((pm : ℝ) / (2 : ℝ) ^ B') * ((v : ℝ) / (2 : ℝ) ^ B') / (m : ℝ) -
        (2 / 3 : ℝ) ^ m * ((v : ℝ) / (2 : ℝ) ^ B') / (m : ℝ)| ≤ 6 / (2 : ℝ) ^ B' := by
      rw [show ((pm : ℝ) / (2 : ℝ) ^ B') * ((v : ℝ) / (2 : ℝ) ^ B') / (m : ℝ) -
            (2 / 3 : ℝ) ^ m * ((v : ℝ) / (2 : ℝ) ^ B') / (m : ℝ) =
          (((pm : ℝ) / (2 : ℝ) ^ B' - (2 / 3 : ℝ) ^ m) * ((v : ℝ) / (2 : ℝ) ^ B')) / (m : ℝ) by ring]
      rw [abs_div, abs_mul, abs_of_pos hmRpos]
      have hnum : |(pm : ℝ) / (2 : ℝ) ^ B' - (2 / 3 : ℝ) ^ m| * |(v : ℝ) / (2 : ℝ) ^ B'| ≤ 6 / (2 : ℝ) ^ B' := by
        calc _ ≤ (3 / (2 : ℝ) ^ B') * 2 := mul_le_mul hpm_err hv_le2 (abs_nonneg _) (by positivity)
          _ = 6 / (2 : ℝ) ^ B' := by ring
      exact le_trans (div_le_div_of_nonneg_right hnum (le_of_lt hmRpos)) (div_le_self (by positivity) hmR)
    have hstep3 : |(2 / 3 : ℝ) ^ m * ((v : ℝ) / (2 : ℝ) ^ B') / (m : ℝ) -
        (2 / 3 : ℝ) ^ m / (m : ℝ) * trg| ≤ 1 / (2 : ℝ) ^ B' := by
      rw [show (2 / 3 : ℝ) ^ m * ((v : ℝ) / (2 : ℝ) ^ B') / (m : ℝ) - (2 / 3 : ℝ) ^ m / (m : ℝ) * trg =
          ((2 / 3 : ℝ) ^ m * ((v : ℝ) / (2 : ℝ) ^ B' - trg)) / (m : ℝ) by ring]
      rw [abs_div, abs_mul, abs_of_pos hmRpos, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ m)]
      have hnum : (2 / 3 : ℝ) ^ m * |(v : ℝ) / (2 : ℝ) ^ B' - trg| ≤ 1 / (2 : ℝ) ^ B' := by
        calc _ ≤ 1 * (1 / (2 : ℝ) ^ B') := mul_le_mul h23_le1 hv (abs_nonneg _) (by norm_num)
          _ = 1 / (2 : ℝ) ^ B' := one_mul _
      exact le_trans (div_le_div_of_nonneg_right hnum (le_of_lt hmRpos)) (div_le_self (by positivity) hmR)
    have ht1 := abs_sub_le ((Int.fdiv q1 (m : ℤ) : ℝ) / (2 : ℝ) ^ B')
      (((pm : ℝ) / (2 : ℝ) ^ B') * ((v : ℝ) / (2 : ℝ) ^ B') / (m : ℝ))
      ((2 / 3 : ℝ) ^ m / (m : ℝ) * trg)
    have ht2 := abs_sub_le (((pm : ℝ) / (2 : ℝ) ^ B') * ((v : ℝ) / (2 : ℝ) ^ B') / (m : ℝ))
      ((2 / 3 : ℝ) ^ m * ((v : ℝ) / (2 : ℝ) ^ B') / (m : ℝ))
      ((2 / 3 : ℝ) ^ m / (m : ℝ) * trg)
    have h9 : 2 / (2 : ℝ) ^ B' + 6 / (2 : ℝ) ^ B' + 1 / (2 : ℝ) ^ B' = 9 / (2 : ℝ) ^ B' := by ring
    linarith
  exact ⟨hcore sc.1 (Real.cos ((m : ℝ) * x)) (Real.abs_cos_le_one _) hcos_err,
         hcore sc.2 (Real.sin ((m : ℝ) * x)) (Real.abs_sin_le_one _) hsin_err⟩

private lemma clogLoop_eq_sum (φ : ℤ) (g B' : ℕ) :
    ∀ (rem : ℕ) (reAcc imAcc : ℤ) (m0 : ℕ),
      clogLoop φ g B' rem reAcc imAcc (clogPow B' m0) m0 =
      (reAcc + ∑ j ∈ Finset.range rem,
        let m := m0 + j
        let dRe := Int.fdiv (Int.fdiv ((clogPow B' m : ℤ) *
          (sinCosFixed ((m : ℤ) * φ * ((2 ^ g : ℕ) : ℤ)) B').1) ((2 ^ B' : ℕ) : ℤ)) (m : ℤ)
        if m % 2 = 1 then dRe else -dRe,
       imAcc + ∑ j ∈ Finset.range rem,
        let m := m0 + j
        let dIm := Int.fdiv (Int.fdiv ((clogPow B' m : ℤ) *
          (sinCosFixed ((m : ℤ) * φ * ((2 ^ g : ℕ) : ℤ)) B').2) ((2 ^ B' : ℕ) : ℤ)) (m : ℤ)
        if m % 2 = 1 then dIm else -dIm)
  | 0, reAcc, imAcc, _ => by simp [clogLoop]
  | rem + 1, reAcc, imAcc, m0 => by
    dsimp only [clogLoop]
    rw [show (2 * clogPow B' m0) / 3 = clogPow B' (m0 + 1) from rfl]
    rw [clogLoop_eq_sum φ g B' rem _ _ (m0 + 1)]
    ext
    · dsimp only; rw [Finset.sum_range_succ', add_zero]
      simp_rw [show ∀ j : ℕ, m0 + 1 + j = m0 + (j + 1) by intro j; omega]
      split_ifs <;> ring
    · dsimp only; rw [Finset.sum_range_succ', add_zero]
      simp_rw [show ∀ j : ℕ, m0 + 1 + j = m0 + (j + 1) by intro j; omega]
      split_ifs <;> ring

private lemma clogLoop_err (φ : ℤ) (B : ℕ) :
    let g := clogG B
    let B' := clogB' B
    let K := clogK B
    let x := (φ : ℝ) / (2 : ℝ) ^ B
    let raw := clogLoop φ g B' K 0 0 ((2 * 2 ^ B') / 3) 1
    |(raw.1 : ℝ) / (2 : ℝ) ^ B' -
        ∑ k ∈ Finset.range K, (-1 : ℝ) ^ k * (2 / 3 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) *
          Real.cos (((k + 1 : ℕ) : ℝ) * x)| ≤ (9 * (K : ℝ)) / (2 : ℝ) ^ B' ∧
    |(raw.2 : ℝ) / (2 : ℝ) ^ B' -
        ∑ k ∈ Finset.range K, (-1 : ℝ) ^ k * (2 / 3 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) *
          Real.sin (((k + 1 : ℕ) : ℝ) * x)| ≤ (9 * (K : ℝ)) / (2 : ℝ) ^ B' := by
  intro g B' K x raw
  have hraw : raw = (∑ k ∈ Finset.range K,
        let m := k + 1
        let dRe := Int.fdiv (Int.fdiv ((clogPow B' m : ℤ) *
          (sinCosFixed ((m : ℤ) * φ * ((2 ^ g : ℕ) : ℤ)) B').1) ((2 ^ B' : ℕ) : ℤ)) (m : ℤ)
        if m % 2 = 1 then dRe else -dRe,
      ∑ k ∈ Finset.range K,
        let m := k + 1
        let dIm := Int.fdiv (Int.fdiv ((clogPow B' m : ℤ) *
          (sinCosFixed ((m : ℤ) * φ * ((2 ^ g : ℕ) : ℤ)) B').2) ((2 ^ B' : ℕ) : ℤ)) (m : ℤ)
        if m % 2 = 1 then dIm else -dIm) := by
    have h := clogLoop_eq_sum φ g B' K 0 0 1
    dsimp only [raw]
    rw [show (2 * 2 ^ B') / 3 = clogPow B' 1 from rfl, h]
    ext
    · dsimp only; rw [zero_add]; refine Finset.sum_congr rfl fun k _ => by rw [Nat.add_comm]
    · dsimp only; rw [zero_add]; refine Finset.sum_congr rfl fun k _ => by rw [Nat.add_comm]
  have hsgn : ∀ (k : ℕ) (a : ℤ),
      ((if (k + 1) % 2 = 1 then a else -a : ℤ) : ℝ) = (-1 : ℝ) ^ k * (a : ℝ) := by
    intro k a
    rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
    · subst ht
      have hm : (t + t + 1) % 2 = 1 := by omega
      have hp : (-1 : ℝ) ^ (t + t) = 1 := by rw [← two_mul, pow_mul]; norm_num
      simp [hm, hp]
    · subst ht
      have hm : (2 * t + 1 + 1) % 2 = 0 := by omega
      have hp : (-1 : ℝ) ^ (2 * t + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      simp [hm, hp]
  constructor
  · rw [hraw]; dsimp only; rw [Int.cast_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hpt : ∀ k ∈ Finset.range K,
        |((if (k + 1) % 2 = 1 then
            Int.fdiv (Int.fdiv ((clogPow B' (k + 1) : ℤ) *
              (sinCosFixed (((k + 1 : ℕ) : ℤ) * φ * ((2 ^ g : ℕ) : ℤ)) B').1) ((2 ^ B' : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ)
          else -Int.fdiv (Int.fdiv ((clogPow B' (k + 1) : ℤ) *
              (sinCosFixed (((k + 1 : ℕ) : ℤ) * φ * ((2 ^ g : ℕ) : ℤ)) B').1) ((2 ^ B' : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) /
          (2 : ℝ) ^ B' -
          (-1 : ℝ) ^ k * (2 / 3 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) * Real.cos (((k + 1 : ℕ) : ℝ) * x)| ≤
        9 / (2 : ℝ) ^ B' := by
      intro k _
      rw [hsgn k]
      rw [show (-1 : ℝ) ^ k * (Int.fdiv (Int.fdiv ((clogPow B' (k + 1) : ℤ) *
            (sinCosFixed (((k + 1 : ℕ) : ℤ) * φ * ((2 ^ g : ℕ) : ℤ)) B').1) ((2 ^ B' : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) : ℝ) /
            (2 : ℝ) ^ B' -
          (-1 : ℝ) ^ k * (2 / 3 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) * Real.cos (((k + 1 : ℕ) : ℝ) * x) =
          (-1 : ℝ) ^ k * ((Int.fdiv (Int.fdiv ((clogPow B' (k + 1) : ℤ) *
            (sinCosFixed (((k + 1 : ℕ) : ℤ) * φ * ((2 ^ g : ℕ) : ℤ)) B').1) ((2 ^ B' : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) : ℝ) /
            (2 : ℝ) ^ B' -
          (2 / 3 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) * Real.cos (((k + 1 : ℕ) : ℝ) * x)) by ring]
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact (clog_step_err φ B (k + 1) (Nat.succ_pos k)).1
    calc ∑ k ∈ Finset.range K, _ ≤ ∑ _k ∈ Finset.range K, (9 / (2 : ℝ) ^ B') := Finset.sum_le_sum hpt
      _ = (9 * (K : ℝ)) / (2 : ℝ) ^ B' := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  · rw [hraw]; dsimp only; rw [Int.cast_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hpt : ∀ k ∈ Finset.range K,
        |((if (k + 1) % 2 = 1 then
            Int.fdiv (Int.fdiv ((clogPow B' (k + 1) : ℤ) *
              (sinCosFixed (((k + 1 : ℕ) : ℤ) * φ * ((2 ^ g : ℕ) : ℤ)) B').2) ((2 ^ B' : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ)
          else -Int.fdiv (Int.fdiv ((clogPow B' (k + 1) : ℤ) *
              (sinCosFixed (((k + 1 : ℕ) : ℤ) * φ * ((2 ^ g : ℕ) : ℤ)) B').2) ((2 ^ B' : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) /
          (2 : ℝ) ^ B' -
          (-1 : ℝ) ^ k * (2 / 3 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) * Real.sin (((k + 1 : ℕ) : ℝ) * x)| ≤
        9 / (2 : ℝ) ^ B' := by
      intro k _
      rw [hsgn k]
      rw [show (-1 : ℝ) ^ k * (Int.fdiv (Int.fdiv ((clogPow B' (k + 1) : ℤ) *
            (sinCosFixed (((k + 1 : ℕ) : ℤ) * φ * ((2 ^ g : ℕ) : ℤ)) B').2) ((2 ^ B' : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) : ℝ) /
            (2 : ℝ) ^ B' -
          (-1 : ℝ) ^ k * (2 / 3 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) * Real.sin (((k + 1 : ℕ) : ℝ) * x) =
          (-1 : ℝ) ^ k * ((Int.fdiv (Int.fdiv ((clogPow B' (k + 1) : ℤ) *
            (sinCosFixed (((k + 1 : ℕ) : ℤ) * φ * ((2 ^ g : ℕ) : ℤ)) B').2) ((2 ^ B' : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) : ℝ) /
            (2 : ℝ) ^ B' -
          (2 / 3 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) * Real.sin (((k + 1 : ℕ) : ℝ) * x)) by ring]
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact (clog_step_err φ B (k + 1) (Nat.succ_pos k)).2
    calc ∑ k ∈ Finset.range K, _ ≤ ∑ _k ∈ Finset.range K, (9 / (2 : ℝ) ^ B') := Finset.sum_le_sum hpt
      _ = (9 * (K : ℝ)) / (2 : ℝ) ^ B' := by simp [Finset.sum_const, nsmul_eq_mul]; ring

/-! ## Section 4: Certified `≤ 2^(-B)` Theorems & Magnitude Bounds -/

private lemma clog_err_combine (B : ℕ) :
    (9 * (clogK B : ℝ) + 1) / (2 : ℝ) ^ clogB' B + (2 : ℝ) ^ (-(B + 9 : ℤ)) ≤ (2 : ℝ) ^ (-(B : ℤ)) / 2 := by
  have hnum_nat : 9 * clogK B + 1 ≤ 2 ^ (B + 10) := by
    dsimp only [clogK]
    induction B with
    | zero => decide
    | succ B ih => rw [show B + 1 + 10 = (B + 10) + 1 by omega, pow_succ]; omega
  have hnum_R : 9 * (clogK B : ℝ) + 1 ≤ (2 : ℝ) ^ (B + 10) := by exact_mod_cast hnum_nat
  have hpart1 : (9 * (clogK B : ℝ) + 1) / (2 : ℝ) ^ clogB' B ≤ (2 : ℝ) ^ (-(B + 10 : ℤ)) := by
    calc (9 * (clogK B : ℝ) + 1) / (2 : ℝ) ^ clogB' B
        ≤ (2 : ℝ) ^ (B + 10) / (2 : ℝ) ^ clogB' B := div_le_div_of_nonneg_right hnum_R (by positivity)
      _ = (2 : ℝ) ^ (((B + 10 : ℕ) : ℤ) - (clogB' B : ℤ)) := by
          rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
      _ = (2 : ℝ) ^ (-(B + 10 : ℤ)) := by
          congr 1; dsimp only [clogB', clogG]; push_cast; omega
  have hpart2 : (2 : ℝ) ^ (-(B + 10 : ℤ)) + (2 : ℝ) ^ (-(B + 9 : ℤ)) ≤ (2 : ℝ) ^ (-(B : ℤ)) / 2 := by
    have h1 : (2 : ℝ) ^ (-(B + 10 : ℤ)) ≤ (2 : ℝ) ^ (-(B + 2 : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : (2 : ℝ) ^ (-(B + 9 : ℤ)) ≤ (2 : ℝ) ^ (-(B + 2 : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h3 : (2 : ℝ) ^ (-(B + 2 : ℤ)) + (2 : ℝ) ^ (-(B + 2 : ℤ)) = (2 : ℝ) ^ (-(B : ℤ)) / 2 := by
      rw [← two_mul, show (2 : ℝ) * (2 : ℝ) ^ (-(B + 2 : ℤ)) = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (-(B + 2 : ℤ)) by simp,
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        show (2 : ℝ) ^ (-(B : ℤ)) / 2 = (2 : ℝ) ^ (-(B : ℤ) - 1) by rw [zpow_sub₀ (by norm_num), zpow_one]]
      congr 1; omega
    linarith
  linarith

theorem complexLogCircleFixed_re_spec (φ : ℤ) (B : ℕ) :
    |((complexLogCircleFixed φ B).1 : ℝ) / (2 : ℝ) ^ B -
      (Complex.log ((3 / 2 : ℂ) + Complex.exp (Complex.I * (((φ : ℝ) / (2 : ℝ) ^ B : ℝ) : ℂ)))).re| ≤
      (2 : ℝ) ^ (-(B : ℤ)) := by
  unfold complexLogCircleFixed; dsimp only
  apply roundHalfUp_err_le (g := clogG B)
  have hB' : B + clogG B = clogB' B := rfl; rw [hB']
  set x := (φ : ℝ) / (2 : ℝ) ^ B
  set B' := clogB' B
  set K := clogK B
  set raw := clogLoop φ (clogG B) B' K 0 0 ((2 * 2 ^ B') / 3) 1
  set S := ∑ k ∈ Finset.range K, (-1 : ℝ) ^ k * (2 / 3 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) *
    Real.cos (((k + 1 : ℕ) : ℝ) * x)
  have hlog : |(logThreeHalvesFixed B' : ℝ) / (2 : ℝ) ^ B' - Real.log (3 / 2)| ≤ 1 / (2 : ℝ) ^ B' := by
    have h := logThreeHalvesFixed_spec B'
    rwa [zpow_neg, zpow_natCast, inv_eq_one_div] at h
  have hloop := (clogLoop_err φ B).1
  have htail := (clog_tail_bound x B).1
  rw [Int.cast_add, add_div]
  have hsplit : (logThreeHalvesFixed B' : ℝ) / (2 : ℝ) ^ B' + (raw.1 : ℝ) / (2 : ℝ) ^ B' -
        (Complex.log ((3 / 2 : ℂ) + Complex.exp (Complex.I * (x : ℂ)))).re =
      ((logThreeHalvesFixed B' : ℝ) / (2 : ℝ) ^ B' - Real.log (3 / 2)) +
      ((raw.1 : ℝ) / (2 : ℝ) ^ B' - S) -
      (((Complex.log ((3 / 2 : ℂ) + Complex.exp (Complex.I * (x : ℂ)))).re - Real.log (3 / 2)) - S) := by ring
  rw [hsplit]
  have ht1 := abs_sub (((logThreeHalvesFixed B' : ℝ) / (2 : ℝ) ^ B' - Real.log (3 / 2)) + ((raw.1 : ℝ) / (2 : ℝ) ^ B' - S))
    (((Complex.log ((3 / 2 : ℂ) + Complex.exp (Complex.I * (x : ℂ)))).re - Real.log (3 / 2)) - S)
  have ht2 := abs_add_le ((logThreeHalvesFixed B' : ℝ) / (2 : ℝ) ^ B' - Real.log (3 / 2))
    ((raw.1 : ℝ) / (2 : ℝ) ^ B' - S)
  have hcomb := clog_err_combine B
  have hadd : 1 / (2 : ℝ) ^ B' + (9 * (K : ℝ)) / (2 : ℝ) ^ B' = (9 * (K : ℝ) + 1) / (2 : ℝ) ^ B' := by ring
  linarith

theorem complexLogCircleFixed_im_spec (φ : ℤ) (B : ℕ) :
    |((complexLogCircleFixed φ B).2 : ℝ) / (2 : ℝ) ^ B -
      (Complex.log ((3 / 2 : ℂ) + Complex.exp (Complex.I * (((φ : ℝ) / (2 : ℝ) ^ B : ℝ) : ℂ)))).im| ≤
      (2 : ℝ) ^ (-(B : ℤ)) := by
  unfold complexLogCircleFixed; dsimp only
  apply roundHalfUp_err_le (g := clogG B)
  have hB' : B + clogG B = clogB' B := rfl; rw [hB']
  set x := (φ : ℝ) / (2 : ℝ) ^ B
  set B' := clogB' B
  set K := clogK B
  set raw := clogLoop φ (clogG B) B' K 0 0 ((2 * 2 ^ B') / 3) 1
  set S := ∑ k ∈ Finset.range K, (-1 : ℝ) ^ k * (2 / 3 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) *
    Real.sin (((k + 1 : ℕ) : ℝ) * x)
  have hloop := (clogLoop_err φ B).2
  have htail := (clog_tail_bound x B).2
  have hsub := abs_sub_le ((raw.2 : ℝ) / (2 : ℝ) ^ B') S
    (Complex.log ((3 / 2 : ℂ) + Complex.exp (Complex.I * (x : ℂ)))).im
  have htail' : |S - (Complex.log ((3 / 2 : ℂ) + Complex.exp (Complex.I * (x : ℂ)))).im| ≤ (2 : ℝ) ^ (-(B + 9 : ℤ)) := by
    rw [abs_sub_comm]; exact htail
  have hcomb := clog_err_combine B
  have h0 : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ B' := by positivity
  have hadd : (9 * (K : ℝ)) / (2 : ℝ) ^ B' + 1 / (2 : ℝ) ^ B' = (9 * (K : ℝ) + 1) / (2 : ℝ) ^ B' := by ring
  linarith

lemma sinCosFixed_natAbs_le (θ : ℤ) (B : ℕ) :
    (sinCosFixed θ B).1.natAbs ≤ 2 ^ (B + 1) ∧ (sinCosFixed θ B).2.natAbs ≤ 2 ^ (B + 1) := by
  have h2p : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have h1 : (2 : ℝ) ^ (-(B : ℤ)) ≤ 1 := by
    rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hc : |((sinCosFixed θ B).1 : ℝ) / (2 : ℝ) ^ B| ≤ 2 := by
    have h := sinCosFixed_cos_spec θ B
    have ht := abs_sub_abs_le_abs_sub (((sinCosFixed θ B).1 : ℝ) / (2 : ℝ) ^ B) (Real.cos ((θ : ℝ) / (2 : ℝ) ^ B))
    linarith [Real.abs_cos_le_one ((θ : ℝ) / (2 : ℝ) ^ B)]
  have hs : |((sinCosFixed θ B).2 : ℝ) / (2 : ℝ) ^ B| ≤ 2 := by
    have h := sinCosFixed_sin_spec θ B
    have ht := abs_sub_abs_le_abs_sub (((sinCosFixed θ B).2 : ℝ) / (2 : ℝ) ^ B) (Real.sin ((θ : ℝ) / (2 : ℝ) ^ B))
    linarith [Real.abs_sin_le_one ((θ : ℝ) / (2 : ℝ) ^ B)]
  rw [abs_div, abs_of_pos h2p, div_le_iff₀ h2p] at hc hs
  have hc' : ((sinCosFixed θ B).1.natAbs : ℝ) ≤ ((2 ^ (B + 1) : ℕ) : ℝ) := by
    rw [int_natAbs_cast_real]; push_cast; rw [pow_succ]; linarith
  have hs' : ((sinCosFixed θ B).2.natAbs : ℝ) ≤ ((2 ^ (B + 1) : ℕ) : ℝ) := by
    rw [int_natAbs_cast_real]; push_cast; rw [pow_succ]; linarith
  exact ⟨by exact_mod_cast hc', by exact_mod_cast hs'⟩

end PrimeDirichletTM2.TM2.ArithSubroutines.Transcendentals
