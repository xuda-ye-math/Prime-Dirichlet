import PrimeDirichletTM2.ArithSubroutines.Transcendentals.SeriesCore
import PrimeDirichletTM2.ArithSubroutines.Transcendentals.RatGeomMachine
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Certified Fixed-Point Specifications for `π`, `log 2`, `log (3/2)`, and `log m` (`Transcendentals.PiAndLogSpec`)

Analytic definitions and certified `≤ 2^(-B)` error bounds for:
- `fixedConstSeries`
- `piFixed`, `piFixed_spec` (Machin's formula `16 atan(1/5) - 4 atan(1/239)`)
- `log2Fixed`, `log2Fixed_spec`
- `logThreeHalvesFixed`, `logThreeHalvesFixed_spec`
- `logSmallFixed`, `logSmallFixed_spec` (`1 ≤ m`)

Re-exported with `FinTM2` realizations by `Transcendentals.PiAndLog`.
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines

namespace PrimeDirichletTM2.TM2.ArithSubroutines.Transcendentals

set_option Elab.async false

/-! ## Section 1: Analytic Tail Bounds & Series Identities -/

lemma two_pow_pred_natEnc_length_le {n : ℕ} (hn : 1 ≤ n) :
    2 ^ ((natEnc n).length - 1) ≤ n := by
  induction n using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm1 : m = 1
    · subst hm1; decide
    · have hm0 : m ≠ 0 := by omega
      have hdiv_pos : 1 ≤ m / 2 := by omega
      have hlen : (natEnc m).length = (natEnc (m / 2)).length + 1 := by
        rw [natEnc_cons_div_mod hm0, List.length_cons]
      have hrec := ih (m / 2) (by omega) hdiv_pos
      have hlen_pos : 1 ≤ (natEnc (m / 2)).length := by
        have hlt := lt_two_pow_natEnc_length (m / 2)
        rcases Nat.eq_zero_or_pos (natEnc (m / 2)).length with h | h
        · rw [h] at hlt; simp at hlt; omega
        · exact h
      have hsub : (natEnc m).length - 1 = ((natEnc (m / 2)).length - 1) + 1 := by omega
      rw [hsub, pow_succ]
      omega

/-- Master real error bound for `ratGeomSum` against an infinite geometric-division series
`∑' k, (num0 / den0) * (numMul / denDiv)^k / (d0 + dStep * k)`. -/
private lemma ratGeomSum_hasSum_err
    {numMul denDiv dStep num0 den0 d0 B' K : ℕ} {target : ℝ}
    (hratio : 2 * numMul ≤ denDiv) (hdenDiv : 0 < denDiv)
    (hden0 : 0 < den0) (hd0 : 1 ≤ d0)
    (hnum0_le : num0 ≤ den0)
    (hsum : HasSum (fun k : ℕ =>
      ((num0 : ℝ) / (den0 : ℝ)) * ((numMul : ℝ) / (denDiv : ℝ)) ^ k / ((d0 + dStep * k : ℕ) : ℝ))
      target) :
    0 ≤ target - (ratGeomSum numMul denDiv dStep (2 ^ B' * num0 / den0) d0 K : ℝ) / (2 : ℝ) ^ B' ∧
    target - (ratGeomSum numMul denDiv dStep (2 ^ B' * num0 / den0) d0 K : ℝ) / (2 : ℝ) ^ B' ≤
      ((3 * K : ℕ) : ℝ) / (2 : ℝ) ^ B' + 2 / (2 : ℝ) ^ K := by
  set r : ℝ := (numMul : ℝ) / (denDiv : ℝ)
  set c : ℝ := (num0 : ℝ) / (den0 : ℝ)
  set pow0 : ℕ := 2 ^ B' * num0 / den0
  have h2B' : (0 : ℝ) < (2 : ℝ) ^ B' := by positivity
  have hdenDivR : (0 : ℝ) < (denDiv : ℝ) := by exact_mod_cast hdenDiv
  have hden0R : (0 : ℝ) < (den0 : ℝ) := by exact_mod_cast hden0
  have hr0 : 0 ≤ r := by positivity
  have hr_half : r ≤ 1 / 2 := by
    dsimp only [r]; rw [div_le_div_iff₀ hdenDivR (by norm_num : (0 : ℝ) < 2)]
    have : (2 * numMul : ℝ) ≤ (denDiv : ℝ) := by exact_mod_cast hratio
    linarith
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := by
    dsimp only [c]; rw [div_le_one hden0R]; exact_mod_cast hnum0_le
  have hpow0_lo : (pow0 : ℝ) ≤ (2 : ℝ) ^ B' * c := by
    dsimp only [pow0, c]
    rw [← mul_div_assoc, le_div_iff₀ hden0R]
    have hnat : (2 ^ B' * num0 / den0) * den0 ≤ 2 ^ B' * num0 := Nat.div_mul_le_self _ _
    have : ((2 ^ B' * num0 / den0 : ℕ) : ℝ) * (den0 : ℝ) ≤ ((2 ^ B' * num0 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa [Nat.cast_mul, Nat.cast_pow] using this
  have hpow0_hi : (2 : ℝ) ^ B' * c ≤ (pow0 : ℝ) + 2 := by
    dsimp only [pow0, c]
    have hnat : 2 ^ B' * num0 < (2 ^ B' * num0 / den0 + 1) * den0 := by
      have := Nat.lt_div_mul_add (a := 2 ^ B' * num0) hden0
      rw [add_mul, one_mul]; omega
    have hreal : ((2 ^ B' * num0 : ℕ) : ℝ) < (((2 ^ B' * num0 / den0 : ℕ) : ℝ) + 1) * (den0 : ℝ) := by
      exact_mod_cast hnat
    have hdiv : (2 : ℝ) ^ B' * ((num0 : ℝ) / (den0 : ℝ)) < ((2 ^ B' * num0 / den0 : ℕ) : ℝ) + 1 := by
      rw [← mul_div_assoc, div_lt_iff₀ hden0R]
      simpa [Nat.cast_mul, Nat.cast_pow] using hreal
    linarith
  have hrg := ratGeomSum_bounds (dStep := dStep) (K := K) hdenDiv hratio hd0 hpow0_lo hpow0_hi
  have hsum_scale : (∑ k ∈ Finset.range K,
      ((2 : ℝ) ^ B' * c) * r ^ k / ((d0 + dStep * k : ℕ) : ℝ)) / (2 : ℝ) ^ B' =
      ∑ k ∈ Finset.range K, c * r ^ k / ((d0 + dStep * k : ℕ) : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hne : (2 : ℝ) ^ B' ≠ 0 := ne_of_gt h2B'
    field_simp [hne]
  have hterm_nn : ∀ k : ℕ, 0 ≤ c * r ^ k / ((d0 + dStep * k : ℕ) : ℝ) := fun k => by positivity
  have htail_hasSum : HasSum (fun k : ℕ => c * r ^ (k + K) / ((d0 + dStep * (k + K) : ℕ) : ℝ))
      (target - ∑ k ∈ Finset.range K, c * r ^ k / ((d0 + dStep * k : ℕ) : ℝ)) :=
    (hasSum_nat_add_iff' K).mpr hsum
  have htail_nn : 0 ≤ target - ∑ k ∈ Finset.range K, c * r ^ k / ((d0 + dStep * k : ℕ) : ℝ) :=
    htail_hasSum.nonneg (fun k => hterm_nn (k + K))
  have htail_le : target - ∑ k ∈ Finset.range K, c * r ^ k / ((d0 + dStep * k : ℕ) : ℝ) ≤
      2 / (2 : ℝ) ^ K := by
    have hgeom : HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ K * (1 / 2 : ℝ) ^ k)
        ((1 / 2 : ℝ) ^ K * (1 - 1 / 2 : ℝ)⁻¹) :=
      (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hpt : ∀ k : ℕ, c * r ^ (k + K) / ((d0 + dStep * (k + K) : ℕ) : ℝ) ≤
        (1 / 2 : ℝ) ^ K * (1 / 2 : ℝ) ^ k := by
      intro k
      have hd_ge1 : (1 : ℝ) ≤ ((d0 + dStep * (k + K) : ℕ) : ℝ) := by
        exact_mod_cast (show 1 ≤ d0 + dStep * (k + K) by omega)
      calc c * r ^ (k + K) / ((d0 + dStep * (k + K) : ℕ) : ℝ)
          ≤ c * r ^ (k + K) / 1 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hd_ge1
        _ = c * r ^ (k + K) := div_one _
        _ ≤ 1 * (1 / 2 : ℝ) ^ (k + K) :=
            mul_le_mul hc1 (pow_le_pow_left₀ hr0 hr_half _) (by positivity) (by norm_num)
        _ = (1 / 2 : ℝ) ^ K * (1 / 2 : ℝ) ^ k := by rw [one_mul, pow_add, mul_comm]
    have hle := hasSum_le hpt htail_hasSum hgeom
    refine le_trans hle ?_
    have heq : (1 / 2 : ℝ) ^ K * (1 - 1 / 2 : ℝ)⁻¹ = 2 / (2 : ℝ) ^ K := by
      rw [one_div_pow]; ring
    linarith
  have hrg_lo : 0 ≤ (∑ k ∈ Finset.range K, c * r ^ k / ((d0 + dStep * k : ℕ) : ℝ)) -
      (ratGeomSum numMul denDiv dStep pow0 d0 K : ℝ) / (2 : ℝ) ^ B' := by
    rw [← hsum_scale, ← sub_div]
    exact div_nonneg (by linarith [hrg.1]) (le_of_lt h2B')
  have hrg_hi : (∑ k ∈ Finset.range K, c * r ^ k / ((d0 + dStep * k : ℕ) : ℝ)) -
      (ratGeomSum numMul denDiv dStep pow0 d0 K : ℝ) / (2 : ℝ) ^ B' ≤
      ((3 * K : ℕ) : ℝ) / (2 : ℝ) ^ B' := by
    rw [← hsum_scale, ← sub_div]
    exact div_le_div_of_nonneg_right (by simpa [Nat.cast_mul, Nat.cast_ofNat] using hrg.2) (le_of_lt h2B')
  exact ⟨by linarith, by linarith⟩

private lemma linear_le_two_pow_shift (B : ℕ) : 3 * (B + 10) ≤ 2 ^ (B + 6) := by
  induction B with
  | zero => norm_num
  | succ n ih =>
    rw [show n + 1 + 6 = (n + 6) + 1 by omega, pow_succ]
    have : 64 ≤ 2 ^ (n + 6) := by
      calc (64 : ℕ) = 2 ^ 6 := by norm_num
        _ ≤ 2 ^ (n + 6) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

/-- Convenient specialization: at `B' = 2 * B + 20`, `K = B + 10`, any qualifying `ratGeomSum`
approximates its target to within `2^(-(B + 8))`. -/
private lemma ratGeomSum_err_le_pow8
    {numMul denDiv dStep num0 den0 d0 B : ℕ} {target : ℝ}
    (hratio : 2 * numMul ≤ denDiv) (hdenDiv : 0 < denDiv)
    (hden0 : 0 < den0) (hd0 : 1 ≤ d0) (hnum0_le : num0 ≤ den0)
    (hsum : HasSum (fun k : ℕ =>
      ((num0 : ℝ) / (den0 : ℝ)) * ((numMul : ℝ) / (denDiv : ℝ)) ^ k / ((d0 + dStep * k : ℕ) : ℝ))
      target) :
    |target - (ratGeomSum numMul denDiv dStep (2 ^ (2 * B + 20) * num0 / den0) d0 (B + 10) : ℝ) /
      (2 : ℝ) ^ (2 * B + 20)| ≤ (2 : ℝ) ^ (-(B : ℤ)) / 256 := by
  have h := ratGeomSum_hasSum_err (B' := 2 * B + 20) (K := B + 10)
    hratio hdenDiv hden0 hd0 hnum0_le hsum
  rw [abs_of_nonneg h.1]
  refine le_trans h.2 ?_
  have hlin : ((3 * (B + 10) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (B + 6) := by
    exact_mod_cast linear_le_two_pow_shift B
  have h2B : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have h1 : ((3 * (B + 10) : ℕ) : ℝ) / (2 : ℝ) ^ (2 * B + 20) ≤
      (2 : ℝ) ^ (-(B : ℤ)) / 1024 := by
    have hpow : (2 : ℝ) ^ (2 * B + 20) = (2 : ℝ) ^ (B + 6) * (2 : ℝ) ^ B * 16384 := by
      have : 2 * B + 20 = (B + 6) + B + 14 := by omega
      rw [this, pow_add, pow_add]; norm_num
    rw [hpow, zpow_neg, zpow_natCast]
    calc ((3 * (B + 10) : ℕ) : ℝ) / ((2 : ℝ) ^ (B + 6) * (2 : ℝ) ^ B * 16384)
        ≤ (2 : ℝ) ^ (B + 6) / ((2 : ℝ) ^ (B + 6) * (2 : ℝ) ^ B * 16384) :=
          div_le_div_of_nonneg_right hlin (by positivity)
      _ = ((2 : ℝ) ^ B)⁻¹ / 16384 := by
          have : (2 : ℝ) ^ (B + 6) ≠ 0 := by positivity
          field_simp
      _ ≤ ((2 : ℝ) ^ B)⁻¹ / 1024 := by
          have : (0 : ℝ) ≤ ((2 : ℝ) ^ B)⁻¹ := by positivity
          linarith
  have h2 : (2 : ℝ) / (2 : ℝ) ^ (B + 10) = (2 : ℝ) ^ (-(B : ℤ)) / 512 := by
    rw [pow_add, zpow_neg, zpow_natCast]; norm_num; field_simp; ring
  linarith

/-- Machin's formula: `π = 16 arctan(1/5) - 4 arctan(1/239)`. -/
theorem machin_pi_eq :
    Real.pi = 16 * Real.arctan (1 / 5 : ℝ) - 4 * Real.arctan (1 / 239 : ℝ) := by
  have h1 : Real.arctan (1 / 5 : ℝ) + Real.arctan (1 / 5 : ℝ) = Real.arctan (5 / 12 : ℝ) := by
    rw [Real.arctan_add (by norm_num)]; congr 1; norm_num
  have h2 : Real.arctan (5 / 12 : ℝ) + Real.arctan (5 / 12 : ℝ) = Real.arctan (120 / 119 : ℝ) := by
    rw [Real.arctan_add (by norm_num)]; congr 1; norm_num
  have h3 : Real.arctan (1 : ℝ) + Real.arctan (1 / 239 : ℝ) = Real.arctan (120 / 119 : ℝ) := by
    rw [Real.arctan_add (by norm_num)]; congr 1; norm_num
  have h4 := Real.arctan_one
  linarith

/-- Splitting `arctan(1 / d)` into even minus odd positive geometric-division series. -/
private lemma arctan_inv_hasSum_split {d : ℕ} (hd : 2 ≤ d) :
    ∃ aPos aNeg : ℝ,
      Real.arctan (1 / (d : ℝ)) = aPos - aNeg ∧
      HasSum (fun k : ℕ => ((1 : ℕ) / (d : ℝ)) * (((1 : ℕ) : ℝ) / ((d ^ 4 : ℕ) : ℝ)) ^ k /
        ((1 + 4 * k : ℕ) : ℝ)) aPos ∧
      HasSum (fun k : ℕ => ((1 : ℕ) / ((d ^ 3 : ℕ) : ℝ)) * (((1 : ℕ) : ℝ) / ((d ^ 4 : ℕ) : ℝ)) ^ k /
        ((3 + 4 * k : ℕ) : ℝ)) aNeg := by
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_ne : (d : ℝ) ≠ 0 := by linarith
  have hnorm : ‖(1 / (d : ℝ))‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [div_lt_one (by linarith)]; linarith
  have hatan := Real.hasSum_arctan hnorm
  have hsum_even : Summable (fun k : ℕ =>
      ((1 : ℕ) / (d : ℝ)) * (((1 : ℕ) : ℝ) / ((d ^ 4 : ℕ) : ℝ)) ^ k / ((1 + 4 * k : ℕ) : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      ((summable_geometric_of_lt_one (by positivity)
        (show (1 / (d : ℝ) ^ 4) < 1 by
          rw [div_lt_one (by positivity)]
          calc (1 : ℝ) < 2 ^ 4 := by norm_num
            _ ≤ (d : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hdR 4)).mul_left (1 / (d : ℝ)))
    have h1 : (1 : ℝ) ≤ ((1 + 4 * k : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 1 + 4 * k by omega)
    rw [Nat.cast_one, Nat.cast_pow]
    exact div_le_self (by positivity) h1
  have hsum_odd : Summable (fun k : ℕ =>
      ((1 : ℕ) / ((d ^ 3 : ℕ) : ℝ)) * (((1 : ℕ) : ℝ) / ((d ^ 4 : ℕ) : ℝ)) ^ k / ((3 + 4 * k : ℕ) : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      ((summable_geometric_of_lt_one (by positivity)
        (show (1 / (d : ℝ) ^ 4) < 1 by
          rw [div_lt_one (by positivity)]
          calc (1 : ℝ) < 2 ^ 4 := by norm_num
            _ ≤ (d : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hdR 4)).mul_left (1 / (d : ℝ) ^ 3))
    have h1 : (1 : ℝ) ≤ ((3 + 4 * k : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 3 + 4 * k by omega)
    rw [Nat.cast_one, Nat.cast_pow, Nat.cast_pow]
    exact div_le_self (by positivity) h1
  refine ⟨∑' k, _, ∑' k, _, ?_, hsum_even.hasSum, hsum_odd.hasSum⟩
  have hev : (fun k : ℕ => (-1 : ℝ) ^ (2 * k) * (1 / (d : ℝ)) ^ (2 * (2 * k) + 1) / ↑(2 * (2 * k) + 1)) =
      (fun k : ℕ => ((1 : ℕ) / (d : ℝ)) * (((1 : ℕ) : ℝ) / ((d ^ 4 : ℕ) : ℝ)) ^ k / ((1 + 4 * k : ℕ) : ℝ)) := by
    funext k
    have hneg : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
    have h4 : (2 * (2 * k) + 1 : ℕ) = 1 + 4 * k := by omega
    rw [hneg, one_mul, Nat.cast_one, Nat.cast_pow, h4, one_div_pow, one_div_pow, pow_add, pow_one,
      pow_mul]
    field_simp [hd_ne]
  have hodd : (fun k : ℕ => (-1 : ℝ) ^ (2 * k + 1) * (1 / (d : ℝ)) ^ (2 * (2 * k + 1) + 1) / ↑(2 * (2 * k + 1) + 1)) =
      (fun k : ℕ => -(((1 : ℕ) / ((d ^ 3 : ℕ) : ℝ)) * (((1 : ℕ) : ℝ) / ((d ^ 4 : ℕ) : ℝ)) ^ k /
        ((3 + 4 * k : ℕ) : ℝ))) := by
    funext k
    have hneg : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    have h4 : (2 * (2 * k + 1) + 1 : ℕ) = 3 + 4 * k := by omega
    rw [hneg, Nat.cast_one, Nat.cast_pow, Nat.cast_pow, h4, one_div_pow, one_div_pow, pow_add,
      pow_mul]
    field_simp [hd_ne]
  have hcomb : HasSum (fun n : ℕ => (-1 : ℝ) ^ n * (1 / (d : ℝ)) ^ (2 * n + 1) / ↑(2 * n + 1))
      ((∑' k, ((1 : ℕ) / (d : ℝ)) * (((1 : ℕ) : ℝ) / ((d ^ 4 : ℕ) : ℝ)) ^ k / ((1 + 4 * k : ℕ) : ℝ)) +
       -(∑' k, ((1 : ℕ) / ((d ^ 3 : ℕ) : ℝ)) * (((1 : ℕ) : ℝ) / ((d ^ 4 : ℕ) : ℝ)) ^ k / ((3 + 4 * k : ℕ) : ℝ))) :=
    HasSum.even_add_odd (by rw [hev]; exact hsum_even.hasSum) (by rw [hodd]; exact hsum_odd.hasSum.neg)
  have heq := hatan.unique hcomb
  linarith

/-- Series for `log ((1 + u) / (1 - u)) / 2` when `0 ≤ u < 1`. -/
private lemma half_log_one_add_div_one_sub_hasSum {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    HasSum (fun k : ℕ => u * (u ^ 2) ^ k / ((1 + 2 * k : ℕ) : ℝ))
      (Real.log ((1 + u) / (1 - u)) / 2) := by
  have h1 : |u| < 1 := by rwa [abs_of_nonneg hu0]
  have h2 : |-u| < 1 := by rwa [abs_neg]
  have hs1 := Real.hasSum_pow_div_log_of_abs_lt_one h1
  have hs2 := Real.hasSum_pow_div_log_of_abs_lt_one h2
  have hsub := hs1.sub hs2
  have hhalf := hsub.div_const 2
  have hlog : (-Real.log (1 - u) - -Real.log (1 - -u)) / 2 = Real.log ((1 + u) / (1 - u)) / 2 := by
    rw [sub_neg_eq_add, Real.log_div (by linarith) (by linarith)]; ring
  rw [hlog] at hhalf
  have hterm : (fun n : ℕ => (u ^ (n + 1) / ((n : ℝ) + 1) - (-u) ^ (n + 1) / ((n : ℝ) + 1)) / 2) =
      (fun n : ℕ => if Even n then u ^ (n + 1) / ((n : ℝ) + 1) else 0) := by
    funext n
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · simp only [show Even (k + k) from ⟨k, rfl⟩, ↓reduceIte]
      have hneg : (-u) ^ (k + k + 1) = -u ^ (k + k + 1) := by
        rw [show k + k + 1 = 2 * k + 1 by omega, Odd.neg_pow ⟨k, rfl⟩]
      rw [hneg]; ring
    · simp only [show ¬ Even (2 * k + 1) from Nat.not_even_iff_odd.mpr ⟨k, rfl⟩, ↓reduceIte]
      have hpos : (-u) ^ (2 * k + 1 + 1) = u ^ (2 * k + 1 + 1) := by
        rw [show 2 * k + 1 + 1 = (k + 1) + (k + 1) by omega, Even.neg_pow ⟨k + 1, rfl⟩]
      rw [hpos]; ring
  rw [hterm] at hhalf
  have hinj : Function.Injective (fun k : ℕ => 2 * k) := fun a b h => by dsimp only at h; omega
  have hsupp : ∀ n : ℕ, n ∉ Set.range (fun k : ℕ => 2 * k) →
      (if Even n then u ^ (n + 1) / ((n : ℝ) + 1) else 0) = 0 := by
    intro n hn
    have hne : ¬ Even n := by
      rintro ⟨k, rfl⟩; exact hn ⟨k, by dsimp only; omega⟩
    simp [hne]
  have hcomp := (Function.Injective.hasSum_iff hinj hsupp).mpr hhalf
  convert hcomp using 1
  funext k
  simp only [Function.comp_apply, show Even (2 * k) from ⟨k, by omega⟩, ↓reduceIte,
    Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
  rw [← pow_mul, ← pow_succ', add_comm (1 : ℝ)]

/-! ## Section 2: Fixed-Point Definitions & Certified Error Specifications -/

/-- Generic fixed-point geometric-division evaluator for constant parameters `(numMul, denDiv, dStep, dInit, d0)`. -/
def fixedConstSeries (numMul denDiv dStep dInit d0 B' K : ℕ) : ℕ :=
  ratGeomSum numMul denDiv dStep (2 ^ B' / dInit) d0 K

/-- Fixed-point `π` to precision `2^(-B)` via Machin's formula `16 atan(1/5) - 4 atan(1/239)`. -/
def piFixed (B : ℕ) : ℤ :=
  let B' := 2 * B + 20
  let K := B + 10
  let a5p := fixedConstSeries 1 625 4 5 1 B' K
  let a5n := fixedConstSeries 1 625 4 125 3 B' K
  let a239p := fixedConstSeries 1 (239 ^ 4) 4 239 1 B' K
  let a239n := fixedConstSeries 1 (239 ^ 4) 4 (239 ^ 3) 3 B' K
  let raw : ℤ := 16 * ((a5p : ℤ) - (a5n : ℤ)) - 4 * ((a239p : ℤ) - (a239n : ℤ))
  roundHalfUp raw (B + 20)

theorem piFixed_spec (B : ℕ) :
    |(piFixed B : ℝ) / (2 : ℝ) ^ B - Real.pi| ≤ (2 : ℝ) ^ (-(B : ℤ)) := by
  unfold piFixed
  dsimp only
  apply roundHalfUp_err_le (g := B + 20)
  rw [show B + (B + 20) = 2 * B + 20 by omega]
  obtain ⟨a5p, a5n, h5eq, h5p, h5n⟩ := arctan_inv_hasSum_split (d := 5) (by norm_num)
  obtain ⟨b1p, b1n, h239eq, h239p, h239n⟩ := arctan_inv_hasSum_split (d := 239) (by norm_num)
  have e5p := ratGeomSum_err_le_pow8 (B := B) (numMul := 1) (denDiv := 625) (dStep := 4)
    (num0 := 1) (den0 := 5) (d0 := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by simpa [show (5 ^ 4 : ℕ) = 625 by norm_num] using h5p)
  have e5n := ratGeomSum_err_le_pow8 (B := B) (numMul := 1) (denDiv := 625) (dStep := 4)
    (num0 := 1) (den0 := 125) (d0 := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by simpa [show (5 ^ 4 : ℕ) = 625 by norm_num, show (5 ^ 3 : ℕ) = 125 by norm_num] using h5n)
  have e239p := ratGeomSum_err_le_pow8 (B := B) (numMul := 1) (denDiv := 239 ^ 4) (dStep := 4)
    (num0 := 1) (den0 := 239) (d0 := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) h239p
  have e239n := ratGeomSum_err_le_pow8 (B := B) (numMul := 1) (denDiv := 239 ^ 4) (dStep := 4)
    (num0 := 1) (den0 := 239 ^ 3) (d0 := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) h239n
  simp only [mul_one, fixedConstSeries] at e5p e5n e239p e239n ⊢
  norm_num at h5eq h239eq
  rw [machin_pi_eq, h5eq, h239eq]
  set s5p := ratGeomSum 1 625 4 (2 ^ (2 * B + 20) / 5) 1 (B + 10)
  set s5n := ratGeomSum 1 625 4 (2 ^ (2 * B + 20) / 125) 3 (B + 10)
  set s239p := ratGeomSum 1 (239 ^ 4) 4 (2 ^ (2 * B + 20) / 239) 1 (B + 10)
  set s239n := ratGeomSum 1 (239 ^ 4) 4 (2 ^ (2 * B + 20) / 239 ^ 3) 3 (B + 10)
  have hpi : (((16 * ((s5p : ℤ) - (s5n : ℤ)) - 4 * ((s239p : ℤ) - (s239n : ℤ)) : ℤ) : ℝ) /
      (2 : ℝ) ^ (2 * B + 20)) - (16 * (a5p - a5n) - 4 * (b1p - b1n)) =
      -(16 * (a5p - (s5p : ℝ) / (2 : ℝ) ^ (2 * B + 20))) +
       16 * (a5n - (s5n : ℝ) / (2 : ℝ) ^ (2 * B + 20)) +
       4 * (b1p - (s239p : ℝ) / (2 : ℝ) ^ (2 * B + 20)) -
       4 * (b1n - (s239n : ℝ) / (2 : ℝ) ^ (2 * B + 20)) := by
    push_cast; ring
  rw [hpi]
  have htri : ∀ x y z w : ℝ, |-x + y + z - w| ≤ |x| + |y| + |z| + |w| := fun x y z w => by
    calc |-x + y + z - w|
        = |(-x + y + z) + (-w)| := by ring_nf
      _ ≤ |-x + y + z| + |-w| := abs_add_le _ _
      _ = |(-x + y) + z| + |w| := by rw [abs_neg]
      _ ≤ |-x + y| + |z| + |w| := by linarith [abs_add_le (-x + y) z]
      _ ≤ |-x| + |y| + |z| + |w| := by linarith [abs_add_le (-x) y]
      _ = |x| + |y| + |z| + |w| := by rw [abs_neg]
  refine le_trans (htri _ _ _ _) ?_
  simp only [abs_mul, show |(16 : ℝ)| = 16 by norm_num, show |(4 : ℝ)| = 4 by norm_num]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-(B : ℤ)) := by positivity
  linarith

/-- Fixed-point `log 2` to precision `2^(-B)` via `2 ∑ 1 / ((2k + 1) * 3^(2k + 1))`. -/
def log2Fixed (B : ℕ) : ℤ :=
  let raw : ℕ := 2 * fixedConstSeries 1 9 2 3 1 (2 * B + 20) (B + 10)
  roundHalfUp (raw : ℤ) (B + 20)

theorem log2Fixed_spec (B : ℕ) :
    |(log2Fixed B : ℝ) / (2 : ℝ) ^ B - Real.log 2| ≤ (2 : ℝ) ^ (-(B : ℤ)) := by
  unfold log2Fixed
  dsimp only
  apply roundHalfUp_err_le (g := B + 20)
  rw [show B + (B + 20) = 2 * B + 20 by omega]
  have hs := half_log_one_add_div_one_sub_hasSum (u := (1 / 3 : ℝ)) (by norm_num) (by norm_num)
  have hlog2 : Real.log ((1 + (1 / 3 : ℝ)) / (1 - (1 / 3 : ℝ))) / 2 = Real.log 2 / 2 := by
    congr 1; congr 1; norm_num
  rw [hlog2] at hs
  have hs' : HasSum (fun k : ℕ =>
      ((1 : ℕ) / (3 : ℝ)) * (((1 : ℕ) : ℝ) / ((9 : ℕ) : ℝ)) ^ k / ((1 + 2 * k : ℕ) : ℝ))
      (Real.log 2 / 2) := by
    convert hs using 1; funext k; push_cast; norm_num
  have herr := ratGeomSum_err_le_pow8 (B := B) (numMul := 1) (denDiv := 9) (dStep := 2)
    (num0 := 1) (den0 := 3) (d0 := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hs'
  simp only [mul_one, fixedConstSeries] at herr ⊢
  set S := ratGeomSum 1 9 2 (2 ^ (2 * B + 20) / 3) 1 (B + 10)
  have hdiff : (((2 * S : ℕ) : ℤ) : ℝ) / (2 : ℝ) ^ (2 * B + 20) - Real.log 2 =
      -(2 * (Real.log 2 / 2 - (S : ℝ) / (2 : ℝ) ^ (2 * B + 20))) := by push_cast; ring
  rw [hdiff, abs_neg, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-(B : ℤ)) := by positivity
  linarith

/-- Fixed-point `log (3 / 2)` to precision `2^(-B)` via `2 ∑ 1 / ((2k + 1) * 5^(2k + 1))`. -/
def logThreeHalvesFixed (B : ℕ) : ℤ :=
  let raw : ℕ := 2 * fixedConstSeries 1 25 2 5 1 (2 * B + 20) (B + 10)
  roundHalfUp (raw : ℤ) (B + 20)

theorem logThreeHalvesFixed_spec (B : ℕ) :
    |(logThreeHalvesFixed B : ℝ) / (2 : ℝ) ^ B - Real.log (3 / 2)| ≤ (2 : ℝ) ^ (-(B : ℤ)) := by
  unfold logThreeHalvesFixed
  dsimp only
  apply roundHalfUp_err_le (g := B + 20)
  rw [show B + (B + 20) = 2 * B + 20 by omega]
  have hs := half_log_one_add_div_one_sub_hasSum (u := (1 / 5 : ℝ)) (by norm_num) (by norm_num)
  have hlog32 : Real.log ((1 + (1 / 5 : ℝ)) / (1 - (1 / 5 : ℝ))) / 2 = Real.log (3 / 2) / 2 := by
    congr 1; congr 1; norm_num
  rw [hlog32] at hs
  have hs' : HasSum (fun k : ℕ =>
      ((1 : ℕ) / (5 : ℝ)) * (((1 : ℕ) : ℝ) / ((25 : ℕ) : ℝ)) ^ k / ((1 + 2 * k : ℕ) : ℝ))
      (Real.log (3 / 2) / 2) := by
    convert hs using 1; funext k; push_cast; norm_num
  have herr := ratGeomSum_err_le_pow8 (B := B) (numMul := 1) (denDiv := 25) (dStep := 2)
    (num0 := 1) (den0 := 5) (d0 := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hs'
  simp only [mul_one, fixedConstSeries] at herr ⊢
  set S := ratGeomSum 1 25 2 (2 ^ (2 * B + 20) / 5) 1 (B + 10)
  have hdiff : (((2 * S : ℕ) : ℤ) : ℝ) / (2 : ℝ) ^ (2 * B + 20) - Real.log (3 / 2) =
      -(2 * (Real.log (3 / 2) / 2 - (S : ℝ) / (2 : ℝ) ^ (2 * B + 20))) := by push_cast; ring
  rw [hdiff, abs_neg, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-(B : ℤ)) := by positivity
  linarith

/-- Fixed-point `log m` to precision `2^(-B)` for any positive natural `m ≥ 1`, using
`m = 2^e * (1 + u) / (1 - u)` with `e = (natEnc m).length - 1` and `u = (m - 2^e) / (m + 2^e) < 1/3`. -/
def logSmallFixed (m B : ℕ) : ℤ :=
  let L := (natEnc m).length
  let e := L - 1
  let B0 := B + L
  let B' := 2 * B0 + 20
  let K := B0 + 10
  let p2 := 2 ^ e
  let num := m - p2
  let den := m + p2
  let rawLog2 := 2 * fixedConstSeries 1 9 2 3 1 B' K
  let rawRem := 2 * ratGeomSum (num * num) (den * den) 2 (2 ^ B' * num / den) 1 K
  roundHalfUp ((e * rawLog2 + rawRem : ℕ) : ℤ) (B + 2 * L + 20)

theorem logSmallFixed_spec {m : ℕ} (hm : 1 ≤ m) (B : ℕ) :
    |(logSmallFixed m B : ℝ) / (2 : ℝ) ^ B - Real.log (m : ℝ)| ≤ (2 : ℝ) ^ (-(B : ℤ)) := by
  unfold logSmallFixed
  dsimp only
  set L := (natEnc m).length
  set e := L - 1
  set B0 := B + L
  apply roundHalfUp_err_le (g := B + 2 * L + 20)
  rw [show B + (B + 2 * L + 20) = 2 * B0 + 20 by omega]
  have hlo : 2 ^ e ≤ m := two_pow_pred_natEnc_length_le hm
  have hhi : m < 2 ^ L := lt_two_pow_natEnc_length m
  have hLpos : 1 ≤ L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · rw [h] at hhi; simp at hhi; omega
    · exact h
  have hL_eq : e + 1 = L := by omega
  have hhi2 : m < 2 * 2 ^ e := by
    have : 2 ^ L = 2 * 2 ^ e := by rw [← hL_eq, pow_succ']
    omega
  set num := m - 2 ^ e
  set den := m + 2 ^ e
  have hden_pos : 0 < den := by omega
  have hnum_le_den : num ≤ den := by omega
  have h3num_lt : 3 * num < den := by omega
  have hratio : 2 * (num * num) ≤ den * den := by nlinarith
  have hden2_pos : 0 < den * den := Nat.mul_pos hden_pos hden_pos
  have hu0 : (0 : ℝ) ≤ (num : ℝ) / (den : ℝ) := by positivity
  have hu1 : (num : ℝ) / (den : ℝ) < 1 := by
    rw [div_lt_one (by exact_mod_cast hden_pos)]; exact_mod_cast (show num < den by omega)
  have hlog_split : Real.log (m : ℝ) =
      (e : ℝ) * Real.log 2 + Real.log ((1 + (num : ℝ) / (den : ℝ)) / (1 - (num : ℝ) / (den : ℝ))) := by
    have h2epos : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
    have hnumR : (num : ℝ) = (m : ℝ) - (2 : ℝ) ^ e := by
      have : (num : ℝ) + (2 : ℝ) ^ e = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hlo
      linarith
    have hdenR : (den : ℝ) = (m : ℝ) + (2 : ℝ) ^ e := by
      exact_mod_cast (rfl : den = m + 2 ^ e)
    have hfrac : (1 + (num : ℝ) / (den : ℝ)) / (1 - (num : ℝ) / (den : ℝ)) =
        (m : ℝ) / (2 : ℝ) ^ e := by
      have hden_ne : (den : ℝ) ≠ 0 := by exact_mod_cast (show den ≠ 0 by omega)
      have hsub_ne : (den : ℝ) - (num : ℝ) ≠ 0 := by rw [hdenR, hnumR]; linarith
      field_simp [hden_ne, hsub_ne]
      rw [hnumR, hdenR]; ring
    rw [hfrac, Real.log_div (by exact_mod_cast (show m ≠ 0 by omega)) (ne_of_gt h2epos),
      Real.log_pow]
    ring
  have hs2 := half_log_one_add_div_one_sub_hasSum (u := (1 / 3 : ℝ)) (by norm_num) (by norm_num)
  have hlog2 : Real.log ((1 + (1 / 3 : ℝ)) / (1 - (1 / 3 : ℝ))) / 2 = Real.log 2 / 2 := by
    congr 1; congr 1; norm_num
  rw [hlog2] at hs2
  have hs2' : HasSum (fun k : ℕ =>
      ((1 : ℕ) / (3 : ℝ)) * (((1 : ℕ) : ℝ) / ((9 : ℕ) : ℝ)) ^ k / ((1 + 2 * k : ℕ) : ℝ))
      (Real.log 2 / 2) := by
    convert hs2 using 1; funext k; push_cast; norm_num
  have herr2 := ratGeomSum_err_le_pow8 (B := B0) (numMul := 1) (denDiv := 9) (dStep := 2)
    (num0 := 1) (den0 := 3) (d0 := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hs2'
  have hsRem := half_log_one_add_div_one_sub_hasSum hu0 hu1
  have hsRem' : HasSum (fun k : ℕ =>
      ((num : ℝ) / (den : ℝ)) * (((num * num : ℕ) : ℝ) / ((den * den : ℕ) : ℝ)) ^ k /
        ((1 + 2 * k : ℕ) : ℝ))
      (Real.log ((1 + (num : ℝ) / (den : ℝ)) / (1 - (num : ℝ) / (den : ℝ))) / 2) := by
    convert hsRem using 1; funext k; push_cast; ring
  have herrRem := ratGeomSum_err_le_pow8 (B := B0) (numMul := num * num) (denDiv := den * den)
    (dStep := 2) (num0 := num) (den0 := den) (d0 := 1) hratio hden2_pos hden_pos (by norm_num)
    hnum_le_den hsRem'
  simp only [mul_one, fixedConstSeries] at herr2 herrRem ⊢
  rw [hlog_split]
  set S2 := ratGeomSum 1 9 2 (2 ^ (2 * B0 + 20) / 3) 1 (B0 + 10)
  set SR := ratGeomSum (num * num) (den * den) 2 (2 ^ (2 * B0 + 20) * num / den) 1 (B0 + 10)
  have hdiff : (((e * (2 * S2) + 2 * SR : ℕ) : ℤ) : ℝ) / (2 : ℝ) ^ (2 * B0 + 20) -
      ((e : ℝ) * Real.log 2 + Real.log ((1 + (num : ℝ) / (den : ℝ)) / (1 - (num : ℝ) / (den : ℝ)))) =
      -(2 * (e : ℝ)) * (Real.log 2 / 2 - (S2 : ℝ) / (2 : ℝ) ^ (2 * B0 + 20)) -
       2 * (Real.log ((1 + (num : ℝ) / (den : ℝ)) / (1 - (num : ℝ) / (den : ℝ))) / 2 -
         (SR : ℝ) / (2 : ℝ) ^ (2 * B0 + 20)) := by push_cast; ring
  rw [hdiff]
  have he_le_pow : (e : ℝ) ≤ (2 : ℝ) ^ L := by
    have hnat : e ≤ 2 ^ L := le_trans (by omega : e ≤ L) (le_of_lt (Nat.lt_two_pow_self))
    exact_mod_cast hnat
  have hB0_pow : (2 : ℝ) ^ (-(B0 : ℤ)) = (2 : ℝ) ^ (-(B : ℤ)) / (2 : ℝ) ^ L := by
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, show B0 = B + L by rfl, pow_add]
    ring
  have h2Lpos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  have h2Bpos : (0 : ℝ) < (2 : ℝ) ^ (-(B : ℤ)) := by positivity
  have hterm1 : |-(2 * (e : ℝ)) * (Real.log 2 / 2 - (S2 : ℝ) / (2 : ℝ) ^ (2 * B0 + 20))| ≤
      (2 : ℝ) ^ (-(B : ℤ)) / 128 := by
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    calc 2 * (e : ℝ) * |Real.log 2 / 2 - (S2 : ℝ) / (2 : ℝ) ^ (2 * B0 + 20)|
        ≤ 2 * (2 : ℝ) ^ L * ((2 : ℝ) ^ (-(B0 : ℤ)) / 256) :=
          mul_le_mul (by linarith) herr2 (abs_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ (-(B : ℤ)) / 128 := by rw [hB0_pow]; field_simp; ring
  have hterm2 : |2 * (Real.log ((1 + (num : ℝ) / (den : ℝ)) / (1 - (num : ℝ) / (den : ℝ))) / 2 -
      (SR : ℝ) / (2 : ℝ) ^ (2 * B0 + 20))| ≤ (2 : ℝ) ^ (-(B : ℤ)) / 128 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hpow_le : (2 : ℝ) ^ (-(B0 : ℤ)) ≤ (2 : ℝ) ^ (-(B : ℤ)) := by
      rw [hB0_pow]
      exact div_le_self (le_of_lt h2Bpos) (by exact_mod_cast (show 1 ≤ 2 ^ L from Nat.one_le_two_pow))
    linarith
  have htri : ∀ a b : ℝ, |a - b| ≤ |a| + |b| := fun a b => by
    calc |a - b| = |a + (-b)| := by ring_nf
      _ ≤ |a| + |-b| := abs_add_le _ _
      _ = |a| + |b| := by rw [abs_neg]
  linarith [htri (-(2 * (e : ℝ)) * (Real.log 2 / 2 - (S2 : ℝ) / (2 : ℝ) ^ (2 * B0 + 20)))
    (2 * (Real.log ((1 + (num : ℝ) / (den : ℝ)) / (1 - (num : ℝ) / (den : ℝ))) / 2 -
      (SR : ℝ) / (2 : ℝ) ^ (2 * B0 + 20)))]

end PrimeDirichletTM2.TM2.ArithSubroutines.Transcendentals
