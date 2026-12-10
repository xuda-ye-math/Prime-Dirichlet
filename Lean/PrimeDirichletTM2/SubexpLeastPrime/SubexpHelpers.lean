import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import PrimeDirichletTM2.SubexpLeastPrime.GadgetBuildersModPowTM2

/-!
# Shared Subexponential Real-Analysis, `StateExtGood`, and `TM2Spec` Helpers (`SubexpHelpers`)

Reusable building blocks shared across `S1CircuitTM2`, `SigmaBoxCircuitTM2`, and `Alg3SearchMachine`:
1. `real_log_le_ten_rpow`, `exists_deg_threshold`, `subexp_time_absorb`
2. `stateGood_empty`, `rangeGadget_ext`, `powerModGadget_ext_covers_ys`
3. `tmComap`, `boolListBitEnc_replicate_len`, `natEnc_div_two_len`, `ptmZerosOfNat`
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines
open PrimeDirichletTM2.TM2.BTNEngine PrimeDirichletTM2.BTNMath PrimeDirichletTM2.BTNMath.CircuitState

namespace PrimeDirichletTM2.TM2.SubexpLeastPrime

set_option Elab.async false

/-! ## Section 1: Elementary Real-Analysis Helpers -/

lemma real_log_le_ten_rpow {y : ℝ} (hy : 1 ≤ y) :
    Real.log y ≤ 10 * y ^ (1 / 10 : ℝ) := by
  have hypos : 0 < y := by linarith
  have h1 : Real.log (y ^ (1 / 10 : ℝ)) ≤ y ^ (1 / 10 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hypos _)
  rw [Real.log_rpow hypos] at h1
  linarith

/-- Elementary threshold `M₀ ≥ 16` ensuring that `O(√(M' log(M' + 2)))` gate arity satisfies
`max 3 d ≤ ⌈(M')^(9/10)⌉₊` for all `M' ≥ M₀`. -/
theorem exists_deg_threshold (C_Δ : ℕ) :
    ∃ M₀ : ℕ, 16 ≤ M₀ ∧
      ∀ M' : ℕ, M₀ ≤ M' → ∀ d : ℕ,
        (d : ℝ) ≤ max 6 ((C_Δ : ℝ) * Real.sqrt ((M' : ℝ) * Real.log ((M' : ℝ) + 2)) + 96) →
        max 3 d ≤ ⌈((M' : ℝ) ^ (9 / 10 : ℝ))⌉₊ := by
  refine ⟨max 16 ((5 * C_Δ + 100) ^ 3 + 1), le_max_left _ _, fun M' hM' d hd => ?_⟩
  have hM16 : (16 : ℝ) ≤ (M' : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hM'
  have hMpos : (0 : ℝ) < (M' : ℝ) := by linarith
  have hMge1 : (1 : ℝ) ≤ (M' : ℝ) := by linarith
  have hlog : Real.log ((M' : ℝ) + 2) ≤ 20 * (M' : ℝ) ^ (1 / 10 : ℝ) := by
    have h1 : Real.log ((M' : ℝ) + 2) ≤ Real.log (2 * (M' : ℝ)) :=
      Real.log_le_log (by linarith) (by linarith)
    have h2 : Real.log (2 * (M' : ℝ)) ≤ 10 * (2 * (M' : ℝ)) ^ (1 / 10 : ℝ) :=
      real_log_le_ten_rpow (by linarith)
    have h2pow : (2 : ℝ) ^ (1 / 10 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 10 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt hMpos)] at h2
    have hMpow_nn : (0 : ℝ) ≤ (M' : ℝ) ^ (1 / 10 : ℝ) := Real.rpow_nonneg (le_of_lt hMpos) _
    nlinarith only [h1, h2, h2pow, hMpow_nn]
  have hprod : (M' : ℝ) * Real.log ((M' : ℝ) + 2) ≤ 25 * ((M' : ℝ) ^ (11 / 20 : ℝ)) ^ 2 := by
    have hsq : ((M' : ℝ) ^ (11 / 20 : ℝ)) ^ 2 = (M' : ℝ) ^ (11 / 10 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hMpos)]; norm_num
    have hsplit : (M' : ℝ) * (M' : ℝ) ^ (1 / 10 : ℝ) = (M' : ℝ) ^ (11 / 10 : ℝ) := by
      calc (M' : ℝ) * (M' : ℝ) ^ (1 / 10 : ℝ)
          = (M' : ℝ) ^ (1 : ℝ) * (M' : ℝ) ^ (1 / 10 : ℝ) := by rw [Real.rpow_one]
        _ = (M' : ℝ) ^ ((1 : ℝ) + 1 / 10) := (Real.rpow_add hMpos 1 (1 / 10)).symm
        _ = (M' : ℝ) ^ (11 / 10 : ℝ) := by norm_num
    have hnn : 0 ≤ (M' : ℝ) ^ (11 / 10 : ℝ) := Real.rpow_nonneg (le_of_lt hMpos) _
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hMpos)
    rw [hsq]; nlinarith only [hmul, hsplit, hnn]
  have hsqrt : Real.sqrt ((M' : ℝ) * Real.log ((M' : ℝ) + 2)) ≤ 5 * (M' : ℝ) ^ (11 / 20 : ℝ) := by
    have hnn : 0 ≤ 5 * (M' : ℝ) ^ (11 / 20 : ℝ) := by positivity
    calc Real.sqrt ((M' : ℝ) * Real.log ((M' : ℝ) + 2))
        ≤ Real.sqrt ((5 * (M' : ℝ) ^ (11 / 20 : ℝ)) ^ 2) :=
          Real.sqrt_le_sqrt (by linarith [show (5 * (M' : ℝ) ^ (11 / 20 : ℝ)) ^ 2 = 25 * ((M' : ℝ) ^ (11 / 20 : ℝ)) ^ 2 by ring])
      _ = 5 * (M' : ℝ) ^ (11 / 20 : ℝ) := Real.sqrt_sq hnn
  have hM3 : ((5 * C_Δ + 100 : ℕ) : ℝ) ^ (3 : ℕ) ≤ (M' : ℝ) := by
    have hnat : (5 * C_Δ + 100) ^ 3 ≤ M' := le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hM')
    exact_mod_cast hnat
  have hK : ((5 * C_Δ + 100 : ℕ) : ℝ) ≤ (M' : ℝ) ^ (7 / 20 : ℝ) := by
    have h1 : ((5 * C_Δ + 100 : ℕ) : ℝ) ≤ (M' : ℝ) ^ (1 / 3 : ℝ) := by
      have hnn : (0 : ℝ) ≤ ((5 * C_Δ + 100 : ℕ) : ℝ) := by positivity
      calc ((5 * C_Δ + 100 : ℕ) : ℝ)
          = (((5 * C_Δ + 100 : ℕ) : ℝ) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by
              rw [← Real.rpow_mul hnn]; norm_num
        _ = (((5 * C_Δ + 100 : ℕ) : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := by
              congr 1; exact Real.rpow_natCast _ 3
        _ ≤ (M' : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) hM3 (by norm_num)
    exact le_trans h1 (Real.rpow_le_rpow_of_exponent_le hMge1 (by norm_num))
  have h11 : (1 : ℝ) ≤ (M' : ℝ) ^ (11 / 20 : ℝ) := Real.one_le_rpow hMge1 (by norm_num)
  have h910 : (M' : ℝ) ^ (11 / 20 : ℝ) * (M' : ℝ) ^ (7 / 20 : ℝ) = (M' : ℝ) ^ (9 / 10 : ℝ) := by
    rw [← Real.rpow_add hMpos]; norm_num
  have hRHS : max 6 ((C_Δ : ℝ) * Real.sqrt ((M' : ℝ) * Real.log ((M' : ℝ) + 2)) + 96) ≤
      (M' : ℝ) ^ (9 / 10 : ℝ) := by
    have hCnn : (0 : ℝ) ≤ (C_Δ : ℝ) := by positivity
    have hterm : (C_Δ : ℝ) * Real.sqrt ((M' : ℝ) * Real.log ((M' : ℝ) + 2)) + 96 ≤
        ((5 * C_Δ + 100 : ℕ) : ℝ) * (M' : ℝ) ^ (11 / 20 : ℝ) := by
      push_cast
      have := mul_le_mul_of_nonneg_left hsqrt hCnn
      nlinarith only [this, h11]
    have hbound : ((5 * C_Δ + 100 : ℕ) : ℝ) * (M' : ℝ) ^ (11 / 20 : ℝ) ≤ (M' : ℝ) ^ (9 / 10 : ℝ) := by
      rw [← h910, mul_comm ((M' : ℝ) ^ (11 / 20 : ℝ)) ((M' : ℝ) ^ (7 / 20 : ℝ))]
      exact mul_le_mul_of_nonneg_right hK (by linarith)
    have h6 : (6 : ℝ) ≤ (M' : ℝ) ^ (9 / 10 : ℝ) := by
      have : (6 : ℝ) ≤ ((5 * C_Δ + 100 : ℕ) : ℝ) * (M' : ℝ) ^ (11 / 20 : ℝ) := by
        have h100 : (100 : ℝ) ≤ ((5 * C_Δ + 100 : ℕ) : ℝ) := by push_cast; linarith
        nlinarith only [h100, h11]
      exact le_trans this hbound
    exact max_le h6 (le_trans hterm hbound)
  have h3 : (3 : ℝ) ≤ (M' : ℝ) ^ (9 / 10 : ℝ) :=
    le_trans (by norm_num : (3 : ℝ) ≤ 6) (le_trans (le_max_left _ _) hRHS)
  have hd' : (d : ℝ) ≤ (M' : ℝ) ^ (9 / 10 : ℝ) := le_trans hd hRHS
  have hceil : (M' : ℝ) ^ (9 / 10 : ℝ) ≤ (⌈(M' : ℝ) ^ (9 / 10 : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  exact max_le (Nat.cast_le.mp (le_trans h3 hceil)) (Nat.cast_le.mp (le_trans hd' hceil))

/-- Real-analytic absorption helper for `A_t * (M')^d_t * 2^(c_t * M' / √(log M'))` with `M' ≤ a * M + b`. -/
lemma subexp_time_absorb (A_t d_t : ℕ) (c_t : ℝ) (hc_t : 0 < c_t) (a b : ℕ) :
    ∃ C_t : ℝ, 0 < C_t ∧
      ∀ (M M' : ℕ), 2 ≤ M → 2 ≤ M' → M' ≤ a * M + b →
        (A_t : ℝ) * (M' : ℝ) ^ d_t * (2 : ℝ) ^ (c_t * (M' : ℝ) / Real.sqrt (Real.log (M' : ℝ))) ≤
          (2 : ℝ) ^ (C_t * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))) := by
  let K : ℝ := (a : ℝ) + (b : ℝ) + 1
  have hK1 : 1 ≤ K := by
    have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
    have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    dsimp only [K]; linarith
  let C_poly : ℝ := ((A_t + 2) : ℝ) + ((d_t + 1) : ℝ) * K * 20
  let C_t : ℝ := C_poly + c_t * K * 2
  have hCpoly_pos : 0 < C_poly := by
    have : (0 : ℝ) ≤ ((d_t + 1) : ℝ) * K * 20 := by positivity
    have : (2 : ℝ) ≤ ((A_t + 2) : ℝ) := by exact_mod_cast (show 2 ≤ A_t + 2 by omega)
    dsimp only [C_poly]; linarith
  have hCt_pos : 0 < C_t := by
    have : (0 : ℝ) < c_t * K * 2 := by nlinarith only [hc_t, hK1]
    dsimp only [C_t]; linarith
  refine ⟨C_t, hCt_pos, fun M M' hM hM' hMM' => ?_⟩
  have hMr : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM'r : (2 : ℝ) ≤ (M' : ℝ) := by exact_mod_cast hM'
  have hM'le : (M' : ℝ) ≤ K * (M : ℝ) := by
    have h1 : (M' : ℝ) ≤ (a : ℝ) * (M : ℝ) + (b : ℝ) := by exact_mod_cast hMM'
    dsimp only [K]; nlinarith only [h1, hMr]
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by linarith)
  have hlogM'_pos : 0 < Real.log (M' : ℝ) := Real.log_pos (by linarith)
  have hsqrtM_pos : 0 < Real.sqrt (Real.log (M : ℝ)) := Real.sqrt_pos.mpr hlogM_pos
  have hsqrtM'_pos : 0 < Real.sqrt (Real.log (M' : ℝ)) := Real.sqrt_pos.mpr hlogM'_pos
  have hratio : (M' : ℝ) / Real.sqrt (Real.log (M' : ℝ)) ≤ 2 * K * (M : ℝ) / Real.sqrt (Real.log (M : ℝ)) := by
    by_cases hge : (M : ℝ) ≤ (M' : ℝ)
    · have hlog_le : Real.sqrt (Real.log (M : ℝ)) ≤ Real.sqrt (Real.log (M' : ℝ)) :=
        Real.sqrt_le_sqrt (Real.log_le_log (by linarith) hge)
      calc (M' : ℝ) / Real.sqrt (Real.log (M' : ℝ))
          ≤ (K * (M : ℝ)) / Real.sqrt (Real.log (M' : ℝ)) := div_le_div_of_nonneg_right hM'le (le_of_lt hsqrtM'_pos)
        _ ≤ (K * (M : ℝ)) / Real.sqrt (Real.log (M : ℝ)) := div_le_div_of_nonneg_left (by positivity) hsqrtM_pos hlog_le
        _ ≤ 2 * K * (M : ℝ) / Real.sqrt (Real.log (M : ℝ)) := by
            apply div_le_div_of_nonneg_right _ (le_of_lt hsqrtM_pos); nlinarith only [hMr, hK1]
    · push Not at hge
      by_cases hmid : Real.sqrt (M : ℝ) ≤ (M' : ℝ)
      · have hlog_half : (1 / 2 : ℝ) * Real.log (M : ℝ) ≤ Real.log (M' : ℝ) := by
          have h1 : Real.log (Real.sqrt (M : ℝ)) ≤ Real.log (M' : ℝ) :=
            Real.log_le_log (Real.sqrt_pos.mpr (by linarith)) hmid
          rw [Real.log_sqrt (by linarith)] at h1; linarith
        have hsq_half : Real.sqrt (Real.log (M : ℝ)) / 2 ≤ Real.sqrt (Real.log (M' : ℝ)) := by
          have h1 : Real.sqrt ((1 / 2 : ℝ) * Real.log (M : ℝ)) ≤ Real.sqrt (Real.log (M' : ℝ)) :=
            Real.sqrt_le_sqrt hlog_half
          have h2 : (1 / 4 : ℝ) * Real.log (M : ℝ) ≤ (1 / 2 : ℝ) * Real.log (M : ℝ) := by linarith
          have h3 : Real.sqrt ((1 / 4 : ℝ) * Real.log (M : ℝ)) = Real.sqrt (Real.log (M : ℝ)) / 2 := by
            rw [Real.sqrt_mul (by norm_num), show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by norm_num]; ring
          exact le_trans (h3 ▸ Real.sqrt_le_sqrt h2) h1
        calc (M' : ℝ) / Real.sqrt (Real.log (M' : ℝ))
            ≤ (M : ℝ) / (Real.sqrt (Real.log (M : ℝ)) / 2) := by
              calc (M' : ℝ) / Real.sqrt (Real.log (M' : ℝ))
                  ≤ (M : ℝ) / Real.sqrt (Real.log (M' : ℝ)) := div_le_div_of_nonneg_right (le_of_lt hge) (le_of_lt hsqrtM'_pos)
                _ ≤ (M : ℝ) / (Real.sqrt (Real.log (M : ℝ)) / 2) := div_le_div_of_nonneg_left (by linarith) (by positivity) hsq_half
          _ = 2 * (M : ℝ) / Real.sqrt (Real.log (M : ℝ)) := by ring
          _ ≤ 2 * K * (M : ℝ) / Real.sqrt (Real.log (M : ℝ)) := by
              apply div_le_div_of_nonneg_right _ (le_of_lt hsqrtM_pos); nlinarith only [hMr, hK1]
      · push Not at hmid
        have hlog2 : (1 / 2 : ℝ) ≤ Real.log (M' : ℝ) := by
          have : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
          exact le_trans this (Real.log_le_log (by norm_num) hM'r)
        have hsq2 : (1 / 2 : ℝ) ≤ Real.sqrt (Real.log (M' : ℝ)) := by
          have h1 : Real.sqrt (1 / 4 : ℝ) ≤ Real.sqrt (Real.log (M' : ℝ)) := Real.sqrt_le_sqrt (by linarith)
          have h2 : Real.sqrt (1 / 4 : ℝ) = (1 / 2 : ℝ) := by norm_num
          linarith
        have hlog_le_M : Real.log (M : ℝ) ≤ (M : ℝ) := by
          have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (M : ℝ)); linarith
        have hsqrt_le : Real.sqrt (Real.log (M : ℝ)) ≤ Real.sqrt (M : ℝ) := Real.sqrt_le_sqrt hlog_le_M
        have h1 : (M' : ℝ) / Real.sqrt (Real.log (M' : ℝ)) ≤ 2 * Real.sqrt (M : ℝ) := by
          rw [div_le_iff₀ hsqrtM'_pos]; nlinarith only [hmid, hsq2, Real.sqrt_nonneg (M : ℝ)]
        have h2 : 2 * Real.sqrt (M : ℝ) ≤ 2 * (M : ℝ) / Real.sqrt (Real.log (M : ℝ)) := by
          rw [le_div_iff₀ hsqrtM_pos]
          have hsqM : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) := Real.mul_self_sqrt (by linarith)
          have := mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg (M : ℝ))
          linarith
        have h3 : 2 * (M : ℝ) / Real.sqrt (Real.log (M : ℝ)) ≤ 2 * K * (M : ℝ) / Real.sqrt (Real.log (M : ℝ)) := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hsqrtM_pos); nlinarith only [hMr, hK1]
        exact le_trans h1 (le_trans h2 h3)
  have hpoly : (A_t : ℝ) * (M' : ℝ) ^ d_t ≤ (2 : ℝ) ^ (C_poly * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))) := by
    have hM_div_ge : Real.sqrt (M : ℝ) ≤ (M : ℝ) / Real.sqrt (Real.log (M : ℝ)) := by
      rw [le_div_iff₀ hsqrtM_pos]
      have hlog_le_M : Real.log (M : ℝ) ≤ (M : ℝ) := by
        have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (M : ℝ)); linarith
      have h1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlog_le_M) (Real.sqrt_nonneg (M : ℝ))
      rwa [Real.mul_self_sqrt (by linarith)] at h1
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (M : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    have hAt : (A_t : ℝ) ≤ (2 : ℝ) ^ ((A_t + 2 : ℕ) : ℝ) := by
      have hnat : A_t ≤ 2 ^ (A_t + 2) := le_trans (le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Real.rpow_natCast]; exact_mod_cast hnat
    have hM'pow : (M' : ℝ) ^ d_t ≤ (2 : ℝ) ^ (((d_t + 1 : ℕ) : ℝ) * K * 20 * Real.sqrt (M : ℝ)) := by
      have hlogM' : Real.log (M' : ℝ) ≤ 10 * (M' : ℝ) ^ (1 / 10 : ℝ) := real_log_le_ten_rpow (by linarith)
      have hM'10 : (M' : ℝ) ^ (1 / 10 : ℝ) ≤ K * Real.sqrt (M : ℝ) := by
        have h1 : (M' : ℝ) ^ (1 / 10 : ℝ) ≤ (K * (M : ℝ)) ^ (1 / 10 : ℝ) :=
          Real.rpow_le_rpow (by linarith) hM'le (by norm_num)
        rw [Real.mul_rpow (by linarith) (by linarith)] at h1
        have hK10 : K ^ (1 / 10 : ℝ) ≤ K := by
          calc K ^ (1 / 10 : ℝ) ≤ K ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hK1 (by norm_num)
            _ = K := Real.rpow_one K
        have hM10 : (M : ℝ) ^ (1 / 10 : ℝ) ≤ Real.sqrt (M : ℝ) := by
          rw [Real.sqrt_eq_rpow]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        exact le_trans h1 (mul_le_mul hK10 hM10 (by positivity) (by linarith))
      have hM'_le_pow2 : (M' : ℝ) ≤ (2 : ℝ) ^ (K * 20 * Real.sqrt (M : ℝ)) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
        have hexp : Real.log (M' : ℝ) ≤ Real.log 2 * (K * 20 * Real.sqrt (M : ℝ)) := by
          have h1 : 10 * (K * Real.sqrt (M : ℝ)) ≤ Real.log 2 * (K * 20 * Real.sqrt (M : ℝ)) := by
            have hKsq : (0 : ℝ) ≤ K * Real.sqrt (M : ℝ) := by nlinarith only [hK1, hsqrt_ge1]
            nlinarith only [hlog2, hKsq]
          nlinarith only [hlogM', hM'10, h1]
        calc (M' : ℝ) = Real.exp (Real.log (M' : ℝ)) := (Real.exp_log (by linarith)).symm
          _ ≤ Real.exp (Real.log 2 * (K * 20 * Real.sqrt (M : ℝ))) := Real.exp_le_exp.mpr hexp
      calc (M' : ℝ) ^ d_t
          ≤ ((2 : ℝ) ^ (K * 20 * Real.sqrt (M : ℝ))) ^ d_t := pow_le_pow_left₀ (by linarith) hM'_le_pow2 d_t
        _ = (2 : ℝ) ^ ((d_t : ℝ) * (K * 20 * Real.sqrt (M : ℝ))) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf
        _ ≤ (2 : ℝ) ^ (((d_t + 1 : ℕ) : ℝ) * K * 20 * Real.sqrt (M : ℝ)) := by
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            push_cast; nlinarith only [hK1, hsqrt_ge1]
    have hprod_le : (A_t : ℝ) * (M' : ℝ) ^ d_t ≤
        (2 : ℝ) ^ (((A_t + 2 : ℕ) : ℝ) + ((d_t + 1 : ℕ) : ℝ) * K * 20 * Real.sqrt (M : ℝ)) := by
      rw [Real.rpow_add (by norm_num)]
      exact mul_le_mul hAt hM'pow (by positivity) (by positivity)
    refine le_trans hprod_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have hcp : ((A_t + 2 : ℕ) : ℝ) + ((d_t + 1 : ℕ) : ℝ) * K * 20 * Real.sqrt (M : ℝ) ≤
        C_poly * Real.sqrt (M : ℝ) := by
      dsimp only [C_poly]; push_cast; nlinarith only [hsqrt_ge1, hK1]
    have hdiv_mul : C_poly * Real.sqrt (M : ℝ) ≤ C_poly * ((M : ℝ) / Real.sqrt (Real.log (M : ℝ))) :=
      mul_le_mul_of_nonneg_left hM_div_ge (le_of_lt hCpoly_pos)
    linarith [show C_poly * ((M : ℝ) / Real.sqrt (Real.log (M : ℝ))) =
      C_poly * (M : ℝ) / Real.sqrt (Real.log (M : ℝ)) by ring]
  have hstep : (2 : ℝ) ^ (c_t * (M' : ℝ) / Real.sqrt (Real.log (M' : ℝ))) ≤
      (2 : ℝ) ^ (c_t * (2 * K * (M : ℝ) / Real.sqrt (Real.log (M : ℝ)))) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left hratio (le_of_lt hc_t)
    linarith [show c_t * (M' : ℝ) / Real.sqrt (Real.log (M' : ℝ)) =
      c_t * ((M' : ℝ) / Real.sqrt (Real.log (M' : ℝ))) by ring]
  calc (A_t : ℝ) * (M' : ℝ) ^ d_t * (2 : ℝ) ^ (c_t * (M' : ℝ) / Real.sqrt (Real.log (M' : ℝ)))
      ≤ (2 : ℝ) ^ (C_poly * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))) *
          (2 : ℝ) ^ (c_t * (2 * K * (M : ℝ) / Real.sqrt (Real.log (M : ℝ)))) :=
        mul_le_mul hpoly hstep (by positivity) (by positivity)
    _ = (2 : ℝ) ^ (C_t * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))) := by
        rw [← Real.rpow_add (by norm_num)]
        congr 1; dsimp only [C_t]; ring

/-! ## Section 2: `StateExtGood` for `rangeGadget` & `powerModGadget` (covering `ys`) -/

lemma stateGood_empty : StateGood CircuitState.empty :=
  ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩

lemma rangeGadget_ext (s : CircuitState) (xs : List ℕ) (hxs : ∀ w ∈ xs, w < s.nWires) (A B : ℕ) :
    StateExtGood s (rangeGadget s xs hxs A B) := by
  unfold rangeGadget; dsimp only
  split_ifs with hAB hB
  · set s1 := (s.allocBus xs.length).2; set aBus := (s.allocBus xs.length).1
    have ha_len : aBus.length = xs.length := allocBus_length xs.length s
    have ha_lt : ∀ u ∈ aBus, u < s1.nWires := fun u hu => (allocBus_bounds xs.length s u hu).2
    have h12 := clampConstGadget_ext aBus ha_lt A (by rw [ha_len]; exact hAB.2)
    set s2 := clampConstGadget s1 aBus ha_lt A
    have h02 : StateExtGood s s2 := h12.1.of_allocBus_covered h12.2
    have h23 := orderGadget_ext false aBus xs ha_len
      (fun u hu => lt_of_lt_of_le (ha_lt u hu) h12.1.nw_le)
      (fun u hu => lt_of_lt_of_le (hxs u hu) h02.nw_le)
    set s3 := leGadget s2 aBus xs ha_len _ _
    set s4 := (s3.allocBus xs.length).2; set bBus := (s3.allocBus xs.length).1
    have hb_len : bBus.length = xs.length := allocBus_length xs.length s3
    have hb_lt : ∀ u ∈ bBus, u < s4.nWires := fun u hu => (allocBus_bounds xs.length s3 u hu).2
    have h45 := clampConstGadget_ext bBus hb_lt B (by rw [hb_len]; exact hB)
    set s5 := clampConstGadget s4 bBus hb_lt B
    have h35 : StateExtGood s3 s5 := h45.1.of_allocBus_covered h45.2
    have h56 := orderGadget_ext false xs bBus hb_len.symm
      (fun u hu => lt_of_lt_of_le (hxs u hu) (le_trans (le_trans h02.nw_le h23.1.nw_le) h35.nw_le))
      (fun u hu => lt_of_lt_of_le (hb_lt u hu) h45.1.nw_le)
    exact ((h02.trans h23.1).trans h35).trans h56.1
  · set s1 := (s.allocBus xs.length).2; set aBus := (s.allocBus xs.length).1
    have ha_len : aBus.length = xs.length := allocBus_length xs.length s
    have ha_lt : ∀ u ∈ aBus, u < s1.nWires := fun u hu => (allocBus_bounds xs.length s u hu).2
    have h12 := clampConstGadget_ext aBus ha_lt A (by rw [ha_len]; exact hAB.2)
    set s2 := clampConstGadget s1 aBus ha_lt A
    have h02 : StateExtGood s s2 := h12.1.of_allocBus_covered h12.2
    have h23 := orderGadget_ext false aBus xs ha_len
      (fun u hu => lt_of_lt_of_le (ha_lt u hu) h12.1.nw_le)
      (fun u hu => lt_of_lt_of_le (hxs u hu) h02.nw_le)
    exact h02.trans h23.1
  · refine ⟨Nat.le_succ _, fun g hg => List.mem_append_left _ hg, fun g hg => ?_, fun u hu1 hu2 => ?_⟩
    · rcases List.mem_append.mp hg with h1 | h2
      · exact Or.inl h1
      · rw [List.mem_singleton] at h2; subst h2; exact Or.inr (by simp)
    · have hu : u = s.nWires := by change u < s.nWires + 1 at hu2; omega
      exact ⟨⟨.constZero, [s.nWires]⟩, List.mem_append_right _ (List.mem_singleton_self _), by simp [hu]⟩

lemma powerModGadget_ext_covers_ys (j : ℕ) (hj : 1 ≤ j) (N k : ℕ) (s : CircuitState) (ys : List ℕ)
    (hW : 16 ≤ ys.length) (hN : N < 2 ^ ys.length) (hNpos : 1 ≤ N)
    (hys : ∀ w ∈ ys, w < s.nWires) :
    StateExtGood s (powerModGadget j hj N k s ys hys) ∧
    (∀ u ∈ ys, ∃ g ∈ (powerModGadget j hj N k s ys hys).gates, u ∈ g.wires) := by
  unfold powerModGadget; dsimp only
  set W := ys.length
  set s1 := (s.allocBus W).2; set rBus := (s.allocBus W).1
  have hr_len : rBus.length = W := allocBus_length W s
  have hys1 : ∀ u ∈ ys, u < s1.nWires := fun u hu => lt_of_lt_of_le (hys u hu) (Nat.le_add_right _ _)
  have hr1 : ∀ u ∈ rBus, u < s1.nWires := fun u hu => (allocBus_bounds W s u hu).2
  have h12 := modReduceGadget_ext N s1 ys rBus hW hN hr_len.symm hys1 hr1
  have hys_cov2 : ∀ u ∈ ys, ∃ g ∈ (modReduceGadget N s1 ys rBus hr_len.symm hys1 hr1).gates, u ∈ g.wires := by
    intro u hu
    unfold modReduceGadget; dsimp only
    set nBus := (s1.allocBus W).1; set s1a := (s1.allocBus W).2
    have hn_len : nBus.length = W := allocBus_length W s1
    have hn_lt1 : ∀ v ∈ nBus, v < s1a.nWires := fun v hv => (allocBus_bounds W s1 v hv).2
    set s2a := clampConstGadget s1a nBus hn_lt1 N
    have hs12a : s1a.nWires ≤ s2a.nWires := (clampConstGadget_spec s1a nBus hn_lt1 N).1.1
    set qBus := (s2a.allocBus W).1; set s3a := (s2a.allocBus W).2
    have hq_len : qBus.length = W := allocBus_length W s2a
    have hq_lt3 : ∀ v ∈ qBus, v < s3a.nWires := fun v hv => (allocBus_bounds W s2a v hv).2
    set qnBus := (s3a.allocBus (2 * W)).1; set s4a := (s3a.allocBus (2 * W)).2
    have hqn_len : qnBus.length = 2 * W := allocBus_length (2 * W) s3a
    have hqn_lt4 : ∀ v ∈ qnBus, v < s4a.nWires := fun v hv => (allocBus_bounds (2 * W) s3a v hv).2
    set z1 := (s4a.allocBus W).1; set s5a := (s4a.allocBus W).2
    have hz1_len : z1.length = W := allocBus_length W s4a
    have hz1_lt5 : ∀ v ∈ z1, v < s5a.nWires := fun v hv => (allocBus_bounds W s4a v hv).2
    set s6a := clampConstGadget s5a z1 hz1_lt5 0
    have hs56a : s5a.nWires ≤ s6a.nWires := (clampConstGadget_spec s5a z1 hz1_lt5 0).1.1
    set z2 := (s6a.allocBus W).1; set s7a := (s6a.allocBus W).2
    have hz2_len : z2.length = W := allocBus_length W s6a
    have hz2_lt7 : ∀ v ∈ z2, v < s7a.nWires := fun v hv => (allocBus_bounds W s6a v hv).2
    set s8a := clampConstGadget s7a z2 hz2_lt7 0
    have hs78a : s7a.nWires ≤ s8a.nWires := (clampConstGadget_spec s7a z2 hz2_lt7 0).1.1
    have hq8 : ∀ v ∈ qBus, v < s8a.nWires := fun v hv =>
      lt_of_lt_of_le (hq_lt3 v hv) (le_trans (Nat.le_add_right _ _)
        (le_trans (Nat.le_add_right _ _) (le_trans hs56a (le_trans (Nat.le_add_right _ _) hs78a))))
    have hn8 : ∀ v ∈ nBus, v < s8a.nWires := fun v hv =>
      lt_of_lt_of_le (hn_lt1 v hv) (le_trans hs12a (le_trans (Nat.le_add_right _ _)
        (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) (le_trans hs56a (le_trans (Nat.le_add_right _ _) hs78a))))))
    have hqn8 : ∀ v ∈ qnBus, v < s8a.nWires := fun v hv =>
      lt_of_lt_of_le (hqn_lt4 v hv) (le_trans (Nat.le_add_right _ _) (le_trans hs56a (le_trans (Nat.le_add_right _ _) hs78a)))
    set s9a := mulGadget s8a qBus nBus qnBus (by rw [hq_len, hn_len]) (by rw [hq_len, hqn_len]) hq8 hn8 hqn8
    have hs89a : s8a.nWires ≤ s9a.nWires := mulGadget_nWires_le s8a qBus nBus qnBus _ _ hq8 hn8 hqn8
    have hs19a : s1.nWires ≤ s9a.nWires := le_trans (Nat.le_add_right _ _) (le_trans hs12a (le_trans (Nat.le_add_right _ _)
      (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) (le_trans hs56a (le_trans (Nat.le_add_right _ _) (le_trans hs78a hs89a)))))))
    have hqn9 : ∀ v ∈ qnBus, v < s9a.nWires := fun v hv => lt_of_lt_of_le (hqn8 v hv) hs89a
    have hrz9 : ∀ v ∈ rBus ++ z1, v < s9a.nWires := fun v hv => by
      rcases List.mem_append.mp hv with h | h
      · exact lt_of_lt_of_le (hr1 v h) hs19a
      · exact lt_of_lt_of_le (hz1_lt5 v h) (le_trans hs56a (le_trans (Nat.le_add_right _ _) (le_trans hs78a hs89a)))
    have hyz9 : ∀ v ∈ ys ++ z2, v < s9a.nWires := fun v hv => by
      rcases List.mem_append.mp hv with h | h
      · exact lt_of_lt_of_le (hys1 v h) hs19a
      · exact lt_of_lt_of_le (hz2_lt7 v h) (le_trans hs78a hs89a)
    have h910 := addGadget_ext (s := s9a) qnBus (rBus ++ z1) (ys ++ z2)
      (by rw [hqn_len, List.length_append, hr_len, hz1_len]; omega)
      (by rw [hqn_len, List.length_append, hz2_len]; omega) hqn9 hrz9 hyz9
    set s10a := addGadget s9a qnBus (rBus ++ z1) (ys ++ z2)
      (by rw [hqn_len, List.length_append, hr_len, hz1_len]; omega)
      (by rw [hqn_len, List.length_append, hz2_len]; omega) hqn9 hrz9 hyz9
    have h1011 := orderGadget_ext (s := s10a) true rBus nBus (by rw [hr_len, hn_len])
      (fun v hv => lt_of_lt_of_le (hr1 v hv) (le_trans hs19a h910.1.nw_le))
      (fun v hv => lt_of_lt_of_le (hn8 v hv) (le_trans hs89a h910.1.nw_le))
    rcases h910.2.2 u (List.mem_append_left _ hu) with ⟨g, hg, hgu⟩
    exact ⟨g, h1011.1.gates_sub g hg, hgu⟩
  set s2 := modReduceGadget N s1 ys rBus hr_len.symm hys1 hr1
  have h02 : StateExtGood s s2 := h12.1.of_allocBus_covered h12.2
  set s3 := (s2.allocBus W).2; set zBus := (s2.allocBus W).1
  have hz_len : zBus.length = W := allocBus_length W s2
  have hr3 : ∀ u ∈ rBus, u < s3.nWires := fun u hu =>
    lt_of_lt_of_le (hr1 u hu) (le_trans h12.1.nw_le (Nat.le_add_right _ _))
  have hz3 : ∀ u ∈ zBus, u < s3.nWires := fun u hu => (allocBus_bounds W s2 u hu).2
  have h34 := powerModAux_ext N j hj s3 rBus zBus
    (by rw [hr_len]; exact hW) (by rw [hr_len]; exact hN) (by rw [hr_len, hz_len]) hr3 hz3
  set s4 := (powerModAux j hj N s3 rBus zBus (by rw [hr_len, hz_len]) hr3 hz3).1
  have h24 : StateExtGood s2 s4 := h34.1.of_allocBus_covered h34.2
  have hz4 : ∀ u ∈ zBus, u < s4.nWires := fun u hu => lt_of_lt_of_le (hz3 u hu) h34.1.nw_le
  have hk_lt : k % N < 2 ^ zBus.length := by
    rw [hz_len]; exact lt_trans (Nat.mod_lt k (by omega)) hN
  have h45 := clampConstGadget_ext zBus hz4 (k % N) hk_lt
  refine ⟨(h02.trans h24).trans h45.1, fun u hu => ?_⟩
  rcases hys_cov2 u hu with ⟨g, hg, hgu⟩
  exact ⟨g, h45.1.gates_sub g (h24.gates_sub g hg), hgu⟩

/-! ## Section 3: `tmComap`, Encoding Length Helpers, and `ptmZerosOfNat` -/

/-- Pull back a `TM2Spec` along a representation-preserving input map `g : α' → α`. -/
def tmComap {α' α β αΓ βΓ : Type} {ea' : α' → List αΓ} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} (M : TM2Spec ea eb f) (g : α' → α) (hEnc : ∀ a', ea' a' = ea (g a')) :
    TM2Spec ea' eb (fun a' => f (g a')) where
  tm := M.tm
  inputAlphabet := M.inputAlphabet
  outputAlphabet := M.outputAlphabet
  timeOf a' := M.timeOf (g a')
  spaceOf a' := M.spaceOf (g a')
  runs a' := by rw [hEnc a']; exact M.runs (g a')

lemma tmComap_timeOf {α' α β αΓ βΓ : Type} {ea' : α' → List αΓ} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} (M : TM2Spec ea eb f) (g : α' → α) (hEnc : ∀ a', ea' a' = ea (g a')) (a' : α') :
    (tmComap M g hEnc).timeOf a' = M.timeOf (g a') := rfl

lemma tmComap_spaceOf {α' α β αΓ βΓ : Type} {ea' : α' → List αΓ} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} (M : TM2Spec ea eb f) (g : α' → α) (hEnc : ∀ a', ea' a' = ea (g a')) (a' : α') :
    (tmComap M g hEnc).spaceOf a' = M.spaceOf (g a') := rfl

lemma boolListBitEnc_replicate_len (n : ℕ) :
    (boolListBitEnc (List.replicate n false)).length = 4 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, boolListBitEnc, listBitEnc_cons_len]
    have hb : (boolBitEnc false).length = 1 := rfl
    change 2 * (boolBitEnc false).length + 2 + (boolListBitEnc (List.replicate n false)).length = 4 * (n + 1); omega

lemma natEnc_div_two_len (n : ℕ) (hn : n ≠ 0) :
    (natEnc n).length = (natEnc (n / 2)).length + 1 := by
  have h1 := natLog2_eq_natEnc_length_sub_one n
  by_cases h1n : n = 1
  · subst h1n; rfl
  · have hge2 : 2 ≤ n := by omega
    have hdiv_ne : n / 2 ≠ 0 := by omega
    have h2 := natLog2_eq_natEnc_length_sub_one (n / 2)
    have hlog : Nat.log 2 n = Nat.log 2 (n / 2) + 1 :=
      Nat.log_of_one_lt_of_le (by decide) hge2
    have hpos1 : 1 ≤ (natEnc n).length := by
      have hlt : n < 2 ^ (natEnc n).length := lt_two_pow_natEnc_length n
      by_contra h0; push Not at h0
      have hlen0 : (natEnc n).length = 0 := by omega
      rw [hlen0] at hlt; omega
    have hpos2 : 1 ≤ (natEnc (n / 2)).length := by
      have hlt : n / 2 < 2 ^ (natEnc (n / 2)).length := lt_two_pow_natEnc_length (n / 2)
      by_contra h0; push Not at h0
      have hlen0 : (natEnc (n / 2)).length = 0 := by omega
      rw [hlen0] at hlt; omega
    omega

/-- Unary-width witness builder: `n ↦ List.replicate (natEnc n).length false` in `PTM2`. -/
def zerosOfNatAux : ℕ → List Bool → List Bool
  | 0, acc => acc
  | n + 1, acc => zerosOfNatAux ((n + 1) / 2) (false :: acc)

lemma zerosOfNatAux_eq (n : ℕ) (acc : List Bool) :
    zerosOfNatAux n acc = List.replicate (natEnc n).length false ++ acc := by
  induction n using Nat.strong_induction_on generalizing acc with
  | h n ih =>
    cases n with
    | zero => simp [zerosOfNatAux, natEnc_length_zero]
    | succ m =>
      rw [zerosOfNatAux, ih ((m + 1) / 2) (Nat.div_lt_self (Nat.succ_pos m) (by decide))]
      rw [natEnc_div_two_len (m + 1) (Nat.succ_ne_zero m), List.replicate_succ', List.append_assoc,
        List.singleton_append]

private abbrev zSt := ℕ × List Bool
private abbrev zStEnc : zSt → List Bool := pairBitEnc natEnc boolListBitEnc

noncomputable def ptmZerosOfNat : PTM2 natEnc boolListBitEnc (fun n => List.replicate (natEnc n).length false) := by
  let mN := PTM2.fst natEnc boolListBitEnc
  let mAcc := PTM2.snd natEnc boolListBitEnc
  let mStep := (mN.comp PTM2.isZero).cond
    (mAcc.comp (PTM2.inr zStEnc boolListBitEnc))
    (((mN.comp PTM2.natShiftR1).pair (((PTM2.const zStEnc boolBitEnc false).pair mAcc).comp
      (PTM2.listCons boolBitEnc))).comp (PTM2.inl zStEnc boolListBitEnc))
  let lp := PTM2.loop (fun p : zSt => zerosOfNatAux p.1 p.2) mStep
    (fun p0 q => zerosOfNatAux q.1 q.2 = zerosOfNatAux p0.1 p0.2 ∧
      4 * (natEnc q.1).length + (boolListBitEnc q.2).length =
        4 * (natEnc p0.1).length + (boolListBitEnc p0.2).length)
    (fun _ q => (natEnc q.1).length)
    (fun _ => ⟨rfl, rfl⟩)
    (fun p0 q ⟨hinv, hlen⟩ => by
      cases hq : q.1 with
      | zero => simp only [decide_true, ↓reduceIte]; simpa [hq, zerosOfNatAux] using hinv
      | succ m =>
        simp only [Nat.succ_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hdiv : (natEnc ((m + 1) / 2)).length + 1 = (natEnc (m + 1)).length :=
          (natEnc_div_two_len (m + 1) (Nat.succ_ne_zero m)).symm
        refine ⟨⟨by simpa [hq, zerosOfNatAux] using hinv, ?_⟩, by omega⟩
        change 4 * (natEnc ((m + 1) / 2)).length + (listBitEnc boolBitEnc (false :: q.2)).length = _
        rw [listBitEnc_cons_len]
        have hb : (boolBitEnc false).length = 1 := rfl
        change 4 * (natEnc ((m + 1) / 2)).length + (2 * (boolBitEnc false).length + 2 + (boolListBitEnc q.2).length) = _
        rw [hq] at hlen; omega)
    ⟨1, 1, fun p0 => by simp only [pairBitEnc_length, one_mul, pow_one]; omega⟩
    ⟨8, 1, fun p0 q ⟨_, hlen⟩ => by simp only [pairBitEnc_length, pow_one]; omega⟩
  exact (((PTM2.id natEnc).pair (PTM2.listNil natEnc boolBitEnc)).comp lp).weaken
    (fun n => by simp [zerosOfNatAux_eq])
attribute [irreducible] ptmZerosOfNat

/-- Change output type/encoding of a `TM2Spec` when the encoded bitstrings are pointwise equal. -/
noncomputable def tmReencOut {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool}
    {ec : γ → List Bool} {f : α → β} (M : TM2Spec ea eb f) (g : α → γ)
    (h : ∀ a, eb (f a) = ec (g a)) : TM2Spec ea ec g where
  tm := M.tm
  inputAlphabet := M.inputAlphabet
  outputAlphabet := M.outputAlphabet
  timeOf := M.timeOf
  spaceOf := M.spaceOf
  runs := fun a => by rw [← h a]; exact M.runs a

@[simp] lemma tmReencOut_timeOf {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool}
    {ec : γ → List Bool} {f : α → β} (M : TM2Spec ea eb f) (g : α → γ)
    (h : ∀ a, eb (f a) = ec (g a)) (a : α) : (tmReencOut M g h).timeOf a = M.timeOf a := rfl

@[simp] lemma tmReencOut_spaceOf {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool}
    {ec : γ → List Bool} {f : α → β} (M : TM2Spec ea eb f) (g : α → γ)
    (h : ∀ a, eb (f a) = ec (g a)) (a : α) : (tmReencOut M g h).spaceOf a = M.spaceOf a := rfl

end PrimeDirichletTM2.TM2.SubexpLeastPrime
