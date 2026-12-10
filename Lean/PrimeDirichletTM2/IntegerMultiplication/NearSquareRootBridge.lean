import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import PrimeDirichletTM2.IntegerMultiplication.NearSquareRootSpec
import PrimeDirichletTM2.IntegerMultiplication.TwoWayTMToFinTM2

/-!
# Near-Square-Root Multiplication Bridge to `Model.LinearSpaceMulTM2`

Converts any inhabitant of `PrimeDirichletTM2.NearSquareRoot.UniformMultiplicationSpec` (or,
equivalently, `PrimeDirichletTM2.NearSquareRoot.UniformWorstCaseSpec`) into
`PrimeDirichletTM2.Model.LinearSpaceMulTM2 κ` for every fixed `0 ≤ κ < 1 / 2`, combining the
concrete `Turing.FinTM2` simulation in `TwoWayTMToFinTM2` with the asymptotic dominance of
`L * (1 + log L)^(1/2 + ε)` by `L * (log L)^(1 - κ)` for `ε = (1/2 - κ) / 2 > 0`.
-/

open Asymptotics Filter PrimeDirichletTM2.Model PrimeDirichletTM2.NearSquareRoot

namespace PrimeDirichletTM2.IntegerMultiplication

/-- For any fixed `0 ≤ κ < 1 / 2`, if `T n ≤ C · n · (1 + log n)^(1/2 + ε)` for every `ε > 0`,
then any function `f L ≤ C₁ · T (max 1 L) + C₂ · (L + 1)` is `O(L · (log L)^(1 - κ))`. -/
lemma isBigO_time_of_allEpsilon {T f : ℕ → ℕ} {C₁ C₂ : ℕ} {κ : ℝ}
    (hκ1 : κ < 1 / 2)
    (hT : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (T n : ℝ) ≤ C * (n : ℝ) * (1 + Real.log n) ^ ((1 : ℝ) / 2 + ε))
    (hf : ∀ L : ℕ, f L ≤ C₁ * T (max 1 L) + C₂ * (L + 1)) :
    (fun L : ℕ => (f L : ℝ)) =O[atTop] (fun L : ℕ => (L : ℝ) * Real.log L ^ (1 - κ)) := by
  let ε : ℝ := (1 / 2 - κ) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  rcases hT ε hε with ⟨C, hCpos, hC⟩
  have hexp_nonneg : (0 : ℝ) ≤ (1 : ℝ) / 2 + ε := by dsimp [ε]; linarith
  have hexp_le : (1 : ℝ) / 2 + ε ≤ 1 - κ := by dsimp [ε]; linarith
  have h1κ_nonneg : (0 : ℝ) ≤ 1 - κ := by linarith
  refine IsBigO.of_bound ((C₁ : ℝ) * C * (2 : ℝ) ^ ((1 : ℝ) / 2 + ε) + 2 * (C₂ : ℝ)) ?_
  have hlog : ∀ᶠ L : ℕ in atTop, (1 : ℝ) ≤ Real.log (L : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have hge1 : ∀ᶠ L : ℕ in atTop, (1 : ℕ) ≤ L := Filter.eventually_ge_atTop 1
  filter_upwards [hlog, hge1] with L hlogL hL1
  have hLpos : 0 < L := by omega
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
  have hL_nonneg : (0 : ℝ) ≤ (L : ℝ) := by linarith
  have hlog_nonneg : (0 : ℝ) ≤ Real.log (L : ℝ) := by linarith
  have hpow_nonneg : (0 : ℝ) ≤ Real.log (L : ℝ) ^ (1 - κ) := Real.rpow_nonneg hlog_nonneg _
  have hpow_ge1 : (1 : ℝ) ≤ Real.log (L : ℝ) ^ (1 - κ) := Real.one_le_rpow hlogL h1κ_nonneg
  have hpow_mono : Real.log (L : ℝ) ^ ((1 : ℝ) / 2 + ε) ≤ Real.log (L : ℝ) ^ (1 - κ) :=
    Real.rpow_le_rpow_of_exponent_le hlogL hexp_le
  have h1log_pow :
      (1 + Real.log (L : ℝ)) ^ ((1 : ℝ) / 2 + ε) ≤
        (2 : ℝ) ^ ((1 : ℝ) / 2 + ε) * Real.log (L : ℝ) ^ (1 - κ) := by
    calc (1 + Real.log (L : ℝ)) ^ ((1 : ℝ) / 2 + ε)
        ≤ (2 * Real.log (L : ℝ)) ^ ((1 : ℝ) / 2 + ε) :=
          Real.rpow_le_rpow (by linarith) (by linarith) hexp_nonneg
      _ = (2 : ℝ) ^ ((1 : ℝ) / 2 + ε) * Real.log (L : ℝ) ^ ((1 : ℝ) / 2 + ε) :=
          Real.mul_rpow (by norm_num) hlog_nonneg
      _ ≤ (2 : ℝ) ^ ((1 : ℝ) / 2 + ε) * Real.log (L : ℝ) ^ (1 - κ) :=
          mul_le_mul_of_nonneg_left hpow_mono (Real.rpow_nonneg (by norm_num) _)
  have hTL :
      (T (max 1 L) : ℝ) ≤
        C * (2 : ℝ) ^ ((1 : ℝ) / 2 + ε) * ((L : ℝ) * Real.log (L : ℝ) ^ (1 - κ)) := by
    rw [max_eq_right hL1]
    calc (T L : ℝ)
        ≤ C * (L : ℝ) * (1 + Real.log (L : ℝ)) ^ ((1 : ℝ) / 2 + ε) := hC L hLpos
      _ ≤ C * (L : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / 2 + ε) * Real.log (L : ℝ) ^ (1 - κ)) :=
          mul_le_mul_of_nonneg_left h1log_pow (mul_nonneg hCpos.le hL_nonneg)
      _ = C * (2 : ℝ) ^ ((1 : ℝ) / 2 + ε) * ((L : ℝ) * Real.log (L : ℝ) ^ (1 - κ)) := by ring
  have hL1_le : (L : ℝ) + 1 ≤ 2 * ((L : ℝ) * Real.log (L : ℝ) ^ (1 - κ)) := by
    nlinarith
  have hf_le : (f L : ℝ) ≤ (C₁ : ℝ) * (T (max 1 L) : ℝ) + (C₂ : ℝ) * ((L : ℝ) + 1) := by
    exact_mod_cast hf L
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (mul_nonneg hL_nonneg hpow_nonneg)]
  have hC1_nn : (0 : ℝ) ≤ (C₁ : ℝ) := Nat.cast_nonneg _
  have hC2_nn : (0 : ℝ) ≤ (C₂ : ℝ) := Nat.cast_nonneg _
  calc (f L : ℝ)
      ≤ (C₁ : ℝ) * (T (max 1 L) : ℝ) + (C₂ : ℝ) * ((L : ℝ) + 1) := hf_le
    _ ≤ (C₁ : ℝ) * (C * (2 : ℝ) ^ ((1 : ℝ) / 2 + ε) * ((L : ℝ) * Real.log (L : ℝ) ^ (1 - κ))) +
          (C₂ : ℝ) * (2 * ((L : ℝ) * Real.log (L : ℝ) ^ (1 - κ))) :=
        add_le_add (mul_le_mul_of_nonneg_left hTL hC1_nn)
          (mul_le_mul_of_nonneg_left hL1_le hC2_nn)
    _ = ((C₁ : ℝ) * C * (2 : ℝ) ^ ((1 : ℝ) / 2 + ε) + 2 * (C₂ : ℝ)) *
          ((L : ℝ) * Real.log (L : ℝ) ^ (1 - κ)) := by ring

/-- Any function bounded by `C₃ · (L + 1)` is `O(L)` as `L → ∞`. -/
lemma isBigO_linear_space {g : ℕ → ℕ} {C₃ : ℕ} (hg : ∀ L : ℕ, g L ≤ C₃ * (L + 1)) :
    (fun L : ℕ => (g L : ℝ)) =O[atTop] (fun L : ℕ => (L : ℝ)) := by
  refine IsBigO.of_bound (2 * (C₃ : ℝ)) ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with L hL1
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
  have hg_le : (g L : ℝ) ≤ (C₃ : ℝ) * ((L : ℝ) + 1) := by exact_mod_cast hg L
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  nlinarith [Nat.cast_nonneg (α := ℝ) C₃]

/-- Any near-square-root linear-space multi-tape integer multiplier (`UniformMultiplicationSpec`)
yields a deterministic `Turing.FinTM2` satisfying `Model.LinearSpaceMulTM2 κ` for every fixed
`0 ≤ κ < 1 / 2`. -/
theorem linearSpaceMulTM2_of_uniformMultiplication
    (h : NearSquareRoot.UniformMultiplicationSpec)
    (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ < 1 / 2) :
    Model.LinearSpaceMulTM2 κ := by
  rcases simMulFinTM2_of_uniformMultiplication h with
    ⟨T, C₁, C₂, C₃, M', hT, hIO, htime, hspace⟩
  exact ⟨hκ0, hκ1, M', hIO,
    isBigO_time_of_allEpsilon hκ1 hT htime,
    isBigO_linear_space hspace⟩

/-- Equivalent entry point starting from `NearSquareRoot.UniformWorstCaseSpec` (matching
upstream `OAI.Computability.NearSquareRoot.uniformIntegerMultiplication`). -/
theorem linearSpaceMulTM2_of_uniformWorstCase
    (h : NearSquareRoot.UniformWorstCaseSpec)
    (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ < 1 / 2) :
    Model.LinearSpaceMulTM2 κ :=
  linearSpaceMulTM2_of_uniformMultiplication
    (NearSquareRoot.uniformMultiplicationSpec_iff_worstCase.mpr h) κ hκ0 hκ1

end PrimeDirichletTM2.IntegerMultiplication
