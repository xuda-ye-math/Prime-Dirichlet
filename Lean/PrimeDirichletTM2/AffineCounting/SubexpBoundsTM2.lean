import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import PrimeDirichletTM2.Model.MainStatements
import PrimeDirichletTM2.Model.Encodings
import PrimeDirichletTM2.NumberTheory.BasicArith
import PrimeDirichletTM2.StackMachine.SpacePreservingEmbed
import PrimeDirichletTM2.BTNEngine.PolyTM2
import PrimeDirichletTM2.BTNEngine.GateEvalPrimitives
import PrimeDirichletTM2.BTNEngine.MatrixChainResidueLoop
import PrimeDirichletTM2.ArithSubroutines.GcdAndModInv
import PrimeDirichletTM2.ArithSubroutines.IntRootAndLcm
import PrimeDirichletTM2.ArithSubroutines.SignedIntArith
import PrimeDirichletTM2.PrimalityTesting.SchoolbookAKS

/-!
# Shared Subexponential Bounds, `PTM2` Arithmetic, and Möbius Evaluator (`SubexpBoundsTM2`)

Shared `FinTM2` foundation for `PrimeDirichletTM2.AffineCounting`:

1. **Subexponential complexity absorption** (`subexp_poly_mul_le`, `subexp_shift_le`,
   `strictIO_of_tm2Spec_subexp`): absorbs polynomial factors and additive `M`-shifts into
   `2^(C_t * M / √(log M))` and wraps any `TM2Spec` into `TM2ComputableInTimeSpace` with
   `Model.TM2IODiscipline`.
2. **`PTM2` arithmetic & fixed-width bit wrappers**: `PTM2` certificates for `SignedIntArith`,
   `tmEuclidGcd`, `tmIntRoot`, `tmNatPowCapped`, `tmAksIsPrimeUncond`, fixed-exponent powers
   `ptmNatPowConst`, and `ptmFixedWidthBitsLen`.
3. **Exact deterministic `FinTM2` Möbius evaluator** (`tmMobius`): computes `μ(n) : ℤ` in
   `poly(n + 1)` bit time and `poly(|n| + 1)` working space (hence `poly(M)` for `1 ≤ n ≤ M`).
-/

open Turing Computability StateTransition
open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory PrimeDirichletTM2.TM2
open PrimeDirichletTM2.TM2.StackProg PrimeDirichletTM2.TM2.TapeSubroutines
open PrimeDirichletTM2.TM2.Main PrimeDirichletTM2.TM2.ArithSubroutines
open PrimeDirichletTM2.TM2.PrimalityTesting PrimeDirichletTM2.TM2.BTNEngine
open PrimeDirichletTM2.BTNMath

namespace PrimeDirichletTM2.TM2.AffineCounting

set_option Elab.async false

/-! ## Section 1: Subexponential Growth Absorption & Strict-IO Lift -/

lemma sqrt_log_le_four_mul {x : ℝ} (hx : 1 ≤ x) : Real.sqrt (Real.log x) ≤ 4 * x := by
  have hx0 : 0 < x := by linarith
  have hlog_le : Real.log x ≤ x := le_trans (Real.log_le_sub_one_of_pos hx0) (by linarith)
  have hsq : Real.sqrt (Real.log x) ≤ Real.sqrt x := Real.sqrt_le_sqrt hlog_le
  have hrx : Real.sqrt x ≤ x := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  linarith

lemma log_mul_sqrt_log_le {x : ℝ} (hx : 1 ≤ x) : Real.log x * Real.sqrt (Real.log x) ≤ 16 * x := by
  set u := Real.sqrt (Real.sqrt x)
  have hu1 : 1 ≤ u := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hx)
  have hu0 : 0 < u := by linarith
  have hu2 : u ^ 2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg x)
  have hu4 : u ^ 4 = x := by
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = (Real.sqrt x) ^ 2 := by rw [hu2]
      _ = x := Real.sq_sqrt (by linarith)
  have hlog_eq : Real.log x = 4 * Real.log u := by
    rw [← hu4, Real.log_pow]; norm_num
  have hlog_u : Real.log u ≤ u := le_trans (Real.log_le_sub_one_of_pos hu0) (by linarith)
  have hlog_le : Real.log x ≤ 4 * u := by linarith
  have hsq_le : Real.sqrt (Real.log x) ≤ 4 * u := by
    calc Real.sqrt (Real.log x) ≤ Real.sqrt (4 * u) := Real.sqrt_le_sqrt hlog_le
      _ ≤ 4 * u := by
        rw [Real.sqrt_le_left (by linarith)]
        nlinarith
  have hrx_le : Real.sqrt x ≤ x := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  calc Real.log x * Real.sqrt (Real.log x) ≤ (4 * u) * (4 * u) :=
        mul_le_mul hlog_le hsq_le (Real.sqrt_nonneg _) (by linarith)
    _ = 16 * u ^ 2 := by ring
    _ = 16 * Real.sqrt x := by rw [hu2]
    _ ≤ 16 * x := by linarith

/-- Absorbs any polynomial prefactor `A * M^d` into the subexponential exponent
`2^(C_t * M / √(log M))` uniformly for all `M ≥ 2`. -/
theorem subexp_poly_mul_le (A d : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C_t : ℝ, 0 < C_t ∧ ∀ M : ℕ, 2 ≤ M →
      (A : ℝ) * (M : ℝ) ^ d * (2 : ℝ) ^ (c * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))) ≤
        (2 : ℝ) ^ (C_t * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C_t : ℝ := c + 4 * ((A : ℝ) + 1) + 16 * (d : ℝ) / Real.log 2
  refine ⟨C_t, by positivity, fun M hM => ?_⟩
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by linarith)
  have hsq_pos : 0 < Real.sqrt (Real.log (M : ℝ)) := Real.sqrt_pos.mpr hlogM_pos
  have hA_le : (A : ℝ) ≤ (2 : ℝ) ^ (4 * ((A : ℝ) + 1) * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))) := by
    have hA1 : (A : ℝ) ≤ (2 : ℝ) ^ (A : ℝ) := by
      have hn : A ≤ 2 ^ A := le_of_lt Nat.lt_two_pow_self
      exact_mod_cast (by simpa [Real.rpow_natCast] using hn)
    have hsq := sqrt_log_le_four_mul hM1
    have hexp : (A : ℝ) ≤ 4 * ((A : ℝ) + 1) * (M : ℝ) / Real.sqrt (Real.log (M : ℝ)) := by
      rw [le_div_iff₀ hsq_pos]
      have h1 : (A : ℝ) * Real.sqrt (Real.log (M : ℝ)) ≤ (A : ℝ) * (4 * (M : ℝ)) :=
        mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg A)
      nlinarith
    exact le_trans hA1 (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)
  have hMd_le : (M : ℝ) ^ d ≤ (2 : ℝ) ^ ((16 * (d : ℝ) / Real.log 2) * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))) := by
    have hMpos : (0 : ℝ) < (M : ℝ) := by linarith
    have hMd_eq : (M : ℝ) ^ d = (2 : ℝ) ^ ((d : ℝ) * Real.log (M : ℝ) / Real.log 2) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 : Real.log 2 * ((d : ℝ) * Real.log (M : ℝ) / Real.log 2) = Real.log (M : ℝ) * (d : ℝ) := by
        field_simp [ne_of_gt hlog2_pos]
      rw [h1, ← Real.rpow_def_of_pos hMpos, Real.rpow_natCast]
    rw [hMd_eq]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    rw [le_div_iff₀ hsq_pos]
    have hls := log_mul_sqrt_log_le hM1
    have h1 : (d : ℝ) * Real.log (M : ℝ) / Real.log 2 * Real.sqrt (Real.log (M : ℝ)) =
        ((d : ℝ) / Real.log 2) * (Real.log (M : ℝ) * Real.sqrt (Real.log (M : ℝ))) := by ring
    have h2 : (16 * (d : ℝ) / Real.log 2) * (M : ℝ) = ((d : ℝ) / Real.log 2) * (16 * (M : ℝ)) := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left hls (by positivity)
  calc (A : ℝ) * (M : ℝ) ^ d * (2 : ℝ) ^ (c * (M : ℝ) / Real.sqrt (Real.log (M : ℝ)))
      ≤ (2 : ℝ) ^ (4 * ((A : ℝ) + 1) * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))) *
          (2 : ℝ) ^ ((16 * (d : ℝ) / Real.log 2) * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))) *
          (2 : ℝ) ^ (c * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul hA_le hMd_le (by positivity) (by positivity)) (by positivity)
    _ = (2 : ℝ) ^ (C_t * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))) := by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 1; dsimp only [C_t]; ring

/-- Monotonicity of `M / √(log M)` under additive shifts `M ↦ M + shift`. -/
theorem subexp_shift_le {c : ℝ} (hc : 0 < c) (shift : ℕ) {M : ℕ} (hM : 2 ≤ M) :
    (2 : ℝ) ^ (c * ((M + shift : ℕ) : ℝ) / Real.sqrt (Real.log ((M + shift : ℕ) : ℝ))) ≤
      (2 : ℝ) ^ ((((shift + 1 : ℕ) : ℝ) * c) * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))) := by
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hMpos : (0 : ℝ) < (M : ℝ) := by linarith
  have hlogM : 0 < Real.log (M : ℝ) := Real.log_pos (by linarith)
  have hsqM : 0 < Real.sqrt (Real.log (M : ℝ)) := Real.sqrt_pos.mpr hlogM
  have hlog_le : Real.log (M : ℝ) ≤ Real.log ((M + shift : ℕ) : ℝ) :=
    Real.log_le_log hMpos (by exact_mod_cast (by omega : M ≤ M + shift))
  have hsq_le : Real.sqrt (Real.log (M : ℝ)) ≤ Real.sqrt (Real.log ((M + shift : ℕ) : ℝ)) :=
    Real.sqrt_le_sqrt hlog_le
  have hnum_le : ((M + shift : ℕ) : ℝ) ≤ ((shift + 1 : ℕ) : ℝ) * (M : ℝ) := by
    have hn : M + shift ≤ (shift + 1) * M := by nlinarith
    exact_mod_cast hn
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  calc c * ((M + shift : ℕ) : ℝ) / Real.sqrt (Real.log ((M + shift : ℕ) : ℝ))
      ≤ c * ((M + shift : ℕ) : ℝ) / Real.sqrt (Real.log (M : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) hsqM hsq_le
    _ ≤ c * (((shift + 1 : ℕ) : ℝ) * (M : ℝ)) / Real.sqrt (Real.log (M : ℝ)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum_le (le_of_lt hc)) (le_of_lt hsqM)
    _ = (((shift + 1 : ℕ) : ℝ) * c) * (M : ℝ) / Real.sqrt (Real.log (M : ℝ)) := by ring

/-- Universal strict-IO wrapper lifting any subexponential-time, polynomial-space `TM2Spec`
whose input encoding length uniquely determines `M_of a` into `TM2ComputableInTimeSpace` with
`Model.TM2IODiscipline` and clean `2^(C_t * M / √(log M))` / `C_s * M^d_s` bounds. -/
theorem strictIO_of_tm2Spec_subexp
    {α β αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ] [Inhabited αΓ] [Inhabited βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (M : TM2Spec ea eb f)
    (M_of : α → ℕ) (hM_ge : ∀ a, 2 ≤ M_of a)
    (lenToM : ℕ → ℕ) (hlenToM : ∀ a, lenToM (ea a).length = M_of a)
    (cIn : ℕ) (hIn : ∀ a, (ea a).length ≤ cIn * M_of a + cIn)
    {c_t : ℝ} (hc_t : 0 < c_t) (A_t d_t A_s d_s : ℕ)
    (hT : ∀ a, (M.timeOf a : ℝ) ≤ (A_t : ℝ) * (M_of a : ℝ) ^ d_t *
      (2 : ℝ) ^ (c_t * (M_of a : ℝ) / Real.sqrt (Real.log (M_of a : ℝ))))
    (hS : ∀ a, M.spaceOf a ≤ A_s * (M_of a) ^ d_s) :
    ∃ M' : TM2ComputableInTimeSpace ea eb f,
      Model.TM2IODiscipline M'.tm ∧
      ∃ C_t C_s : ℝ, ∃ d_s' : ℕ, 0 < C_t ∧ 0 < C_s ∧
        ∀ a : α,
          (M'.time (ea a).length : ℝ) ≤
            (2 : ℝ) ^ (C_t * (M_of a : ℝ) / Real.sqrt (Real.log (M_of a : ℝ))) ∧
          (M'.space (ea a).length : ℝ) ≤ C_s * (M_of a : ℝ) ^ d_s' := by
  let D_s : ℕ := max d_s 1
  let K_s : ℕ := 3 * A_s + 6 * cIn + 10
  let timeFn : ℕ → ℕ := fun n =>
    let m := max 2 (lenToM n)
    2 * expBudget c_t A_t d_t m + 8 * (A_s + 2 * cIn + 3) * m ^ D_s + 20
  let spaceFn : ℕ → ℕ := fun n =>
    let m := max 2 (lenToM n)
    K_s * m ^ D_s
  have hm_eq : ∀ a, max 2 (lenToM (ea a).length) = M_of a := fun a => by
    rw [hlenToM a]; exact max_eq_right (hM_ge a)
  have hTime : ∀ a, 2 * M.timeOf a + 4 * (ea a).length + 4 * (eb (f a)).length + 12 ≤
      timeFn (ea a).length := fun a => by
    dsimp only [timeFn]; rw [hm_eq a]
    set m := M_of a
    have hm1 : 1 ≤ m := by have := hM_ge a; omega
    have hmd : m ^ d_s ≤ m ^ D_s := Nat.pow_le_pow_right hm1 (le_max_left d_s 1)
    have hm_le : m ≤ m ^ D_s := by
      simpa only [pow_one] using Nat.pow_le_pow_right hm1 (le_max_right d_s 1)
    have hmD1 : 1 ≤ m ^ D_s := one_le_pow₀ hm1
    have hMt : M.timeOf a ≤ expBudget c_t A_t d_t m := by
      have h1 := hT a
      have h2 : (M.timeOf a : ℝ) ≤ (expBudget c_t A_t d_t m : ℝ) := by
        unfold expBudget
        have := Nat.le_ceil ((A_t : ℝ) * (m : ℝ) ^ d_t *
          (2 : ℝ) ^ (c_t * (m : ℝ) / Real.sqrt (Real.log (m : ℝ))))
        push_cast; linarith
      exact Nat.cast_le.mp h2
    have hMs : M.spaceOf a ≤ A_s * m ^ D_s := le_trans (hS a) (Nat.mul_le_mul_left A_s hmd)
    have hOut : (eb (f a)).length ≤ A_s * m ^ D_s := le_trans (tm2Spec_output_length_le_spaceOf M a) hMs
    have hIn' : (ea a).length ≤ 2 * cIn * m ^ D_s := by
      have := hIn a; nlinarith
    have hring : 8 * (A_s + 2 * cIn + 3) * m ^ D_s =
        8 * (A_s * m ^ D_s) + 8 * (2 * cIn * m ^ D_s) + 24 * m ^ D_s := by ring
    omega
  have hSpace : ∀ a,
      max (M.spaceOf a) (max (ea a).length (eb (f a)).length) + 1 +
        (ea a).length + (eb (f a)).length ≤ spaceFn (ea a).length := fun a => by
    dsimp only [spaceFn]; rw [hm_eq a]
    set m := M_of a
    have hm1 : 1 ≤ m := by have := hM_ge a; omega
    have hmd : m ^ d_s ≤ m ^ D_s := Nat.pow_le_pow_right hm1 (le_max_left d_s 1)
    have hm_le : m ≤ m ^ D_s := by
      simpa only [pow_one] using Nat.pow_le_pow_right hm1 (le_max_right d_s 1)
    have hmD1 : 1 ≤ m ^ D_s := one_le_pow₀ hm1
    have hMs : M.spaceOf a ≤ A_s * m ^ D_s := le_trans (hS a) (Nat.mul_le_mul_left A_s hmd)
    have hOut : (eb (f a)).length ≤ A_s * m ^ D_s := le_trans (tm2Spec_output_length_le_spaceOf M a) hMs
    have hIn' : (ea a).length ≤ 2 * cIn * m ^ D_s := by
      have := hIn a; nlinarith
    have hmax : max (M.spaceOf a) (max (ea a).length (eb (f a)).length) ≤
        A_s * m ^ D_s + 2 * cIn * m ^ D_s := by omega
    have hring : K_s * m ^ D_s =
        3 * (A_s * m ^ D_s) + 3 * (2 * cIn * m ^ D_s) + 10 * m ^ D_s := by dsimp only [K_s]; ring
    omega
  let res := tm2SpecToStrictIOComputable M timeFn spaceFn hTime hSpace
  let D_t : ℕ := max d_t D_s
  let B_t : ℕ := 2 * (A_t + 2) + 8 * (A_s + 2 * cIn + 3) + 20
  obtain ⟨C_t, hCt_pos, hCt⟩ := subexp_poly_mul_le B_t D_t hc_t
  refine ⟨res.1, res.2.down.1, C_t, (K_s : ℝ), D_s, hCt_pos, by dsimp only [K_s]; positivity, fun a => ?_⟩
  constructor
  · change (timeFn (ea a).length : ℝ) ≤ _
    dsimp only [timeFn]; rw [hm_eq a]
    set m := M_of a
    have hm2 : 2 ≤ m := hM_ge a
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have hE1 : (1 : ℝ) ≤ (2 : ℝ) ^ (c_t * (m : ℝ) / Real.sqrt (Real.log (m : ℝ))) :=
      one_le_two_rpow_subexp hc_t hm2
    have hEB := expBudget_le_real hc_t (A_t := A_t) (d_t := d_t) hm2
    have hmd1 : (m : ℝ) ^ d_t ≤ (m : ℝ) ^ D_t := pow_le_pow_right₀ hm1 (le_max_left _ _)
    have hmd2 : (m : ℝ) ^ D_s ≤ (m : ℝ) ^ D_t := pow_le_pow_right₀ hm1 (le_max_right _ _)
    have h1D : (1 : ℝ) ≤ (m : ℝ) ^ D_t := one_le_pow₀ hm1
    have hPoly : (2 * expBudget c_t A_t d_t m + 8 * (A_s + 2 * cIn + 3) * m ^ D_s + 20 : ℝ) ≤
        (B_t : ℝ) * (m : ℝ) ^ D_t * (2 : ℝ) ^ (c_t * (m : ℝ) / Real.sqrt (Real.log (m : ℝ))) := by
      set E := (2 : ℝ) ^ (c_t * (m : ℝ) / Real.sqrt (Real.log (m : ℝ)))
      have hEB' : (expBudget c_t A_t d_t m : ℝ) ≤ ((A_t + 2 : ℕ) : ℝ) * (m : ℝ) ^ D_t * E :=
        le_trans hEB (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hmd1 (by positivity)) (by positivity))
      have h2 : (8 * (A_s + 2 * cIn + 3) * m ^ D_s : ℝ) ≤
          ((8 * (A_s + 2 * cIn + 3) : ℕ) : ℝ) * (m : ℝ) ^ D_t * E := by
        have : ((8 * (A_s + 2 * cIn + 3) : ℕ) : ℝ) * (m : ℝ) ^ D_s ≤
            ((8 * (A_s + 2 * cIn + 3) : ℕ) : ℝ) * (m : ℝ) ^ D_t * E := by
          calc _ ≤ ((8 * (A_s + 2 * cIn + 3) : ℕ) : ℝ) * (m : ℝ) ^ D_t :=
                mul_le_mul_of_nonneg_left hmd2 (by positivity)
            _ ≤ ((8 * (A_s + 2 * cIn + 3) : ℕ) : ℝ) * (m : ℝ) ^ D_t * E :=
                le_mul_of_one_le_right (by positivity) hE1
        push_cast at this ⊢; linarith
      have h3 : (20 : ℝ) ≤ (20 : ℝ) * (m : ℝ) ^ D_t * E := by nlinarith
      have hBt : (B_t : ℝ) = 2 * ((A_t + 2 : ℕ) : ℝ) + ((8 * (A_s + 2 * cIn + 3) : ℕ) : ℝ) + 20 := by
        dsimp only [B_t]; push_cast; ring
      rw [hBt]; nlinarith
    have hcast : ((2 * expBudget c_t A_t d_t m + 8 * (A_s + 2 * cIn + 3) * m ^ D_s + 20 : ℕ) : ℝ) =
        2 * (expBudget c_t A_t d_t m : ℝ) + 8 * ((A_s : ℝ) + 2 * (cIn : ℝ) + 3) * (m : ℝ) ^ D_s + 20 := by
      push_cast; ring
    rw [hcast]
    exact le_trans hPoly (hCt m hm2)
  · change (spaceFn (ea a).length : ℝ) ≤ _
    dsimp only [spaceFn]; rw [hm_eq a]; push_cast; exact le_rfl

/-! ## Section 2: `PTM2` Certificates for Arithmetic & Fixed-Width Bit Subroutines -/

lemma polyTM2_intIsNeg : PolyTM2 tmIntIsNeg :=
  ⟨10, 1, fun z => by have h := tmIntIsNeg_cost z; simp only [intBitEnc_length, pow_one]; omega⟩

lemma polyTM2_intNatAbs : PolyTM2 tmIntNatAbs :=
  ⟨16, 1, fun z => by have h := tmIntNatAbs_cost z; simp only [intBitEnc_length, pow_one]; omega⟩

lemma polyTM2_natToInt : PolyTM2 tmNatToInt :=
  ⟨16, 1, fun n => by have h := tmNatToInt_cost n; simp only [pow_one]; omega⟩

lemma polyTM2_negNatToInt : PolyTM2 tmNegNatToInt :=
  ⟨20, 1, fun n => by have h := tmNegNatToInt_cost n; simp only [pow_one]; omega⟩

lemma polyTM2_intNeg : PolyTM2 tmIntNeg :=
  ⟨500, 1, fun z => by have h := tmIntNeg_cost z; simp only [intBitEnc_length, pow_one]; omega⟩

lemma polyTM2_intAdd : PolyTM2 tmIntAdd :=
  ⟨300000, 1, fun p => by have h := tmIntAdd_cost p; simp only [int2Enc_length, pow_one]; omega⟩

lemma polyTM2_intSub : PolyTM2 tmIntSub :=
  ⟨600000, 1, fun p => by have h := tmIntSub_cost p; simp only [int2Enc_length, pow_one]; omega⟩

lemma polyTM2_intMul : PolyTM2 tmIntMul := by
  refine ⟨10 ^ 8, 2, fun p => ?_⟩
  have h := tmIntMul_cost p
  set L := (int2Enc p).length + 1
  have h1 : (natEnc p.1.natAbs).length + (natEnc p.2.natAbs).length + 1 ≤ L := by
    dsimp only [L]; rw [int2Enc_length]; omega
  have hL1 : 1 ≤ L := Nat.succ_pos _
  have hL2 : L ≤ L ^ 2 := by nlinarith only [hL1]
  have hsq : ((natEnc p.1.natAbs).length + (natEnc p.2.natAbs).length + 1) ^ 2 ≤ L ^ 2 :=
    Nat.pow_le_pow_left h1 2
  exact ⟨by nlinarith only [h.1, hsq, hL1, hL2], by nlinarith only [h.2, h1, hL1, hL2]⟩

lemma polyTM2_intDivFloor : PolyTM2 tmIntDivFloor := by
  refine ⟨10 ^ 11, 2, fun p => ?_⟩
  have h := tmIntDivFloor_cost p
  set L := (int2Enc p).length + 1
  have h1 : (natEnc p.1.natAbs).length + (natEnc p.2.natAbs).length + 1 ≤ L := by
    dsimp only [L]; rw [int2Enc_length]; omega
  have hL1 : 1 ≤ L := Nat.succ_pos _
  have hL2 : L ≤ L ^ 2 := by nlinarith only [hL1]
  have hsq : ((natEnc p.1.natAbs).length + (natEnc p.2.natAbs).length + 1) ^ 2 ≤ L ^ 2 :=
    Nat.pow_le_pow_left h1 2
  exact ⟨by nlinarith only [h.1, hsq, hL1, hL2], by nlinarith only [h.2, h1, hL1, hL2]⟩

lemma polyTM2_euclidGcd : PolyTM2 tmEuclidGcd := by
  refine ⟨10 ^ 12, 3, fun p => ?_⟩
  set L := (nat2Enc p).length + 1
  have h1 : (natEnc p.1).length + (natEnc p.2).length + 1 ≤ L := by
    dsimp only [L]; rw [BTNEngine.nat2Enc_len]; omega
  have hL1 : 1 ≤ L := Nat.succ_pos _
  have hL2 : L ≤ L ^ 2 := by nlinarith only [hL1]
  have hL3 : L ^ 2 ≤ L ^ 3 := by nlinarith only [hL1, hL2]
  have h3 : ((natEnc p.1).length + (natEnc p.2).length + 1) ^ 3 ≤ L ^ 3 :=
    Nat.pow_le_pow_left h1 3
  have ht := tmEuclidGcd_timeOf_le p
  have hs := tmEuclidGcd_spaceOf_le p
  exact ⟨by nlinarith only [ht, h3, hL1, hL2, hL3], by nlinarith only [hs, h1, hL1, hL2, hL3]⟩

lemma polyTM2_intRoot : PolyTM2 tmIntRoot := by
  refine ⟨10 ^ 23, 4, fun p => ?_⟩
  have h := tmIntRoot_cost p
  set L := (nat2Enc p).length + 1
  have h1 : (natEnc p.1).length + 1 ≤ L := by dsimp only [L]; rw [BTNEngine.nat2Enc_len]; omega
  have h2 : (natEnc p.2).length + 1 ≤ L := by dsimp only [L]; rw [BTNEngine.nat2Enc_len]; omega
  have hL1 : 1 ≤ L := Nat.succ_pos _
  have hL4 : L ≤ L ^ 4 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hL1 (by decide : 1 ≤ 4)
  have h14 : ((natEnc p.1).length + 1) ^ 4 ≤ L ^ 4 := Nat.pow_le_pow_left h1 4
  exact ⟨by nlinarith only [h.1, h14, h2, hL1, hL4], by nlinarith only [h.2, h1, h2, hL1, hL4]⟩

lemma polyTM2_natPowCapped : PolyTM2 tmNatPowCapped := by
  refine ⟨10 ^ 14, 3, fun x => ?_⟩
  have h := tmNatPowCapped_cost x
  set L := (nat3Enc x).length + 1
  have h1 : (natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1 ≤ L := by
    dsimp only [L]; rw [BTNEngine.nat3Enc_len]; omega
  have hL1 : 1 ≤ L := Nat.succ_pos _
  have hL3 : L ≤ L ^ 3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hL1 (by decide : 1 ≤ 3)
  have h13 : ((natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1) ^ 3 ≤ L ^ 3 :=
    Nat.pow_le_pow_left h1 3
  exact ⟨by nlinarith only [h.1, h13, hL1, hL3], by nlinarith only [h.2, h1, hL1, hL3]⟩

lemma polyTM2_aksIsPrimeUncond : PolyTM2 tmAksIsPrimeUncond :=
  tmAksIsPrimeUncond_poly_time_space

noncomputable def ptmIntIsNeg : PTM2 intBitEnc boolBitEnc (fun z => decide (z < 0)) :=
  ⟨tmIntIsNeg, polyTM2_intIsNeg⟩
noncomputable def ptmIntNatAbs : PTM2 intBitEnc natEnc Int.natAbs :=
  ⟨tmIntNatAbs, polyTM2_intNatAbs⟩
noncomputable def ptmNatToInt : PTM2 natEnc intBitEnc (fun n : ℕ => (n : ℤ)) :=
  ⟨tmNatToInt, polyTM2_natToInt⟩
noncomputable def ptmNegNatToInt : PTM2 natEnc intBitEnc (fun n : ℕ => -(n : ℤ)) :=
  ⟨tmNegNatToInt, polyTM2_negNatToInt⟩
noncomputable def ptmIntNeg : PTM2 intBitEnc intBitEnc (fun z : ℤ => -z) :=
  ⟨tmIntNeg, polyTM2_intNeg⟩
noncomputable def ptmIntAdd : PTM2 int2Enc intBitEnc (fun p : ℤ × ℤ => p.1 + p.2) :=
  ⟨tmIntAdd, polyTM2_intAdd⟩
noncomputable def ptmIntSub : PTM2 int2Enc intBitEnc (fun p : ℤ × ℤ => p.1 - p.2) :=
  ⟨tmIntSub, polyTM2_intSub⟩
noncomputable def ptmIntMul : PTM2 int2Enc intBitEnc (fun p : ℤ × ℤ => p.1 * p.2) :=
  ⟨tmIntMul, polyTM2_intMul⟩
noncomputable def ptmIntDivFloor : PTM2 int2Enc intBitEnc (fun p : ℤ × ℤ => Int.fdiv p.1 p.2) :=
  ⟨tmIntDivFloor, polyTM2_intDivFloor⟩
noncomputable def ptmEuclidGcd : PTM2 nat2Enc natEnc (fun p => Nat.gcd p.1 p.2) :=
  ⟨tmEuclidGcd, polyTM2_euclidGcd⟩
noncomputable def ptmIntRoot : PTM2 nat2Enc natEnc (fun p => ArithSubroutines.intRoot p.1 p.2) :=
  ⟨tmIntRoot, polyTM2_intRoot⟩
noncomputable def ptmNatPowCapped : PTM2 nat3Enc natEnc (fun x => min (x.1 ^ x.2.1) (x.2.2 + 1)) :=
  ⟨tmNatPowCapped, polyTM2_natPowCapped⟩
noncomputable def ptmAksIsPrime : PTM2 natEnc boolBitEnc (fun n => decide n.Prime) :=
  ⟨tmAksIsPrimeUncond, polyTM2_aksIsPrimeUncond⟩
noncomputable def ptmBitsToNatList : PTM2 boolListBitEnc natEnc bitsToNatList :=
  ⟨tmBitsToNatList, polyTM2_bitsToNatList⟩
noncomputable def ptmBoolListDrop : PTM2 (pairBitEnc boolListBitEnc natEnc) boolListBitEnc (fun p => p.1.drop p.2) :=
  ⟨tmBoolListDrop, polyTM2_boolListDrop⟩
noncomputable def ptmBoolListTake : PTM2 (pairBitEnc boolListBitEnc natEnc) boolListBitEnc (fun p => p.1.take p.2) :=
  ⟨tmBoolListTake, polyTM2_boolListTake⟩

/-- Fixed-exponent natural power `n ↦ n ^ k` as a `PTM2` (by recursion on fixed `k`). -/
noncomputable def ptmNatPowConst : (k : ℕ) → PTM2 natEnc natEnc (fun n => n ^ k)
  | 0 => (PTM2.const natEnc natEnc 1).weaken (fun n => by simp)
  | k + 1 =>
    (((PTM2.id natEnc).pair (ptmNatPowConst k)).comp PTM2.natMul).weaken
      (fun n => by dsimp only [_root_.id]; rw [pow_succ, mul_comm])

lemma fixedWidthBits_succ_eq (w a : ℕ) :
    fixedWidthBits (w + 1) a = decide (a % 2 = 1) :: fixedWidthBits w (a / 2) := by
  unfold fixedWidthBits
  rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.testBit_zero]
  congr 1
  apply List.map_congr_left
  intro j _
  simpa [Function.comp_apply] using Nat.testBit_succ a j

lemma bitsToNatList_fixedWidthBits_mod (w a : ℕ) :
    bitsToNatList (fixedWidthBits w a) = a % 2 ^ w := by
  induction w generalizing a with
  | zero => simp [fixedWidthBits, bitsToNatList, Nat.mod_one]
  | succ w ih =>
    rw [fixedWidthBits_succ_eq, bitsToNatList, ih]
    have hbit : (decide (a % 2 = 1)).toNat = a % 2 := by
      rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h]
    rw [hbit, pow_succ']
    have hdm := Nat.mod_mul_right_div_self a 2 (2 ^ w)
    have hm2 := Nat.mod_mul_right_mod a 2 (2 ^ w)
    have hd := Nat.div_add_mod (a % (2 * 2 ^ w)) 2
    omega

lemma bitsToNatList_fixedWidthBits {w a : ℕ} (ha : a < 2 ^ w) :
    bitsToNatList (fixedWidthBits w a) = a := by
  rw [bitsToNatList_fixedWidthBits_mod, Nat.mod_eq_of_lt ha]

private def fwAccFn : List Bool → ℕ → List Bool → List Bool
  | [], _, acc => acc.reverse
  | _ :: rs, n, acc => fwAccFn rs (n / 2) (decide (n % 2 = 1) :: acc)

private lemma fwAccFn_eq (rs : List Bool) (n : ℕ) (acc : List Bool) :
    fwAccFn rs n acc = acc.reverse ++ fixedWidthBits rs.length n := by
  induction rs generalizing n acc with
  | nil => simp [fwAccFn, fixedWidthBits]
  | cons _ rs ih =>
    simp only [fwAccFn, ih, List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons, fixedWidthBits_succ_eq]

private noncomputable def ptmFixedWidthBitsLenCore :
    PTM2 (pairBitEnc boolListBitEnc natEnc) boolListBitEnc (fun p => fixedWidthBits p.1.length p.2) := by
  let pe0 := pairBitEnc boolListBitEnc natEnc
  let pe := pairBitEnc pe0 boolListBitEnc
  let m0 := PTM2.fst pe0 boolListBitEnc
  let mRs := m0.comp (PTM2.fst boolListBitEnc natEnc)
  let mN := m0.comp (PTM2.snd boolListBitEnc natEnc)
  let mAcc := PTM2.snd pe0 boolListBitEnc
  let mStep := (mRs.comp (PTM2.listIsNil boolBitEnc)).cond
    ((mAcc.comp (PTM2.listRev boolBitEnc false)).comp (PTM2.inr pe boolListBitEnc))
    ((((mRs.comp (PTM2.listTail boolBitEnc false)).pair (mN.comp PTM2.natShiftR1)).pair
      (((mN.comp PTM2.natMod2).pair mAcc).comp (PTM2.listCons boolBitEnc))).comp
      (PTM2.inl pe boolListBitEnc))
  let lp := PTM2.loop (fun s : (List Bool × ℕ) × List Bool => fwAccFn s.1.1 s.1.2 s.2) mStep
    (fun s0 q =>
      fwAccFn q.1.1 q.1.2 q.2 = fwAccFn s0.1.1 s0.1.2 s0.2 ∧
      (natEnc q.1.2).length ≤ (natEnc s0.1.2).length ∧
      q.1.1.length + q.2.length = s0.1.1.length + s0.2.length)
    (fun _ q => q.1.1.length) (fun _ => ⟨rfl, le_rfl, rfl⟩)
    (fun s0 q ⟨hinv, hn, hsum⟩ => by
      cases hq : q.1.1 with
      | nil => simp; simpa [hq, fwAccFn] using hinv
      | cons b bs =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
        have hd := natEnc_length_div_le q.1.2 2
        refine ⟨⟨by simpa [hq, fwAccFn] using hinv, by omega, by simp [hq] at hsum ⊢; omega⟩, by simp⟩)
    ⟨1, 1, fun s0 => by
      have hlen : 2 * s0.1.1.length ≤ (boolListBitEnc s0.1.1).length := listBitEnc_length_ge_two_mul _ _
      simp only [pe0, pairBitEnc_length, one_mul, pow_one]; omega⟩
    ⟨8, 1, fun s0 q ⟨_, hn, hsum⟩ => by
      have hbl : ∀ l : List Bool, (boolListBitEnc l).length = 4 * l.length := fun l => by
        induction l with
        | nil => rfl
        | cons _ _ ih => simp only [boolListBitEnc, listBitEnc_cons_len, List.length_cons] at ih ⊢
                         change 2 * 1 + 2 + _ = _; omega
      simp only [pe0, pairBitEnc_length, hbl, pow_one]; omega⟩
  exact (((PTM2.id pe0).pair (PTM2.listNil pe0 boolBitEnc)).comp lp).weaken
    (fun p => by simp [fwAccFn_eq])

/-- `FinTM2` fixed-width binary encoder `(ruler, n) ↦ fixedWidthBits ruler.length n`. -/
noncomputable def tmFixedWidthBitsLen :
    TM2Spec (pairBitEnc boolListBitEnc natEnc) boolListBitEnc (fun p => fixedWidthBits p.1.length p.2) :=
  ptmFixedWidthBitsLenCore.spec
theorem polyTM2_fixedWidthBitsLen : PolyTM2 tmFixedWidthBitsLen := ptmFixedWidthBitsLenCore.poly
attribute [irreducible] tmFixedWidthBitsLen

noncomputable def ptmFixedWidthBitsLen :
    PTM2 (pairBitEnc boolListBitEnc natEnc) boolListBitEnc (fun p => fixedWidthBits p.1.length p.2) :=
  ⟨tmFixedWidthBitsLen, polyTM2_fixedWidthBitsLen⟩

/-! ## Section 3: Exact Deterministic `FinTM2` Möbius Function Evaluator (`tmMobius`) -/

/-- Exact trial-division Möbius loop on `(n, d, acc)`. -/
def mobiusLoop (n d : ℕ) (acc : ℤ) : ℤ :=
  if _h : n ≤ 1 then acc
  else if d < 2 ∨ n < d then 0
  else if n % d = 0 then
    if (n / d) % d = 0 then 0
    else mobiusLoop (n / d) (d + 1) (-acc)
  else mobiusLoop n (d + 1) acc
termination_by n + 1 - d
decreasing_by
  · have hlt : n / d < n := Nat.div_lt_self (by omega) (by omega)
    omega
  · omega

/-- Deterministic trial-division Möbius function `μ(n) : ℤ`. -/
def mobiusNat (n : ℕ) : ℤ :=
  if n = 0 then 0 else mobiusLoop n 2 1

private lemma mobiusLoop_spec :
    ∀ k n d acc, n + 1 - d = k → 1 ≤ n → 2 ≤ d →
      (∀ p : ℕ, p.Prime → p ∣ n → d ≤ p) →
      mobiusLoop n d acc = acc * ArithmeticFunction.moebius n := by
  intro k; induction k using Nat.strong_induction_on with
  | h k ih =>
    intro n d acc hk hn1 hd2 hmin
    rw [mobiusLoop]
    by_cases hle1 : n ≤ 1
    · have hn : n = 1 := by omega
      subst hn; simp
    · simp only [hle1, ↓reduceDIte]
      have hn2 : 2 ≤ n := by omega
      have hmf_pr : n.minFac.Prime := Nat.minFac_prime (by omega)
      have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
      have hmf_le : n.minFac ≤ n := Nat.le_of_dvd (by omega) hmf_dvd
      have hd_le_n : d ≤ n := le_trans (hmin n.minFac hmf_pr hmf_dvd) hmf_le
      have hnot_out : ¬ (d < 2 ∨ n < d) := by omega
      simp only [hnot_out, ↓reduceIte]
      by_cases hdvd : n % d = 0
      · simp only [hdvd, ↓reduceIte]
        have hd_dvd_n : d ∣ n := Nat.dvd_of_mod_eq_zero hdvd
        have hd_pr : d.Prime := by
          have hdmf_pr : d.minFac.Prime := Nat.minFac_prime (by omega)
          have hdmf_dvd : d.minFac ∣ d := Nat.minFac_dvd d
          have hle1' : d ≤ d.minFac := hmin d.minFac hdmf_pr (dvd_trans hdmf_dvd hd_dvd_n)
          have hle2' : d.minFac ≤ d := Nat.le_of_dvd (by omega) hdmf_dvd
          have heq : d = d.minFac := by omega
          rwa [heq]
        by_cases hsq : (n / d) % d = 0
        · simp only [hsq, ↓reduceIte]
          have hd2_dvd : d * d ∣ n := by
            have h1 : d ∣ n / d := Nat.dvd_of_mod_eq_zero hsq
            obtain ⟨m, hm⟩ := h1
            refine ⟨m, ?_⟩
            have hmul := Nat.mul_div_cancel' hd_dvd_n
            rw [hm] at hmul; linarith
          have hnsf : ¬ Squarefree n := fun hsf =>
            hd_pr.ne_one (Nat.isUnit_iff.mp (hsf d hd2_dvd))
          rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsf, mul_zero]
        · simp only [hsq, ↓reduceIte]
          have hq_pos : 1 ≤ n / d := Nat.div_pos hd_le_n (by omega)
          have hq_lt : n / d < n := Nat.div_lt_self (by omega) (by omega)
          have hq_not_dvd : ¬ (d ∣ n / d) := fun h => hsq (Nat.mod_eq_zero_of_dvd h)
          have hcop : Nat.Coprime d (n / d) := (hd_pr.coprime_iff_not_dvd).mpr hq_not_dvd
          have hmin' : ∀ p : ℕ, p.Prime → p ∣ n / d → d + 1 ≤ p := by
            intro p hp hpdvd
            have hpn : p ∣ n := dvd_trans hpdvd (Nat.div_dvd_of_dvd hd_dvd_n)
            have hge : d ≤ p := hmin p hp hpn
            have hne : p ≠ d := fun heq => hq_not_dvd (heq ▸ hpdvd)
            omega
          have hrec := ih (n / d + 1 - (d + 1)) (by omega) (n / d) (d + 1) (-acc) rfl hq_pos (by omega) hmin'
          rw [hrec]
          have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd_n
          conv_rhs => rw [← hmul]
          rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
            ArithmeticFunction.moebius_apply_prime hd_pr]
          ring
      · simp only [hdvd, ↓reduceIte]
        have hnot_dvd : ¬ (d ∣ n) := fun h => hdvd (Nat.mod_eq_zero_of_dvd h)
        have hmin' : ∀ p : ℕ, p.Prime → p ∣ n → d + 1 ≤ p := by
          intro p hp hpn
          have hge : d ≤ p := hmin p hp hpn
          have hne : p ≠ d := fun heq => hnot_dvd (heq ▸ hpn)
          omega
        exact ih (n + 1 - (d + 1)) (by omega) n (d + 1) acc rfl hn1 (by omega) hmin'

theorem mobiusNat_eq_moebius (n : ℕ) : mobiusNat n = ArithmeticFunction.moebius n := by
  unfold mobiusNat
  by_cases hn0 : n = 0
  · subst hn0; simp
  · simp only [hn0, ↓reduceIte]
    have h := mobiusLoop_spec (n + 1 - 2) n 2 1 rfl (by omega) le_rfl (fun p hp _ => hp.two_le)
    simpa using h

private abbrev MobSt := (ℕ × ℕ) × ℤ
private abbrev mobStEnc : MobSt → List Bool := pairBitEnc nat2Enc intBitEnc

private def mobStepFn (s : MobSt) : MobSt ⊕ ℤ :=
  if decide (s.1.1 ≤ 1) then .inr s.2
  else if decide (s.1.2 < 2) || decide (s.1.1 < s.1.2) then .inr 0
  else if decide (s.1.1 % s.1.2 = 0) then
    if decide ((s.1.1 / s.1.2) % s.1.2 = 0) then .inr 0
    else .inl ((s.1.1 / s.1.2, s.1.2 + 1), -s.2)
  else .inl ((s.1.1, s.1.2 + 1), s.2)

private noncomputable def ptmMobStep : PTM2 mobStEnc (sumBitEnc mobStEnc intBitEnc) mobStepFn :=
  let mND := PTM2.fst nat2Enc intBitEnc
  let mN := mND.comp (PTM2.fst natEnc natEnc)
  let mD := mND.comp (PTM2.snd natEnc natEnc)
  let mAcc := PTM2.snd nat2Enc intBitEnc
  let mLe1 := (mN.pair (PTM2.const mobStEnc natEnc 1)).comp PTM2.natLe
  let mBad := (((mD.pair (PTM2.const mobStEnc natEnc 2)).comp PTM2.natLt).pair
    ((mN.pair mD).comp PTM2.natLt)).comp PTM2.boolOr
  let mMod0 := ((mN.pair mD).comp PTM2.natMod).comp PTM2.isZero
  let mQ := (mN.pair mD).comp PTM2.natDiv
  let mQMod0 := ((mQ.pair mD).comp PTM2.natMod).comp PTM2.isZero
  let mD1 := mD.comp (PTM2.addConst 1)
  let mZeroOut := (PTM2.const mobStEnc intBitEnc 0).comp (PTM2.inr mobStEnc intBitEnc)
  let mDivNext := ((mQ.pair mD1).pair (mAcc.comp ptmIntNeg)).comp (PTM2.inl mobStEnc intBitEnc)
  let mSkipNext := ((mN.pair mD1).pair mAcc).comp (PTM2.inl mobStEnc intBitEnc)
  (mLe1.cond (mAcc.comp (PTM2.inr mobStEnc intBitEnc))
    (mBad.cond mZeroOut
      (mMod0.cond (mQMod0.cond mZeroOut mDivNext) mSkipNext))).weaken (fun _ => rfl)

private noncomputable def tmMobStep := ptmMobStep.spec
private lemma polyTM2_mobStep : PolyTM2 tmMobStep := ptmMobStep.poly
attribute [irreducible] tmMobStep

private noncomputable def mobCs : ℕ := Classical.choose polyTM2_mobStep
private noncomputable def mobDs : ℕ := Classical.choose (Classical.choose_spec polyTM2_mobStep)
private lemma mobCs_spec (s : MobSt) :
    tmMobStep.timeOf s ≤ mobCs * ((mobStEnc s).length + 1) ^ mobDs ∧
    tmMobStep.spaceOf s ≤ mobCs * ((mobStEnc s).length + 1) ^ mobDs :=
  Classical.choose_spec (Classical.choose_spec polyTM2_mobStep) s

private def mobW0 (s : MobSt) : ℕ :=
  10 * ((natEnc s.1.1).length + (natEnc s.1.2).length + (natEnc s.2.natAbs).length + 5)

private noncomputable def mobStepT (s : MobSt) : ℕ :=
  6 * (mobCs + 20) * (mobW0 s) ^ (max mobDs 1) + 40

private noncomputable def mobStepS (s : MobSt) : ℕ :=
  (mobCs + 20) * (mobW0 s) ^ (max mobDs 1) + 40

private noncomputable def tmMobLoop :
    TM2Spec mobStEnc intBitEnc (fun s => mobiusLoop s.1.1 s.1.2 s.2) :=
  tmLoopBounded (fun s => mobiusLoop s.1.1 s.1.2 s.2) tmMobStep
    (fun s => (s.1.1 + 2 - s.1.2 + 1) * mobStepT s) mobStepS
    (fun s0 => by
      set W := mobW0 s0
      have hW1 : 1 ≤ W := by dsimp only [W, mobW0]; omega
      have hWD1 : 1 ≤ W ^ max mobDs 1 := one_le_pow₀ hW1
      have hW_D : W ≤ W ^ max mobDs 1 := by
        simpa only [pow_one] using Nat.pow_le_pow_right hW1 (le_max_right mobDs 1)
      refine loopTrace_of_measure_le
        (fun s : MobSt =>
          mobiusLoop s.1.1 s.1.2 s.2 = mobiusLoop s0.1.1 s0.1.2 s0.2 ∧
          s.1.1 ≤ s0.1.1 ∧ s.1.2 ≤ max s0.1.2 (s0.1.1 + 1) ∧ s.2.natAbs ≤ s0.2.natAbs)
        (fun s => s.1.1 + 1 - s.1.2) (fun s => mobiusLoop s.1.1 s.1.2 s.2)
        (s0.1.1 + 2 - s0.1.2 + 1) (mobStepT s0) (mobStepS s0)
        (fun s ⟨hinv, hn, hd, ha⟩ => by
          have hnL : (natEnc s.1.1).length ≤ (natEnc s0.1.1).length := natEnc_length_mono hn
          have hdL : (natEnc s.1.2).length ≤ (natEnc s0.1.1).length + (natEnc s0.1.2).length + 2 := by
            have h1 := natEnc_length_mono hd
            have h2 : max s0.1.2 (s0.1.1 + 1) ≤ s0.1.2 + s0.1.1 + 1 := by omega
            have h3 := natEnc_length_mono h2
            have h4 := natEnc_length_add_le (s0.1.2 + s0.1.1) 1
            have h5 := natEnc_length_add_le s0.1.2 s0.1.1
            have h6 : (natEnc 1).length = 1 := rfl
            omega
          have haL : (natEnc s.2.natAbs).length ≤ (natEnc s0.2.natAbs).length := natEnc_length_mono ha
          have hInL : (mobStEnc s).length + 1 ≤ W := by
            simp only [mobStEnc, pairBitEnc_length, intBitEnc_length, W, mobW0]; omega
          have hpow : ((mobStEnc s).length + 1) ^ mobDs ≤ W ^ max mobDs 1 :=
            le_trans (Nat.pow_le_pow_left hInL mobDs) (Nat.pow_le_pow_right hW1 (le_max_left mobDs 1))
          have hMt : tmMobStep.timeOf s ≤ mobCs * W ^ max mobDs 1 :=
            le_trans (mobCs_spec s).1 (Nat.mul_le_mul_left mobCs hpow)
          have hMs : tmMobStep.spaceOf s ≤ mobCs * W ^ max mobDs 1 :=
            le_trans (mobCs_spec s).2 (Nat.mul_le_mul_left mobCs hpow)
          have hOut : (match mobStepFn s with | .inl x' => (mobStEnc x').length | .inr b => (intBitEnc b).length) ≤
              mobCs * W ^ max mobDs 1 := by
            have ho := tm2Spec_output_length_le_spaceOf tmMobStep s
            cases hst : mobStepFn s <;> rw [hst] at ho <;> simp only [sumBitEnc, List.length_cons] at ho ⊢ <;> omega
          have hST : mobStepT s0 = 6 * (mobCs * W ^ max mobDs 1) + 120 * W ^ max mobDs 1 + 40 := by
            dsimp only [mobStepT, W]; ring
          have hSS : mobStepS s0 = mobCs * W ^ max mobDs 1 + 20 * W ^ max mobDs 1 + 40 := by
            dsimp only [mobStepS, W]; ring
          refine ⟨by cases hst : mobStepFn s <;> rw [hst] at hOut <;> dsimp only at hOut ⊢ <;> omega,
            by cases hst : mobStepFn s <;> rw [hst] at hOut <;> dsimp only at hOut ⊢ <;> omega, ?_⟩
          dsimp only [mobStepFn]
          by_cases h1 : s.1.1 ≤ 1
          · simp only [h1, decide_true, ↓reduceIte]; rw [mobiusLoop]; simp [h1]
          · simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte]
            by_cases h2 : s.1.2 < 2 ∨ s.1.1 < s.1.2
            · have hd2 : (decide (s.1.2 < 2) || decide (s.1.1 < s.1.2)) = true := by
                rcases h2 with h | h <;> simp [h]
              simp only [hd2, ↓reduceIte]; rw [mobiusLoop]; simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
            · have hd2 : (decide (s.1.2 < 2) || decide (s.1.1 < s.1.2)) = false := by
                push Not at h2; simp [show ¬ s.1.2 < 2 by omega, show ¬ s.1.1 < s.1.2 by omega]
              simp only [hd2, Bool.false_eq_true, ↓reduceIte]
              by_cases h3 : s.1.1 % s.1.2 = 0
              · simp only [h3, decide_true, ↓reduceIte]
                by_cases h4 : (s.1.1 / s.1.2) % s.1.2 = 0
                · simp only [h4, decide_true, ↓reduceIte]; rw [mobiusLoop]; simp only [h1, h2, h3, h4, ↓reduceDIte, ↓reduceIte]
                · simp only [decide_eq_false h4, Bool.false_eq_true, ↓reduceIte]
                  have hrec : mobiusLoop (s.1.1 / s.1.2) (s.1.2 + 1) (-s.2) = mobiusLoop s.1.1 s.1.2 s.2 := by
                    conv_rhs => rw [mobiusLoop]; simp only [h1, h2, h3, h4, ↓reduceDIte, ↓reduceIte]
                  have hlt : s.1.1 / s.1.2 < s.1.1 := Nat.div_lt_self (by omega) (by omega)
                  refine ⟨⟨hrec.trans hinv, by omega, by omega, by simpa using ha⟩, hrec, by omega⟩
              · simp only [decide_eq_false h3, Bool.false_eq_true, ↓reduceIte]
                have hrec : mobiusLoop s.1.1 (s.1.2 + 1) s.2 = mobiusLoop s.1.1 s.1.2 s.2 := by
                  conv_rhs => rw [mobiusLoop]; simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte]
                refine ⟨⟨hrec.trans hinv, hn, by omega, ha⟩, hrec, by omega⟩)
        s0 ⟨rfl, le_rfl, le_max_left _ _, le_rfl⟩ (by omega))

private lemma tmMobLoop_time_space (n : ℕ) :
    let L := (natEnc n).length + 1
    let dm := max mobDs 1
    tmMobLoop.timeOf ((n, 2), (1 : ℤ)) ≤
      (n + 1) * (6 * (mobCs + 20) * 100 ^ dm * (n + 1) ^ dm + 40) + 50 * (n + 1) + 60 ∧
    tmMobLoop.spaceOf ((n, 2), (1 : ℤ)) ≤
      (mobCs + 20) * 100 ^ dm * L ^ dm + 30 * L + 60 := by
  intro L dm
  have hL1 : 1 ≤ L := Nat.succ_pos _
  have hLn : L ≤ n + 1 := by have := natEnc_length_le_self n; dsimp only [L]; omega
  have hW_le : mobW0 ((n, 2), (1 : ℤ)) ≤ 100 * L := by
    have h2 : (natEnc 2).length = 2 := rfl
    have h1 : (natEnc (1 : ℤ).natAbs).length = 1 := rfl
    dsimp only [mobW0, L]; rw [h2, h1]; omega
  have hW_pow : (mobW0 ((n, 2), (1 : ℤ))) ^ dm ≤ 100 ^ dm * L ^ dm := by
    calc _ ≤ (100 * L) ^ dm := Nat.pow_le_pow_left hW_le dm
      _ = 100 ^ dm * L ^ dm := mul_pow 100 L dm
  have hLdm_n : L ^ dm ≤ (n + 1) ^ dm := Nat.pow_le_pow_left hLn dm
  have hMuLen : (intBitEnc (mobiusLoop n 2 1)).length ≤ 2 := by
    by_cases hn0 : n = 0
    · subst hn0; rw [mobiusLoop]; decide
    · have h := mobiusLoop_spec (n + 1 - 2) n 2 1 rfl (by omega) le_rfl (fun p hp _ => hp.two_le)
      rw [h, one_mul]
      by_cases hsf : Squarefree n
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf, intBitEnc_length]
        have h1 : ((-1 : ℤ) ^ (ArithmeticFunction.cardFactors n)).natAbs = 1 := by simp
        rw [h1]; decide
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; decide
  have hInStL : (mobStEnc ((n, 2), (1 : ℤ))).length ≤ 12 * L := by
    have h2 : (natEnc 2).length = 2 := rfl
    have h1 : (natEnc (1 : ℤ).natAbs).length = 1 := rfl
    simp only [mobStEnc, pairBitEnc_length, intBitEnc_length, h2, h1, L]; omega
  dsimp only [tmMobLoop]; rw [tmLoopBounded_timeOf, tmLoopBounded_spaceOf]
  constructor
  · dsimp only [mobStepT]
    have hcnt : n + 2 - 2 + 1 ≤ n + 1 := by omega
    have h1 : 6 * (mobCs + 20) * (mobW0 ((n, 2), (1 : ℤ))) ^ dm ≤
        6 * (mobCs + 20) * 100 ^ dm * (n + 1) ^ dm := by
      calc _ ≤ 6 * (mobCs + 20) * (100 ^ dm * L ^ dm) := Nat.mul_le_mul_left _ hW_pow
        _ ≤ 6 * (mobCs + 20) * (100 ^ dm * (n + 1) ^ dm) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hLdm_n)
        _ = _ := by ring
    have hmul : (n + 2 - 2 + 1) * (6 * (mobCs + 20) * (mobW0 ((n, 2), (1 : ℤ))) ^ max mobDs 1 + 40) ≤
        (n + 1) * (6 * (mobCs + 20) * 100 ^ dm * (n + 1) ^ dm + 40) :=
      Nat.mul_le_mul hcnt (Nat.add_le_add_right h1 40)
    omega
  · dsimp only [mobStepS]
    have h1 : (mobCs + 20) * (mobW0 ((n, 2), (1 : ℤ))) ^ max mobDs 1 ≤ (mobCs + 20) * 100 ^ dm * L ^ dm := by
      calc _ ≤ (mobCs + 20) * (100 ^ dm * L ^ dm) := Nat.mul_le_mul_left _ hW_pow
        _ = _ := by ring
    omega

attribute [irreducible] tmMobLoop

private noncomputable def tmMobInit : TM2Spec natEnc mobStEnc (fun n => ((n, 2), (1 : ℤ))) :=
  TM2Spec.pair (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 2))
    (TM2Spec.const natEnc intBitEnc 1)
private lemma polyTM2_mobInit : PolyTM2 tmMobInit :=
  ((PolyTM2.id _).pair (PolyTM2.const _ _ 2)).pair (PolyTM2.const _ _ 1)
attribute [irreducible] tmMobInit

private noncomputable def tmMobBody : TM2Spec natEnc intBitEnc (fun n => mobiusLoop n 2 1) :=
  TM2Spec.comp tmMobInit tmMobLoop

private noncomputable def tmMobRaw : TM2Spec natEnc intBitEnc mobiusNat :=
  let mFull := TM2Spec.cond ArithSubroutines.tmIsZero (TM2Spec.const natEnc intBitEnc 0) tmMobBody
  mFull.weaken (fun n => by unfold mobiusNat; by_cases h : n = 0 <;> simp [h])
    mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

/-- Exact deterministic `FinTM2` Möbius evaluator `n ↦ ArithmeticFunction.moebius n : ℤ`
running in `poly(n + 1)` bit time and `poly(|n| + 1)` working space. -/
noncomputable def tmMobius : TM2Spec natEnc intBitEnc (fun n => (ArithmeticFunction.moebius n : ℤ)) :=
  tmMobRaw.weaken mobiusNat_eq_moebius tmMobRaw.timeOf tmMobRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

theorem tmMobius_poly_val :
    ∃ C d : ℕ, ∀ n : ℕ,
      tmMobius.timeOf n ≤ C * (n + 1) ^ d ∧
      tmMobius.spaceOf n ≤ C * ((natEnc n).length + 1) ^ d := by
  rcases polyTM2_mobInit with ⟨Ci, di, hCi⟩
  set dm := max mobDs 1
  set D := max di dm + 1
  set K := 200 * (Ci + 1) * (mobCs + 20) * 100 ^ dm + 50000
  refine ⟨K, D, fun n => ?_⟩
  set L := (natEnc n).length + 1
  have hL1 : 1 ≤ L := Nat.succ_pos _
  have hLn : L ≤ n + 1 := by have := natEnc_length_le_self n; dsimp only [L]; omega
  have hLdef : (natEnc n).length ≤ L := by dsimp only [L]; omega
  have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
  have hLD : L ≤ L ^ D := by simpa only [pow_one] using Nat.pow_le_pow_right hL1 (by dsimp only [D]; omega : 1 ≤ D)
  have hnD : n + 1 ≤ (n + 1) ^ D := by simpa only [pow_one] using Nat.pow_le_pow_right hn1 (by dsimp only [D]; omega : 1 ≤ D)
  have h1L : 1 ≤ L ^ D := one_le_pow₀ hL1
  have h1n : 1 ≤ (n + 1) ^ D := one_le_pow₀ hn1
  have hLi : L ^ di ≤ L ^ D := Nat.pow_le_pow_right hL1 (by dsimp only [D]; omega)
  have hLm : L ^ dm ≤ L ^ D := Nat.pow_le_pow_right hL1 (by dsimp only [D]; omega)
  have hLD_n : L ^ D ≤ (n + 1) ^ D := Nat.pow_le_pow_left hLn D
  have hLoop := tmMobLoop_time_space n
  have hMuLen : (intBitEnc (mobiusLoop n 2 1)).length ≤ 2 := by
    by_cases hn0 : n = 0
    · subst hn0; rw [mobiusLoop]; decide
    · have h := mobiusLoop_spec (n + 1 - 2) n 2 1 rfl (by omega) le_rfl (fun p hp _ => hp.two_le)
      rw [h, one_mul]
      by_cases hsf : Squarefree n
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf, intBitEnc_length]
        have h1 : ((-1 : ℤ) ^ (ArithmeticFunction.cardFactors n)).natAbs = 1 := by simp
        rw [h1]; decide
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; decide
  have hInStL : (mobStEnc ((n, 2), (1 : ℤ))).length ≤ 12 * L := by
    have h2 : (natEnc 2).length = 2 := rfl
    have h1 : (natEnc (1 : ℤ).natAbs).length = 1 := rfl
    simp only [mobStEnc, pairBitEnc_length, intBitEnc_length, h2, h1, L]; omega
  have hInitS : tmMobInit.spaceOf n ≤ Ci * L ^ D := le_trans (hCi n).2 (Nat.mul_le_mul_left Ci hLi)
  have hInitT : tmMobInit.timeOf n ≤ Ci * (n + 1) ^ D := le_trans (hCi n).1 (Nat.mul_le_mul_left Ci (le_trans hLi hLD_n))
  have hLoopS' : tmMobLoop.spaceOf ((n, 2), (1 : ℤ)) ≤ (mobCs + 20) * 100 ^ dm * L ^ D + 30 * L + 60 := by
    have := Nat.mul_le_mul_left ((mobCs + 20) * 100 ^ dm) hLm
    have h2 : tmMobLoop.spaceOf ((n, 2), (1 : ℤ)) ≤ (mobCs + 20) * 100 ^ dm * L ^ dm + 30 * L + 60 := hLoop.2
    omega
  have hLoopT' : tmMobLoop.timeOf ((n, 2), (1 : ℤ)) ≤
      6 * (mobCs + 20) * 100 ^ dm * (n + 1) ^ D + 90 * (n + 1) + 60 := by
    have hpow : (n + 1) * (n + 1) ^ dm ≤ (n + 1) ^ D := by
      rw [← pow_succ']; exact Nat.pow_le_pow_right hn1 (by dsimp only [D]; omega)
    have h1 : (n + 1) * (6 * (mobCs + 20) * 100 ^ dm * (n + 1) ^ dm + 40) ≤
        6 * (mobCs + 20) * 100 ^ dm * (n + 1) ^ D + 40 * (n + 1) := by
      calc _ = 6 * (mobCs + 20) * 100 ^ dm * ((n + 1) * (n + 1) ^ dm) + 40 * (n + 1) := by ring
        _ ≤ 6 * (mobCs + 20) * 100 ^ dm * (n + 1) ^ D + 40 * (n + 1) :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ hpow) _
    have h2 : tmMobLoop.timeOf ((n, 2), (1 : ℤ)) ≤
        (n + 1) * (6 * (mobCs + 20) * 100 ^ dm * (n + 1) ^ dm + 40) + 50 * (n + 1) + 60 := hLoop.1
    omega
  have hBodyT : tmMobBody.timeOf n ≤
      2 * Ci * (n + 1) ^ D + 12 * (mobCs + 20) * 100 ^ dm * (n + 1) ^ D + 300 * (n + 1) + 300 := by
    dsimp only [tmMobBody]; rw [tm2Spec_comp_timeOf]
    have h2Ci : 2 * (Ci * (n + 1) ^ D) = 2 * Ci * (n + 1) ^ D := by ring
    have h2Cs : 2 * (6 * (mobCs + 20) * 100 ^ dm * (n + 1) ^ D) = 12 * (mobCs + 20) * 100 ^ dm * (n + 1) ^ D := by ring
    change 2 * tmMobInit.timeOf n + 2 * tmMobLoop.timeOf ((n, 2), (1 : ℤ)) +
      4 * (natEnc n).length + 4 * (mobStEnc ((n, 2), (1 : ℤ))).length +
      4 * (intBitEnc (mobiusLoop n 2 1)).length + 18 ≤ _
    omega
  have hBodyS : tmMobBody.spaceOf n ≤
      Ci * L ^ D + (mobCs + 20) * 100 ^ dm * L ^ D + 50 * L + 80 := by
    have h := tm2Spec_comp_spaceOf_le tmMobInit tmMobLoop n
    change tmMobBody.spaceOf n ≤ tmMobInit.spaceOf n + tmMobLoop.spaceOf ((n, 2), (1 : ℤ)) +
      2 * (natEnc n).length + (mobStEnc ((n, 2), (1 : ℤ))).length +
      2 * (intBitEnc (mobiusLoop n 2 1)).length + 1 at h
    omega
  have hIsZ := tmIsZero_cost n
  have hout' : (intBitEnc (if decide (n = 0) = true then 0 else mobiusLoop n 2 1)).length ≤ 2 := by
    split_ifs
    · decide
    · exact hMuLen
  have hK_ge : 4 * Ci + 24 * (mobCs + 20) * 100 ^ dm + 2000 ≤ K := by
    have h100 : 1 ≤ 100 ^ dm := one_le_pow₀ (by decide)
    have hpos1 : 1 ≤ (mobCs + 20) * 100 ^ dm :=
      Nat.le_trans (by omega : 1 ≤ mobCs + 20) (Nat.le_mul_of_pos_right _ h100)
    have hprod1 : Ci ≤ (Ci + 1) * (mobCs + 20) * 100 ^ dm := by
      rw [mul_assoc]
      exact le_trans (Nat.le_succ Ci) (Nat.le_mul_of_pos_right _ hpos1)
    have hprod2 : (mobCs + 20) * 100 ^ dm ≤ (Ci + 1) * (mobCs + 20) * 100 ^ dm := by
      rw [mul_assoc]
      exact Nat.le_mul_of_pos_left _ (Nat.succ_pos Ci)
    have hr1 : 200 * (Ci + 1) * (mobCs + 20) * 100 ^ dm = 200 * ((Ci + 1) * (mobCs + 20) * 100 ^ dm) := by ring
    have hr2 : 24 * (mobCs + 20) * 100 ^ dm = 24 * ((mobCs + 20) * 100 ^ dm) := by ring
    dsimp only [K]; omega
  have hEqT : tmMobius.timeOf n =
      (TM2Spec.cond ArithSubroutines.tmIsZero (TM2Spec.const natEnc intBitEnc 0) tmMobBody).timeOf n := rfl
  have hEqS : tmMobius.spaceOf n =
      (TM2Spec.cond ArithSubroutines.tmIsZero (TM2Spec.const natEnc intBitEnc 0) tmMobBody).spaceOf n := rfl
  rw [hEqT, hEqS]
  constructor
  · rw [tm2Spec_cond_timeOf]
    have hbr : (if decide (n = 0) = true then (TM2Spec.const natEnc intBitEnc 0).timeOf n else tmMobBody.timeOf n) ≤
        2 * Ci * (n + 1) ^ D + 12 * (mobCs + 20) * 100 ^ dm * (n + 1) ^ D + 300 * (n + 1) + 300 := by
      split_ifs
      · simp only [tm2Spec_const_timeOf]; omega
      · exact hBodyT
    have hKm := Nat.mul_le_mul_right ((n + 1) ^ D) hK_ge
    have hring : (4 * Ci + 24 * (mobCs + 20) * 100 ^ dm + 2000) * (n + 1) ^ D =
        4 * (Ci * (n + 1) ^ D) + 24 * ((mobCs + 20) * 100 ^ dm * (n + 1) ^ D) + 2000 * (n + 1) ^ D := by ring
    have hring2 : 2 * Ci * (n + 1) ^ D = 2 * (Ci * (n + 1) ^ D) := by ring
    have hring3 : 12 * (mobCs + 20) * 100 ^ dm * (n + 1) ^ D = 12 * ((mobCs + 20) * 100 ^ dm * (n + 1) ^ D) := by ring
    omega
  · have hc := tm2Spec_cond_spaceOf_le ArithSubroutines.tmIsZero (TM2Spec.const natEnc intBitEnc 0) tmMobBody n
    have hbr : (if decide (n = 0) = true then (TM2Spec.const natEnc intBitEnc 0).spaceOf n else tmMobBody.spaceOf n) ≤
        Ci * L ^ D + (mobCs + 20) * 100 ^ dm * L ^ D + 50 * L + 80 := by
      split_ifs
      · simp only [tm2Spec_const_spaceOf]; change (natEnc n).length + 1 + 1 ≤ _; omega
      · exact hBodyS
    have hKm := Nat.mul_le_mul_right (L ^ D) hK_ge
    have hring : (4 * Ci + 24 * (mobCs + 20) * 100 ^ dm + 2000) * L ^ D =
        4 * (Ci * L ^ D) + 24 * ((mobCs + 20) * 100 ^ dm * L ^ D) + 2000 * L ^ D := by ring
    omega

attribute [irreducible] tmMobius

end PrimeDirichletTM2.TM2.AffineCounting
