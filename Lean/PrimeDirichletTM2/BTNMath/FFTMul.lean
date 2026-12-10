import PrimeDirichletTM2.BTNMath.FFTMulLayers
import PrimeDirichletTM2.BTNMath.FFTMulConstruction
import PrimeDirichletTM2.BTNMath.FFTMulSpec

/-!
# Proposition 1 (`prop:fft-mul`) — Unified Linear-Edge Multiplication Gadget (`FFTMul`)

Re-exports `FFTMulLayers`, `FFTMulConstruction`, and `FFTMulSpec`, and proves the unified
`mulGadget_spec` combining `fftMulGadget_spec` (`W ≥ 16`) with `schoolbookMulGadget_spec` (`W < 16`).
-/

namespace PrimeDirichletTM2.BTNMath

open CircuitState

/-- **Proposition 1 (`prop:fft-mul`, unified linear-edge + `O(√(W log W))`-degree bounds)**:
under `Model.UnconditionalLinnik5`, there exist uniform constants `C_E, C_Δ ≥ 1` such that for
every width `W ≥ 1` and every `s : CircuitState`, `mulGadget` enforces `x * y = z` with unit
multiplicity, at most `C_E * W + 30` added edges, and max gate arity at most
`max s.maxGateArity (C_Δ * √(W * log (W + 2)) + 96)`. -/
theorem mulGadget_spec (hL : Model.UnconditionalLinnik5) :
    ∃ (C_E C_Δ : ℕ), 1 ≤ C_E ∧ 1 ≤ C_Δ ∧
      ∀ (s : CircuitState) (xs ys zs : List ℕ)
        (hxy : xs.length = ys.length) (hxz : 2 * xs.length = zs.length)
        (hxs : ∀ w ∈ xs, w < s.nWires) (hys : ∀ w ∈ ys, w < s.nWires)
        (hzs : ∀ w ∈ zs, w < s.nWires),
        let W := xs.length
        let s' := mulGadget s xs ys zs hxy hxz hxs hys hzs
        ExtendsUniquely s s' (fun val => busVal xs val * busVal ys val = busVal zs val) ∧
        s'.edgeCount ≤ s.edgeCount + C_E * W + 30 ∧
        (s'.maxGateArity : ℝ) ≤
          max (s.maxGateArity : ℝ) ((C_Δ : ℝ) * Real.sqrt ((W : ℝ) * Real.log ((W : ℝ) + 2)) + 96) := by
  obtain ⟨C₀, hC₀, hbound⟩ := fft_prime_bound hL
  let K_w : ℕ := Nat.clog 2 C₀ + 36
  let C_E : ℕ := 300 * K_w + 30
  let C_Δ : ℕ := 16 * K_w
  refine ⟨C_E, C_Δ, by omega, by omega, fun s xs ys zs hxy hxz hxs hys hzs => ?_⟩
  set W := xs.length
  unfold mulGadget
  by_cases hW : 16 ≤ W
  · rw [dite_eq_left hW]
    have hsp := fftMulGadget_spec s xs ys zs hW (leastFFTPrimeData hW) hxy hxz hxs hys hzs
    have hwb := (hbound W hW).2
    have hb4 := FFTParams.b_ge_four hW
    have hKb := FFTParams.K₀_mul_b_le_two_M hW
    have hDK := FFTParams.D_lt_four_mul_K₀ hW
    have hw_le : (leastFFTPrimeData hW).w + (FFTParams W).b ≤ K_w * (FFTParams W).b := by
      have : Nat.clog 2 C₀ + 20 + 16 * (FFTParams W).b ≤ K_w * (FFTParams W).b := by dsimp [K_w]; nlinarith
      omega
    have hDb : (FFTParams W).D * (FFTParams W).b ≤ 8 * W := by
      calc (FFTParams W).D * (FFTParams W).b
          ≤ (4 * (FFTParams W).K₀) * (FFTParams W).b := Nat.mul_le_mul_right _ (le_of_lt hDK)
        _ = 4 * ((FFTParams W).K₀ * (FFTParams W).b) := by ring
        _ ≤ 4 * (2 * W) := Nat.mul_le_mul_left 4 hKb
        _ = 8 * W := by ring
    refine ⟨hsp.1, ?_, ?_⟩
    · have h1 := hsp.2.1
      have h2 : (FFTParams W).D * ((leastFFTPrimeData hW).w + (FFTParams W).b) ≤ 8 * K_w * W := by
        calc (FFTParams W).D * ((leastFFTPrimeData hW).w + (FFTParams W).b)
            ≤ (FFTParams W).D * (K_w * (FFTParams W).b) := Nat.mul_le_mul_left _ hw_le
          _ = K_w * ((FFTParams W).D * (FFTParams W).b) := by ring
          _ ≤ K_w * (8 * W) := Nat.mul_le_mul_left K_w hDb
          _ = 8 * K_w * W := by ring
      dsimp [C_E]; nlinarith
    · have hR2sq : (FFTParams W).R₂ ^ 2 ≤ 2 * (FFTParams W).D := FFTParams.R₂_sq_le_two_mul_D W
      have hR2b : ((FFTParams W).R₂ * (FFTParams W).b) ^ 2 ≤ 16 * W * (FFTParams W).b := by
        calc ((FFTParams W).R₂ * (FFTParams W).b) ^ 2
            = (FFTParams W).R₂ ^ 2 * (FFTParams W).b * (FFTParams W).b := by ring
          _ ≤ (2 * (FFTParams W).D) * (FFTParams W).b * (FFTParams W).b := by gcongr
          _ = 2 * ((FFTParams W).D * (FFTParams W).b) * (FFTParams W).b := by ring
          _ ≤ 2 * (8 * W) * (FFTParams W).b := by gcongr
          _ = 16 * W * (FFTParams W).b := by ring
      have hb_log : ((FFTParams W).b : ℝ) ≤ 4 * Real.log ((W : ℝ) + 2) := by
        have hlt : 2 ^ ((FFTParams W).b - 1) < W := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
        have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
          have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2); linarith
        have h1 : (((FFTParams W).b - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log ((W : ℝ) + 2) := by
          have hpow_r : (2 : ℝ) ^ ((FFTParams W).b - 1) ≤ (W : ℝ) + 2 := by
            have : (2 : ℝ) ^ ((FFTParams W).b - 1) < (W : ℝ) := by exact_mod_cast hlt
            linarith
          calc (((FFTParams W).b - 1 : ℕ) : ℝ) * Real.log 2
              = Real.log ((2 : ℝ) ^ ((FFTParams W).b - 1)) := (Real.log_pow 2 _).symm
            _ ≤ Real.log ((W : ℝ) + 2) := Real.log_le_log (by positivity) hpow_r
        have hcast : (((FFTParams W).b - 1 : ℕ) : ℝ) = ((FFTParams W).b : ℝ) - 1 := by
          exact_mod_cast Nat.cast_sub (by omega : 1 ≤ (FFTParams W).b)
        rw [hcast] at h1
        have hlog_ge2 : (1 : ℝ) ≤ Real.log ((W : ℝ) + 2) := by
          have he : Real.exp 1 ≤ (W : ℝ) + 2 := by
            have : (16 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW
            linarith [Real.exp_one_lt_d9]
          calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
            _ ≤ Real.log ((W : ℝ) + 2) := Real.log_le_log (Real.exp_pos 1) he
        nlinarith
      have hR2b_real : ((FFTParams W).R₂ : ℝ) * ((FFTParams W).b : ℝ) ≤
          8 * Real.sqrt ((W : ℝ) * Real.log ((W : ℝ) + 2)) := by
        have hsq : (((FFTParams W).R₂ : ℝ) * ((FFTParams W).b : ℝ)) ^ 2 ≤
            (8 * Real.sqrt ((W : ℝ) * Real.log ((W : ℝ) + 2))) ^ 2 := by
          have hnn : 0 ≤ (W : ℝ) * Real.log ((W : ℝ) + 2) := by
            have : (1 : ℝ) ≤ (W : ℝ) + 2 := by linarith [show (0 : ℝ) ≤ (W : ℝ) by positivity]
            exact mul_nonneg (by positivity) (Real.log_nonneg this)
          rw [mul_pow, mul_pow, Real.sq_sqrt hnn]
          have hr : (((FFTParams W).R₂ * (FFTParams W).b : ℕ) : ℝ) ^ 2 ≤ (16 * W * (FFTParams W).b : ℕ) := by
            exact_mod_cast hR2b
          push_cast at hr ⊢; nlinarith
        have hnn_rhs : 0 ≤ 8 * Real.sqrt ((W : ℝ) * Real.log ((W : ℝ) + 2)) := by positivity
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (FFTParams W).R₂) (Nat.cast_nonneg (α := ℝ) (FFTParams W).b)]
      have hterm1 : (2 * (FFTParams W).R₂ * (leastFFTPrimeData hW).w : ℝ) ≤
          (C_Δ : ℝ) * Real.sqrt ((W : ℝ) * Real.log ((W : ℝ) + 2)) := by
        have hw_r : ((leastFFTPrimeData hW).w : ℝ) ≤ (K_w : ℝ) * ((FFTParams W).b : ℝ) := by
          exact_mod_cast le_trans (Nat.le_add_right _ _) hw_le
        calc (2 * (FFTParams W).R₂ * (leastFFTPrimeData hW).w : ℝ)
            ≤ 2 * ((FFTParams W).R₂ : ℝ) * ((K_w : ℝ) * ((FFTParams W).b : ℝ)) := by gcongr
          _ = 2 * (K_w : ℝ) * (((FFTParams W).R₂ : ℝ) * ((FFTParams W).b : ℝ)) := by ring
          _ ≤ 2 * (K_w : ℝ) * (8 * Real.sqrt ((W : ℝ) * Real.log ((W : ℝ) + 2))) := by gcongr
          _ = (C_Δ : ℝ) * Real.sqrt ((W : ℝ) * Real.log ((W : ℝ) + 2)) := by dsimp [C_Δ]; push_cast; ring
      have hR2_ge2 : 2 ≤ (FFTParams W).R₂ := by
        rw [FFTParams.R₂_eq_pow]
        have hd := FFTParams.clog_two_K₀_ge_two hW
        exact le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega))
      have h3w_r : (3 * (leastFFTPrimeData hW).w : ℝ) ≤ (2 * (FFTParams W).R₂ * (leastFFTPrimeData hW).w : ℝ) := by
        exact_mod_cast (show 3 * (leastFFTPrimeData hW).w ≤ 2 * (FFTParams W).R₂ * (leastFFTPrimeData hW).w by nlinarith)
      have hsp_r : ((fftMulGadget s xs ys zs hW (leastFFTPrimeData hW) hxy hxz hxs hys hzs).maxGateArity : ℝ) ≤
          max (s.maxGateArity : ℝ) (max (2 * (FFTParams W).R₂ * (leastFFTPrimeData hW).w : ℝ)
            (max (3 * (leastFFTPrimeData hW).w : ℝ) 5)) := by exact_mod_cast hsp.2.2
      have hsqrt_nn : 0 ≤ (C_Δ : ℝ) * Real.sqrt ((W : ℝ) * Real.log ((W : ℝ) + 2)) := by positivity
      exact le_trans hsp_r (max_le_max_left _ (max_le (by linarith) (max_le (by linarith) (by linarith))))
  · rw [dite_eq_right hW]
    have hsp := schoolbookMulGadget_spec s xs ys zs hxy hxz hxs hys hzs
    refine ⟨hsp.1, ?_, ?_⟩
    · have h1 := hsp.2.1; dsimp [C_E, K_w]; nlinarith
    · have h6W : (6 * W : ℝ) ≤ 96 := by exact_mod_cast (show 6 * W ≤ 96 by omega)
      have hsqrt_nn : 0 ≤ (C_Δ : ℝ) * Real.sqrt ((W : ℝ) * Real.log ((W : ℝ) + 2)) := by positivity
      have hsp_r : ((schoolbookMulGadget s xs ys zs hxy hxz hxs hys hzs).maxGateArity : ℝ) ≤
          max (s.maxGateArity : ℝ) (6 * W : ℝ) := by exact_mod_cast hsp.2.2
      exact le_trans hsp_r (max_le_max_left _ (by linarith))

/-- Unconditional unit-multiplicity extension specification for `mulGadget` (no Linnik bound needed). -/
lemma mulGadget_extendsUniquely (s : CircuitState) (xs ys zs : List ℕ)
    (hxy : xs.length = ys.length) (hxz : 2 * xs.length = zs.length)
    (hxs : ∀ w ∈ xs, w < s.nWires) (hys : ∀ w ∈ ys, w < s.nWires)
    (hzs : ∀ w ∈ zs, w < s.nWires) :
    ExtendsUniquely s (mulGadget s xs ys zs hxy hxz hxs hys hzs)
      (fun val => busVal xs val * busVal ys val = busVal zs val) := by
  unfold mulGadget
  by_cases hW : 16 ≤ xs.length
  · rw [dite_eq_left hW]
    exact (fftMulGadget_spec s xs ys zs hW (leastFFTPrimeData hW) hxy hxz hxs hys hzs).1
  · rw [dite_eq_right hW]
    exact (schoolbookMulGadget_spec s xs ys zs hxy hxz hxs hys hzs).1

lemma mulGadget_nWires_le (s : CircuitState) (xs ys zs : List ℕ)
    (hxy : xs.length = ys.length) (hxz : 2 * xs.length = zs.length)
    (hxs : ∀ w ∈ xs, w < s.nWires) (hys : ∀ w ∈ ys, w < s.nWires)
    (hzs : ∀ w ∈ zs, w < s.nWires) :
    s.nWires ≤ (mulGadget s xs ys zs hxy hxz hxs hys hzs).nWires :=
  (mulGadget_extendsUniquely s xs ys zs hxy hxz hxs hys hzs).1

end PrimeDirichletTM2.BTNMath
