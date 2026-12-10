import PrimeDirichletTM2.AffineCounting.CoupledEvalDecomp
import PrimeDirichletTM2.ArithSubroutines.SignedIntArith

/-!
# Certified Error Analysis & Exact Rounding for Coupled `r`-Form Evaluation (`CoupledEvalError`)

Formalizes the sharp multi-coordinate quadrature, outer-scalar, and matrix-chain error analysis
for Paper Lemma 11 (`lem:coupled-eval`) and proves the master exact rounding theorem:

1. **Sharp exact-weight bound**: `norm_W_exact_le_one` (`‖W_exact d h m y‖ ≤ 1` whenever
   `2 ≤ d`, `2 ≤ m`, `d * m = y`).
2. **Finset product telescoping**: `norm_finset_prod_sub_prod_le`.
3. **Per-box error bound**: `coupled_box_error_bound` — combines `matrix_chain_total_error`
   (`C₁ = 3, C₂ = 840, P₁ = 20 * r * M'`), `quadScalarApprox_err` at `P_fac = (840 * r + 30) * r * M'`,
   `coupledQuadTotalCard_le_two_pow` (`≤ 2^(3 * r * M')`), and sharp telescoping of
   `rotatedQuadrature_error` across active coordinates `i ∈ I` to obtain
   `|(coupledBoxAccInt a : ℝ) / 2^(E_I) - Re(∑_{t ∈ witnesses} ∏_{i ∈ I} W_exact)| ≤ 2^(-(6 * r * M') + 1)`.
4. **Master rounding certificate**: `coupled_round_eq_exact` — proves that rounding
   `coupledTotalAccInt * (L_M x.M)^r` at common scale `E_* = coupledShiftEMax r M'` and adding
   `smallRootPeelAffine + (L_M x.M)^r * |coupledEmptySet|` recovers `(L_M x.M)^r * PiAffine_rat x j`
   **exactly** as an integer for all `M₀ ≥ max 1024 (16 * r)`.
-/

open scoped Classical BigOperators ArithmeticFunction.Moebius
open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory PrimeDirichletTM2.QuadratureMath
open PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines PrimeDirichletTM2.TM2.BTNEngine
open PrimeDirichletTM2.TM2.ArithSubroutines PrimeDirichletTM2.TM2.SubexpLeastPrime
open PrimeDirichletTM2.TM2.MultSummatory
open PrimeDirichletTM2.BTNMath PrimeDirichletTM2.BTNMath.CircuitState

namespace PrimeDirichletTM2.TM2.AffineCounting

set_option Elab.async false

/-! ## Section 1: Sharp `‖W_exact‖ ≤ 1` and Finset Product Telescoping -/

/-- On any proper factorization `d * m = y` with `2 ≤ d` and `2 ≤ m`, the exact weight
`W_exact d h m y = e^{2π i h / d} * (log m / log y)` has norm at most `1`. -/
lemma norm_W_exact_le_one {d h m y : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m) (hdm : d * m = y) :
    ‖W_exact d h m y‖ ≤ 1 := by
  have hy_ge4 : 4 ≤ y := by nlinarith
  have hm_le_y : (m : ℝ) ≤ (y : ℝ) := by exact_mod_cast (by nlinarith : m ≤ y)
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hy_gt1 : (1 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 1 < y)
  have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm_ge1
  have hlogy_pos : 0 < Real.log (y : ℝ) := Real.log_pos hy_gt1
  have hlog_le : Real.log (m : ℝ) ≤ Real.log (y : ℝ) := Real.log_le_log (by positivity) hm_le_y
  have hexp_norm : ‖Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) / (d : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    have hre : (2 * Real.pi * Complex.I * (h : ℂ) / (d : ℂ)).re = 0 := by
      have : (2 * Real.pi * Complex.I * (h : ℂ) / (d : ℂ)) =
          ((2 * Real.pi * (h : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this]; simp
    rw [hre, Real.exp_zero]
  have hlogm_c : Complex.log (m : ℂ) = ((Real.log (m : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log (by positivity)]
  have hlogy_c : Complex.log (y : ℂ) = ((Real.log (y : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log (by positivity)]
  unfold W_exact W_phase_exact
  rw [norm_mul, hexp_norm, one_mul, hlogm_c, hlogy_c, ← Complex.ofReal_div, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg hlogm_nn (le_of_lt hlogy_pos))]
  exact (div_le_one hlogy_pos).mpr hlog_le

/-- General finite-product telescoping inequality over `ℂ`: if `‖f i‖ ≤ C`, `‖g i‖ ≤ C`, and
`‖f i - g i‖ ≤ ε` for all `i ∈ s` with `1 ≤ C` and `0 ≤ ε`, then
`‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ ≤ s.card * C ^ s.card * ε`. -/
lemma norm_finset_prod_sub_prod_le {ι : Type*} (s : Finset ι) (f g : ι → ℂ) {C ε : ℝ}
    (hC : 1 ≤ C) (hε : 0 ≤ ε)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ C) (hg : ∀ i ∈ s, ‖g i‖ ≤ C) (hfg : ∀ i ∈ s, ‖f i - g i‖ ≤ ε) :
    ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ ≤ (s.card : ℝ) * C ^ s.card * ε := by
  have hC0 : 0 ≤ C := le_trans zero_le_one hC
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hsplit : f a * ∏ i ∈ t, f i - g a * ∏ i ∈ t, g i =
        (f a - g a) * ∏ i ∈ t, f i + g a * (∏ i ∈ t, f i - ∏ i ∈ t, g i) := by ring
    rw [hsplit]
    have hpf : ‖∏ i ∈ t, f i‖ ≤ C ^ t.card := by
      rw [norm_prod]
      calc ∏ i ∈ t, ‖f i‖ ≤ ∏ _i ∈ t, C :=
            real_prod_le_prod (fun _ _ => norm_nonneg _) fun i hi => hf i (Finset.mem_insert_of_mem hi)
        _ = C ^ t.card := by simp
    have h1 : ‖(f a - g a) * ∏ i ∈ t, f i‖ ≤ C ^ (t.card + 1) * ε := by
      rw [norm_mul]
      have hCpow : C ^ t.card ≤ C ^ (t.card + 1) := by
        rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg hC0 _) hC
      calc ‖f a - g a‖ * ‖∏ i ∈ t, f i‖
          ≤ ε * C ^ t.card := mul_le_mul (hfg a (Finset.mem_insert_self a t)) hpf (norm_nonneg _) hε
        _ = C ^ t.card * ε := mul_comm _ _
        _ ≤ C ^ (t.card + 1) * ε := mul_le_mul_of_nonneg_right hCpow hε
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hg i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    have h2 : ‖g a * (∏ i ∈ t, f i - ∏ i ∈ t, g i)‖ ≤ (t.card : ℝ) * C ^ (t.card + 1) * ε := by
      rw [norm_mul]
      calc ‖g a‖ * ‖∏ i ∈ t, f i - ∏ i ∈ t, g i‖
          ≤ C * ((t.card : ℝ) * C ^ t.card * ε) :=
            mul_le_mul (hg a (Finset.mem_insert_self a t)) hih (norm_nonneg _) hC0
        _ = (t.card : ℝ) * (C ^ t.card * C) * ε := by ring
        _ = (t.card : ℝ) * C ^ (t.card + 1) * ε := by rw [← pow_succ]
    have hsum : C ^ (t.card + 1) * ε + (t.card : ℝ) * C ^ (t.card + 1) * ε =
        ((t.card + 1 : ℕ) : ℝ) * C ^ (t.card + 1) * ε := by push_cast; ring
    exact le_trans (norm_add_le _ _) (by linarith)

/-! ## Section 2: Per-Box Error Bound (`coupled_box_error_bound`) -/

private lemma quadScalar_norm_le_two_pow {r M' ℓd ℓm ℓy : ℕ} (hr : 1 ≤ r) (hM' : 1024 ≤ M')
    (hℓm : ℓm < M') (hℓy : 2 ≤ ℓy) (σ : QuadTuple ℓd (coupledPquad r M')) :
    ‖quadScalar ℓd ℓm ℓy (coupledPquad r M') σ‖ ≤ (2 : ℝ) ^ (2 * M') := by
  have hPq16 : 16 ≤ coupledPquad r M' := by unfold coupledPquad; nlinarith
  have h1 := rotatedQuadrature_scalar_le (M := M') hPq16 hℓm hℓy σ
  have h2 : Real.exp (2 * Real.pi) ≤ 4096 :=
    le_of_lt (by simpa [show (2 : ℝ) ^ 12 = 4096 by norm_num] using exp_two_pi_lt)
  have h3 : (M' : ℝ) + 6 ≤ 2 * (M' : ℝ) := by
    have : (6 : ℝ) ≤ (M' : ℝ) := by exact_mod_cast (show 6 ≤ M' by omega)
    linarith only [this]
  have h4 : (M' : ℝ) ≤ (2 : ℝ) ^ M' := by exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := M'))
  have h5 : (2 : ℝ) ^ 24 ≤ (2 : ℝ) ^ M' := pow_le_pow_right₀ (by norm_num) (by omega)
  have h24 : (756 : ℝ) * 4096 * 2 ≤ (2 : ℝ) ^ 24 := by norm_num
  calc ‖quadScalar ℓd ℓm ℓy (coupledPquad r M') σ‖
      ≤ 756 * Real.exp (2 * Real.pi) * ((M' : ℝ) + 6) := h1
    _ ≤ 756 * 4096 * (2 * (M' : ℝ)) := by nlinarith [h2, h3, show (0 : ℝ) ≤ (M' : ℝ) + 6 by positivity]
    _ = (756 * 4096 * 2) * (M' : ℝ) := by ring
    _ ≤ (2 : ℝ) ^ 24 * (2 : ℝ) ^ M' := mul_le_mul h24 h4 (by positivity) (by positivity)
    _ ≤ (2 : ℝ) ^ M' * (2 : ℝ) ^ M' := mul_le_mul_of_nonneg_right h5 (by positivity)
    _ = (2 : ℝ) ^ (2 * M') := by rw [← pow_add, two_mul]

lemma coupledBoxDesignatedWires_length_eq {r M₀ : ℕ} (a : CoupledBoxInstance r M₀) :
    (coupledBoxDesignatedWires a).length = 4 * maskCard a.mask * a.M' := by
  unfold coupledBoxDesignatedWires
  rw [List.length_flatMap]
  have hmap : (((List.finRange r).filter (fun i => a.mask i)).map fun i =>
      (busAt a.M' (1 + 6 * i.val) ++ busAt a.M' (1 + 6 * i.val + 1) ++
       busAt a.M' (1 + 6 * i.val + 2) ++ busAt a.M' (1 + 6 * i.val + 3)).length) =
      List.replicate (((List.finRange r).filter (fun i => a.mask i)).length) (4 * a.M') := by
    apply List.ext_getElem (by simp)
    intro j hj1 hj2
    simp only [List.getElem_map, List.getElem_replicate, List.length_append, busAt_length]
    omega
  rw [hmap, List.sum_replicate, smul_eq_mul]
  have hfltLen : ((List.finRange r).filter (fun i => a.mask i)).length = maskCard a.mask := by
    have hnd : ((List.finRange r).filter (fun i => a.mask i)).Nodup := (List.nodup_finRange r).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1; ext i; simp
  rw [hfltLen]; ring

private lemma coupled_box_term_err (hL : Model.UnconditionalLinnik5)
    {r M₀ : ℕ} (hr : 1 ≤ r) (hM₀ : 1024 ≤ M₀) (hrM₀ : 16 * r ≤ M₀)
    (a : CoupledBoxInstance r M₀)
    (σ : CoupledQuadTuple a.mask a.ℓd (coupledPquad r a.M')) :
    let M' := a.M'
    let k := maskCard a.mask
    let Pq := coupledPquad r M'
    let P₀ := coupledP0 r k M'
    let P_fac := coupledPfac r M'
    let Active := { i : Fin r // a.mask i = true }
    let eQ := coupledQuadEquiv a.mask a.ℓd Pq
    let L_ex : ℂ := ∏ i : Active, quadScalar (a.ℓd i.val) (a.ℓm i.val) (a.ℓy i.val) Pq (σ i)
    let L_hat : ℂ := ∏ i : Active, roundedWeightOfPair P_fac
      (quadScalarApprox (a.ℓd i.val) (a.ℓm i.val) (a.ℓy i.val) Pq (quadTupleToRaw (σ i)) P_fac)
    let uvs := coupledQuadWeightsAux (List.ofFn a.mask) (List.ofFn a.ℓd) (List.ofFn a.ℓm) (List.ofFn a.ℓy) M' Pq P₀ (eQ.symm σ).val r
    let T_hat : ℂ := roundedWeightOfPair ((4 * k * M') * P₀)
      (matrixChainZ0 (coupledBoxCircuitDesc a) P₀ (coupledBoxDesignatedWires a) uvs,
       matrixChainZ1 (coupledBoxCircuitDesc a) P₀ (coupledBoxDesignatedWires a) uvs)
    let T_ex : ℂ := ∑ t ∈ coupledBoxWitnesses a,
      ∏ i : Active,
        ∏ j ∈ Finset.range M',
          (if (t.2 i.val).1.testBit j then quadFactorD (a.ℓd i.val) Pq (σ i) j else 1) *
          (if (t.2 i.val).2.1.testBit j then quadFactorH (a.ℓd i.val) Pq (σ i) j else 1) *
          (if (t.2 i.val).2.2.1.testBit j then quadFactorM (a.ℓd i.val) (a.ℓm i.val) Pq (σ i) j else 1) *
          (if (t.2 i.val).2.2.2.1.testBit j then quadFactorY (a.ℓd i.val) (a.ℓy i.val) Pq (σ i) j else 1)
    ‖L_hat * T_hat - L_ex * T_ex‖ ≤ (2 : ℝ) ^ (-(18 * (r : ℤ) * (M' : ℤ)) + (r : ℤ) + 2) := by
  intro M' k Pq P₀ P_fac Active eQ L_ex L_hat uvs T_hat T_ex
  have hM16 : 16 ≤ M₀ := by omega
  have hM'1024 : 1024 ≤ M' := le_trans hM₀ a.hM'
  have hrM' : 16 * r ≤ M' := le_trans hrM₀ a.hM'
  have hk_pos : 1 ≤ k := maskCard_pos_of_nonempty a.hMaskNonempty
  have hk_le : k ≤ r := maskCard_le a.mask
  have hPq16 : 16 ≤ Pq := by unfold Pq coupledPquad; nlinarith
  have hCardAct : Fintype.card Active = k := by
    dsimp only [Active, k, maskCard]; rw [Fintype.card_subtype]
  have hDesLen : (coupledBoxDesignatedWires a).length = 4 * k * M' := coupledBoxDesignatedWires_length_eq a
  set qIdx := eQ.symm σ
  have hq_eq : eQ qIdx = σ := eQ.apply_symm_apply σ
  have hWLen : (coupledBoxDesignatedWires a).length = uvs.length :=
    (coupledQuadWeightsAux_length a Pq P₀ qIdx).symm
  have hKpos : 1 ≤ (coupledBoxDesignatedWires a).length := by rw [hDesLen]; nlinarith
  let wTrue : Fin (coupledBoxDesignatedWires a).length → ℂ := coupledTrueWeight a Pq σ
  let wHat : Fin (coupledBoxDesignatedWires a).length → ℂ := fun t =>
    roundedWeightOfPair P₀ (uvs[t.val]'(by omega))
  -- 3a: Matrix-chain error `‖T_hat - T_ex‖ ≤ 2^(-20 * r * M')`.
  have hMC_err : ‖T_hat - T_ex‖ ≤ (2 : ℝ) ^ (-(20 * (r : ℤ) * (M' : ℤ))) := by
    have hcx := matrixChainZ_complex_eq (coupledBoxCircuitDesc a) P₀ (coupledBoxDesignatedWires a) uvs hWLen
    have hThat_eq : T_hat = ∑ w ∈ baseSupport (coupledBoxCircuitDesc a),
        ∏ t : Fin (coupledBoxDesignatedWires a).length,
          if extendWire (coupledBoxCircuitDesc a) w ((coupledBoxDesignatedWires a)[t.val]'t.isLt) then wHat t else 1 := by
      dsimp only [T_hat]
      rw [← hcx]
      unfold roundedWeightOfPair
      rw [div_eq_mul_inv, hDesLen]
      refine congrArg₂ (· * ·) (by dsimp only; push_cast; ring) ?_
      have h2inv : (((2 : ℝ) : ℂ) ^ (4 * k * M' * P₀))⁻¹ =
          (2 : ℂ) ^ (-((4 * k * M' : ℕ) * (P₀ : ℤ))) := by
        rw [Complex.ofReal_ofNat, ← zpow_neg_one, ← zpow_natCast (2 : ℂ), ← zpow_mul]
        congr 1; push_cast; ring
      exact h2inv
    have hTex_eq : T_ex = ∑ w ∈ baseSupport (coupledBoxCircuitDesc a),
        ∏ t : Fin (coupledBoxDesignatedWires a).length,
          if extendWire (coupledBoxCircuitDesc a) w ((coupledBoxDesignatedWires a)[t.val]'t.isLt) then wTrue t else 1 := by
      symm
      have h1 := coupledBox_baseSupport_sum_eq hL hM16 a (fun t =>
        ∏ i : Active,
          ∏ j ∈ Finset.range M',
            (if (t i.val).1.testBit j then quadFactorD (a.ℓd i.val) Pq (σ i) j else 1) *
            (if (t i.val).2.1.testBit j then quadFactorH (a.ℓd i.val) Pq (σ i) j else 1) *
            (if (t i.val).2.2.1.testBit j then quadFactorM (a.ℓd i.val) (a.ℓm i.val) Pq (σ i) j else 1) *
            (if (t i.val).2.2.2.testBit j then quadFactorY (a.ℓd i.val) (a.ℓy i.val) Pq (σ i) j else 1))
      dsimp only [T_ex]
      rw [← h1]
      refine Finset.sum_congr rfl fun w _ => coupledBox_prod_eq_quad a Pq σ w
    have hprod_le : ∏ t : Fin (coupledBoxDesignatedWires a).length, max 1 ‖wTrue t‖ ≤
        (2 : ℝ) ^ (840 * r ^ 2 * M') := coupledBox_quadTrueWeight_prod_norm_le hr hM16 a σ
    have herr_w : ∀ t : Fin (coupledBoxDesignatedWires a).length, ‖wHat t - wTrue t‖ ≤ (2 : ℝ) ^ (-(P₀ : ℤ)) := by
      intro t
      have hr0 := coupledQuadWeightsAux_hRound a hPq16 P₀ qIdx t
      rw [hq_eq] at hr0
      exact norm_roundedWeightOfPair_sub_le P₀ _ _ hr0.1 hr0.2
    have hcardS : (baseSupport (coupledBoxCircuitDesc a)).card ≤ 2 ^ (3 * r * M') :=
      (coupledBox_bijection_and_support_card hL hr hM16 a).2.2.1
    have htot := matrix_chain_total_error (baseSupport (coupledBoxCircuitDesc a))
      (r := r) (M := M') (C₁ := 3) (C₂ := 840) (P₁ := 20 * r * M')
      hr (by omega) (by decide) (by decide) hKpos hcardS
      wTrue wHat (fun w t => extendWire (coupledBoxCircuitDesc a) w ((coupledBoxDesignatedWires a)[t.val]'t.isLt))
      hprod_le (by intro t; simpa only [hDesLen, P₀, coupledP0, mcP0] using herr_w t)
    rw [hThat_eq, hTex_eq]
    simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using htot.1
  -- 3b: Outer-scalar product norm and error bounds.
  have hL_coord : ∀ i : Active,
      ‖quadScalar (a.ℓd i.val) (a.ℓm i.val) (a.ℓy i.val) Pq (σ i)‖ ≤ (2 : ℝ) ^ (2 * M' + 1) ∧
      ‖roundedWeightOfPair P_fac
          (quadScalarApprox (a.ℓd i.val) (a.ℓm i.val) (a.ℓy i.val) Pq (quadTupleToRaw (σ i)) P_fac)‖ ≤
        (2 : ℝ) ^ (2 * M' + 1) ∧
      ‖roundedWeightOfPair P_fac
          (quadScalarApprox (a.ℓd i.val) (a.ℓm i.val) (a.ℓy i.val) Pq (quadTupleToRaw (σ i)) P_fac) -
        quadScalar (a.ℓd i.val) (a.ℓm i.val) (a.ℓy i.val) Pq (σ i)‖ ≤ (2 : ℝ) ^ (-(P_fac : ℤ)) := by
    intro i
    have hbd := quadScalar_norm_le_two_pow hr hM'1024 (a.hℓm_lt i.val) (a.hℓy i.val i.property) (σ i)
    have herr := quadScalarApprox_err (ℓ_d := a.ℓd i.val) (ℓ_m := a.ℓm i.val) (ℓ_y := a.ℓy i.val)
      hPq16 (a.hℓy i.val i.property) (σ i) P_fac
    have h1le : (2 : ℝ) ^ (-(P_fac : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    have h1pow : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * M') := one_le_pow₀ (by norm_num)
    have htri := norm_sub_norm_le
      (roundedWeightOfPair P_fac (quadScalarApprox (a.ℓd i.val) (a.ℓm i.val) (a.ℓy i.val) Pq (quadTupleToRaw (σ i)) P_fac))
      (quadScalar (a.ℓd i.val) (a.ℓm i.val) (a.ℓy i.val) Pq (σ i))
    refine ⟨le_trans hbd (pow_le_pow_right₀ (by norm_num) (by omega)), ?_, herr⟩
    rw [pow_succ]; linarith
  have hLhat_bd : ‖L_hat‖ ≤ (2 : ℝ) ^ (2 * r * M' + r) := by
    dsimp only [L_hat]
    rw [norm_prod]
    calc ∏ i : Active, _ ≤ ∏ _i : Active, (2 : ℝ) ^ (2 * M' + 1) :=
          real_prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => (hL_coord i).2.1
      _ = ((2 : ℝ) ^ (2 * M' + 1)) ^ k := by simp [hCardAct]
      _ ≤ ((2 : ℝ) ^ (2 * M' + 1)) ^ r := pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hk_le
      _ = (2 : ℝ) ^ (2 * r * M' + r) := by rw [← pow_mul]; congr 1; ring
  have hL_err : ‖L_hat - L_ex‖ ≤ (2 : ℝ) ^ (-((840 * (r : ℤ) + 26) * (r : ℤ) * (M' : ℤ))) := by
    have htel := norm_finset_prod_sub_prod_le (Finset.univ : Finset Active)
      (fun i => roundedWeightOfPair P_fac
        (quadScalarApprox (a.ℓd i.val) (a.ℓm i.val) (a.ℓy i.val) Pq (quadTupleToRaw (σ i)) P_fac))
      (fun i => quadScalar (a.ℓd i.val) (a.ℓm i.val) (a.ℓy i.val) Pq (σ i))
      (C := (2 : ℝ) ^ (2 * M' + 1)) (ε := (2 : ℝ) ^ (-(P_fac : ℤ)))
      (one_le_pow₀ (by norm_num)) (by positivity)
      (fun i _ => (hL_coord i).2.1) (fun i _ => (hL_coord i).1) (fun i _ => (hL_coord i).2.2)
    have hkle : ((Finset.univ : Finset Active).card : ℝ) ≤ (2 : ℝ) ^ r := by
      rw [Finset.card_univ, hCardAct]
      exact_mod_cast le_trans hk_le (le_of_lt Nat.lt_two_pow_self)
    have hCpow : ((2 : ℝ) ^ (2 * M' + 1)) ^ (Finset.univ : Finset Active).card ≤ (2 : ℝ) ^ (2 * r * M' + r) := by
      rw [Finset.card_univ, hCardAct, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
    have hexp : ((r : ℤ) + (2 * (r : ℤ) * (M' : ℤ) + (r : ℤ))) + -(P_fac : ℤ) ≤
        -((840 * (r : ℤ) + 26) * (r : ℤ) * (M' : ℤ)) := by
      dsimp only [P_fac, coupledPfac]; push_cast
      have hr1 : (1 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
      have hM1 : (1024 : ℤ) ≤ (M' : ℤ) := by exact_mod_cast hM'1024
      nlinarith only [hr1, hM1]
    calc ‖L_hat - L_ex‖
        ≤ ((Finset.univ : Finset Active).card : ℝ) *
            ((2 : ℝ) ^ (2 * M' + 1)) ^ (Finset.univ : Finset Active).card * (2 : ℝ) ^ (-(P_fac : ℤ)) := htel
      _ ≤ (2 : ℝ) ^ r * (2 : ℝ) ^ (2 * r * M' + r) * (2 : ℝ) ^ (-(P_fac : ℤ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hkle hCpow (by positivity) (by positivity)) (by positivity)
      _ = (2 : ℝ) ^ (((r : ℤ) + (2 * (r : ℤ) * (M' : ℤ) + (r : ℤ))) + -(P_fac : ℤ)) := by
          rw [← pow_add, ← zpow_natCast (2 : ℝ), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; push_cast; rfl
      _ ≤ (2 : ℝ) ^ (-((840 * (r : ℤ) + 26) * (r : ℤ) * (M' : ℤ))) :=
          zpow_le_zpow_right₀ (by norm_num) hexp
  -- 3c: Norm bound `‖T_ex‖ ≤ 2^((840 * r + 3) * r * M')`.
  have hTex_bd : ‖T_ex‖ ≤ (2 : ℝ) ^ ((840 * r + 3) * r * M') := by
    have hcard : ((coupledBoxWitnesses a).card : ℝ) ≤ (2 : ℝ) ^ (3 * r * M') := by
      have hbij := coupledBox_bijection_and_support_card hL hr hM16 a
      rw [← hbij.1]; exact_mod_cast hbij.2.2.1
    have hterm : ∀ t ∈ coupledBoxWitnesses a,
        ‖∏ i : Active, ∏ j ∈ Finset.range M',
          (if (t.2 i.val).1.testBit j then quadFactorD (a.ℓd i.val) Pq (σ i) j else 1) *
          (if (t.2 i.val).2.1.testBit j then quadFactorH (a.ℓd i.val) Pq (σ i) j else 1) *
          (if (t.2 i.val).2.2.1.testBit j then quadFactorM (a.ℓd i.val) (a.ℓm i.val) Pq (σ i) j else 1) *
          (if (t.2 i.val).2.2.2.1.testBit j then quadFactorY (a.ℓd i.val) (a.ℓy i.val) Pq (σ i) j else 1)‖ ≤
        (2 : ℝ) ^ (840 * r ^ 2 * M') := by
      intro t _
      rw [norm_prod]
      have heach : ∀ i : Active,
          ‖∏ j ∈ Finset.range M',
            (if (t.2 i.val).1.testBit j then quadFactorD (a.ℓd i.val) Pq (σ i) j else 1) *
            (if (t.2 i.val).2.1.testBit j then quadFactorH (a.ℓd i.val) Pq (σ i) j else 1) *
            (if (t.2 i.val).2.2.1.testBit j then quadFactorM (a.ℓd i.val) (a.ℓm i.val) Pq (σ i) j else 1) *
            (if (t.2 i.val).2.2.2.1.testBit j then quadFactorY (a.ℓd i.val) (a.ℓy i.val) Pq (σ i) j else 1)‖ ≤
          (2 : ℝ) ^ (840 * r * M') := by
        intro i
        rw [norm_prod]
        have hfac : ∀ j ∈ Finset.range M',
            ‖(if (t.2 i.val).1.testBit j then quadFactorD (a.ℓd i.val) Pq (σ i) j else 1) *
             (if (t.2 i.val).2.1.testBit j then quadFactorH (a.ℓd i.val) Pq (σ i) j else 1) *
             (if (t.2 i.val).2.2.1.testBit j then quadFactorM (a.ℓd i.val) (a.ℓm i.val) Pq (σ i) j else 1) *
             (if (t.2 i.val).2.2.2.1.testBit j then quadFactorY (a.ℓd i.val) (a.ℓy i.val) Pq (σ i) j else 1)‖ ≤
            max 1 ‖quadFactorD (a.ℓd i.val) Pq (σ i) j‖ *
            max 1 ‖quadFactorH (a.ℓd i.val) Pq (σ i) j‖ *
            max 1 ‖quadFactorM (a.ℓd i.val) (a.ℓm i.val) Pq (σ i) j‖ *
            max 1 ‖quadFactorY (a.ℓd i.val) (a.ℓy i.val) Pq (σ i) j‖ := by
          intro j _
          rw [norm_mul, norm_mul, norm_mul]
          have hite : ∀ (b : Bool) (z : ℂ), ‖if b then z else 1‖ ≤ max 1 ‖z‖ := fun b z => by cases b <;> simp
          exact mul_le_mul (mul_le_mul (mul_le_mul (hite _ _) (hite _ _) (norm_nonneg _) (by positivity))
            (hite _ _) (norm_nonneg _) (by positivity)) (hite _ _) (norm_nonneg _) (by positivity)
        refine le_trans (real_prod_le_prod (fun _ _ => norm_nonneg _) hfac) ?_
        refine le_trans (rotatedQuadrature_partial_prod_le hPq16 (σ i)) ?_
        have hexp_le : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
        calc Real.exp (42 * (Pq : ℝ)) = (Real.exp 1) ^ (420 * r * M') := by
              rw [← Real.exp_nat_mul]; congr 1; dsimp only [Pq, coupledPquad]; push_cast; ring
          _ ≤ (4 : ℝ) ^ (420 * r * M') := pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) hexp_le _
          _ = (2 : ℝ) ^ (840 * r * M') := by
              rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]; congr 1; ring
      calc ∏ i : Active, _ ≤ ∏ _i : Active, (2 : ℝ) ^ (840 * r * M') :=
            real_prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => heach i
        _ = ((2 : ℝ) ^ (840 * r * M')) ^ k := by simp [hCardAct]
        _ ≤ ((2 : ℝ) ^ (840 * r * M')) ^ r := pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hk_le
        _ = (2 : ℝ) ^ (840 * r ^ 2 * M') := by rw [← pow_mul]; congr 1; ring
    calc ‖T_ex‖ ≤ ∑ t ∈ coupledBoxWitnesses a, _ := norm_sum_le _ _
      _ ≤ ∑ _t ∈ coupledBoxWitnesses a, (2 : ℝ) ^ (840 * r ^ 2 * M') := Finset.sum_le_sum hterm
      _ = ((coupledBoxWitnesses a).card : ℝ) * (2 : ℝ) ^ (840 * r ^ 2 * M') := by simp
      _ ≤ (2 : ℝ) ^ (3 * r * M') * (2 : ℝ) ^ (840 * r ^ 2 * M') := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (2 : ℝ) ^ ((840 * r + 3) * r * M') := by rw [← pow_add]; congr 1; ring
  -- 3d: Combine `L_hat * (T_hat - T_ex) + (L_hat - L_ex) * T_ex`.
  have hsplit : L_hat * T_hat - L_ex * T_ex = L_hat * (T_hat - T_ex) + (L_hat - L_ex) * T_ex := by ring
  rw [hsplit]
  have hA : ‖L_hat * (T_hat - T_ex)‖ ≤ (2 : ℝ) ^ (-(18 * (r : ℤ) * (M' : ℤ)) + (r : ℤ) + 1) := by
    rw [norm_mul]
    calc ‖L_hat‖ * ‖T_hat - T_ex‖
        ≤ (2 : ℝ) ^ (2 * r * M' + r) * (2 : ℝ) ^ (-(20 * (r : ℤ) * (M' : ℤ))) :=
          mul_le_mul hLhat_bd hMC_err (norm_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ (-(18 * (r : ℤ) * (M' : ℤ)) + (r : ℤ)) := by
          rw [← zpow_natCast (2 : ℝ), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; push_cast; ring
      _ ≤ (2 : ℝ) ^ (-(18 * (r : ℤ) * (M' : ℤ)) + (r : ℤ) + 1) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hB : ‖(L_hat - L_ex) * T_ex‖ ≤ (2 : ℝ) ^ (-(18 * (r : ℤ) * (M' : ℤ)) + (r : ℤ) + 1) := by
    rw [norm_mul]
    calc ‖L_hat - L_ex‖ * ‖T_ex‖
        ≤ (2 : ℝ) ^ (-((840 * (r : ℤ) + 26) * (r : ℤ) * (M' : ℤ))) * (2 : ℝ) ^ ((840 * r + 3) * r * M') :=
          mul_le_mul hL_err hTex_bd (norm_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ (-(23 * (r : ℤ) * (M' : ℤ))) := by
          rw [← zpow_natCast (2 : ℝ), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; push_cast; ring
      _ ≤ (2 : ℝ) ^ (-(18 * (r : ℤ) * (M' : ℤ)) + (r : ℤ) + 1) :=
          zpow_le_zpow_right₀ (by norm_num) (by
            have hr1 : (1 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
            have hM1 : (1024 : ℤ) ≤ (M' : ℤ) := by exact_mod_cast hM'1024
            nlinarith only [hr1, hM1])
  have h2pow : (2 : ℝ) ^ (-(18 * (r : ℤ) * (M' : ℤ)) + (r : ℤ) + 1) +
      (2 : ℝ) ^ (-(18 * (r : ℤ) * (M' : ℤ)) + (r : ℤ) + 1) =
      (2 : ℝ) ^ (-(18 * (r : ℤ) * (M' : ℤ)) + (r : ℤ) + 2) := by
    calc _ = (2 : ℝ) ^ (-(18 * (r : ℤ) * (M' : ℤ)) + (r : ℤ) + 1) * 2 := by ring
      _ = (2 : ℝ) ^ ((-(18 * (r : ℤ) * (M' : ℤ)) + (r : ℤ) + 1) + 1) :=
          (zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0) _).symm
      _ = _ := by congr 1; omega
  have htri := norm_add_le (L_hat * (T_hat - T_ex)) ((L_hat - L_ex) * T_ex)
  linarith only [htri, hA, hB, h2pow]

/-- **Per-box certified error bound**: for any dyadic box `a : CoupledBoxInstance r M₀` with
`M₀ ≥ max 1024 (16 * r)`, the accumulated integer `coupledBoxAccInt a` divided by
`2^(coupledShiftE r (maskCard a.mask) a.M')` approximates the real part of the exact box sum
to within `2^(-(6 * r * a.M') + 1)`. -/
theorem coupled_box_error_bound (hL : Model.UnconditionalLinnik5)
    (hTW : Model.TrefethenWeidemanInterface)
    {r M₀ : ℕ} (hr : 1 ≤ r) (hM₀ : 1024 ≤ M₀) (hrM₀ : 16 * r ≤ M₀)
    (a : CoupledBoxInstance r M₀) :
    let M' := a.M'
    let E_I := coupledShiftE r (maskCard a.mask) M'
    |(coupledBoxAccInt a : ℝ) / (2 : ℝ) ^ E_I -
      (∑ t ∈ coupledBoxWitnesses a,
        ∏ i : { i : Fin r // a.mask i = true },
          W_exact (t.2 i.val).1 (t.2 i.val).2.1 (t.2 i.val).2.2.1 (t.2 i.val).2.2.2.1).re| ≤
      (2 : ℝ) ^ (-(6 * (r : ℤ) * (M' : ℤ)) + 1) := by
  intro M' E_I
  have hM16 : 16 ≤ M₀ := by omega
  have hM'1024 : 1024 ≤ M' := le_trans hM₀ a.hM'
  have hrM' : 16 * r ≤ M' := le_trans hrM₀ a.hM'
  set k := maskCard a.mask
  have hk_le : k ≤ r := maskCard_le a.mask
  set Pq := coupledPquad r M'
  set P₀ := coupledP0 r k M'
  set P_fac := coupledPfac r M'
  have hPq16 : 16 ≤ Pq := by unfold Pq coupledPquad; nlinarith
  let Active := { i : Fin r // a.mask i = true }
  have hCardAct : Fintype.card Active = k := by
    dsimp only [Active, k, maskCard]; rw [Fintype.card_subtype]
  let eQ := coupledQuadEquiv a.mask a.ℓd Pq
  let L_ex : CoupledQuadTuple a.mask a.ℓd Pq → ℂ := fun σ =>
    ∏ i : Active, quadScalar (a.ℓd i.val) (a.ℓm i.val) (a.ℓy i.val) Pq (σ i)
  let L_hat : CoupledQuadTuple a.mask a.ℓd Pq → ℂ := fun σ =>
    ∏ i : Active, roundedWeightOfPair P_fac
      (quadScalarApprox (a.ℓd i.val) (a.ℓm i.val) (a.ℓy i.val) Pq (quadTupleToRaw (σ i)) P_fac)
  let T_hat : CoupledQuadTuple a.mask a.ℓd Pq → ℂ := fun σ =>
    let qIdx := eQ.symm σ
    let uvs := coupledQuadWeightsAux (List.ofFn a.mask) (List.ofFn a.ℓd) (List.ofFn a.ℓm) (List.ofFn a.ℓy) M' Pq P₀ qIdx.val r
    let Z₀ := matrixChainZ0 (coupledBoxCircuitDesc a) P₀ (coupledBoxDesignatedWires a) uvs
    let Z₁ := matrixChainZ1 (coupledBoxCircuitDesc a) P₀ (coupledBoxDesignatedWires a) uvs
    roundedWeightOfPair ((4 * k * M') * P₀) (Z₀, Z₁)
  let T_ex : CoupledQuadTuple a.mask a.ℓd Pq → ℂ := fun σ =>
    ∑ t ∈ coupledBoxWitnesses a,
      ∏ i : Active,
        ∏ j ∈ Finset.range M',
          (if (t.2 i.val).1.testBit j then quadFactorD (a.ℓd i.val) Pq (σ i) j else 1) *
          (if (t.2 i.val).2.1.testBit j then quadFactorH (a.ℓd i.val) Pq (σ i) j else 1) *
          (if (t.2 i.val).2.2.1.testBit j then quadFactorM (a.ℓd i.val) (a.ℓm i.val) Pq (σ i) j else 1) *
          (if (t.2 i.val).2.2.2.1.testBit j then quadFactorY (a.ℓd i.val) (a.ℓy i.val) Pq (σ i) j else 1)
  have hReEq : (coupledBoxAccInt a : ℝ) / (2 : ℝ) ^ E_I =
      (∑ σ : CoupledQuadTuple a.mask a.ℓd Pq, L_hat σ * T_hat σ).re := by
    unfold coupledBoxAccInt
    rw [Int.cast_sum, Finset.sum_div, Complex.re_sum]
    refine Finset.sum_bij (fun qIdx _ => eQ qIdx)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => eQ.injective h)
      (fun σ _ => ⟨eQ.symm σ, Finset.mem_univ _, eQ.apply_symm_apply σ⟩) (fun qIdx _ => ?_)
    have hsc := coupledQuadScalarAux_complex_eq a Pq P_fac qIdx
    have hmul := roundedWeightOfPair_gMul (k * P_fac) ((4 * k * M') * P₀)
      (coupledQuadScalarAux (List.ofFn a.mask) (List.ofFn a.ℓd) (List.ofFn a.ℓm) (List.ofFn a.ℓy) Pq P_fac qIdx.val r)
      (matrixChainZ0 (coupledBoxCircuitDesc a) P₀ (coupledBoxDesignatedWires a)
        (coupledQuadWeightsAux (List.ofFn a.mask) (List.ofFn a.ℓd) (List.ofFn a.ℓm) (List.ofFn a.ℓy) M' Pq P₀ qIdx.val r),
       matrixChainZ1 (coupledBoxCircuitDesc a) P₀ (coupledBoxDesignatedWires a)
        (coupledQuadWeightsAux (List.ofFn a.mask) (List.ofFn a.ℓd) (List.ofFn a.ℓm) (List.ofFn a.ℓy) M' Pq P₀ qIdx.val r))
    have hre := congrArg Complex.re hmul
    rw [roundedWeightOfPair_re] at hre
    dsimp only [coupledTermInt, L_hat, T_hat, E_I, coupledShiftE, gMul] at hre ⊢
    rw [eQ.symm_apply_apply]
    have hsc' : roundedWeightOfPair (k * P_fac)
        (coupledQuadScalarAux (List.ofFn a.mask) (List.ofFn a.ℓd) (List.ofFn a.ℓm) (List.ofFn a.ℓy) Pq P_fac qIdx.val r) =
        ∏ i : Active, roundedWeightOfPair P_fac
          (quadScalarApprox (a.ℓd i.val) (a.ℓm i.val) (a.ℓy i.val) Pq (quadTupleToRaw (eQ qIdx i)) P_fac) := hsc
    rw [← hsc']
    exact hre
  have hSwap : ∑ σ : CoupledQuadTuple a.mask a.ℓd Pq, L_ex σ * T_ex σ =
      ∑ t ∈ coupledBoxWitnesses a,
        ∏ i : Active,
          W_quad (a.ℓd i.val) (a.ℓm i.val) (a.ℓy i.val) M' Pq
            (t.2 i.val).1 (t.2 i.val).2.1 (t.2 i.val).2.2.1 (t.2 i.val).2.2.2.1 := by
    have h1 : ∀ σ : CoupledQuadTuple a.mask a.ℓd Pq,
        L_ex σ * T_ex σ = ∑ t ∈ coupledBoxWitnesses a,
          ∏ i : Active,
            quadScalar (a.ℓd i.val) (a.ℓm i.val) (a.ℓy i.val) Pq (σ i) *
            ∏ j ∈ Finset.range M',
              (if (t.2 i.val).1.testBit j then quadFactorD (a.ℓd i.val) Pq (σ i) j else 1) *
              (if (t.2 i.val).2.1.testBit j then quadFactorH (a.ℓd i.val) Pq (σ i) j else 1) *
              (if (t.2 i.val).2.2.1.testBit j then quadFactorM (a.ℓd i.val) (a.ℓm i.val) Pq (σ i) j else 1) *
              (if (t.2 i.val).2.2.2.1.testBit j then quadFactorY (a.ℓd i.val) (a.ℓy i.val) Pq (σ i) j else 1) := by
      intro σ
      dsimp only [L_ex, T_ex]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => (Finset.prod_mul_distrib).symm
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    exact (Fintype.prod_sum (fun (i : Active) (τ : QuadTuple (a.ℓd i.val) Pq) =>
      quadScalar (a.ℓd i.val) (a.ℓm i.val) (a.ℓy i.val) Pq τ *
      ∏ j ∈ Finset.range M',
        (if (t.2 i.val).1.testBit j then quadFactorD (a.ℓd i.val) Pq τ j else 1) *
        (if (t.2 i.val).2.1.testBit j then quadFactorH (a.ℓd i.val) Pq τ j else 1) *
        (if (t.2 i.val).2.2.1.testBit j then quadFactorM (a.ℓd i.val) (a.ℓm i.val) Pq τ j else 1) *
        (if (t.2 i.val).2.2.2.1.testBit j then quadFactorY (a.ℓd i.val) (a.ℓy i.val) Pq τ j else 1))).symm
  have hTermErr : ∀ σ : CoupledQuadTuple a.mask a.ℓd Pq,
      ‖L_hat σ * T_hat σ - L_ex σ * T_ex σ‖ ≤ (2 : ℝ) ^ (-(18 * (r : ℤ) * (M' : ℤ)) + (r : ℤ) + 2) :=
    fun σ => coupled_box_term_err hL hr hM₀ hrM₀ a σ
  -- Step 4: Sum `hTermErr` over `≤ 2^(3 * r * M')` quadrature tuples.
  have hCardQ : (Fintype.card (CoupledQuadTuple a.mask a.ℓd Pq) : ℝ) ≤ (2 : ℝ) ^ (3 * r * M') := by
    have heq : Fintype.card (CoupledQuadTuple a.mask a.ℓd Pq) = coupledQuadTotalCard a.mask a.ℓd Pq := by
      rw [← Fintype.card_fin (coupledQuadTotalCard a.mask a.ℓd Pq)]
      exact Fintype.card_congr eQ.symm
    rw [heq]
    exact_mod_cast coupledQuadTotalCard_le_two_pow hM'1024 hrM' a.mask a.ℓd a.hℓd_lt
  have hPart1 : ‖∑ σ : CoupledQuadTuple a.mask a.ℓd Pq, L_hat σ * T_hat σ -
      ∑ t ∈ coupledBoxWitnesses a, ∏ i : Active,
        W_quad (a.ℓd i.val) (a.ℓm i.val) (a.ℓy i.val) M' Pq
          (t.2 i.val).1 (t.2 i.val).2.1 (t.2 i.val).2.2.1 (t.2 i.val).2.2.2.1‖ ≤
      (2 : ℝ) ^ (-(6 * (r : ℤ) * (M' : ℤ))) := by
    rw [← hSwap, ← Finset.sum_sub_distrib]
    calc ‖∑ σ : CoupledQuadTuple a.mask a.ℓd Pq, (L_hat σ * T_hat σ - L_ex σ * T_ex σ)‖
        ≤ ∑ σ : CoupledQuadTuple a.mask a.ℓd Pq, ‖L_hat σ * T_hat σ - L_ex σ * T_ex σ‖ := norm_sum_le _ _
      _ ≤ ∑ _σ : CoupledQuadTuple a.mask a.ℓd Pq, (2 : ℝ) ^ (-(18 * (r : ℤ) * (M' : ℤ)) + (r : ℤ) + 2) :=
          Finset.sum_le_sum fun σ _ => hTermErr σ
      _ = (Fintype.card (CoupledQuadTuple a.mask a.ℓd Pq) : ℝ) *
            (2 : ℝ) ^ (-(18 * (r : ℤ) * (M' : ℤ)) + (r : ℤ) + 2) := by simp
      _ ≤ (2 : ℝ) ^ (3 * r * M') * (2 : ℝ) ^ (-(18 * (r : ℤ) * (M' : ℤ)) + (r : ℤ) + 2) :=
          mul_le_mul_of_nonneg_right hCardQ (by positivity)
      _ = (2 : ℝ) ^ (-(15 * (r : ℤ) * (M' : ℤ)) + (r : ℤ) + 2) := by
          rw [← zpow_natCast (2 : ℝ), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; push_cast; ring
      _ ≤ (2 : ℝ) ^ (-(6 * (r : ℤ) * (M' : ℤ))) :=
          zpow_le_zpow_right₀ (by norm_num) (by
            have hr1 : (1 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
            have hM1 : (1024 : ℤ) ≤ (M' : ℤ) := by exact_mod_cast hM'1024
            nlinarith only [hr1, hM1])
  -- Step 5: Sharp telescoping quadrature truncation error `hPart2 ≤ 2^(-(6 * r * M'))`.
  have hPart2 : ‖∑ t ∈ coupledBoxWitnesses a,
      ∏ i : Active, W_quad (a.ℓd i.val) (a.ℓm i.val) (a.ℓy i.val) M' Pq
        (t.2 i.val).1 (t.2 i.val).2.1 (t.2 i.val).2.2.1 (t.2 i.val).2.2.2.1 -
      ∑ t ∈ coupledBoxWitnesses a,
      ∏ i : Active, W_exact (t.2 i.val).1 (t.2 i.val).2.1 (t.2 i.val).2.2.1 (t.2 i.val).2.2.2.1‖ ≤
      (2 : ℝ) ^ (-(6 * (r : ℤ) * (M' : ℤ))) := by
    rw [← Finset.sum_sub_distrib]
    have hcard : ((coupledBoxWitnesses a).card : ℝ) ≤ (2 : ℝ) ^ (3 * r * M') := by
      have hbij := coupledBox_bijection_and_support_card hL hr hM16 a
      rw [← hbij.1]; exact_mod_cast hbij.2.2.1
    have hWitErr : ∀ t ∈ coupledBoxWitnesses a,
        ‖∏ i : Active, W_quad (a.ℓd i.val) (a.ℓm i.val) (a.ℓy i.val) M' Pq
            (t.2 i.val).1 (t.2 i.val).2.1 (t.2 i.val).2.2.1 (t.2 i.val).2.2.2.1 -
          ∏ i : Active, W_exact (t.2 i.val).1 (t.2 i.val).2.1 (t.2 i.val).2.2.1 (t.2 i.val).2.2.2.1‖ ≤
        (2 : ℝ) ^ (-(9 * (r : ℤ) * (M' : ℤ))) := by
      intro t ht
      have hW := (Finset.mem_filter.mp ht).2
      have hcoord : ∀ i : Active,
          ‖W_quad (a.ℓd i.val) (a.ℓm i.val) (a.ℓy i.val) M' Pq
              (t.2 i.val).1 (t.2 i.val).2.1 (t.2 i.val).2.2.1 (t.2 i.val).2.2.2.1‖ ≤ 2 ∧
          ‖W_exact (t.2 i.val).1 (t.2 i.val).2.1 (t.2 i.val).2.2.1 (t.2 i.val).2.2.2.1‖ ≤ 2 ∧
          ‖W_quad (a.ℓd i.val) (a.ℓm i.val) (a.ℓy i.val) M' Pq
              (t.2 i.val).1 (t.2 i.val).2.1 (t.2 i.val).2.2.1 (t.2 i.val).2.2.2.1 -
            W_exact (t.2 i.val).1 (t.2 i.val).2.1 (t.2 i.val).2.2.1 (t.2 i.val).2.2.2.1‖ ≤
            (2 : ℝ) ^ (-(Pq : ℤ)) := by
        intro i
        have hAi := (hW.2.2 i.val).2.2.2
        split_ifs at hAi with hcond
        · rcases hAi with ⟨hd2, _, hld1, hld2, hm2, _, hlm1, hlm2, hly1, hly2, hdm, hh1, hhd, _⟩
          have hEx1 : ‖W_exact (t.2 i.val).1 (t.2 i.val).2.1 (t.2 i.val).2.2.1 (t.2 i.val).2.2.2.1‖ ≤ 1 :=
            norm_W_exact_le_one hd2 hm2 hdm
          have hlmPq : a.ℓm i.val ≤ Pq :=
            le_trans (le_of_lt (a.hℓm_lt i.val)) (Nat.le_mul_of_pos_left M' (by omega : 0 < 10 * r))
          have herr := rotatedQuadrature_error hTW hPq16 (a.hℓd_lt i.val) (a.hℓm_lt i.val)
            hlmPq (a.hℓy i.val i.property) (a.hℓy_lt i.val)
            ⟨hld1, hld2, hh1, hhd, hlm1, hlm2, hly1, hly2⟩
          have h1le : (2 : ℝ) ^ (-(Pq : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
          have htri := norm_sub_norm_le
            (W_quad (a.ℓd i.val) (a.ℓm i.val) (a.ℓy i.val) M' Pq (t.2 i.val).1 (t.2 i.val).2.1 (t.2 i.val).2.2.1 (t.2 i.val).2.2.2.1)
            (W_exact (t.2 i.val).1 (t.2 i.val).2.1 (t.2 i.val).2.2.1 (t.2 i.val).2.2.2.1)
          exact ⟨by linarith only [htri, herr, hEx1, h1le], by linarith only [hEx1], herr⟩
        · exact absurd i.property hcond
      have htel := norm_finset_prod_sub_prod_le (Finset.univ : Finset Active)
        (fun i => W_quad (a.ℓd i.val) (a.ℓm i.val) (a.ℓy i.val) M' Pq
          (t.2 i.val).1 (t.2 i.val).2.1 (t.2 i.val).2.2.1 (t.2 i.val).2.2.2.1)
        (fun i => W_exact (t.2 i.val).1 (t.2 i.val).2.1 (t.2 i.val).2.2.1 (t.2 i.val).2.2.2.1)
        (C := 2) (ε := (2 : ℝ) ^ (-(Pq : ℤ))) (by norm_num) (by positivity)
        (fun i _ => (hcoord i).1) (fun i _ => (hcoord i).2.1) (fun i _ => (hcoord i).2.2)
      have hkle : ((Finset.univ : Finset Active).card : ℝ) ≤ (2 : ℝ) ^ r := by
        rw [Finset.card_univ, hCardAct]
        exact_mod_cast le_trans hk_le (le_of_lt Nat.lt_two_pow_self)
      have h2k : (2 : ℝ) ^ (Finset.univ : Finset Active).card ≤ (2 : ℝ) ^ r := by
        rw [Finset.card_univ, hCardAct]; exact pow_le_pow_right₀ (by norm_num) hk_le
      have hexp : ((r + r : ℕ) : ℤ) + -(Pq : ℤ) ≤ -(9 * (r : ℤ) * (M' : ℤ)) := by
        dsimp only [Pq, coupledPquad]; push_cast
        have hr1 : (1 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
        have hM1 : (1024 : ℤ) ≤ (M' : ℤ) := by exact_mod_cast hM'1024
        nlinarith only [hr1, hM1]
      calc _ ≤ ((Finset.univ : Finset Active).card : ℝ) * (2 : ℝ) ^ (Finset.univ : Finset Active).card *
              (2 : ℝ) ^ (-(Pq : ℤ)) := htel
        _ ≤ (2 : ℝ) ^ r * (2 : ℝ) ^ r * (2 : ℝ) ^ (-(Pq : ℤ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hkle h2k (by positivity) (by positivity)) (by positivity)
        _ = (2 : ℝ) ^ (((r + r : ℕ) : ℤ) + -(Pq : ℤ)) := by
            rw [← pow_add, ← zpow_natCast (2 : ℝ), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        _ ≤ (2 : ℝ) ^ (-(9 * (r : ℤ) * (M' : ℤ))) := zpow_le_zpow_right₀ (by norm_num) hexp
    calc ‖∑ t ∈ coupledBoxWitnesses a, _‖
        ≤ ∑ t ∈ coupledBoxWitnesses a, _ := norm_sum_le _ _
      _ ≤ ∑ _t ∈ coupledBoxWitnesses a, (2 : ℝ) ^ (-(9 * (r : ℤ) * (M' : ℤ))) := Finset.sum_le_sum hWitErr
      _ = ((coupledBoxWitnesses a).card : ℝ) * (2 : ℝ) ^ (-(9 * (r : ℤ) * (M' : ℤ))) := by simp
      _ ≤ (2 : ℝ) ^ (3 * r * M') * (2 : ℝ) ^ (-(9 * (r : ℤ) * (M' : ℤ))) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (2 : ℝ) ^ (-(6 * (r : ℤ) * (M' : ℤ))) := by
          rw [← zpow_natCast (2 : ℝ), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; push_cast; ring
  -- Step 6: Combine `hPart1` and `hPart2` and take real parts.
  have hCplx : ‖∑ σ : CoupledQuadTuple a.mask a.ℓd Pq, L_hat σ * T_hat σ -
      ∑ t ∈ coupledBoxWitnesses a,
        ∏ i : Active, W_exact (t.2 i.val).1 (t.2 i.val).2.1 (t.2 i.val).2.2.1 (t.2 i.val).2.2.2.1‖ ≤
      (2 : ℝ) ^ (-(6 * (r : ℤ) * (M' : ℤ)) + 1) := by
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (∑ σ : CoupledQuadTuple a.mask a.ℓd Pq, L_hat σ * T_hat σ)
      (∑ t ∈ coupledBoxWitnesses a, ∏ i : Active,
        W_quad (a.ℓd i.val) (a.ℓm i.val) (a.ℓy i.val) M' Pq
          (t.2 i.val).1 (t.2 i.val).2.1 (t.2 i.val).2.2.1 (t.2 i.val).2.2.2.1)
      (∑ t ∈ coupledBoxWitnesses a,
        ∏ i : Active, W_exact (t.2 i.val).1 (t.2 i.val).2.1 (t.2 i.val).2.2.1 (t.2 i.val).2.2.2.1)
    have h2pow : (2 : ℝ) ^ (-(6 * (r : ℤ) * (M' : ℤ))) + (2 : ℝ) ^ (-(6 * (r : ℤ) * (M' : ℤ))) =
        (2 : ℝ) ^ (-(6 * (r : ℤ) * (M' : ℤ)) + 1) := by
      calc _ = (2 : ℝ) ^ (-(6 * (r : ℤ) * (M' : ℤ))) * 2 := by ring
        _ = (2 : ℝ) ^ (-(6 * (r : ℤ) * (M' : ℤ)) + 1) := (zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0) _).symm
    linarith only [htri, hPart1, hPart2, h2pow]
  rw [hReEq, ← Complex.sub_re]
  exact le_trans (Complex.abs_re_le_norm _) hCplx

/-! ## Section 3: Master Exact Rounding Certificate (`coupled_round_eq_exact`) -/

/-- **Master Paper Lemma 11 Rounding Certificate**: for `M₀ ≥ max 1024 (16 * r)`, scaling
`coupledTotalAccInt M₀ _ p` by `(L_M x.M)^r`, rounding at common scale `E_* = coupledShiftEMax r M'`,
and adding `smallRootPeelAffine + (L_M x.M)^r * |coupledEmptySet|` recovers
`(L_M x.M)^r * PiAffine_rat x j` **exactly** as an integer. -/
theorem coupled_round_eq_exact (hL : Model.UnconditionalLinnik5)
    (hTW : Model.TrefethenWeidemanInterface)
    {r M₀ : ℕ} (hr : 1 ≤ r) (hM₀ : 1024 ≤ M₀) (hrM₀ : 16 * r ≤ M₀)
    (p : CoupledEvalInput r) :
    let x := p.val.1
    let j := p.val.2
    let M' := coupledM' M₀ x
    let L_r := (L_M x.M) ^ r
    let zTot : ℤ :=
      roundHalfUp (coupledTotalAccInt M₀ (by omega) p * (L_r : ℤ)) (coupledShiftEMax r M') +
      (smallRootPeelAffine r (L_M x.M) (encodeAffineSpec x) (List.ofFn j) : ℤ) +
      (L_r : ℤ) * ((coupledEmptySet x j).card : ℤ)
    (zTot : ℚ) / (L_r : ℚ) = PiAffine_rat x j := by
  intro x j M' L_r zTot
  have hM16 : 16 ≤ M₀ := by omega
  have hM'1024 : 1024 ≤ M' := by unfold M' coupledM'; omega
  have hrM' : 16 * r ≤ M' := by unfold M' coupledM'; omega
  have hMx_le : x.M ≤ M' := by unfold M' coupledM'; omega
  obtain ⟨zEx, hzEx⟩ := L_M_pow_mul_PiAffine_rat_isInt x j (fun i => (p.property i).1)
  have hLpos : 0 < L_r := Nat.pow_pos (L_M_pos x.M)
  have hLne : (L_r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hLr_le : (L_r : ℝ) ≤ (2 : ℝ) ^ (2 * r * M') := by
    have h1 : L_r ≤ 2 ^ (2 * r * M') := by
      calc (L_M x.M) ^ r ≤ (2 ^ (2 * x.M)) ^ r := Nat.pow_le_pow_left (L_M_le_two_pow_two_mul x.M) r
        _ = 2 ^ (2 * r * x.M) := by rw [← pow_mul]; congr 1; ring
        _ ≤ 2 ^ (2 * r * M') := Nat.pow_le_pow_right (by decide) (by nlinarith)
    exact_mod_cast h1
  set E_max := coupledShiftEMax r M'
  set S_ex : ℂ := ∑ mIdx : Fin (2 ^ r - 1),
    let mask := maskOfNat r (mIdx.val + 1)
    let hMask : ∃ i, mask i = true := maskOfNat_nonempty (by omega)
      (by have := mIdx.isLt; have : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide); omega)
    ∑ bIdx : Fin (coupledBoxTotalCount mask M'),
      ∑ t ∈ coupledBoxWitnesses (coupledBoxOfFlatIdx M₀ hM16 p mask hMask bIdx.val),
        ∏ i : { i : Fin r // mask i = true },
          W_exact (t.2 i.val).1 (t.2 i.val).2.1 (t.2 i.val).2.2.1 (t.2 i.val).2.2.2.1
  -- Step 1: Total approximation error `|coupledTotalAccInt / 2^E_max - Re(S_ex)| ≤ 2^(-(2*r*M' + 3))`.
  have hTotErr : |(coupledTotalAccInt M₀ hM16 p : ℝ) / (2 : ℝ) ^ E_max - S_ex.re| ≤
      (2 : ℝ) ^ (-((2 * r * M' + 3 : ℕ) : ℤ)) := by
    have hsplit : (coupledTotalAccInt M₀ hM16 p : ℝ) / (2 : ℝ) ^ E_max - S_ex.re =
        ∑ mIdx : Fin (2 ^ r - 1),
          let mask := maskOfNat r (mIdx.val + 1)
          let hMask : ∃ i, mask i = true := maskOfNat_nonempty (by omega)
            (by have := mIdx.isLt; have : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide); omega)
          let E_I := coupledShiftE r (maskCard mask) M'
          ((coupledSubsetAccInt M₀ hM16 p mask hMask : ℝ) / (2 : ℝ) ^ E_I -
            (∑ bIdx : Fin (coupledBoxTotalCount mask M'),
              ∑ t ∈ coupledBoxWitnesses (coupledBoxOfFlatIdx M₀ hM16 p mask hMask bIdx.val),
                ∏ i : { i : Fin r // mask i = true },
                  W_exact (t.2 i.val).1 (t.2 i.val).2.1 (t.2 i.val).2.2.1 (t.2 i.val).2.2.2.1).re) := by
      unfold coupledTotalAccInt S_ex
      rw [Int.cast_sum, Finset.sum_div, Complex.re_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun mIdx _ => ?_
      dsimp only
      set mask := maskOfNat r (mIdx.val + 1)
      set E_I := coupledShiftE r (maskCard mask) M'
      have hEle : E_I ≤ E_max := coupledShiftE_le_max (maskCard_le mask)
      have hpow : (2 : ℝ) ^ E_max = (2 : ℝ) ^ E_I * (2 : ℝ) ^ (E_max - E_I) := by
        rw [← pow_add, Nat.add_sub_of_le hEle]
      have hpos : (2 : ℝ) ^ (E_max - E_I) ≠ 0 := by positivity
      congr 1
      rw [Int.cast_mul, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, hpow,
          mul_div_mul_right _ _ hpos]
    rw [hsplit]
    have hSubErr : ∀ mIdx : Fin (2 ^ r - 1),
        let mask := maskOfNat r (mIdx.val + 1)
        let hMask : ∃ i, mask i = true := maskOfNat_nonempty (by omega)
          (by have := mIdx.isLt; have : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide); omega)
        let E_I := coupledShiftE r (maskCard mask) M'
        |(coupledSubsetAccInt M₀ hM16 p mask hMask : ℝ) / (2 : ℝ) ^ E_I -
          (∑ bIdx : Fin (coupledBoxTotalCount mask M'),
            ∑ t ∈ coupledBoxWitnesses (coupledBoxOfFlatIdx M₀ hM16 p mask hMask bIdx.val),
              ∏ i : { i : Fin r // mask i = true },
                W_exact (t.2 i.val).1 (t.2 i.val).2.1 (t.2 i.val).2.2.1 (t.2 i.val).2.2.2.1).re| ≤
          (2 : ℝ) ^ (-(3 * (r : ℤ) * (M' : ℤ)) + 1) := by
      intro mIdx
      dsimp only
      set mask := maskOfNat r (mIdx.val + 1)
      set hMask : ∃ i, mask i = true := maskOfNat_nonempty (by omega)
        (by have := mIdx.isLt; have : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide); omega)
      set E_I := coupledShiftE r (maskCard mask) M'
      have hBsplit : (coupledSubsetAccInt M₀ hM16 p mask hMask : ℝ) / (2 : ℝ) ^ E_I -
          (∑ bIdx : Fin (coupledBoxTotalCount mask M'),
            ∑ t ∈ coupledBoxWitnesses (coupledBoxOfFlatIdx M₀ hM16 p mask hMask bIdx.val),
              ∏ i : { i : Fin r // mask i = true },
                W_exact (t.2 i.val).1 (t.2 i.val).2.1 (t.2 i.val).2.2.1 (t.2 i.val).2.2.2.1).re =
          ∑ bIdx : Fin (coupledBoxTotalCount mask M'),
            ((coupledBoxAccInt (coupledBoxOfFlatIdx M₀ hM16 p mask hMask bIdx.val) : ℝ) / (2 : ℝ) ^ E_I -
              (∑ t ∈ coupledBoxWitnesses (coupledBoxOfFlatIdx M₀ hM16 p mask hMask bIdx.val),
                ∏ i : { i : Fin r // mask i = true },
                  W_exact (t.2 i.val).1 (t.2 i.val).2.1 (t.2 i.val).2.2.1 (t.2 i.val).2.2.2.1).re) := by
        unfold coupledSubsetAccInt
        rw [Int.cast_sum, Finset.sum_div, Complex.re_sum, ← Finset.sum_sub_distrib]
      rw [hBsplit]
      have hBoxCard : (coupledBoxTotalCount mask M' : ℝ) ≤ (2 : ℝ) ^ (3 * r * M') := by
        have hMlt : M' < 2 ^ M' := Nat.lt_two_pow_self
        have h1 : boxTotalCount M' ≤ 2 ^ (3 * M') := by
          unfold boxTotalCount
          calc (M' - 1) * ((M' - 1) * (M' - 2)) ≤ M' * (M' * M') :=
                Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
            _ ≤ 2 ^ M' * (2 ^ M' * 2 ^ M') :=
                Nat.mul_le_mul (le_of_lt hMlt) (Nat.mul_le_mul (le_of_lt hMlt) (le_of_lt hMlt))
            _ = 2 ^ (3 * M') := by rw [← pow_add, ← pow_add]; congr 1; omega
        have hnat : coupledBoxTotalCount mask M' ≤ 2 ^ (3 * r * M') := by
          unfold coupledBoxTotalCount
          calc (boxTotalCount M') ^ (maskCard mask) ≤ (2 ^ (3 * M')) ^ (maskCard mask) :=
                Nat.pow_le_pow_left h1 _
            _ ≤ (2 ^ (3 * M')) ^ r := Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by decide)) (maskCard_le mask)
            _ = 2 ^ (3 * r * M') := by rw [← pow_mul]; congr 1; ring
        exact_mod_cast hnat
      calc |∑ bIdx : Fin (coupledBoxTotalCount mask M'), _|
          ≤ ∑ bIdx : Fin (coupledBoxTotalCount mask M'), _ := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _bIdx : Fin (coupledBoxTotalCount mask M'), (2 : ℝ) ^ (-(6 * (r : ℤ) * (M' : ℤ)) + 1) :=
            Finset.sum_le_sum fun bIdx _ =>
              coupled_box_error_bound hL hTW hr hM₀ hrM₀ (coupledBoxOfFlatIdx M₀ hM16 p mask hMask bIdx.val)
        _ = (coupledBoxTotalCount mask M' : ℝ) * (2 : ℝ) ^ (-(6 * (r : ℤ) * (M' : ℤ)) + 1) := by simp
        _ ≤ (2 : ℝ) ^ (3 * r * M') * (2 : ℝ) ^ (-(6 * (r : ℤ) * (M' : ℤ)) + 1) :=
            mul_le_mul_of_nonneg_right hBoxCard (by positivity)
        _ = (2 : ℝ) ^ (-(3 * (r : ℤ) * (M' : ℤ)) + 1) := by
            rw [← zpow_natCast (2 : ℝ), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; push_cast; ring
    have hMCard : ((2 ^ r - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ r := by
      exact_mod_cast Nat.sub_le (2 ^ r) 1
    calc |∑ mIdx : Fin (2 ^ r - 1), _|
        ≤ ∑ mIdx : Fin (2 ^ r - 1), _ := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _mIdx : Fin (2 ^ r - 1), (2 : ℝ) ^ (-(3 * (r : ℤ) * (M' : ℤ)) + 1) :=
          Finset.sum_le_sum fun mIdx _ => hSubErr mIdx
      _ = ((2 ^ r - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(3 * (r : ℤ) * (M' : ℤ)) + 1) := by simp
      _ ≤ (2 : ℝ) ^ r * (2 : ℝ) ^ (-(3 * (r : ℤ) * (M' : ℤ)) + 1) :=
          mul_le_mul_of_nonneg_right hMCard (by positivity)
      _ = (2 : ℝ) ^ (-(3 * (r : ℤ) * (M' : ℤ)) + (r : ℤ) + 1) := by
          rw [← zpow_natCast (2 : ℝ), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
      _ ≤ (2 : ℝ) ^ (-((2 * r * M' + 3 : ℕ) : ℤ)) :=
          zpow_le_zpow_right₀ (by norm_num) (by
            have hr1 : (1 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
            have hM1 : (1024 : ℤ) ≤ (M' : ℤ) := by exact_mod_cast hM'1024
            have hrm : 16 * (r : ℤ) ≤ (M' : ℤ) := by exact_mod_cast hrM'
            have hnat : ((2 * r * M' + 3 : ℕ) : ℤ) = 2 * (r : ℤ) * (M' : ℤ) + 3 := by push_cast; ring
            rw [hnat]; nlinarith only [hr1, hM1, hrm])
  -- Step 2: Exact integer identity `L_r * Re(S_ex) = zSig`.
  set zSig : ℤ := zEx - (smallRootPeelAffine r (L_M x.M) (encodeAffineSpec x) (List.ofFn j) : ℤ) -
    (L_r : ℤ) * ((coupledEmptySet x j).card : ℤ)
  have hSigRe : (L_r : ℝ) * S_ex.re = (zSig : ℝ) := by
    have hDec : (PiAffine_rat x j : ℝ) =
        (PiAffine_S0_rat x j : ℝ) + ((coupledEmptySet x j).card : ℝ) + S_ex.re := by
      have h0 := congrArg Complex.re (coupled_complex_eq_small_add_empty_add_subsets hr M₀ hM16 p)
      simpa only [Complex.ratCast_re, Complex.add_re, Complex.natCast_re] using h0
    have hzR : (L_r : ℝ) * (PiAffine_rat x j : ℝ) = (zEx : ℝ) := by
      have := congrArg (Rat.cast (K := ℝ)) hzEx
      simpa only [L_r, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_intCast, Nat.cast_pow] using this
    have hPeelR : (smallRootPeelAffine r (L_M x.M) (encodeAffineSpec x) (List.ofFn j) : ℝ) =
        (L_r : ℝ) * (PiAffine_S0_rat x j : ℝ) := by
      have := congrArg (Rat.cast (K := ℝ)) (smallRootPeelAffine_cast_rat hr x j (fun i => (p.property i).1))
      simpa only [L_r, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Nat.cast_pow] using this
    rw [hDec] at hzR
    dsimp only [zSig]; push_cast at hzR ⊢; linarith
  -- Step 3: `roundHalfUp (coupledTotalAccInt * L_r) E_max = zSig`, hence `zTot = zEx`.
  have hScaledErr : |((coupledTotalAccInt M₀ hM16 p * (L_r : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ E_max - (zSig : ℝ)| ≤ 1 / 8 := by
    rw [← hSigRe, Int.cast_mul, Int.cast_natCast, mul_div_right_comm, mul_comm _ (L_r : ℝ), ← mul_sub,
      abs_mul, abs_of_pos (by exact_mod_cast hLpos : (0 : ℝ) < (L_r : ℝ))]
    calc (L_r : ℝ) * |(coupledTotalAccInt M₀ hM16 p : ℝ) / (2 : ℝ) ^ E_max - S_ex.re|
        ≤ (2 : ℝ) ^ (2 * r * M') * (2 : ℝ) ^ (-((2 * r * M' + 3 : ℕ) : ℤ)) :=
          mul_le_mul hLr_le hTotErr (abs_nonneg _) (by positivity)
      _ = 1 / 8 := by
          rw [← zpow_natCast (2 : ℝ), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          have : ((2 * r * M' : ℕ) : ℤ) + -((2 * r * M' + 3 : ℕ) : ℤ) = (-3 : ℤ) := by push_cast; ring
          rw [this]; norm_num
  have hRoundEq : roundHalfUp (coupledTotalAccInt M₀ hM16 p * (L_r : ℤ)) E_max = zSig := by
    have hrh := roundHalfUp_abs_sub_le (coupledTotalAccInt M₀ hM16 p * (L_r : ℤ)) E_max
    have hlt1 : |(roundHalfUp (coupledTotalAccInt M₀ hM16 p * (L_r : ℤ)) E_max : ℝ) - (zSig : ℝ)| < 1 := by
      have htri := abs_sub_le (roundHalfUp (coupledTotalAccInt M₀ hM16 p * (L_r : ℤ)) E_max : ℝ)
        (((coupledTotalAccInt M₀ hM16 p * (L_r : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ E_max) (zSig : ℝ)
      linarith only [htri, hrh, hScaledErr]
    have hcast : ((roundHalfUp (coupledTotalAccInt M₀ hM16 p * (L_r : ℤ)) E_max - zSig : ℤ) : ℝ) =
        (roundHalfUp (coupledTotalAccInt M₀ hM16 p * (L_r : ℤ)) E_max : ℝ) - (zSig : ℝ) := by push_cast; rfl
    rw [← hcast, ← Int.cast_abs] at hlt1
    have habs0 : |roundHalfUp (coupledTotalAccInt M₀ hM16 p * (L_r : ℤ)) E_max - zSig| < 1 := by exact_mod_cast hlt1
    rw [abs_lt] at habs0
    omega
  have hzTot_eq : zTot = zEx := by
    dsimp only [zTot]; rw [hRoundEq]; dsimp only [zSig]; ring
  have hzEx' : (L_r : ℚ) * PiAffine_rat x j = (zEx : ℚ) := by
    simpa only [L_r, Nat.cast_pow] using hzEx
  rw [hzTot_eq, ← hzEx', mul_div_cancel_left₀ _ hLne]

end PrimeDirichletTM2.TM2.AffineCounting
