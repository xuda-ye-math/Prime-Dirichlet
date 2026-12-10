import PrimeDirichletTM2.AffineCounting.MobInvStepTM2

/-!
# Outer `FinTM2` Coordinatewise Möbius Inversion for Theorem 3 (`MobiusInversionTM2`)

Builds the full `M^r` coordinatewise Möbius inversion `FinTM2` machine over common denominator
`L_M^(2 * r)` in a signed integer accumulator (`SignedIntArith`), given any Lemma 11 oracle
`ora : CoupledEvalOracleTM2 r hr`.

Main exported results:
- `tmPiAffineOfCoupledEval`: deterministic `FinTM2` (`TM2Spec`) computing `piAffine x` from
  `encodeAffineSpec x` in sharp bit time `2^(O_r(M / √(log M)))` and working space `poly(M)`.
- `theorem3_piAffine_of_coupledEval`: strict-IO conjunct 1 of `Model.Theorem3_AffineCounting`.
- `theorem3_body_of_coupledEval`: BOTH strict-IO conjuncts (`M₁` for `piAffine` and `M₂` for
  `PiAffine_rat x (fun _ => 1)`) from `ora : CoupledEvalOracleTM2 r hr`.
- `theorem3_of_coupledEval`: direct implication to `Model.Theorem3_AffineCounting r hr`.
-/

open Turing Computability StateTransition BigOperators Finset
open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory PrimeDirichletTM2.QuadratureMath
open PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines
open PrimeDirichletTM2.TM2.BTNEngine PrimeDirichletTM2.TM2.ArithSubroutines

namespace PrimeDirichletTM2.TM2.AffineCounting

set_option Elab.async false

/-! ## Section 1: Loop Driver `tmMobInvLoop` -/

private noncomputable def mobStepAt {r : ℕ} {hr : 1 ≤ r} (ora : CoupledEvalOracleTM2 r hr) : ℕ :=
  Classical.choose (tmMobInvStep_cost ora)
private noncomputable def mobStepDt {r : ℕ} {hr : 1 ≤ r} (ora : CoupledEvalOracleTM2 r hr) : ℕ :=
  Classical.choose (Classical.choose_spec (tmMobInvStep_cost ora))
private noncomputable def mobStepAs {r : ℕ} {hr : 1 ≤ r} (ora : CoupledEvalOracleTM2 r hr) : ℕ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (tmMobInvStep_cost ora)))
private noncomputable def mobStepDs {r : ℕ} {hr : 1 ≤ r} (ora : CoupledEvalOracleTM2 r hr) : ℕ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (tmMobInvStep_cost ora))))

private lemma tmMobInvStep_spec {r : ℕ} {hr : 1 ≤ r} (ora : CoupledEvalOracleTM2 r hr) (s : MobInvState r) :
    ((tmMobInvStep ora).timeOf s : ℝ) ≤ (mobStepAt ora : ℝ) * (mobW s : ℝ) ^ mobStepDt ora *
      (2 : ℝ) ^ (ora.c_t * (s.val.1.M : ℝ) / Real.sqrt (Real.log (s.val.1.M : ℝ))) ∧
    (tmMobInvStep ora).spaceOf s ≤ mobStepAs ora * (mobW s) ^ mobStepDs ora :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (tmMobInvStep_cost ora)))) s

private def mobLoopW0 {r : ℕ} (s0 : MobInvState r) : ℕ :=
  (6 * r + 10) * mobW s0

private noncomputable def mobLoopStepT {r : ℕ} {hr : 1 ≤ r} (ora : CoupledEvalOracleTM2 r hr) (s0 : MobInvState r) : ℕ :=
  let W0 := mobLoopW0 s0
  let M := s0.val.1.M
  6 * (W0 ^ mobStepDt ora * expBudget ora.c_t (mobStepAt ora) 0 M) + 600 * (r + 1) * W0 + 40

private noncomputable def mobLoopStepS {r : ℕ} {hr : 1 ≤ r} (ora : CoupledEvalOracleTM2 r hr) (s0 : MobInvState r) : ℕ :=
  let W0 := mobLoopW0 s0
  mobStepAs ora * W0 ^ mobStepDs ora + 300 * (r + 1) * W0 + 40

private lemma mobInvStepOut_length_le {r : ℕ} (hr : 1 ≤ r) (s0 s : MobInvState r)
    (hx : s.val.1 = s0.val.1) (hWs : mobW s ≤ mobLoopW0 s0) :
    (match mobInvStepFn r s with
      | .inl x' => (mobInvStateEnc x').length
      | .inr b => (mobInvOutEnc b).length) ≤ (80 * r + 80) * mobLoopW0 s0 := by
  set M := s0.val.1.M
  set W0 := mobLoopW0 s0
  have hM3 : 3 ≤ M := s0.val.1.hM_ge
  have hM_s : s.val.1.M = M := congrArg AffineSpec.M hx
  have hMr_s : s.val.2.2.2.1 = M ^ r := s.property.2.2.2.trans (by rw [hM_s])
  have hLr_s : s.val.2.1.2.2 = (L_M M) ^ r := s.property.2.2.1.trans (by rw [hM_s])
  have hMW0 : M ≤ W0 := by
    have : M ≤ mobW s0 := by unfold mobW; omega
    dsimp only [W0, mobLoopW0]; nlinarith only [this]
  have hLrL : (natEnc s.val.2.1.2.2).length ≤ 2 * r * M + 1 := by
    rw [hLr_s]; refine natEnc_length_le_of_le_two_pow ?_
    calc (L_M M) ^ r ≤ (2 ^ (2 * M)) ^ r := Nat.pow_le_pow_left (L_M_le_two_pow_two_mul M) r
      _ = 2 ^ (2 * r * M) := by rw [← pow_mul]; congr 1; ring
  unfold mobInvStepFn; dsimp only; split_ifs
  · have hAccS : (intBitEnc s.val.2.2.2.2).length ≤ W0 := by
      have : (intBitEnc s.val.2.2.2.2).length ≤ mobW s := by unfold mobW; omega
      omega
    simp only [mobInvOutEnc, pairBitEnc_length]; nlinarith only [hLrL, hAccS, hMW0, hM3]
  · have hXL : (encodeAffineSpec s.val.1).length ≤ (4 * r + 4) * M := by
      have h := encodeAffineSpec_length s.val.1; rw [hM_s] at h; nlinarith only [h, hM3]
    have hML : (natEnc s.val.2.1.1).length ≤ M := by rw [s.property.1, hM_s]; exact natEnc_length_le_self M
    have hLL : (natEnc s.val.2.1.2.1).length ≤ 2 * M + 1 := by
      rw [s.property.2.1, hM_s]; exact natEnc_length_le_of_le_two_pow (L_M_le_two_pow_two_mul M)
    have hMrL : (natEnc s.val.2.2.2.1).length ≤ r * M + 1 := by
      rw [hMr_s]; refine natEnc_length_le_of_le_two_pow ?_
      calc M ^ r ≤ (2 ^ M) ^ r := Nat.pow_le_pow_left (le_of_lt Nat.lt_two_pow_self) r
        _ = 2 ^ (r * M) := by rw [← pow_mul]; congr 1; ring
    have hIdx1 : (natEnc (s.val.2.2.1 + 1)).length ≤ W0 + 1 := by
      have h1 := BTNEngine.natEnc_length_succ_le s.val.2.2.1
      have h2 : (natEnc s.val.2.2.1).length ≤ mobW s := by unfold mobW; omega
      omega
    have hAcc1 : (intBitEnc (s.val.2.2.2.2 + mobInvTermRaw r s.val.1 s.val.2.2.1)).length ≤ W0 + (4 * r + 1) * M + 3 := by
      rw [intBitEnc_length]
      have h1 := natEnc_length_mono (Int.natAbs_add_le s.val.2.2.2.2 (mobInvTermRaw r s.val.1 s.val.2.2.1))
      have h2 := natEnc_length_add_le s.val.2.2.2.2.natAbs (mobInvTermRaw r s.val.1 s.val.2.2.1).natAbs
      have h3 : (natEnc (mobInvTermRaw r s.val.1 s.val.2.2.1).natAbs).length ≤ (4 * r + 1) * M + 1 := by
        have := natEnc_length_le_of_le_two_pow (mobInvTermRaw_natAbs_le hr s.val.1 s.val.2.2.1)
        rwa [hM_s] at this
      have h4 : (natEnc s.val.2.2.2.2.natAbs).length ≤ W0 := by
        have h5 := intBitEnc_length s.val.2.2.2.2
        have h6 : (intBitEnc s.val.2.2.2.2).length ≤ mobW s := by unfold mobW; omega
        omega
      omega
    simp only [mobInvStateEnc, mobInvAuxEnc, pairBitEnc_length]
    nlinarith only [hXL, hML, hLL, hLrL, hMrL, hIdx1, hAcc1, hMW0, hM3]

/-- Full `M^r`-iteration coordinatewise Möbius inversion loop starting from any `MobInvState r`. -/
private noncomputable def tmMobInvLoop {r : ℕ} {hr : 1 ≤ r} (ora : CoupledEvalOracleTM2 r hr) :
    TM2Spec (mobInvStateEnc (r := r)) mobInvOutEnc (mobInvFinal r) :=
  tmLoopBounded (mobInvFinal r) (tmMobInvStep ora)
    (fun s0 => (s0.val.1.M ^ r - s0.val.2.2.1 + 1) * mobLoopStepT ora s0)
    (mobLoopStepS ora)
    (fun s0 => by
      set M := s0.val.1.M
      set W0 := mobLoopW0 s0
      have hM3 : 3 ≤ M := s0.val.1.hM_ge
      refine loopTrace_of_measure_le
        (fun s : MobInvState r =>
          mobInvFinal r s = mobInvFinal r s0 ∧
          s.val.1 = s0.val.1 ∧
          s0.val.2.2.1 ≤ s.val.2.2.1 ∧
          s.val.2.2.1 ≤ max s0.val.2.2.1 (M ^ r) ∧
          s.val.2.2.2.2.natAbs ≤ s0.val.2.2.2.2.natAbs + (s.val.2.2.1 - s0.val.2.2.1) * 2 ^ ((4 * r + 1) * M))
        (fun s => M ^ r - s.val.2.2.1) (mobInvFinal r)
        (M ^ r - s0.val.2.2.1 + 1) (mobLoopStepT ora s0) (mobLoopStepS ora s0)
        (fun s ⟨hfin, hx, hidx_ge, hidx_le, hacc_le⟩ => by
          have hM_s : s.val.1.M = M := congrArg AffineSpec.M hx
          have hMr_s : s.val.2.2.2.1 = M ^ r := s.property.2.2.2.trans (by rw [hM_s])
          have hLr_s : s.val.2.1.2.2 = (L_M M) ^ r := s.property.2.2.1.trans (by rw [hM_s])
          have hMr_2 : M ^ r ≤ 2 ^ (r * M) := by
            calc M ^ r ≤ (2 ^ M) ^ r := Nat.pow_le_pow_left (le_of_lt Nat.lt_two_pow_self) r
              _ = 2 ^ (r * M) := by rw [← pow_mul]; congr 1; ring
          have hIdx_L : (natEnc s.val.2.2.1).length ≤ (natEnc s0.val.2.2.1).length + r * M + 2 := by
            have h1 : s.val.2.2.1 ≤ s0.val.2.2.1 + M ^ r := by omega
            have h2 := le_trans (natEnc_length_mono h1) (natEnc_length_add_le s0.val.2.2.1 (M ^ r))
            have h3 := natEnc_length_le_of_le_two_pow hMr_2
            omega
          have hAcc_L : (intBitEnc s.val.2.2.2.2).length ≤ (intBitEnc s0.val.2.2.2.2).length + (5 * r + 1) * M + 3 := by
            have hdiff : s.val.2.2.1 - s0.val.2.2.1 ≤ M ^ r := by omega
            have hprod : (s.val.2.2.1 - s0.val.2.2.1) * 2 ^ ((4 * r + 1) * M) ≤ 2 ^ ((5 * r + 1) * M) := by
              calc _ ≤ 2 ^ (r * M) * 2 ^ ((4 * r + 1) * M) := Nat.mul_le_mul_right _ (le_trans hdiff hMr_2)
                _ = 2 ^ ((5 * r + 1) * M) := by rw [← pow_add]; congr 1; ring
            have h1 : s.val.2.2.2.2.natAbs ≤ s0.val.2.2.2.2.natAbs + 2 ^ ((5 * r + 1) * M) :=
              le_trans hacc_le (Nat.add_le_add_left hprod _)
            have h2 := le_trans (natEnc_length_mono h1) (natEnc_length_add_le _ _)
            have h3 := natEnc_length_le_of_le_two_pow (le_refl (2 ^ ((5 * r + 1) * M)))
            rw [intBitEnc_length, intBitEnc_length]; omega
          have hWs_le : mobW s ≤ W0 := by
            unfold mobW; rw [hM_s]
            have hW0def : W0 = (6 * r + 10) * (M + (natEnc s0.val.2.2.1).length + (intBitEnc s0.val.2.2.2.2).length) := rfl
            nlinarith only [hIdx_L, hAcc_L, hW0def, hM3]
          have hStL : (mobInvStateEnc s).length ≤ (40 * r + 40) * W0 :=
            le_trans (mobInvStateEnc_length_le s) (Nat.mul_le_mul_left _ hWs_le)
          have hOutDirect := mobInvStepOut_length_le hr s0 s hx hWs_le
          have hStep := tmMobInvStep_spec ora s
          rw [hM_s] at hStep
          have hStepT_le : (tmMobInvStep ora).timeOf s ≤ W0 ^ mobStepDt ora * expBudget ora.c_t (mobStepAt ora) 0 M := by
            have h1 : ((tmMobInvStep ora).timeOf s : ℝ) ≤
                ((W0 ^ mobStepDt ora * expBudget ora.c_t (mobStepAt ora) 0 M : ℕ) : ℝ) := by
              have hWpow : (mobW s : ℝ) ^ mobStepDt ora ≤ (W0 : ℝ) ^ mobStepDt ora :=
                pow_le_pow_left₀ (by positivity) (by exact_mod_cast hWs_le) _
              have hEB : (mobStepAt ora : ℝ) * (2 : ℝ) ^ (ora.c_t * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))) ≤
                  (expBudget ora.c_t (mobStepAt ora) 0 M : ℝ) := by
                unfold expBudget
                simp only [pow_zero, mul_one]
                have hc := Nat.le_ceil ((mobStepAt ora : ℝ) *
                  (2 : ℝ) ^ (ora.c_t * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))))
                push_cast; linarith only [hc]
              push_cast
              calc ((tmMobInvStep ora).timeOf s : ℝ)
                  ≤ (mobStepAt ora : ℝ) * (mobW s : ℝ) ^ mobStepDt ora * (2 : ℝ) ^ (ora.c_t * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))) := hStep.1
                _ = (mobW s : ℝ) ^ mobStepDt ora * ((mobStepAt ora : ℝ) * (2 : ℝ) ^ (ora.c_t * (M : ℝ) / Real.sqrt (Real.log (M : ℝ)))) := by ring
                _ ≤ (W0 : ℝ) ^ mobStepDt ora * (expBudget ora.c_t (mobStepAt ora) 0 M : ℝ) :=
                    mul_le_mul hWpow hEB (by positivity) (by positivity)
            exact Nat.cast_le.mp h1
          have hStepS_le : (tmMobInvStep ora).spaceOf s ≤ mobStepAs ora * W0 ^ mobStepDs ora :=
            le_trans hStep.2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hWs_le _))
          have hOutDirect' : (match mobInvStepFn r s with
              | .inl x' => (mobInvStateEnc x').length
              | .inr b => (mobInvOutEnc b).length) ≤ (80 * r + 80) * W0 := hOutDirect
          have hTdef : mobLoopStepT ora s0 =
              6 * (W0 ^ mobStepDt ora * expBudget ora.c_t (mobStepAt ora) 0 M) + 600 * (r + 1) * W0 + 40 := rfl
          have hSdef : mobLoopStepS ora s0 = mobStepAs ora * W0 ^ mobStepDs ora + 300 * (r + 1) * W0 + 40 := rfl
          have hringT : 600 * (r + 1) * W0 = 4 * ((40 * r + 40) * W0) + 4 * ((80 * r + 80) * W0) + 120 * (r + 1) * W0 := by ring
          have hringS : 300 * (r + 1) * W0 = 2 * ((40 * r + 40) * W0) + 2 * ((80 * r + 80) * W0) + 60 * (r + 1) * W0 := by ring
          refine ⟨by cases hst : mobInvStepFn r s <;> rw [hst] at hOutDirect' <;> dsimp only at hOutDirect' ⊢ <;> omega,
            by cases hst : mobInvStepFn r s <;> rw [hst] at hOutDirect' <;> dsimp only at hOutDirect' ⊢ <;> omega, ?_⟩
          unfold mobInvStepFn; dsimp only
          by_cases hdone : s.val.2.2.2.1 ≤ s.val.2.2.1
          · simp only [hdone, ↓reduceIte]
            unfold mobInvFinal
            have hge : M ^ r ≤ s.val.2.2.1 := by rw [← hMr_s]; exact hdone
            simp only [hLr_s, hM_s, Finset.Ico_eq_empty_of_le hge, Finset.sum_empty, add_zero]
          · simp only [hdone, ↓reduceIte]
            have hlt : s.val.2.2.1 < M ^ r := by omega
            have hfin_next : mobInvFinal r ⟨(s.val.1, (s.val.2.1, (s.val.2.2.1 + 1, (s.val.2.2.2.1, s.val.2.2.2.2 + mobInvTermRaw r s.val.1 s.val.2.2.1)))), s.property⟩ =
                mobInvFinal r s := by
              unfold mobInvFinal; dsimp only; congr 1
              have hlt' : s.val.2.2.1 < s.val.1.M ^ r := by rw [hM_s]; exact hlt
              rw [Finset.sum_eq_sum_Ico_succ_bot hlt']; ring
            have hacc_next : (s.val.2.2.2.2 + mobInvTermRaw r s.val.1 s.val.2.2.1).natAbs ≤
                s0.val.2.2.2.2.natAbs + (s.val.2.2.1 + 1 - s0.val.2.2.1) * 2 ^ ((4 * r + 1) * M) := by
              have h1 := Int.natAbs_add_le s.val.2.2.2.2 (mobInvTermRaw r s.val.1 s.val.2.2.1)
              have h2 := mobInvTermRaw_natAbs_le hr s.val.1 s.val.2.2.1; rw [hM_s] at h2
              have hstep : (s.val.2.2.1 + 1 - s0.val.2.2.1) * 2 ^ ((4 * r + 1) * M) =
                  (s.val.2.2.1 - s0.val.2.2.1) * 2 ^ ((4 * r + 1) * M) + 2 ^ ((4 * r + 1) * M) := by
                have : s.val.2.2.1 + 1 - s0.val.2.2.1 = (s.val.2.2.1 - s0.val.2.2.1) + 1 := by omega
                rw [this, add_mul, one_mul]
              omega
            exact ⟨⟨hfin_next.trans hfin, hx, by omega, by omega, hacc_next⟩, hfin_next, by omega⟩)
        s0 ⟨rfl, rfl, le_rfl, le_max_left _ _, by simp⟩ (by omega))

private lemma tmMobInvLoop_timeOf {r : ℕ} {hr : 1 ≤ r} (ora : CoupledEvalOracleTM2 r hr) (s0 : MobInvState r) :
    (tmMobInvLoop ora).timeOf s0 =
      (s0.val.1.M ^ r - s0.val.2.2.1 + 1) * mobLoopStepT ora s0 +
      4 * (mobInvStateEnc s0).length + 4 * (mobInvOutEnc (mobInvFinal r s0)).length + 14 := by
  dsimp only [tmMobInvLoop]; rw [tmLoopBounded_timeOf]; ring

private lemma tmMobInvLoop_spaceOf {r : ℕ} {hr : 1 ≤ r} (ora : CoupledEvalOracleTM2 r hr) (s0 : MobInvState r) :
    (tmMobInvLoop ora).spaceOf s0 =
      max (mobLoopStepS ora s0) (max (mobInvStateEnc s0).length (mobInvOutEnc (mobInvFinal r s0)).length) +
      1 + (mobInvStateEnc s0).length + (mobInvOutEnc (mobInvFinal r s0)).length := by
  dsimp only [tmMobInvLoop]; rw [tmLoopBounded_spaceOf]

attribute [irreducible] tmMobInvLoop

/-! ## Section 2: Initializer `tmMobInvInit`, Finalizer `tmMobInvFin`, and `tmPiAffineOfCoupledEval` -/

/-- Initial state `(x, ((x.M, (L_M x.M, (L_M x.M)^r)), (0, (x.M^r, 0))))`. -/
private def mobInvInitFn (r : ℕ) (x : AffineSpec r) : MobInvState r :=
  ⟨(x, ((x.M, (L_M x.M, (L_M x.M) ^ r)), (0, (x.M ^ r, 0)))), ⟨rfl, rfl, rfl, rfl⟩⟩

private noncomputable def tmMobInvInit (r : ℕ) :
    TM2Spec (encodeAffineSpec (r := r)) (mobInvStateEnc (r := r)) (mobInvInitFn r) :=
  let mM := tmExtractM r
  let mL := TM2Spec.comp mM tmLcmRange
  let mLr := TM2Spec.comp mL (ptmNatPowConst r).spec
  let mMr := TM2Spec.comp mM (ptmNatPowConst r).spec
  let mAux := TM2Spec.pair
    (TM2Spec.pair mM (TM2Spec.pair mL mLr))
    (TM2Spec.pair (TM2Spec.const (encodeAffineSpec (r := r)) natEnc 0)
      (TM2Spec.pair mMr (TM2Spec.const (encodeAffineSpec (r := r)) intBitEnc 0)))
  (TM2Spec.pair (TM2Spec.id (encodeAffineSpec (r := r))) mAux).pullback _root_.id
    (fun _ => rfl) (fun _ => rfl)

private lemma tmMobInvInit_poly (r : ℕ) :
    ∃ C d : ℕ, ∀ x : AffineSpec r,
      (tmMobInvInit r).timeOf x ≤ C * x.M ^ d ∧
      (tmMobInvInit r).spaceOf x ≤ C * x.M ^ d := by
  obtain ⟨Cm, dm, hCm⟩ := tmExtractM_poly r
  rcases (ptmNatPowConst r).poly with ⟨Cp, dp, hCp⟩
  set D := max (max dm dp) 5
  set Wc := 100 * r + 100
  set K := 12000 * (Cm + Cp + 2 * 10 ^ 18 + 1000) * Wc ^ D + 100000
  refine ⟨K, D, fun x => ?_⟩
  set M := x.M
  have hM3 : 3 ≤ M := x.hM_ge
  have hM1 : 1 ≤ M := by omega
  have hWc1 : 1 ≤ Wc := by dsimp only [Wc]; omega
  have h1D : 1 ≤ M ^ D := one_le_pow₀ hM1
  have hWcD : 1 ≤ Wc ^ D := one_le_pow₀ hWc1
  have hpow : ∀ {X e : ℕ}, X ≤ Wc * M → e ≤ D → X ^ e ≤ Wc ^ D * M ^ D := fun {X e} hX he => by
    calc X ^ e ≤ (Wc * M) ^ e := Nat.pow_le_pow_left hX e
      _ ≤ (Wc * M) ^ D := Nat.pow_le_pow_right (Nat.mul_pos hWc1 hM1) he
      _ = Wc ^ D * M ^ D := Nat.mul_pow Wc M D
  set U := (Cm + Cp + 2 * 10 ^ 18 + 1000) * Wc ^ D * M ^ D
  have h1D_le : 1 ≤ D := le_trans (by decide : 1 ≤ 5) (le_max_right _ _)
  have hWcM_U : Wc * M ≤ U := by
    have h1 : Wc * M ≤ Wc ^ D * M ^ D := by simpa only [pow_one] using hpow (X := Wc * M) (e := 1) le_rfl h1D_le
    dsimp only [U]; rw [mul_assoc]; exact le_trans h1 (Nat.le_mul_of_pos_left _ (by omega))
  have h1U : 1 ≤ U := le_trans (Nat.mul_pos hWc1 hM1) hWcM_U
  have hXL : (encodeAffineSpec x).length ≤ (4 * r + 4) * M := by
    have h := encodeAffineSpec_length x; nlinarith only [h, hM3]
  have hML : (natEnc M).length ≤ M := natEnc_length_le_self M
  have hLL : (natEnc (L_M M)).length ≤ 2 * M + 1 := natEnc_length_le_of_le_two_pow (L_M_le_two_pow_two_mul M)
  have hLrL : (natEnc ((L_M M) ^ r)).length ≤ 2 * r * M + 1 :=
    natEnc_length_le_of_le_two_pow (by calc (L_M M) ^ r ≤ (2 ^ (2 * M)) ^ r := Nat.pow_le_pow_left (L_M_le_two_pow_two_mul M) r
      _ = 2 ^ (2 * r * M) := by rw [← pow_mul]; congr 1; ring)
  have hMrL : (natEnc (M ^ r)).length ≤ r * M + 1 :=
    natEnc_length_le_of_le_two_pow (by calc M ^ r ≤ (2 ^ M) ^ r := Nat.pow_le_pow_left (le_of_lt Nat.lt_two_pow_self) r
      _ = 2 ^ (r * M) := by rw [← pow_mul]; congr 1; ring)
  have hXU : (encodeAffineSpec x).length ≤ 4 * U := by dsimp only [Wc] at hWcM_U; nlinarith only [hXL, hWcM_U, hM3]
  have hMU : (natEnc M).length ≤ 4 * U := by dsimp only [Wc] at hWcM_U; nlinarith only [hML, hWcM_U, hM3]
  have hLU : (natEnc (L_M M)).length ≤ 4 * U := by dsimp only [Wc] at hWcM_U; nlinarith only [hLL, hWcM_U, hM3]
  have hLrU : (natEnc ((L_M M) ^ r)).length ≤ 4 * U := by dsimp only [Wc] at hWcM_U; nlinarith only [hLrL, hWcM_U, hM3]
  have hMrU : (natEnc (M ^ r)).length ≤ 4 * U := by dsimp only [Wc] at hWcM_U; nlinarith only [hMrL, hWcM_U, hM3]
  have hdm : dm ≤ D := le_trans (le_max_left _ _) (le_max_left _ _)
  have hdp : dp ≤ D := le_trans (le_max_right _ _) (le_max_left _ _)
  have hmM_b : (tmExtractM r).timeOf x ≤ 1 * U ∧ (tmExtractM r).spaceOf x ≤ 1 * U := by
    have h := hCm x
    have h1 : Cm * M ^ dm ≤ 1 * U := by
      rw [one_mul]
      calc Cm * M ^ dm ≤ Cm * M ^ D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 hdm)
        _ ≤ Cm * (Wc ^ D * M ^ D) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hWcD)
        _ = (Cm * Wc ^ D) * M ^ D := by ring
        _ ≤ U := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    exact ⟨le_trans h.1 h1, le_trans h.2 h1⟩
  have hLcm_b : tmLcmRange.timeOf M ≤ 20 * U ∧ tmLcmRange.spaceOf M ≤ 1 * U := by
    have h := tmLcmRange_cost M
    have hM4 : (M + 1) ^ 4 ≤ 16 * M ^ D := by
      calc (M + 1) ^ 4 ≤ (2 * M) ^ 4 := Nat.pow_le_pow_left (by omega) 4
        _ = 16 * M ^ 4 := by ring
        _ ≤ 16 * M ^ D := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right hM1 (le_trans (by decide : 4 ≤ 5) (le_max_right _ _)))
    have h18U : 2 * 10 ^ 18 * M ^ D ≤ U := by
      calc 2 * 10 ^ 18 * M ^ D ≤ 2 * 10 ^ 18 * (Wc ^ D * M ^ D) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hWcD)
        _ = (2 * 10 ^ 18 * Wc ^ D) * M ^ D := by ring
        _ ≤ U := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    have hMD : M ≤ M ^ D := by simpa only [pow_one] using Nat.pow_le_pow_right hM1 h1D_le
    exact ⟨by nlinarith only [h.1, hM4, h18U, h1D], by rw [one_mul]; nlinarith only [h.2, hMD, h18U, h1D]⟩
  have hPowL_b : (ptmNatPowConst r).spec.timeOf (L_M M) ≤ 1 * U ∧ (ptmNatPowConst r).spec.spaceOf (L_M M) ≤ 1 * U := by
    have h := hCp (L_M M)
    have hp := hpow (X := (natEnc (L_M M)).length + 1) (e := dp) (by dsimp only [Wc]; nlinarith only [hLL, hM3]) hdp
    have h1 : Cp * (Wc ^ D * M ^ D) ≤ 1 * U := by
      rw [one_mul, ← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    exact ⟨le_trans h.1 (le_trans (Nat.mul_le_mul_left _ hp) h1), le_trans h.2 (le_trans (Nat.mul_le_mul_left _ hp) h1)⟩
  have hPowM_b : (ptmNatPowConst r).spec.timeOf M ≤ 1 * U ∧ (ptmNatPowConst r).spec.spaceOf M ≤ 1 * U := by
    have h := hCp M
    have hp := hpow (X := (natEnc M).length + 1) (e := dp) (by dsimp only [Wc]; nlinarith only [hML, hM3]) hdp
    have h1 : Cp * (Wc ^ D * M ^ D) ≤ 1 * U := by
      rw [one_mul, ← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    exact ⟨le_trans h.1 (le_trans (Nat.mul_le_mul_left _ hp) h1), le_trans h.2 (le_trans (Nat.mul_le_mul_left _ hp) h1)⟩
  have hmL_T : (TM2Spec.comp (tmExtractM r) tmLcmRange).timeOf x ≤ 108 * U := by
    rw [tm2Spec_comp_timeOf]; exact comp_lin_time_le (U := U) hmM_b.1 hLcm_b.1 hXU hMU hLU h1U
  have hmL_S : (TM2Spec.comp (tmExtractM r) tmLcmRange).spaceOf x ≤ 23 * U :=
    le_trans (tm2Spec_comp_spaceOf_le (tmExtractM r) tmLcmRange x) (comp_lin_space_le (U := U) hmM_b.2 hLcm_b.2 hXU hMU hLU h1U)
  have hmLr_T : (TM2Spec.comp (TM2Spec.comp (tmExtractM r) tmLcmRange) (ptmNatPowConst r).spec).timeOf x ≤ 284 * U := by
    rw [tm2Spec_comp_timeOf]; exact comp_lin_time_le (U := U) hmL_T hPowL_b.1 hXU hLU hLrU h1U
  have hmLr_S : (TM2Spec.comp (TM2Spec.comp (tmExtractM r) tmLcmRange) (ptmNatPowConst r).spec).spaceOf x ≤ 45 * U :=
    le_trans (tm2Spec_comp_spaceOf_le _ (ptmNatPowConst r).spec x) (comp_lin_space_le (U := U) hmL_S hPowL_b.2 hXU hLU hLrU h1U)
  have hmMr_T : (TM2Spec.comp (tmExtractM r) (ptmNatPowConst r).spec).timeOf x ≤ 70 * U := by
    rw [tm2Spec_comp_timeOf]; exact comp_lin_time_le (U := U) hmM_b.1 hPowM_b.1 hXU hMU hMrU h1U
  have hmMr_S : (TM2Spec.comp (tmExtractM r) (ptmNatPowConst r).spec).spaceOf x ≤ 23 * U :=
    le_trans (tm2Spec_comp_spaceOf_le (tmExtractM r) (ptmNatPowConst r).spec x) (comp_lin_space_le (U := U) hmM_b.2 hPowM_b.2 hXU hMU hMrU h1U)
  have h0n : (natEnc 0).length = 0 := rfl
  have h0z : (intBitEnc 0).length = 1 := rfl
  have hP1L : (pairBitEnc natEnc nat2Enc (M, (L_M M, (L_M M) ^ r))).length ≤ 4 * U := by
    rw [pairBitEnc_length, BTNEngine.nat2Enc_len]; dsimp only [Wc] at hWcM_U; nlinarith only [hML, hLL, hLrL, hWcM_U, hM3]
  have hP2L : (pairBitEnc natEnc (pairBitEnc natEnc intBitEnc) (0, (M ^ r, (0 : ℤ)))).length ≤ 4 * U := by
    rw [pairBitEnc_length, pairBitEnc_length, h0n, h0z]; dsimp only [Wc] at hWcM_U; nlinarith only [hMrL, hWcM_U, hM3]
  have hAuxL : (mobInvAuxEnc ((M, (L_M M, (L_M M) ^ r)), (0, (M ^ r, (0 : ℤ))))).length ≤ 4 * U := by
    simp only [mobInvAuxEnc, pairBitEnc_length, h0n, h0z]
    dsimp only [Wc] at hWcM_U; nlinarith only [hML, hLL, hLrL, hMrL, hWcM_U, hM3]
  have hKU : 12000 * U ≤ K * M ^ D := by
    have hr : K * M ^ D = 12000 * U + 100000 * M ^ D := by dsimp only [K, U]; ring
    omega
  have hLLrU : (nat2Enc (L_M M, (L_M M) ^ r)).length ≤ 4 * U := by
    rw [BTNEngine.nat2Enc_len]; dsimp only [Wc] at hWcM_U; nlinarith only [hLL, hLrL, hWcM_U, hM3]
  have hMr0U : (pairBitEnc natEnc intBitEnc (M ^ r, (0 : ℤ))).length ≤ 4 * U := by
    rw [pairBitEnc_length, h0z]; dsimp only [Wc] at hWcM_U; nlinarith only [hMrL, hWcM_U, hM3]
  have h0nU : (natEnc 0).length ≤ 4 * U := by rw [h0n]; omega
  have h0zU : (intBitEnc 0).length ≤ 4 * U := by rw [h0z]; omega
  have hId_b : (TM2Spec.id (encodeAffineSpec (r := r))).timeOf x ≤ 24 * U ∧
      (TM2Spec.id (encodeAffineSpec (r := r))).spaceOf x ≤ 13 * U := by
    rw [tm2Spec_id_timeOf, tm2Spec_id_spaceOf]; omega
  have hC0n_b : (TM2Spec.const (encodeAffineSpec (r := r)) natEnc 0).timeOf x ≤ 20 * U ∧
      (TM2Spec.const (encodeAffineSpec (r := r)) natEnc 0).spaceOf x ≤ 13 * U := by
    rw [tm2Spec_const_timeOf, tm2Spec_const_spaceOf, h0n]; omega
  have hC0z_b : (TM2Spec.const (encodeAffineSpec (r := r)) intBitEnc 0).timeOf x ≤ 20 * U ∧
      (TM2Spec.const (encodeAffineSpec (r := r)) intBitEnc 0).spaceOf x ≤ 13 * U := by
    rw [tm2Spec_const_timeOf, tm2Spec_const_spaceOf, h0z]; omega
  let mA := TM2Spec.pair (TM2Spec.comp (tmExtractM r) tmLcmRange)
    (TM2Spec.comp (TM2Spec.comp (tmExtractM r) tmLcmRange) (ptmNatPowConst r).spec)
  let mB := TM2Spec.pair (tmExtractM r) mA
  let mC := TM2Spec.pair (TM2Spec.comp (tmExtractM r) (ptmNatPowConst r).spec)
    (TM2Spec.const (encodeAffineSpec (r := r)) intBitEnc 0)
  let mD := TM2Spec.pair (TM2Spec.const (encodeAffineSpec (r := r)) natEnc 0) mC
  let mE := TM2Spec.pair mB mD
  let mF := TM2Spec.pair (TM2Spec.id (encodeAffineSpec (r := r))) mE
  have hEqT : (tmMobInvInit r).timeOf x = mF.timeOf x := rfl
  have hEqS : (tmMobInvInit r).spaceOf x = mF.spaceOf x := rfl
  rw [hEqT, hEqS]
  constructor
  · have hA : mA.timeOf x ≤ 862 * U := by
      rw [tm2Spec_pair_timeOf]; exact pair_lin_time_le (U := U) hmL_T hmLr_T hXU hLU hLrU h1U
    have hB : mB.timeOf x ≤ 1804 * U := by
      rw [tm2Spec_pair_timeOf]; exact pair_lin_time_le (U := U) hmM_b.1 hA hXU hMU hLLrU h1U
    have hC : mC.timeOf x ≤ 258 * U := by
      rw [tm2Spec_pair_timeOf]; exact pair_lin_time_le (U := U) hmMr_T hC0z_b.1 hXU hMrU h0zU h1U
    have hD : mD.timeOf x ≤ 634 * U := by
      rw [tm2Spec_pair_timeOf]; exact pair_lin_time_le (U := U) hC0n_b.1 hC hXU h0nU hMr0U h1U
    have hE : mE.timeOf x ≤ 4954 * U := by
      rw [tm2Spec_pair_timeOf]; exact pair_lin_time_le (U := U) hB hD hXU hP1L hP2L h1U
    have hF : mF.timeOf x ≤ 10034 * U := by
      rw [tm2Spec_pair_timeOf]; exact pair_lin_time_le (U := U) hId_b.1 hE hXU hXU hAuxL h1U
    omega
  · have hA : mA.spaceOf x ≤ 103 * U :=
      le_trans (tm2Spec_pair_spaceOf_le _ _ x) (pair_lin_space_le (U := U) hmL_S hmLr_S hXU hLU hLrU h1U)
    have hB : mB.spaceOf x ≤ 139 * U :=
      le_trans (tm2Spec_pair_spaceOf_le (tmExtractM r) mA x) (pair_lin_space_le (U := U) hmM_b.2 hA hXU hMU hLLrU h1U)
    have hC : mC.spaceOf x ≤ 71 * U :=
      le_trans (tm2Spec_pair_spaceOf_le _ _ x) (pair_lin_space_le (U := U) hmMr_S hC0z_b.2 hXU hMrU h0zU h1U)
    have hD : mD.spaceOf x ≤ 119 * U :=
      le_trans (tm2Spec_pair_spaceOf_le _ mC x) (pair_lin_space_le (U := U) hC0n_b.2 hC hXU h0nU hMr0U h1U)
    have hE : mE.spaceOf x ≤ 293 * U :=
      le_trans (tm2Spec_pair_spaceOf_le mB mD x) (pair_lin_space_le (U := U) hB hD hXU hP1L hP2L h1U)
    have hF : mF.spaceOf x ≤ 341 * U :=
      le_trans (tm2Spec_pair_spaceOf_le _ mE x) (pair_lin_space_le (U := U) hId_b.2 hE hXU hXU hAuxL h1U)
    omega

attribute [irreducible] tmMobInvInit

/-- Finalizer `(acc, L_r) ↦ (Int.fdiv acc (L_r * L_r)).natAbs`. -/
private noncomputable def ptmMobInvFin :
    PTM2 mobInvOutEnc natEnc (fun p => (Int.fdiv p.1 ((p.2 * p.2 : ℕ) : ℤ)).natAbs) :=
  let mAcc := PTM2.fst intBitEnc natEnc
  let mLr := PTM2.snd intBitEnc natEnc
  let mDen := ((mLr.pair mLr).comp PTM2.natMul).comp ptmNatToInt
  ((mAcc.pair mDen).comp ptmIntDivFloor).comp ptmIntNatAbs

private noncomputable def tmMobInvFin :
    TM2Spec mobInvOutEnc natEnc (fun p => (Int.fdiv p.1 ((p.2 * p.2 : ℕ) : ℤ)).natAbs) :=
  ptmMobInvFin.spec
private lemma polyTM2_mobInvFin : PolyTM2 tmMobInvFin := ptmMobInvFin.poly
attribute [irreducible] tmMobInvFin

/-- Deterministic `FinTM2` (`TM2Spec`) computing `piAffine x` from `encodeAffineSpec x`
via `M^r` coordinatewise Möbius inversion over common denominator `L_M^(2r)`. -/
noncomputable def tmPiAffineOfCoupledEval {r : ℕ} {hr : 1 ≤ r} (ora : CoupledEvalOracleTM2 r hr) :
    TM2Spec (encodeAffineSpec (r := r)) natEnc (piAffine (r := r)) :=
  let mAll := TM2Spec.comp (TM2Spec.comp (tmMobInvInit r) (tmMobInvLoop ora)) tmMobInvFin
  mAll.weaken
    (fun x => by
      dsimp only [mAll, mobInvFinal, mobInvInitFn]
      rw [zero_add, Nat.Ico_zero_eq_range]
      exact mobInvSum_eq_piAffine x)
    mAll.timeOf mAll.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma mobInvInit_out_lengths {r : ℕ} (hr : 1 ≤ r) (x : AffineSpec r) :
    let s0 := mobInvInitFn r x
    (mobInvStateEnc s0).length ≤ (80 * r + 80) * x.M ∧
    (mobInvOutEnc (mobInvFinal r s0)).length ≤ (15 * r + 10) * x.M ∧
    mobInvFinal r s0 = (∑ k ∈ Finset.range (x.M ^ r), mobInvTermRaw r x k, (L_M x.M) ^ r) ∧
    mobLoopW0 s0 ≤ (12 * r + 20) * x.M := by
  set M := x.M
  set s0 := mobInvInitFn r x
  have hM3 : 3 ≤ M := x.hM_ge
  have hM1 : 1 ≤ M := by omega
  have hW1 : mobW s0 = M + 1 := by
    have h0n : (natEnc 0).length = 0 := rfl
    have h0z : (intBitEnc 0).length = 1 := rfl
    change M + (natEnc 0).length + (intBitEnc 0).length = M + 1
    rw [h0n, h0z]
  have hW0_le : mobLoopW0 s0 ≤ (12 * r + 20) * M := by
    have hdef : mobLoopW0 s0 = (6 * r + 10) * (M + 1) := by unfold mobLoopW0; rw [hW1]
    nlinarith only [hdef, hM3]
  have hSt0L : (mobInvStateEnc s0).length ≤ (80 * r + 80) * M := by
    have h1 := mobInvStateEnc_length_le s0; rw [hW1] at h1; nlinarith only [h1, hM3]
  have hFinPair : mobInvFinal r s0 = (∑ k ∈ Finset.range (M ^ r), mobInvTermRaw r x k, (L_M M) ^ r) := by
    change (0 + ∑ k ∈ Finset.Ico 0 (M ^ r), mobInvTermRaw r x k, (L_M M) ^ r) = _
    rw [zero_add, Nat.Ico_zero_eq_range]
  have hSumAbs : (∑ k ∈ Finset.range (M ^ r), mobInvTermRaw r x k).natAbs ≤ 2 ^ ((5 * r + 1) * M) := by
    have hSumQ : ((∑ k ∈ Finset.range (M ^ r), mobInvTermRaw r x k : ℤ) : ℚ) =
        ∑ j : Fin r → Fin M, mobiusAffineNum x j := by
      rw [Int.cast_sum]
      refine Finset.sum_bij (fun k _ => decodeTupleFin r M hM1 k) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro k₁ hk₁ k₂ hk₂ heq
        have h1 := encodeTupleFin_decodeTupleFin hM1 (Finset.mem_range.mp hk₁)
        have h2 := encodeTupleFin_decodeTupleFin hM1 (Finset.mem_range.mp hk₂)
        rw [heq] at h1; omega
      · intro j _
        exact ⟨encodeTupleFin j, Finset.mem_range.mpr (encodeTupleFin_lt hM1 j),
          decodeTupleFin_encodeTupleFin hM1 j⟩
      · intro k _; exact mobInvTermRaw_eq_mobiusAffineNum x k
    have habs := abs_partial_sum_mobiusAffineNum_le hr x Finset.univ
    rw [← hSumQ] at habs
    have habsZ : |(∑ k ∈ Finset.range (M ^ r), mobInvTermRaw r x k : ℤ)| ≤ (2 ^ ((5 * r + 1) * M) : ℤ) := by
      exact_mod_cast habs
    exact Int.ofNat_le.mp (by simpa [Int.natCast_natAbs] using habsZ)
  have hMidL : (mobInvOutEnc (mobInvFinal r s0)).length ≤ (15 * r + 10) * M := by
    rw [hFinPair, pairBitEnc_length, intBitEnc_length]
    have h1 := natEnc_length_le_of_le_two_pow hSumAbs
    have h2 : (natEnc ((L_M M) ^ r)).length ≤ 2 * r * M + 1 :=
      natEnc_length_le_of_le_two_pow (by calc (L_M M) ^ r ≤ (2 ^ (2 * M)) ^ r := Nat.pow_le_pow_left (L_M_le_two_pow_two_mul M) r
        _ = 2 ^ (2 * r * M) := by rw [← pow_mul]; congr 1; ring)
    nlinarith only [h1, h2, hM3]
  exact ⟨hSt0L, hMidL, hFinPair, hW0_le⟩

private lemma tmMobInvLoop_init_cost {r : ℕ} {hr : 1 ≤ r} (ora : CoupledEvalOracleTM2 r hr)
    (D : ℕ) (hDs : mobStepDs ora ≤ D) (hDt : mobStepDt ora ≤ D) (h1D : 1 ≤ D) (x : AffineSpec r) :
    let s0 := mobInvInitFn r x
    let Cw := 12 * r + 20
    let KloopS := (mobStepAs ora + 300 * (r + 1) + 100) * Cw ^ D
    let KloopT := (mobStepAt ora + 2) * Cw ^ D + (600 * (r + 1) + 100) * Cw ^ D
    (mobLoopStepT ora s0 : ℝ) ≤
      6 * (KloopT : ℝ) * (x.M : ℝ) ^ D * (2 : ℝ) ^ (ora.c_t * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
    mobLoopStepS ora s0 ≤ KloopS * x.M ^ D := by
  intro s0 Cw KloopS KloopT
  set M := x.M
  have hM3 : 3 ≤ M := x.hM_ge
  have hM1 : 1 ≤ M := by omega
  have hM2 : 2 ≤ M := by omega
  have hCw1 : 1 ≤ Cw := by dsimp only [Cw]; omega
  have hW0_le : mobLoopW0 s0 ≤ Cw * M := (mobInvInit_out_lengths hr x).2.2.2
  have hE1 : (1 : ℝ) ≤ (2 : ℝ) ^ (ora.c_t * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))) :=
    one_le_two_rpow_subexp ora.hc_t hM2
  have hp2 : mobLoopW0 s0 ≤ Cw ^ D * M ^ D := by
    calc _ ≤ Cw * M := hW0_le
      _ = (Cw * M) ^ 1 := (pow_one _).symm
      _ ≤ (Cw * M) ^ D := Nat.pow_le_pow_right (Nat.mul_pos hCw1 hM1) h1D
      _ = Cw ^ D * M ^ D := Nat.mul_pow Cw M D
  have h1U : 1 ≤ Cw ^ D * M ^ D := Nat.mul_pos (one_le_pow₀ hCw1) (one_le_pow₀ hM1)
  constructor
  · have hTdef : mobLoopStepT ora s0 =
        6 * ((mobLoopW0 s0) ^ mobStepDt ora * expBudget ora.c_t (mobStepAt ora) 0 M) + 600 * (r + 1) * mobLoopW0 s0 + 40 := rfl
    rw [hTdef]
    have hp1 : (mobLoopW0 s0) ^ mobStepDt ora ≤ Cw ^ D * M ^ D := by
      calc _ ≤ (Cw * M) ^ mobStepDt ora := Nat.pow_le_pow_left hW0_le _
        _ ≤ (Cw * M) ^ D := Nat.pow_le_pow_right (Nat.mul_pos hCw1 hM1) hDt
        _ = Cw ^ D * M ^ D := Nat.mul_pow Cw M D
    have hEB := expBudget_le_real ora.hc_t (A_t := mobStepAt ora) (d_t := 0) hM2
    simp only [pow_zero, mul_one] at hEB
    set E := (2 : ℝ) ^ (ora.c_t * (M : ℝ) / Real.sqrt (Real.log (M : ℝ)))
    have hp1r : ((mobLoopW0 s0) ^ mobStepDt ora : ℝ) ≤ (Cw : ℝ) ^ D * (M : ℝ) ^ D := by exact_mod_cast hp1
    have hp2r : (mobLoopW0 s0 : ℝ) ≤ (Cw : ℝ) ^ D * (M : ℝ) ^ D := by exact_mod_cast hp2
    have h1Ur : (1 : ℝ) ≤ (Cw : ℝ) ^ D * (M : ℝ) ^ D := by exact_mod_cast h1U
    have hterm1 : ((mobLoopW0 s0) ^ mobStepDt ora : ℝ) * (expBudget ora.c_t (mobStepAt ora) 0 M : ℝ) ≤
        ((mobStepAt ora + 2 : ℕ) : ℝ) * ((Cw : ℝ) ^ D * (M : ℝ) ^ D) * E := by
      calc _ ≤ ((Cw : ℝ) ^ D * (M : ℝ) ^ D) * (((mobStepAt ora + 2 : ℕ) : ℝ) * E) :=
            mul_le_mul hp1r hEB (by positivity) (by positivity)
        _ = _ := by ring
    have hterm2 : (600 * (r + 1) * (mobLoopW0 s0) + 40 : ℝ) ≤
        (((600 * (r + 1) + 100 : ℕ) : ℝ) * ((Cw : ℝ) ^ D * (M : ℝ) ^ D)) * E := by
      have ha : (600 * (r + 1) * (mobLoopW0 s0) + 40 : ℝ) ≤
          ((600 * (r + 1) + 100 : ℕ) : ℝ) * ((Cw : ℝ) ^ D * (M : ℝ) ^ D) := by
        push_cast; nlinarith only [hp2r, h1Ur]
      exact le_trans ha (le_mul_of_one_le_right (by positivity) hE1)
    have hKeq : 6 * (KloopT : ℝ) * (M : ℝ) ^ D * E =
        6 * (((mobStepAt ora + 2 : ℕ) : ℝ) * ((Cw : ℝ) ^ D * (M : ℝ) ^ D) * E) +
        6 * ((((600 * (r + 1) + 100 : ℕ) : ℝ) * ((Cw : ℝ) ^ D * (M : ℝ) ^ D)) * E) := by
      dsimp only [KloopT]; push_cast; ring
    have hPos2 : (0 : ℝ) ≤ (((600 * (r + 1) + 100 : ℕ) : ℝ) * ((Cw : ℝ) ^ D * (M : ℝ) ^ D)) * E := by positivity
    push_cast; rw [hKeq]; linarith only [hterm1, hterm2, hPos2]
  · have hSdef : mobLoopStepS ora s0 = mobStepAs ora * (mobLoopW0 s0) ^ mobStepDs ora + 300 * (r + 1) * mobLoopW0 s0 + 40 := rfl
    have hp1 : (mobLoopW0 s0) ^ mobStepDs ora ≤ Cw ^ D * M ^ D := by
      calc _ ≤ (Cw * M) ^ mobStepDs ora := Nat.pow_le_pow_left hW0_le _
        _ ≤ (Cw * M) ^ D := Nat.pow_le_pow_right (Nat.mul_pos hCw1 hM1) hDs
        _ = Cw ^ D * M ^ D := Nat.mul_pow Cw M D
    have hring : KloopS * M ^ D = mobStepAs ora * (Cw ^ D * M ^ D) + 300 * (r + 1) * (Cw ^ D * M ^ D) + 100 * (Cw ^ D * M ^ D) := by
      dsimp only [KloopS]; ring
    have h1 := Nat.mul_le_mul_left (mobStepAs ora) hp1
    have h2 := Nat.mul_le_mul_left (300 * (r + 1)) hp2
    omega

private lemma tmPiAffineOfCoupledEval_space {r : ℕ} {hr : 1 ≤ r} (ora : CoupledEvalOracleTM2 r hr)
    {Ci di Cf df D : ℕ}
    (hCi : ∀ x : AffineSpec r, (tmMobInvInit r).timeOf x ≤ Ci * x.M ^ di ∧ (tmMobInvInit r).spaceOf x ≤ Ci * x.M ^ di)
    (hCf : ∀ a : ℤ × ℕ, tmMobInvFin.timeOf a ≤ Cf * ((mobInvOutEnc a).length + 1) ^ df ∧
      tmMobInvFin.spaceOf a ≤ Cf * ((mobInvOutEnc a).length + 1) ^ df)
    (hdi : di ≤ D) (hdf : df ≤ D) (hds : mobStepDs ora ≤ D) (hdt : mobStepDt ora ≤ D) (h1D : 1 ≤ D)
    (x : AffineSpec r) :
    let Cw := 12 * r + 20
    let Kfin := (Cf + 1) * (20 * r + 20) ^ D
    let KloopS := (mobStepAs ora + 300 * (r + 1) + 100) * Cw ^ D
    let As := 10 * (Ci + KloopS + Kfin + 200 * r + 200)
    (tmPiAffineOfCoupledEval ora).spaceOf x ≤ As * x.M ^ D := by
  intro Cw Kfin KloopS As
  set M := x.M
  have hM3 : 3 ≤ M := x.hM_ge
  have hM1 : 1 ≤ M := by omega
  have hMD : M ≤ M ^ D := by simpa only [pow_one] using Nat.pow_le_pow_right hM1 h1D
  obtain ⟨hSt0L, hMidL, hFinPair, _⟩ := mobInvInit_out_lengths hr x
  change (mobInvStateEnc (mobInvInitFn r x)).length ≤ (80 * r + 80) * M at hSt0L
  change (mobInvOutEnc (mobInvFinal r (mobInvInitFn r x))).length ≤ (15 * r + 10) * M at hMidL
  have hInit := hCi x
  change (tmMobInvInit r).timeOf x ≤ Ci * M ^ di ∧ (tmMobInvInit r).spaceOf x ≤ Ci * M ^ di at hInit
  have hInitS : (tmMobInvInit r).spaceOf x ≤ Ci * M ^ D :=
    le_trans hInit.2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 hdi))
  have hInL : (encodeAffineSpec x).length ≤ (4 * r + 4) * M := by
    have h := encodeAffineSpec_length x; nlinarith only [h, hM3]
  have hOutL : (natEnc (piAffine x)).length ≤ M + 1 := by
    have h1 : piAffine x ≤ x.N := by
      unfold piAffine
      calc (Finset.filter _ (Finset.Icc 1 x.N)).card ≤ (Finset.Icc 1 x.N).card := Finset.card_filter_le _ _
        _ = x.N := by simp
    exact natEnc_length_le_of_le_two_pow (le_trans h1 (affineSpec_N_le_two_pow hr x))
  have hFinS : tmMobInvFin.spaceOf (mobInvFinal r (mobInvInitFn r x)) ≤ Kfin * M ^ D := by
    have h1 : (mobInvOutEnc (mobInvFinal r (mobInvInitFn r x))).length + 1 ≤ (20 * r + 20) * M := by nlinarith only [hMidL, hM3]
    have h2 : ((mobInvOutEnc (mobInvFinal r (mobInvInitFn r x))).length + 1) ^ df ≤ (20 * r + 20) ^ D * M ^ D := by
      calc _ ≤ ((20 * r + 20) * M) ^ df := Nat.pow_le_pow_left h1 df
        _ ≤ ((20 * r + 20) * M) ^ D := Nat.pow_le_pow_right (by nlinarith only [hM3]) hdf
        _ = (20 * r + 20) ^ D * M ^ D := Nat.mul_pow _ _ D
    have h3 : Cf * ((20 * r + 20) ^ D * M ^ D) ≤ Kfin * M ^ D := by
      rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    exact le_trans (hCf _).2 (le_trans (Nat.mul_le_mul_left _ h2) h3)
  have hStepS_b : mobLoopStepS ora (mobInvInitFn r x) ≤ KloopS * M ^ D :=
    (tmMobInvLoop_init_cost ora D hds hdt h1D x).2
  have hLoopS := tmMobInvLoop_spaceOf ora (mobInvInitFn r x)
  have hLoopS_b : (tmMobInvLoop ora).spaceOf (mobInvInitFn r x) ≤ KloopS * M ^ D + (200 * r + 200) * M ^ D := by
    rw [hLoopS]
    have hlin : (mobInvStateEnc (mobInvInitFn r x)).length + (mobInvOutEnc (mobInvFinal r (mobInvInitFn r x))).length + 1 ≤ (100 * r + 100) * M ^ D := by
      have h2 : (100 * r + 100) * M = (80 * r + 80) * M + (15 * r + 10) * M + (5 * r + 10) * M := by ring
      have h3 : 1 ≤ (5 * r + 10) * M := Nat.mul_pos (by omega) hM1
      exact le_trans (by omega) (Nat.mul_le_mul_left _ hMD)
    have h2x : (200 * r + 200) * M ^ D = 2 * ((100 * r + 100) * M ^ D) := by ring
    omega
  have hOutEq : (Int.fdiv (mobInvFinal r (mobInvInitFn r x)).1 (((mobInvFinal r (mobInvInitFn r x)).2 * (mobInvFinal r (mobInvInitFn r x)).2 : ℕ) : ℤ)).natAbs = piAffine x := by
    rw [hFinPair]; exact mobInvSum_eq_piAffine x
  have hEqS : (tmPiAffineOfCoupledEval ora).spaceOf x =
      (TM2Spec.comp (TM2Spec.comp (tmMobInvInit r) (tmMobInvLoop ora)) tmMobInvFin).spaceOf x := rfl
  rw [hEqS]
  have hS1 := tm2Spec_comp_spaceOf_le (tmMobInvInit r) (tmMobInvLoop ora) x
  have hS2 := tm2Spec_comp_spaceOf_le (TM2Spec.comp (tmMobInvInit r) (tmMobInvLoop ora)) tmMobInvFin x
  rw [hOutEq] at hS2
  have hLinS : 2 * (encodeAffineSpec x).length + (mobInvStateEnc (mobInvInitFn r x)).length +
      2 * (mobInvOutEnc (mobInvFinal r (mobInvInitFn r x))).length + 1 +
      (2 * (encodeAffineSpec x).length + (mobInvOutEnc (mobInvFinal r (mobInvInitFn r x))).length +
      2 * (natEnc (piAffine x)).length + 1) ≤ (200 * r + 200) * M ^ D := by
    have h2 : (200 * r + 200) * M = 4 * ((4 * r + 4) * M) + (80 * r + 80) * M + 3 * ((15 * r + 10) * M) + 2 * M + (59 * r + 72) * M := by ring
    have h3 : 4 ≤ (59 * r + 72) * M := by
      have : 72 * 3 ≤ (59 * r + 72) * M := Nat.mul_le_mul (by omega) hM3
      omega
    exact le_trans (by omega) (Nat.mul_le_mul_left _ hMD)
  have hAsE : As * M ^ D = 10 * (Ci * M ^ D) + 10 * (KloopS * M ^ D) + 10 * (Kfin * M ^ D) + 10 * ((200 * r + 200) * M ^ D) := by
    dsimp only [As]; ring
  omega

lemma tmPiAffineOfCoupledEval_bounds {r : ℕ} {hr : 1 ≤ r} (ora : CoupledEvalOracleTM2 r hr) :
    ∃ A_t d_t A_s d_s : ℕ, ∀ x : AffineSpec r,
      ((tmPiAffineOfCoupledEval ora).timeOf x : ℝ) ≤ (A_t : ℝ) * (x.M : ℝ) ^ d_t *
        (2 : ℝ) ^ (ora.c_t * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
      (tmPiAffineOfCoupledEval ora).spaceOf x ≤ A_s * x.M ^ d_s := by
  obtain ⟨Ci, di, hCi⟩ := tmMobInvInit_poly r
  rcases polyTM2_mobInvFin with ⟨Cf, df, hCf⟩
  set Cw := 12 * r + 20
  set D := max (max (max di df) (max (mobStepDs ora) (mobStepDt ora + r))) 2
  set Kfin := (Cf + 1) * (20 * r + 20) ^ D
  set KloopS := (mobStepAs ora + 300 * (r + 1) + 100) * Cw ^ D
  set KloopT := (mobStepAt ora + 2) * Cw ^ D + (600 * (r + 1) + 100) * Cw ^ D
  set As := 10 * (Ci + KloopS + Kfin + 200 * r + 200)
  set At := 100 * (Ci + KloopT + Kfin + 200 * r + 200)
  have h1D_le : 1 ≤ D := le_trans (by decide : 1 ≤ 2) (le_max_right _ _)
  have hdi : di ≤ D := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hdf : df ≤ D := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hds : mobStepDs ora ≤ D := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hdt : mobStepDt ora ≤ D :=
    le_trans (Nat.le_add_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
  refine ⟨At, D + r + 1, As, D, fun x => ⟨?_, tmPiAffineOfCoupledEval_space ora hCi hCf hdi hdf hds hdt h1D_le x⟩⟩
  set M := x.M
  have hM3 : 3 ≤ M := x.hM_ge
  have hM1 : 1 ≤ M := by omega
  have hM2 : 2 ≤ M := by omega
  have hM1r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hE1 : (1 : ℝ) ≤ (2 : ℝ) ^ (ora.c_t * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))) :=
    one_le_two_rpow_subexp ora.hc_t hM2
  obtain ⟨hSt0L, hMidL, hFinPair, _⟩ := mobInvInit_out_lengths hr x
  change (mobInvStateEnc (mobInvInitFn r x)).length ≤ (80 * r + 80) * M at hSt0L
  change (mobInvOutEnc (mobInvFinal r (mobInvInitFn r x))).length ≤ (15 * r + 10) * M at hMidL
  have hInit := hCi x
  change (tmMobInvInit r).timeOf x ≤ Ci * M ^ di ∧ (tmMobInvInit r).spaceOf x ≤ Ci * M ^ di at hInit
  have hInL : (encodeAffineSpec x).length ≤ (4 * r + 4) * M := by
    have h := encodeAffineSpec_length x; nlinarith only [h, hM3]
  have hOutL : (natEnc (piAffine x)).length ≤ M + 1 := by
    have h1 : piAffine x ≤ x.N := by
      unfold piAffine
      calc (Finset.filter _ (Finset.Icc 1 x.N)).card ≤ (Finset.Icc 1 x.N).card := Finset.card_filter_le _ _
        _ = x.N := by simp
    exact natEnc_length_le_of_le_two_pow (le_trans h1 (affineSpec_N_le_two_pow hr x))
  have hLoopT : (tmMobInvLoop ora).timeOf (mobInvInitFn r x) =
      (M ^ r + 1) * mobLoopStepT ora (mobInvInitFn r x) + 4 * (mobInvStateEnc (mobInvInitFn r x)).length +
      4 * (mobInvOutEnc (mobInvFinal r (mobInvInitFn r x))).length + 14 := by
    simpa [mobInvInitFn] using tmMobInvLoop_timeOf ora (mobInvInitFn r x)
  have hFinT : tmMobInvFin.timeOf (mobInvFinal r (mobInvInitFn r x)) ≤ Kfin * M ^ D := by
    have h1 : (mobInvOutEnc (mobInvFinal r (mobInvInitFn r x))).length + 1 ≤ (20 * r + 20) * M := by nlinarith only [hMidL, hM3]
    have h2 : ((mobInvOutEnc (mobInvFinal r (mobInvInitFn r x))).length + 1) ^ df ≤ (20 * r + 20) ^ D * M ^ D := by
      calc _ ≤ ((20 * r + 20) * M) ^ df := Nat.pow_le_pow_left h1 df
        _ ≤ ((20 * r + 20) * M) ^ D := Nat.pow_le_pow_right (by nlinarith only [hM3]) hdf
        _ = (20 * r + 20) ^ D * M ^ D := Nat.mul_pow _ _ D
    have h3 : Cf * ((20 * r + 20) ^ D * M ^ D) ≤ Kfin * M ^ D := by
      rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    exact le_trans (hCf _).1 (le_trans (Nat.mul_le_mul_left _ h2) h3)
  have hStepT_r : (mobLoopStepT ora (mobInvInitFn r x) : ℝ) ≤
      6 * (KloopT : ℝ) * (M : ℝ) ^ D * (2 : ℝ) ^ (ora.c_t * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))) :=
    (tmMobInvLoop_init_cost ora D hds hdt h1D_le x).1
  have hMD : M ≤ M ^ D := by simpa only [pow_one] using Nat.pow_le_pow_right hM1 h1D_le
  have hInitT : (tmMobInvInit r).timeOf x ≤ Ci * M ^ D :=
    le_trans hInit.1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 hdi))
  have hOutEq : (Int.fdiv (mobInvFinal r (mobInvInitFn r x)).1 (((mobInvFinal r (mobInvInitFn r x)).2 * (mobInvFinal r (mobInvInitFn r x)).2 : ℕ) : ℤ)).natAbs = piAffine x := by
    rw [hFinPair]; exact mobInvSum_eq_piAffine x
  have hEqT : (tmPiAffineOfCoupledEval ora).timeOf x =
      (TM2Spec.comp (TM2Spec.comp (tmMobInvInit r) (tmMobInvLoop ora)) tmMobInvFin).timeOf x := rfl
  rw [hEqT, tm2Spec_comp_timeOf, tm2Spec_comp_timeOf, hLoopT, hOutEq]
  set E := (2 : ℝ) ^ (ora.c_t * (M : ℝ) / Real.sqrt (Real.log (M : ℝ)))
  have hMr1 : ((M ^ r + 1 : ℕ) : ℝ) ≤ (M : ℝ) ^ (r + 1) := by
    have hnat : M ^ r + 1 ≤ M ^ (r + 1) := by
      rw [pow_succ]; have h1 : 1 ≤ M ^ r := one_le_pow₀ hM1; nlinarith only [h1, hM3]
    exact_mod_cast hnat
  have hPowEq : (M : ℝ) ^ (r + 1) * (M : ℝ) ^ D = (M : ℝ) ^ (D + r + 1) := by
    rw [← pow_add]; congr 1; omega
  have hLoopMain : ((M ^ r + 1 : ℕ) : ℝ) * (mobLoopStepT ora (mobInvInitFn r x) : ℝ) ≤
      6 * (KloopT : ℝ) * (M : ℝ) ^ (D + r + 1) * E := by
    calc _ ≤ (M : ℝ) ^ (r + 1) * (6 * (KloopT : ℝ) * (M : ℝ) ^ D * E) :=
          mul_le_mul hMr1 hStepT_r (by positivity) (by positivity)
      _ = 6 * (KloopT : ℝ) * ((M : ℝ) ^ (r + 1) * (M : ℝ) ^ D) * E := by ring
      _ = _ := by rw [hPowEq]
  have hMD_big : (M : ℝ) ^ D ≤ (M : ℝ) ^ (D + r + 1) := pow_le_pow_right₀ hM1r (by omega)
  have hLift : ∀ (c v : ℕ), v ≤ c * M ^ D → (v : ℝ) ≤ (c : ℝ) * (M : ℝ) ^ (D + r + 1) * E := fun c v hv => by
    have h1 : (v : ℝ) ≤ (c : ℝ) * (M : ℝ) ^ D := by exact_mod_cast hv
    have h2 : (c : ℝ) * (M : ℝ) ^ D ≤ (c : ℝ) * (M : ℝ) ^ (D + r + 1) :=
      mul_le_mul_of_nonneg_left hMD_big (Nat.cast_nonneg c)
    exact le_trans (le_trans h1 h2) (le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg c) (pow_nonneg (Nat.cast_nonneg M) _)) hE1)
  have hInitR := hLift Ci _ hInitT
  have hFinR := hLift Kfin _ hFinT
  have hInR := hLift (4 * r + 4) _ (le_trans hInL (Nat.mul_le_mul_left _ hMD))
  have hStR := hLift (80 * r + 80) _ (le_trans hSt0L (Nat.mul_le_mul_left _ hMD))
  have hMidR := hLift (15 * r + 10) _ (le_trans hMidL (Nat.mul_le_mul_left _ hMD))
  have hOutR := hLift 2 _ (le_trans (by omega : (natEnc (piAffine x)).length ≤ 2 * M) (Nat.mul_le_mul_left _ hMD))
  have h1R : (1 : ℝ) ≤ (M : ℝ) ^ (D + r + 1) * E :=
    le_trans (one_le_pow₀ hM1r) (le_mul_of_one_le_right (pow_nonneg (Nat.cast_nonneg M) _) hE1)
  have hAtE : (At : ℝ) * (M : ℝ) ^ (D + r + 1) * E =
      100 * ((Ci : ℝ) * (M : ℝ) ^ (D + r + 1) * E) + 100 * ((KloopT : ℝ) * (M : ℝ) ^ (D + r + 1) * E) +
      100 * ((Kfin : ℝ) * (M : ℝ) ^ (D + r + 1) * E) +
      (20000 * (r : ℝ) + 20000) * ((M : ℝ) ^ (D + r + 1) * E) := by
    dsimp only [At]; push_cast; ring
  have hPosM : (0 : ℝ) ≤ (M : ℝ) ^ (D + r + 1) * E := mul_nonneg (pow_nonneg (Nat.cast_nonneg M) _) (by linarith only [hE1])
  have hPos1 : (0 : ℝ) ≤ (Ci : ℝ) * (M : ℝ) ^ (D + r + 1) * E := by rw [mul_assoc]; exact mul_nonneg (Nat.cast_nonneg _) hPosM
  have hPos2 : (0 : ℝ) ≤ (KloopT : ℝ) * (M : ℝ) ^ (D + r + 1) * E := by rw [mul_assoc]; exact mul_nonneg (Nat.cast_nonneg _) hPosM
  have hPos3 : (0 : ℝ) ≤ (Kfin : ℝ) * (M : ℝ) ^ (D + r + 1) * E := by rw [mul_assoc]; exact mul_nonneg (Nat.cast_nonneg _) hPosM
  have hPosr : (0 : ℝ) ≤ (r : ℝ) * ((M : ℝ) ^ (D + r + 1) * E) := mul_nonneg (Nat.cast_nonneg _) hPosM
  push_cast at hInR hStR hMidR hOutR hLoopMain ⊢
  linarith only [hLoopMain, hInitR, hFinR, hInR, hStR, hMidR, hOutR, h1R, hAtE, hPos1, hPos2, hPos3, hPosM, hPosr]

attribute [irreducible] tmPiAffineOfCoupledEval

/-! ## Section 3: Main Exported Theorem 3 Reductions -/

/-- **Theorem 3, Conjunct 1**: from `CoupledEvalOracleTM2 r hr`, build the strict-IO `FinTM2`
machine computing `piAffine x` in sharp bit time `2^(O_r(M / √(log M)))` and working space `poly(M)`. -/
theorem theorem3_piAffine_of_coupledEval {r : ℕ} {hr : 1 ≤ r} (ora : CoupledEvalOracleTM2 r hr) :
    ∃ M₁ : TM2ComputableInTimeSpace (encodeAffineSpec (r := r)) natBitEnc piAffine,
      TM2IODiscipline M₁.tm ∧
      ∃ C_t C_s : ℝ, ∃ d_s : ℕ, 0 < C_t ∧ 0 < C_s ∧
        ∀ x : AffineSpec r,
          (M₁.time (encodeAffineSpec x).length : ℝ) ≤
            (2 : ℝ) ^ (C_t * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
          (M₁.space (encodeAffineSpec x).length : ℝ) ≤ C_s * (x.M : ℝ) ^ d_s := by
  obtain ⟨At, dt, As, ds, hB⟩ := tmPiAffineOfCoupledEval_bounds ora
  exact strictIO_of_tm2Spec_subexp (tmPiAffineOfCoupledEval ora) (fun x => x.M)
    (fun x => by have := x.hM_ge; omega)
    (fun n => (n - r) / (2 * r + 1) - 1) (affineLenToM_eq r) (4 * r + 4)
    (fun x => by have h := encodeAffineSpec_length x; have hM := x.hM_ge; nlinarith only [h, hM])
    ora.hc_t At dt As ds (fun x => (hB x).1) (fun x => (hB x).2)

/-- Combined reduction from `CoupledEvalOracleTM2 r hr` to BOTH conjuncts of Theorem 3. -/
theorem theorem3_body_of_coupledEval {r : ℕ} {hr : 1 ≤ r} (ora : CoupledEvalOracleTM2 r hr) :
    (∃ M₁ : TM2ComputableInTimeSpace (encodeAffineSpec (r := r)) natBitEnc piAffine,
      TM2IODiscipline M₁.tm ∧
      ∃ C_t C_s : ℝ, ∃ d_s : ℕ, 0 < C_t ∧ 0 < C_s ∧
        ∀ x : AffineSpec r,
          (M₁.time (encodeAffineSpec x).length : ℝ) ≤
            (2 : ℝ) ^ (C_t * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
          (M₁.space (encodeAffineSpec x).length : ℝ) ≤ C_s * (x.M : ℝ) ^ d_s) ∧
    (∃ M₂ : TM2ComputableInTimeSpace (encodeAffineSpec (r := r)) ratEnc
        (fun x : AffineSpec r => PiAffine_rat x (fun _ => 1)),
      TM2IODiscipline M₂.tm ∧
      ∃ C_t C_s : ℝ, ∃ d_s : ℕ, 0 < C_t ∧ 0 < C_s ∧
        ∀ x : AffineSpec r,
          (M₂.time (encodeAffineSpec x).length : ℝ) ≤
            (2 : ℝ) ^ (C_t * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
          (M₂.space (encodeAffineSpec x).length : ℝ) ≤ C_s * (x.M : ℝ) ^ d_s) :=
  ⟨theorem3_piAffine_of_coupledEval ora, theorem3_piRatOne_of_coupledEval ora⟩

/-- **Theorem 3 (`thm:affine`) reduction**: any Lemma 11 coupled evaluation oracle
`CoupledEvalOracleTM2 r hr` (from Oracle 2, Linnik, and Trefethen–Weideman) directly implies
`Model.Theorem3_AffineCounting r hr`. -/
theorem theorem3_of_coupledEval (r : ℕ) (hr : 1 ≤ r)
    (hOra : BTNOracleTM2 → UnconditionalLinnik5 → TrefethenWeidemanInterface →
      CoupledEvalOracleTM2 r hr) :
    Model.Theorem3_AffineCounting r hr :=
  fun hBTN hLin hTW => theorem3_body_of_coupledEval (hOra hBTN hLin hTW)

end PrimeDirichletTM2.TM2.AffineCounting
