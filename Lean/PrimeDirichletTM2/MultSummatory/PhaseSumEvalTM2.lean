import PrimeDirichletTM2.MultSummatory.PhaseSumLoopTM2

/-!
# Generic Phase-Only Quadrature Evaluation Engine & Strict-IO Lifts (`PhaseSumEvalTM2`)

Completes the shared Stage B3 evaluation engine:
1. **`phaseSumEval_tm2`**: composes `tmPhaseSumInitRaw`, `tmPhaseSumLoop`, `tmPhaseSumGetShiftRaw`,
   and `tmRoundHalfUp` to evaluate `fam.target` for any `PhaseBoxCircuitFamily M₀ hM₀` (`1024 ≤ M₀`)
   in subexponential bit time `A_t * (M')^d_t * 2^(c_t * M' / √(log M'))` and polynomial space
   `A_s * (M')^d_s`.
2. **`remark1_int_from_inst_machine`** and **`remark1_nat_from_inst_machine`**: uniform strict-IO
   `NatGe2` wrappers (`TM2ComputableInTimeSpace` + `TM2IODiscipline`) outputting `intBitEnc`
   (Mertens) and `natBitEnc` (Squarefree) respectively.
-/

open scoped Classical BigOperators
open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory PrimeDirichletTM2.QuadratureMath
open PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines PrimeDirichletTM2.TM2.BTNEngine
open PrimeDirichletTM2.TM2.ArithSubroutines PrimeDirichletTM2.TM2.SubexpLeastPrime
open PrimeDirichletTM2.TM2.AffineCounting
open PrimeDirichletTM2.BTNMath PrimeDirichletTM2.BTNMath.CircuitState

namespace PrimeDirichletTM2.TM2.MultSummatory

set_option Elab.async false

/-! ## Section 1: Initialization, Shift Computation, and `phaseSumEval_tm2` -/

private noncomputable def ptmPhaseSumInitRaw :
    PTM2 sumRawEnc phaseLoopRawEnc (fun a => (a, ((1, 0), (0 : ℤ)))) :=
  (PTM2.id sumRawEnc).pair (PTM2.const sumRawEnc (pairBitEnc nat2Enc intBitEnc) ((1, 0), (0 : ℤ)))
private noncomputable def tmPhaseSumInitRaw := ptmPhaseSumInitRaw.spec
private lemma polyTM2_phaseSumInitRaw : PolyTM2 tmPhaseSumInitRaw := ptmPhaseSumInitRaw.poly
attribute [irreducible] tmPhaseSumInitRaw

private noncomputable def ptmPhaseSumGetShiftRaw :
    PTM2 sumRawEnc natEnc (fun a => phaseShift a.1.2) :=
  ((PTM2.fst nat2Enc boolListBitEnc).comp (PTM2.snd natEnc natEnc)).comp ptmPhaseShift
private noncomputable def tmPhaseSumGetShiftRaw := ptmPhaseSumGetShiftRaw.spec
private lemma polyTM2_phaseSumGetShiftRaw : PolyTM2 tmPhaseSumGetShiftRaw := ptmPhaseSumGetShiftRaw.poly
attribute [irreducible] tmPhaseSumGetShiftRaw

private lemma natAbs_finset_sum_le {ι : Type*} (S : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ S, f i).natAbs ≤ ∑ i ∈ S, (f i).natAbs := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)

private lemma phaseLoopFinal_start_natEnc_len {M₀ : ℕ} {hM₀ : 1024 ≤ M₀}
    {fam : PhaseBoxCircuitFamily M₀ hM₀} (ora : PhaseTermOracle M₀ hM₀ fam) (a : SummatoryInstance M₀) :
    (natEnc (phaseLoopFinal ora (a, ((1, 0), (0 : ℤ)))).natAbs).length ≤ 8000 * a.M' ^ 2 + 40 := by
  set M' := a.M'
  have hM1024 : 1024 ≤ M' := le_trans hM₀ a.hM'
  have hM1 : 1 ≤ M' := by omega
  have hSh := (phaseShift_bounds (by omega : 16 ≤ M')).2
  have hSum : (phaseLoopFinal ora (a, ((1, 0), (0 : ℤ)))).natAbs ≤ 2 ^ (8000 * M' ^ 2 + 22) := by
    rw [phaseLoopFinal_start ora a]
    have hterm : ∀ ℓ_d ∈ (Finset.Ico 1 M').attach,
        (∑ idx ∈ (Finset.range (phaseTupleCard ℓ_d.1 (phaseP1 M'))).attach,
          phaseTermInt ℓ_d.1 M' idx.1
            (ora.Zof ⟨⟨a.N, M', ℓ_d.1, a.hN2, a.hN_lt, (Finset.mem_Ico.mp ℓ_d.2).1,
              (Finset.mem_Ico.mp ℓ_d.2).2, a.hM'⟩, idx.1, Finset.mem_range.mp idx.2⟩)).natAbs ≤
          2 ^ 21 * M' ^ 4 * 2 ^ (phaseShift M' + 1220 * M') := by
      intro ℓ_d _
      have hlo := (Finset.mem_Ico.mp ℓ_d.2).1
      have hhi := (Finset.mem_Ico.mp ℓ_d.2).2
      calc _ ≤ ∑ idx ∈ (Finset.range (phaseTupleCard ℓ_d.1 (phaseP1 M'))).attach,
            (phaseTermInt ℓ_d.1 M' idx.1
              (ora.Zof ⟨⟨a.N, M', ℓ_d.1, a.hN2, a.hN_lt, hlo, hhi, a.hM'⟩, idx.1, Finset.mem_range.mp idx.2⟩)).natAbs :=
            natAbs_finset_sum_le _ _
        _ ≤ ∑ _idx ∈ (Finset.range (phaseTupleCard ℓ_d.1 (phaseP1 M'))).attach,
            2 ^ (phaseShift M' + 1220 * M') :=
            Finset.sum_le_sum fun idx _ =>
              let b : PhaseBoxInst M₀ := ⟨a.N, a.M', ℓ_d.1, a.hN2, a.hN_lt, hlo, hhi, a.hM'⟩
              let q : PhaseBoxQuery M₀ := ⟨b, idx.1, Finset.mem_range.mp idx.2⟩
              (phaseTerm_err_and_bound hM1024 hhi (Finset.mem_range.mp idx.2)
                (fam.hNWires b) (fam.hCard b) (ora.Zof q) (ora.hZ q)).2.2.2
        _ = phaseTupleCard ℓ_d.1 (phaseP1 M') * 2 ^ (phaseShift M' + 1220 * M') := by simp
        _ ≤ 2 ^ 21 * M' ^ 4 * 2 ^ (phaseShift M' + 1220 * M') :=
            Nat.mul_le_mul_right _ (phaseTupleCard_le hhi hM1)
    have hM5 : M' ^ 5 ≤ 2 ^ (5 * M') := by
      calc M' ^ 5 ≤ (2 ^ M') ^ 5 := Nat.pow_le_pow_left (le_of_lt Nat.lt_two_pow_self) 5
        _ = 2 ^ (5 * M') := by rw [← pow_mul]; congr 1; ring
    have hMsq : M' ≤ M' ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) M'
    have hexp : 21 + 5 * M' + (phaseShift M' + 1220 * M') ≤ 8000 * M' ^ 2 + 22 := by
      nlinarith only [hSh, hMsq, hM1024]
    calc _ ≤ ∑ ℓ_d ∈ (Finset.Ico 1 M').attach,
          (∑ idx ∈ (Finset.range (phaseTupleCard ℓ_d.1 (phaseP1 M'))).attach,
            phaseTermInt ℓ_d.1 M' idx.1
              (ora.Zof ⟨⟨a.N, M', ℓ_d.1, a.hN2, a.hN_lt, (Finset.mem_Ico.mp ℓ_d.2).1,
                (Finset.mem_Ico.mp ℓ_d.2).2, a.hM'⟩, idx.1, Finset.mem_range.mp idx.2⟩)).natAbs :=
          natAbs_finset_sum_le _ _
      _ ≤ ∑ _ℓ_d ∈ (Finset.Ico 1 M').attach, (2 ^ 21 * M' ^ 4 * 2 ^ (phaseShift M' + 1220 * M')) :=
          Finset.sum_le_sum hterm
      _ = (Finset.Ico 1 M').card * (2 ^ 21 * M' ^ 4 * 2 ^ (phaseShift M' + 1220 * M')) := by simp
      _ ≤ M' * (2 ^ 21 * M' ^ 4 * 2 ^ (phaseShift M' + 1220 * M')) :=
          Nat.mul_le_mul_right _ (by simp)
      _ = 2 ^ 21 * M' ^ 5 * 2 ^ (phaseShift M' + 1220 * M') := by ring
      _ ≤ 2 ^ 21 * 2 ^ (5 * M') * 2 ^ (phaseShift M' + 1220 * M') :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hM5)
      _ = 2 ^ (21 + 5 * M' + (phaseShift M' + 1220 * M')) := by rw [← pow_add, ← pow_add]
      _ ≤ 2 ^ (8000 * M' ^ 2 + 22) := Nat.pow_le_pow_right (by decide) hexp
  have := natEnc_length_le_of_le_two_pow hSum; omega

private noncomputable def evalDtStep {M₀ : ℕ} {hM₀ : 1024 ≤ M₀} {fam : PhaseBoxCircuitFamily M₀ hM₀}
    (ora : PhaseTermOracle M₀ hM₀ fam) : ℕ := max (2 * stepDt ora) 2
private noncomputable def evalDtLoop {M₀ : ℕ} {hM₀ : 1024 ≤ M₀} {fam : PhaseBoxCircuitFamily M₀ hM₀}
    (ora : PhaseTermOracle M₀ hM₀ fam) : ℕ := evalDtStep ora + 5
private noncomputable def evalAtStep {M₀ : ℕ} {hM₀ : 1024 ≤ M₀} {fam : PhaseBoxCircuitFamily M₀ hM₀}
    (ora : PhaseTermOracle M₀ hM₀ fam) : ℕ := 12 * 40000 ^ stepDt ora * (stepAt ora + 2) + 10 ^ 8
private noncomputable def evalAtLoop {M₀ : ℕ} {hM₀ : 1024 ≤ M₀} {fam : PhaseBoxCircuitFamily M₀ hM₀}
    (ora : PhaseTermOracle M₀ hM₀ fam) : ℕ := 2 ^ 23 * evalAtStep ora + 100000

private lemma phaseSumLoop_time_bound {M₀ : ℕ} {hM₀ : 1024 ≤ M₀}
    {fam : PhaseBoxCircuitFamily M₀ hM₀} (ora : PhaseTermOracle M₀ hM₀ fam) (a : SummatoryInstance M₀) :
    ((tmPhaseSumLoop ora).timeOf (a, ((1, 0), (0 : ℤ))) : ℝ) ≤
      (evalAtLoop ora : ℝ) * (a.M' : ℝ) ^ evalDtLoop ora *
        (2 : ℝ) ^ (ora.c_t * (a.M' : ℝ) / Real.sqrt (Real.log (a.M' : ℝ))) := by
  set DtStep := evalDtStep ora
  set DtLoop := evalDtLoop ora
  set AtStep := evalAtStep ora
  set AtLoop := evalAtLoop ora
  set M' := a.M'
  set s0 : PhaseLoopState M₀ := (a, ((1, 0), (0 : ℤ)))
  have hM1024 : 1024 ≤ M' := le_trans hM₀ a.hM'
  have hM2 : 2 ≤ M' := by omega
  have hM1 : 1 ≤ M' := by omega
  have hM'r1 : (1 : ℝ) ≤ (M' : ℝ) := by exact_mod_cast hM1
  set E := (2 : ℝ) ^ (ora.c_t * (M' : ℝ) / Real.sqrt (Real.log (M' : ℝ)))
  have hE1 : (1 : ℝ) ≤ E := one_le_two_rpow_subexp ora.hc_pos hM2
  have hE0 : (0 : ℝ) ≤ E := by linarith only [hE1]
  have hLoopW0 : loopW s0 ≤ 2 * M' := by
    unfold loopW; dsimp only [s0]
    have h1 : (natEnc 1).length = 1 := rfl
    have h0 : (natEnc 0).length = 0 := rfl
    have hz : (intBitEnc 0).length = 1 := rfl
    rw [h1, h0, hz]; omega
  have hW0_le : phaseLoopW0 s0 ≤ 40000 * M' ^ 2 := by
    unfold phaseLoopW0
    have hsq : (loopW s0) ^ 2 ≤ 4 * M' ^ 2 := by
      calc (loopW s0) ^ 2 ≤ (2 * M') ^ 2 := Nat.pow_le_pow_left hLoopW0 2
        _ = 4 * M' ^ 2 := by ring
    calc 10000 * (loopW s0) ^ 2 ≤ 10000 * (4 * M' ^ 2) := Nat.mul_le_mul_left _ hsq
      _ = 40000 * M' ^ 2 := by ring
  have hStepT_R : (phaseLoopStepT ora s0 : ℝ) ≤ (AtStep : ℝ) * (M' : ℝ) ^ DtStep * E := by
    have hWpow : (phaseLoopW0 s0) ^ stepDt ora ≤ 40000 ^ stepDt ora * M' ^ DtStep := by
      calc (phaseLoopW0 s0) ^ stepDt ora ≤ (40000 * M' ^ 2) ^ stepDt ora := Nat.pow_le_pow_left hW0_le _
        _ = 40000 ^ stepDt ora * (M' ^ 2) ^ stepDt ora := mul_pow _ _ _
        _ = 40000 ^ stepDt ora * M' ^ (2 * stepDt ora) := by rw [← pow_mul]
        _ ≤ 40000 ^ stepDt ora * M' ^ DtStep := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (le_max_left _ _))
    have hEB_R : (expBudget ora.c_t (stepAt ora) 0 M' : ℝ) ≤ ((stepAt ora + 2 : ℕ) : ℝ) * E := by
      simpa only [pow_zero, mul_one] using expBudget_le_real (A_t := stepAt ora) (d_t := 0) ora.hc_pos hM2
    have hM2_S : M' ^ 2 ≤ M' ^ DtStep := Nat.pow_le_pow_right hM1 (le_max_right _ _)
    have hM1_S : 1 ≤ M' ^ DtStep := one_le_pow₀ hM1
    have hRest_nat : 2000 * phaseLoopW0 s0 + 40 ≤ 10 ^ 8 * M' ^ DtStep := by
      have hW' : phaseLoopW0 s0 ≤ 40000 * M' ^ DtStep := le_trans hW0_le (Nat.mul_le_mul_left _ hM2_S)
      linarith only [hW', hM1_S]
    have hRest_R : ((2000 * phaseLoopW0 s0 + 40 : ℕ) : ℝ) ≤ (10 ^ 8 : ℝ) * (M' : ℝ) ^ DtStep * E := by
      have h1 : ((2000 * phaseLoopW0 s0 + 40 : ℕ) : ℝ) ≤ (10 ^ 8 : ℝ) * (M' : ℝ) ^ DtStep := by exact_mod_cast hRest_nat
      exact le_trans h1 (le_mul_of_one_le_right (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) _)) hE1)
    have hMain_R : ((6 * ((phaseLoopW0 s0) ^ stepDt ora * expBudget ora.c_t (stepAt ora) 0 M') : ℕ) : ℝ) ≤
        ((6 * 40000 ^ stepDt ora * (stepAt ora + 2) : ℕ) : ℝ) * (M' : ℝ) ^ DtStep * E := by
      have hWp_R : (((phaseLoopW0 s0) ^ stepDt ora : ℕ) : ℝ) ≤
          ((40000 ^ stepDt ora : ℕ) : ℝ) * (M' : ℝ) ^ DtStep := by exact_mod_cast hWpow
      have hprod := mul_le_mul hWp_R hEB_R (Nat.cast_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
      have hmul := mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 6)
      push_cast at hmul ⊢
      have heq1 : (6 : ℝ) * (((40000 : ℝ) ^ stepDt ora * (M' : ℝ) ^ DtStep) * (((stepAt ora : ℝ) + 2) * E)) =
          6 * (40000 : ℝ) ^ stepDt ora * ((stepAt ora : ℝ) + 2) * (M' : ℝ) ^ DtStep * E := by ring
      linarith only [hmul, heq1]
    have hAtStep_eq : (AtStep : ℝ) * (M' : ℝ) ^ DtStep * E =
        2 * (((6 * 40000 ^ stepDt ora * (stepAt ora + 2) : ℕ) : ℝ) * (M' : ℝ) ^ DtStep * E) +
        (10 ^ 8 : ℝ) * (M' : ℝ) ^ DtStep * E := by dsimp only [AtStep, evalAtStep]; push_cast; ring
    have hPosA : (0 : ℝ) ≤ ((6 * 40000 ^ stepDt ora * (stepAt ora + 2) : ℕ) : ℝ) * (M' : ℝ) ^ DtStep * E :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)) hE0
    have hSum_R : (phaseLoopStepT ora s0 : ℝ) =
        ((6 * ((phaseLoopW0 s0) ^ stepDt ora * expBudget ora.c_t (stepAt ora) 0 M') : ℕ) : ℝ) +
        ((2000 * phaseLoopW0 s0 + 40 : ℕ) : ℝ) := by unfold phaseLoopStepT; dsimp only [s0]; push_cast; ring
    rw [hSum_R]; linarith only [hMain_R, hRest_R, hAtStep_eq, hPosA]
  rw [tmPhaseSumLoop_timeOf]
  have hRem : phaseRemSteps a 1 0 + 1 ≤ 2 ^ 23 * M' ^ 5 := by
    have h1 : phaseRemSteps a 1 0 ≤ 2 ^ 22 * M' ^ 5 := phaseRemSteps_le_total hM₀ a 1 0
    have h5 : 1 ≤ M' ^ 5 := one_le_pow₀ hM1
    have h23 : 2 ^ 23 * M' ^ 5 = 2 ^ 22 * M' ^ 5 + 2 ^ 22 * M' ^ 5 := by ring
    omega
  have hRem_R : ((phaseRemSteps a 1 0 + 1 : ℕ) : ℝ) ≤ (2 ^ 23 : ℝ) * (M' : ℝ) ^ 5 := by exact_mod_cast hRem
  have hProd_R : (((phaseRemSteps a 1 0 + 1) * phaseLoopStepT ora s0 : ℕ) : ℝ) ≤
      ((2 ^ 23 * AtStep : ℕ) : ℝ) * (M' : ℝ) ^ DtLoop * E := by
    have h1 := mul_le_mul hRem_R hStepT_R (Nat.cast_nonneg _)
      (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) _))
    push_cast at h1 ⊢
    have h2 : (2 ^ 23 : ℝ) * (M' : ℝ) ^ 5 * ((AtStep : ℝ) * (M' : ℝ) ^ DtStep * E) =
        (2 ^ 23 : ℝ) * (AtStep : ℝ) * (M' : ℝ) ^ DtLoop * E := by dsimp only [DtLoop, evalDtLoop]; rw [pow_add]; ring
    linarith only [h1, h2]
  have hM'2L : M' ^ 2 ≤ M' ^ DtLoop := Nat.pow_le_pow_right hM1 (by dsimp only [DtLoop, evalDtLoop, DtStep, evalDtStep]; omega)
  have hM'1L : 1 ≤ M' ^ DtLoop := one_le_pow₀ hM1
  have hS0Len : (phaseLoopStateEnc s0).length ≤ 120 * M' ^ DtLoop :=
    le_trans (phaseLoopStateEnc_len_le hM₀ s0) (by
      have hM1L : M' ≤ M' ^ DtLoop := by
        simpa only [pow_one] using Nat.pow_le_pow_right hM1 (by dsimp only [DtLoop, evalDtLoop, DtStep, evalDtStep]; omega : 1 ≤ DtLoop)
      nlinarith only [hLoopW0, hM1L])
  have hAccLen : (intBitEnc (phaseLoopFinal ora s0)).length ≤ 9000 * M' ^ DtLoop := by
    have hN := phaseLoopFinal_start_natEnc_len ora a
    rw [intBitEnc_length]; nlinarith only [hN, hM'2L, hM'1L]
  have hTail_nat : 4 * (phaseLoopStateEnc s0).length + 4 * (intBitEnc (phaseLoopFinal ora s0)).length + 14 ≤
      100000 * M' ^ DtLoop := by linarith only [hS0Len, hAccLen, hM'1L]
  have hTail_R : ((4 * (phaseLoopStateEnc s0).length + 4 * (intBitEnc (phaseLoopFinal ora s0)).length + 14 : ℕ) : ℝ) ≤
      (100000 : ℝ) * (M' : ℝ) ^ DtLoop * E := by
    have h1 : ((4 * (phaseLoopStateEnc s0).length + 4 * (intBitEnc (phaseLoopFinal ora s0)).length + 14 : ℕ) : ℝ) ≤
        (100000 : ℝ) * (M' : ℝ) ^ DtLoop := by exact_mod_cast hTail_nat
    exact le_trans h1 (le_mul_of_one_le_right (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) _)) hE1)
  have hAtLoop_eq : (AtLoop : ℝ) * (M' : ℝ) ^ DtLoop * E =
      ((2 ^ 23 * AtStep : ℕ) : ℝ) * (M' : ℝ) ^ DtLoop * E + (100000 : ℝ) * (M' : ℝ) ^ DtLoop * E := by
    dsimp only [AtLoop, evalAtLoop]; push_cast; ring
  have hEq_R : ((4 * (phaseLoopStateEnc s0).length +
      (phaseRemSteps s0.1 s0.2.1.1 s0.2.1.2 + 1) * phaseLoopStepT ora s0 +
      4 * (intBitEnc (phaseLoopFinal ora s0)).length + 14 : ℕ) : ℝ) =
      (((phaseRemSteps a 1 0 + 1) * phaseLoopStepT ora s0 : ℕ) : ℝ) +
      ((4 * (phaseLoopStateEnc s0).length + 4 * (intBitEnc (phaseLoopFinal ora s0)).length + 14 : ℕ) : ℝ) := by
    dsimp only [s0]; push_cast; ring
  rw [hEq_R]; linarith only [hProd_R, hTail_R, hAtLoop_eq]

private noncomputable def tmPhaseSumInit (M₀ : ℕ) :
    TM2Spec (eSummatoryInst (M₀ := M₀)) (phaseLoopStateEnc (M₀ := M₀))
      (fun a => (a, ((1, 0), (0 : ℤ)))) :=
  tmPhaseSumInitRaw.pullback sumInstToRaw (fun _ => rfl) (fun _ => rfl)
private lemma tmPhaseSumInit_ts (M₀ : ℕ) (a : SummatoryInstance M₀) :
    (tmPhaseSumInit M₀).timeOf a = tmPhaseSumInitRaw.timeOf (sumInstToRaw a) ∧
    (tmPhaseSumInit M₀).spaceOf a = tmPhaseSumInitRaw.spaceOf (sumInstToRaw a) := ⟨rfl, rfl⟩
attribute [irreducible] tmPhaseSumInit

private noncomputable def tmPhaseSumShift (M₀ : ℕ) :
    TM2Spec (eSummatoryInst (M₀ := M₀)) natEnc (fun a => phaseShift a.M') :=
  tmPhaseSumGetShiftRaw.pullback sumInstToRaw (fun _ => rfl) (fun _ => rfl)
private lemma tmPhaseSumShift_ts (M₀ : ℕ) (a : SummatoryInstance M₀) :
    (tmPhaseSumShift M₀).timeOf a = tmPhaseSumGetShiftRaw.timeOf (sumInstToRaw a) ∧
    (tmPhaseSumShift M₀).spaceOf a = tmPhaseSumGetShiftRaw.spaceOf (sumInstToRaw a) := ⟨rfl, rfl⟩
attribute [irreducible] tmPhaseSumShift

private noncomputable def tmPhaseSumEval (hTW : Model.TrefethenWeidemanInterface)
    {M₀ : ℕ} {hM₀ : 1024 ≤ M₀} {fam : PhaseBoxCircuitFamily M₀ hM₀}
    (ora : PhaseTermOracle M₀ hM₀ fam) :
    TM2Spec (eSummatoryInst (M₀ := M₀)) intBitEnc fam.target :=
  let mAcc := TM2Spec.comp (tmPhaseSumInit M₀) (tmPhaseSumLoop ora)
  let mFull := TM2Spec.comp (TM2Spec.pair mAcc (tmPhaseSumShift M₀)) tmRoundHalfUp
  mFull.weaken (fun a => by
    rw [phaseLoopFinal_start ora a]
    exact phaseSum_roundHalfUp_eq hTW (le_trans hM₀ a.hM')
      (fun ℓ hlo hhi => fam.baseCirc ⟨a.N, a.M', ℓ, a.hN2, a.hN_lt, hlo, hhi, a.hM'⟩)
      (fun ℓ hlo hhi => fam.hNWires ⟨a.N, a.M', ℓ, a.hN2, a.hN_lt, hlo, hhi, a.hM'⟩)
      (fun ℓ hlo hhi => fam.hCard ⟨a.N, a.M', ℓ, a.hN2, a.hN_lt, hlo, hhi, a.hM'⟩)
      (fun ℓ hlo hhi => fam.hBox ⟨a.N, a.M', ℓ, a.hN2, a.hN_lt, hlo, hhi, a.hM'⟩)
      (fun ℓ hlo hhi idx hIdx => ora.Zof ⟨⟨a.N, a.M', ℓ, a.hN2, a.hN_lt, hlo, hhi, a.hM'⟩, idx, hIdx⟩)
      (fun ℓ hlo hhi idx hIdx => ora.hZ ⟨⟨a.N, a.M', ℓ, a.hN2, a.hN_lt, hlo, hhi, a.hM'⟩, idx, hIdx⟩)
      (fam.target a) (fam.hTarget a))
    mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmPhaseSumEval_timeOf (hTW : Model.TrefethenWeidemanInterface)
    {M₀ : ℕ} {hM₀ : 1024 ≤ M₀} {fam : PhaseBoxCircuitFamily M₀ hM₀}
    (ora : PhaseTermOracle M₀ hM₀ fam) (a : SummatoryInstance M₀) :
    (tmPhaseSumEval hTW ora).timeOf a =
      (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (tmPhaseSumInit M₀) (tmPhaseSumLoop ora))
        (tmPhaseSumShift M₀)) tmRoundHalfUp).timeOf a := rfl

private lemma tmPhaseSumEval_spaceOf (hTW : Model.TrefethenWeidemanInterface)
    {M₀ : ℕ} {hM₀ : 1024 ≤ M₀} {fam : PhaseBoxCircuitFamily M₀ hM₀}
    (ora : PhaseTermOracle M₀ hM₀ fam) (a : SummatoryInstance M₀) :
    (tmPhaseSumEval hTW ora).spaceOf a =
      (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (tmPhaseSumInit M₀) (tmPhaseSumLoop ora))
        (tmPhaseSumShift M₀)) tmRoundHalfUp).spaceOf a := rfl

attribute [irreducible] tmPhaseSumEval

/-- **Main Stage B3 Phase-Only Quadrature Evaluation Engine (`phaseSumEval_tm2`)**:
for any validated `PhaseBoxCircuitFamily M₀ hM₀` (`1024 ≤ M₀`), produces a deterministic `FinTM2`
machine `M : TM2Spec (eSummatoryInst (M₀ := M₀)) intBitEnc fam.target` running in subexponential bit
time `A_t * (M')^d_t * 2^(c_t * M' / √(log M'))` and polynomial working space `A_s * (M')^d_s`. -/
theorem phaseSumEval_tm2
    (hBTN : Model.BTNOracleTM2) (hTW : Model.TrefethenWeidemanInterface)
    {M₀ : ℕ} (hM₀ : 1024 ≤ M₀) (fam : PhaseBoxCircuitFamily M₀ hM₀) :
    ∃ (M : TM2Spec (eSummatoryInst (M₀ := M₀)) intBitEnc fam.target)
      (c_t : ℝ) (A_t d_t A_s d_s : ℕ),
      0 < c_t ∧
      ∀ a : SummatoryInstance M₀,
        (M.timeOf a : ℝ) ≤ (A_t : ℝ) * (a.M' : ℝ) ^ d_t *
          (2 : ℝ) ^ (c_t * (a.M' : ℝ) / Real.sqrt (Real.log (a.M' : ℝ))) ∧
        M.spaceOf a ≤ A_s * a.M' ^ d_s := by
  have ⟨ora⟩ := buildPhaseTermOracle hBTN hM₀ fam
  rcases polyTM2_phaseSumInitRaw with ⟨Ci, di, hInitP⟩
  rcases polyTM2_phaseSumGetShiftRaw with ⟨Cs, ds, hShP⟩
  set Cinit := Ci * 21 ^ di
  set Csh := Cs * 21 ^ ds
  set D0 := max (max di ds) (max (2 * stepDs ora) 4)
  set AsStep := stepAs ora * 40000 ^ stepDs ora + 50000000
  set AsLoop := 4 * AsStep + 100000
  set AsAll := 100 * (Cinit + Csh + AsLoop + 10 ^ 9)
  set DtLoop := evalDtLoop ora
  set DtAll := max D0 DtLoop
  set AtLoop := evalAtLoop ora
  set AtAll := 200 * (AtLoop + Cinit + Csh + AsAll + 2 * 10 ^ 17)
  exact ⟨tmPhaseSumEval hTW ora, ora.c_t, AtAll, DtAll, AsAll, D0, ora.hc_pos, fun a => by
  set M' := a.M'
  set s0 : PhaseLoopState M₀ := (a, ((1, 0), (0 : ℤ)))
  have hM1024 : 1024 ≤ M' := le_trans hM₀ a.hM'
  have hM16 : 16 ≤ M' := by omega
  have hM2 : 2 ≤ M' := by omega
  have hM1 : 1 ≤ M' := by omega
  have hSh := (phaseShift_bounds hM16).2
  have hInL : (eSummatoryInst a).length ≤ 20 * M' := (eSummatoryInst_len_bounds (by omega : 16 ≤ M₀) a).2
  have hInP1 : (sumRawEnc (sumInstToRaw a)).length + 1 ≤ 21 * M' := by
    change (eSummatoryInst a).length + 1 ≤ 21 * M'; omega
  have hInitT : (tmPhaseSumInit M₀).timeOf a ≤ Cinit * M' ^ di := by
    have hp := Nat.pow_le_pow_left hInP1 di; rw [mul_pow] at hp
    rw [(tmPhaseSumInit_ts M₀ a).1]
    simpa only [Cinit, mul_assoc] using le_trans (hInitP (sumInstToRaw a)).1 (Nat.mul_le_mul_left Ci hp)
  have hInitS : (tmPhaseSumInit M₀).spaceOf a ≤ Cinit * M' ^ di := by
    have hp := Nat.pow_le_pow_left hInP1 di; rw [mul_pow] at hp
    rw [(tmPhaseSumInit_ts M₀ a).2]
    simpa only [Cinit, mul_assoc] using le_trans (hInitP (sumInstToRaw a)).2 (Nat.mul_le_mul_left Ci hp)
  have hShT : (tmPhaseSumShift M₀).timeOf a ≤ Csh * M' ^ ds := by
    have hp := Nat.pow_le_pow_left hInP1 ds; rw [mul_pow] at hp
    rw [(tmPhaseSumShift_ts M₀ a).1]
    simpa only [Csh, mul_assoc] using le_trans (hShP (sumInstToRaw a)).1 (Nat.mul_le_mul_left Cs hp)
  have hShS : (tmPhaseSumShift M₀).spaceOf a ≤ Csh * M' ^ ds := by
    have hp := Nat.pow_le_pow_left hInP1 ds; rw [mul_pow] at hp
    rw [(tmPhaseSumShift_ts M₀ a).2]
    simpa only [Csh, mul_assoc] using le_trans (hShP (sumInstToRaw a)).2 (Nat.mul_le_mul_left Cs hp)
  have hLoopW0 : loopW s0 ≤ 2 * M' := by
    unfold loopW; dsimp only [s0]
    have h1 : (natEnc 1).length = 1 := rfl
    have h0 : (natEnc 0).length = 0 := rfl
    have hz : (intBitEnc 0).length = 1 := rfl
    rw [h1, h0, hz]; omega
  have hW0_le : phaseLoopW0 s0 ≤ 40000 * M' ^ 2 := by
    unfold phaseLoopW0
    have hsq : (loopW s0) ^ 2 ≤ 4 * M' ^ 2 := by
      calc (loopW s0) ^ 2 ≤ (2 * M') ^ 2 := Nat.pow_le_pow_left hLoopW0 2
        _ = 4 * M' ^ 2 := by ring
    calc 10000 * (loopW s0) ^ 2 ≤ 10000 * (4 * M' ^ 2) := Nat.mul_le_mul_left _ hsq
      _ = 40000 * M' ^ 2 := by ring
  have hM'1D : 1 ≤ M' ^ D0 := one_le_pow₀ hM1
  have hM'2D : M' ^ 2 ≤ M' ^ D0 :=
    Nat.pow_le_pow_right hM1 (le_trans (by decide : 2 ≤ 4) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hM'4D : M' ^ 4 ≤ M' ^ D0 :=
    Nat.pow_le_pow_right hM1 (le_trans (le_max_right _ _) (le_max_right _ _))
  have hM'1_D : M' ≤ M' ^ D0 := by
    simpa only [pow_one] using
      Nat.pow_le_pow_right hM1 (le_trans (by decide : 1 ≤ 4) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hInD : (eSummatoryInst a).length ≤ 20 * M' ^ D0 := le_trans hInL (Nat.mul_le_mul_left _ hM'1_D)
  have hInitT' : (tmPhaseSumInit M₀).timeOf a ≤ Cinit * M' ^ D0 :=
    le_trans hInitT (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (le_trans (le_max_left _ _) (le_max_left _ _))))
  have hInitS' : (tmPhaseSumInit M₀).spaceOf a ≤ Cinit * M' ^ D0 :=
    le_trans hInitS (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (le_trans (le_max_left _ _) (le_max_left _ _))))
  have hShT' : (tmPhaseSumShift M₀).timeOf a ≤ Csh * M' ^ D0 :=
    le_trans hShT (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (le_trans (le_max_right _ _) (le_max_left _ _))))
  have hShS' : (tmPhaseSumShift M₀).spaceOf a ≤ Csh * M' ^ D0 :=
    le_trans hShS (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (le_trans (le_max_right _ _) (le_max_left _ _))))
  have hS0Len : (phaseLoopStateEnc s0).length ≤ 120 * M' ^ D0 :=
    le_trans (phaseLoopStateEnc_len_le hM₀ s0) (by nlinarith only [hLoopW0, hM'1_D])
  have hAccNatLen : (natEnc (phaseLoopFinal ora s0).natAbs).length ≤ 8000 * M' ^ 2 + 40 :=
    phaseLoopFinal_start_natEnc_len ora a
  have hAccLen : (intBitEnc (phaseLoopFinal ora s0)).length ≤ 9000 * M' ^ D0 := by
    rw [intBitEnc_length]; nlinarith only [hAccNatLen, hM'2D, hM'1D]
  have hShLen : (natEnc (phaseShift M')).length ≤ 6000 * M' ^ D0 :=
    le_trans (natEnc_length_le_self _) (le_trans hSh (Nat.mul_le_mul_left _ hM'2D))
  have hStepS_le : phaseLoopStepS ora s0 ≤ AsStep * M' ^ D0 := by
    unfold phaseLoopStepS
    have hpow : (phaseLoopW0 s0) ^ stepDs ora ≤ 40000 ^ stepDs ora * M' ^ (2 * stepDs ora) := by
      calc (phaseLoopW0 s0) ^ stepDs ora ≤ (40000 * M' ^ 2) ^ stepDs ora := Nat.pow_le_pow_left hW0_le _
        _ = 40000 ^ stepDs ora * (M' ^ 2) ^ stepDs ora := mul_pow _ _ _
        _ = 40000 ^ stepDs ora * M' ^ (2 * stepDs ora) := by rw [← pow_mul]
    have hD2 : M' ^ (2 * stepDs ora) ≤ M' ^ D0 :=
      Nat.pow_le_pow_right hM1 (le_trans (le_max_left _ _) (le_max_right _ _))
    have h1 : stepAs ora * (phaseLoopW0 s0) ^ stepDs ora ≤ (stepAs ora * 40000 ^ stepDs ora) * M' ^ D0 := by
      simpa only [mul_assoc] using Nat.mul_le_mul_left (stepAs ora) (le_trans hpow (Nat.mul_le_mul_left _ hD2))
    have hW' : phaseLoopW0 s0 ≤ 40000 * M' ^ D0 := le_trans hW0_le (Nat.mul_le_mul_left _ hM'2D)
    have hAs : AsStep * M' ^ D0 = (stepAs ora * 40000 ^ stepDs ora) * M' ^ D0 + 50000000 * M' ^ D0 := by
      dsimp only [AsStep]; ring
    linarith only [h1, hW', hM'1D, hAs]
  have hLoopS : (tmPhaseSumLoop ora).spaceOf s0 ≤ AsLoop * M' ^ D0 := by
    rw [tmPhaseSumLoop_spaceOf]
    have hmax : max (phaseLoopStepS ora s0) (max (phaseLoopStateEnc s0).length (intBitEnc (phaseLoopFinal ora s0)).length) ≤
        AsStep * M' ^ D0 + 10000 * M' ^ D0 :=
      max_le (by linarith only [hStepS_le, hM'1D])
        (max_le (by have := Nat.zero_le (AsStep * M' ^ D0); linarith only [hS0Len, hM'1D, this])
          (by have := Nat.zero_le (AsStep * M' ^ D0); linarith only [hAccLen, hM'1D, this]))
    have hAsL : AsLoop * M' ^ D0 = 4 * (AsStep * M' ^ D0) + 100000 * M' ^ D0 := by dsimp only [AsLoop]; ring
    have h0 : 0 ≤ AsStep * M' ^ D0 := Nat.zero_le _
    linarith only [hmax, hS0Len, hAccLen, hM'1D, hAsL, h0]
  have hRndW : (natEnc (phaseLoopFinal ora s0).natAbs).length + phaseShift M' + 1 ≤ 20000 * M' ^ 2 := by
    have hM2_1 : 1 ≤ M' ^ 2 := one_le_pow₀ hM1
    nlinarith only [hAccNatLen, hSh, hM2_1, hM1024]
  have hRndC := tmRoundHalfUp_cost (phaseLoopFinal ora s0, phaseShift M')
  have hRndT : tmRoundHalfUp.timeOf (phaseLoopFinal ora s0, phaseShift M') ≤ 10 ^ 17 * M' ^ D0 := by
    have hsq : ((natEnc (phaseLoopFinal ora s0).natAbs).length + phaseShift M' + 1) ^ 2 ≤ 4 * 10 ^ 8 * M' ^ 4 := by
      calc _ ≤ (20000 * M' ^ 2) ^ 2 := Nat.pow_le_pow_left hRndW 2
        _ = 4 * 10 ^ 8 * M' ^ 4 := by ring
    have hsqD := Nat.mul_le_mul_left (11 * 10 ^ 7) (le_trans hsq (Nat.mul_le_mul_left _ hM'4D))
    linarith only [hRndC.1, hsqD, hM'1D]
  have hRndS : tmRoundHalfUp.spaceOf (phaseLoopFinal ora s0, phaseShift M') ≤ 3 * 10 ^ 8 * M' ^ D0 := by
    have hWD := Nat.mul_le_mul_left 10000 (le_trans hRndW (Nat.mul_le_mul_left _ hM'2D))
    linarith only [hRndC.2, hWD, hM'1D]
  have hOutLen : (intBitEnc (roundHalfUp (phaseLoopFinal ora s0) (phaseShift M'))).length ≤ 3 * 10 ^ 8 * M' ^ D0 :=
    le_trans (tm2Spec_output_length_le_spaceOf tmRoundHalfUp (phaseLoopFinal ora s0, phaseShift M')) hRndS
  have hPairL : (pairBitEnc intBitEnc natEnc (phaseLoopFinal ora s0, phaseShift M')).length ≤
      2 * (9000 * M' ^ D0) + 6000 * M' ^ D0 + 2 * M' ^ D0 := by
    rw [pairBitEnc_length]; dsimp only; linarith only [hAccLen, hShLen, hM'1D]
  have hAccS : (TM2Spec.comp (tmPhaseSumInit M₀) (tmPhaseSumLoop ora)).spaceOf a ≤
      Cinit * M' ^ D0 + AsLoop * M' ^ D0 + 2 * (20 * M' ^ D0) + 120 * M' ^ D0 +
      2 * (9000 * M' ^ D0) + M' ^ D0 := by
    have h := tm2Spec_comp_spaceOf_le (tmPhaseSumInit M₀) (tmPhaseSumLoop ora) a
    linarith only [h, hInitS', hLoopS, hInD, hS0Len, hAccLen, hM'1D]
  have hPairS : (TM2Spec.pair (TM2Spec.comp (tmPhaseSumInit M₀) (tmPhaseSumLoop ora))
      (tmPhaseSumShift M₀)).spaceOf a ≤
      Cinit * M' ^ D0 + Csh * M' ^ D0 + AsLoop * M' ^ D0 + 80000 * M' ^ D0 := by
    have h := tm2Spec_pair_spaceOf_le (TM2Spec.comp (tmPhaseSumInit M₀) (tmPhaseSumLoop ora))
      (tmPhaseSumShift M₀) a
    linarith only [h, hAccS, hShS', hInD, hAccLen, hShLen, hPairL, hM'1D]
  have hAsAll_eq : AsAll * M' ^ D0 = 100 * (Cinit * M' ^ D0) + 100 * (Csh * M' ^ D0) +
      100 * (AsLoop * M' ^ D0) + 100 * (10 ^ 9 * M' ^ D0) := by dsimp only [AsAll]; ring
  have h0_s : 0 ≤ Cinit * M' ^ D0 ∧ 0 ≤ Csh * M' ^ D0 ∧ 0 ≤ AsLoop * M' ^ D0 :=
    ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  have hSpace : (tmPhaseSumEval hTW ora).spaceOf a ≤ AsAll * M' ^ D0 := by
    rw [tmPhaseSumEval_spaceOf]
    have h := tm2Spec_comp_spaceOf_le (TM2Spec.pair (TM2Spec.comp (tmPhaseSumInit M₀) (tmPhaseSumLoop ora))
      (tmPhaseSumShift M₀)) tmRoundHalfUp a
    linarith only [h, hPairS, hRndS, hInD, hPairL, hOutLen, hM'1D, hAsAll_eq, h0_s.1, h0_s.2.1, h0_s.2.2]
  constructor
  · -- Time bound
    set E := (2 : ℝ) ^ (ora.c_t * (M' : ℝ) / Real.sqrt (Real.log (M' : ℝ)))
    have hE1 : (1 : ℝ) ≤ E := one_le_two_rpow_subexp ora.hc_pos hM2
    have hE0 : (0 : ℝ) ≤ E := by linarith only [hE1]
    have hM'r1 : (1 : ℝ) ≤ (M' : ℝ) := by exact_mod_cast hM1
    have hFullNat : (tmPhaseSumEval hTW ora).timeOf a ≤ 8 * (tmPhaseSumLoop ora).timeOf s0 +
        (8 * Cinit + 4 * Csh + 2 * 10 ^ 17 + 10 ^ 10) * M' ^ D0 := by
      rw [tmPhaseSumEval_timeOf, tm2Spec_comp_timeOf, tm2Spec_pair_timeOf, tm2Spec_comp_timeOf]
      have hring : (8 * Cinit + 4 * Csh + 2 * 10 ^ 17 + 10 ^ 10) * M' ^ D0 =
          8 * (Cinit * M' ^ D0) + 4 * (Csh * M' ^ D0) + 2 * (10 ^ 17 * M' ^ D0) + 10 ^ 10 * M' ^ D0 := by ring
      linarith only [hInitT', hShT', hRndT, hInD, hS0Len, hAccLen, hShLen, hPairL, hOutLen, hM'1D, hring]
    have hLoopT_R : ((tmPhaseSumLoop ora).timeOf s0 : ℝ) ≤ (AtLoop : ℝ) * (M' : ℝ) ^ DtAll * E := by
      have hL := phaseSumLoop_time_bound ora a
      have hpow : (M' : ℝ) ^ DtLoop ≤ (M' : ℝ) ^ DtAll := pow_le_pow_right₀ hM'r1 (le_max_right _ _)
      exact le_trans hL (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)) hE0)
    have hRest_R : (((8 * Cinit + 4 * Csh + 2 * 10 ^ 17 + 10 ^ 10) * M' ^ D0 : ℕ) : ℝ) ≤
        ((8 * Cinit + 4 * Csh + 2 * 10 ^ 17 + 10 ^ 10 : ℕ) : ℝ) * (M' : ℝ) ^ DtAll * E := by
      rw [Nat.cast_mul, Nat.cast_pow]
      have h1 : (M' : ℝ) ^ D0 ≤ (M' : ℝ) ^ DtAll := pow_le_pow_right₀ hM'r1 (le_max_left _ _)
      have hc0 : (0 : ℝ) ≤ ((8 * Cinit + 4 * Csh + 2 * 10 ^ 17 + 10 ^ 10 : ℕ) : ℝ) := Nat.cast_nonneg _
      exact le_trans (mul_le_mul_of_nonneg_left h1 hc0)
        (le_mul_of_one_le_right (mul_nonneg hc0 (pow_nonneg (Nat.cast_nonneg _) _)) hE1)
    have hFull_R : ((tmPhaseSumEval hTW ora).timeOf a : ℝ) ≤ 8 * ((tmPhaseSumLoop ora).timeOf s0 : ℝ) +
        (((8 * Cinit + 4 * Csh + 2 * 10 ^ 17 + 10 ^ 10) * M' ^ D0 : ℕ) : ℝ) := by
      exact_mod_cast hFullNat
    have hAtAll_nat : AtAll = 200 * AtLoop + 200 * Cinit + 200 * Csh + 200 * AsAll + 400 * 10 ^ 17 := by
      dsimp only [AtAll]; ring
    have hAtAll_eq : (AtAll : ℝ) * (M' : ℝ) ^ DtAll * E =
        200 * ((AtLoop : ℝ) * (M' : ℝ) ^ DtAll * E) +
        200 * ((Cinit : ℝ) * (M' : ℝ) ^ DtAll * E) +
        200 * ((Csh : ℝ) * (M' : ℝ) ^ DtAll * E) +
        200 * ((AsAll : ℝ) * (M' : ℝ) ^ DtAll * E) +
        400 * (10 ^ 17 : ℝ) * ((M' : ℝ) ^ DtAll * E) := by
      rw [hAtAll_nat]; push_cast; ring
    have hRest_split : ((8 * Cinit + 4 * Csh + 2 * 10 ^ 17 + 10 ^ 10 : ℕ) : ℝ) * (M' : ℝ) ^ DtAll * E =
        8 * ((Cinit : ℝ) * (M' : ℝ) ^ DtAll * E) + 4 * ((Csh : ℝ) * (M' : ℝ) ^ DtAll * E) +
        (2 * 10 ^ 17 + 10 ^ 10 : ℝ) * ((M' : ℝ) ^ DtAll * E) := by push_cast; ring
    have hME : (0 : ℝ) ≤ (M' : ℝ) ^ DtAll * E := mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hE0
    have hP1 : (0 : ℝ) ≤ (AtLoop : ℝ) * (M' : ℝ) ^ DtAll * E := by rw [mul_assoc]; exact mul_nonneg (Nat.cast_nonneg _) hME
    have hP2 : (0 : ℝ) ≤ (Cinit : ℝ) * (M' : ℝ) ^ DtAll * E := by rw [mul_assoc]; exact mul_nonneg (Nat.cast_nonneg _) hME
    have hP3 : (0 : ℝ) ≤ (Csh : ℝ) * (M' : ℝ) ^ DtAll * E := by rw [mul_assoc]; exact mul_nonneg (Nat.cast_nonneg _) hME
    have hP4 : (0 : ℝ) ≤ (AsAll : ℝ) * (M' : ℝ) ^ DtAll * E := by rw [mul_assoc]; exact mul_nonneg (Nat.cast_nonneg _) hME
    linarith only [hFull_R, hLoopT_R, hRest_R, hAtAll_eq, hRest_split, hME, hP1, hP2, hP3, hP4]
  · exact hSpace⟩

/-! ## Section 2: Shared Strict-IO `NatGe2` Wrappers (`intBitEnc` and `natBitEnc`) -/

private noncomputable def ptmRawBitsToSumRawInstB3 (M₀ : ℕ) :
    PTM2 (fun l : List Bool => l) sumRawEnc
      (fun l =>
        let n := bitsToNatList l
        let z := List.replicate (natEnc n).length false ++ List.replicate (M₀ + 1) false
        ((n, z.length), z)) :=
  let mN := ptmRawToBoolList.comp ptmBitsToNatList
  let mZN := mN.comp ptmZerosOfNat
  let mZConst := PTM2.const (fun l : List Bool => l) boolListBitEnc (List.replicate (M₀ + 1) false)
  let mWBus := (mZN.pair mZConst).comp (PTM2.listAppend boolBitEnc false)
  let mM' := mWBus.comp (PTM2.listLength boolBitEnc false)
  ((mN.pair mM').pair mWBus).weaken (fun _ => rfl)
attribute [irreducible] ptmRawBitsToSumRawInstB3

noncomputable def tmNatGe2ToSumInstB3 (M₀ : ℕ) :
    TM2Spec encodeNatGe2 (eSummatoryInst (M₀ := M₀)) (natGe2ToSumInst M₀) :=
  tmReencOut
    (tmComap (ptmRawBitsToSumRawInstB3 M₀).spec encodeNatGe2 (fun _ => rfl))
    (natGe2ToSumInst M₀) (fun x => by
      have hn : bitsToNatList (encodeNatGe2 x) = x.N :=
        bitsToNatList_fixedWidthBits (natGe2_N_lt_two_pow x)
      have hrep : List.replicate (natEnc x.N).length false ++ List.replicate (M₀ + 1) false =
          List.replicate ((natEnc x.N).length + M₀ + 1) false := by
        rw [← List.replicate_add]; congr 1
      change sumRawEnc
        ((bitsToNatList (encodeNatGe2 x),
          (List.replicate (natEnc (bitsToNatList (encodeNatGe2 x))).length false ++
            List.replicate (M₀ + 1) false).length),
          List.replicate (natEnc (bitsToNatList (encodeNatGe2 x))).length false ++
            List.replicate (M₀ + 1) false) = eSummatoryInst (natGe2ToSumInst M₀ x)
      rw [hn, hrep, List.length_replicate]; rfl)
attribute [irreducible] tmNatGe2ToSumInstB3

private lemma tmNatGe2ToSumInstB3_poly (M₀ : ℕ) :
    ∃ C d, ∀ x : NatGe2,
      (tmNatGe2ToSumInstB3 M₀).timeOf x ≤ C * x.M ^ d ∧
      (tmNatGe2ToSumInstB3 M₀).spaceOf x ≤ C * x.M ^ d := by
  obtain ⟨Cr, dr, hR⟩ := (ptmRawBitsToSumRawInstB3 M₀).poly
  refine ⟨Cr * 2 ^ dr, dr, fun x => ?_⟩
  have hM3 : 3 ≤ x.M := le_max_left 3 _
  have hLen : (encodeNatGe2 x).length + 1 ≤ 2 * x.M := by rw [natGe2_enc_len]; omega
  have hPow : ((encodeNatGe2 x).length + 1) ^ dr ≤ 2 ^ dr * x.M ^ dr := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hLen dr
  unfold tmNatGe2ToSumInstB3
  rw [tmReencOut_timeOf, tmReencOut_spaceOf, tmComap_timeOf, tmComap_spaceOf]
  have hc := hR (encodeNatGe2 x)
  exact ⟨le_trans hc.1 (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left Cr hPow),
         le_trans hc.2 (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left Cr hPow)⟩

/-- Generic strict-IO subexponential wrapper from a `SummatoryInstance M₀` machine over any output
encoding `eOut` (instantiated below for both `intBitEnc` and `natBitEnc`). -/
theorem remark1_enc_from_inst_machine
    {M₀ : ℕ} (hM₀ : 16 ≤ M₀)
    {β : Type} (eOut : β → List Bool)
    {target : NatGe2 → β}
    (M_inst : TM2Spec (eSummatoryInst (M₀ := M₀)) eOut (fun a => target ⟨a.N, a.hN2⟩))
    {c_t : ℝ} (hc_pos : 0 < c_t) (A_t d_t A_s d_s : ℕ)
    (hInst : ∀ a : SummatoryInstance M₀,
      (M_inst.timeOf a : ℝ) ≤ (A_t : ℝ) * (a.M' : ℝ) ^ d_t *
        (2 : ℝ) ^ (c_t * (a.M' : ℝ) / Real.sqrt (Real.log (a.M' : ℝ))) ∧
      M_inst.spaceOf a ≤ A_s * a.M' ^ d_s)
    (hTargetLen : ∀ x : NatGe2, (eOut (target x)).length ≤ 3 * x.M + 3) :
    ∃ M : TM2ComputableInTimeSpace encodeNatGe2 eOut target,
      TM2IODiscipline M.tm ∧
      ∃ C_t C_s : ℝ, ∃ d_s' : ℕ, 0 < C_t ∧ 0 < C_s ∧
        ∀ x : NatGe2,
          (M.time (encodeNatGe2 x).length : ℝ) ≤
            (2 : ℝ) ^ (C_t * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
          (M.space (encodeNatGe2 x).length : ℝ) ≤ C_s * (x.M : ℝ) ^ d_s' := by
  obtain ⟨Cq, dq, hQ⟩ := tmNatGe2ToSumInstB3_poly M₀
  let M_raw : TM2Spec encodeNatGe2 eOut target :=
    (TM2Spec.comp (tmNatGe2ToSumInstB3 M₀) M_inst).weaken (fun _ => rfl) _ _ (fun _ => le_rfl) (fun _ => le_rfl)
  let d_all := max (max d_t dq) (max d_s 2)
  let A_time := 10 * (A_t + Cq + 100)
  obtain ⟨C_abs, hCabs_pos, hAbs⟩ := subexp_time_absorb A_time d_all c_t hc_pos 1 (M₀ + 1)
  let C_sp := 20 * (A_s + Cq + 100) * (M₀ + 2) ^ (d_all + 1)
  refine strictIO_of_tm2Spec_subexp M_raw (fun x => x.M) (fun x => by have : 3 ≤ x.M := le_max_left 3 _; omega)
    _root_.id (fun x => natGe2_enc_len x) 1 (fun x => by rw [natGe2_enc_len]; omega)
    hCabs_pos 1 0 C_sp (d_all + 1) ?_ ?_
  · intro x
    set a := natGe2ToSumInst M₀ x
    have hM2 : 2 ≤ x.M := by have : 3 ≤ x.M := le_max_left 3 _; omega
    have hM'2 : 2 ≤ a.M' := by have := le_trans hM₀ a.hM'; omega
    have hM'_le : a.M' ≤ 1 * x.M + (M₀ + 1) := by
      have := natGe2_natEnc_len_le_M x; dsimp only [a, natGe2ToSumInst]; omega
    have hM_le_M' : x.M ≤ a.M' := by
      have hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
      have hlen : x.M ≤ (natEnc x.N).length + 3 := by
        unfold NatGe2.M bitLen
        have hlt : x.N < 2 ^ (natEnc x.N).length := lt_two_pow_natEnc_length x.N
        have hlog : Nat.log 2 x.N < (natEnc x.N).length :=
          (Nat.log_lt_iff_lt_pow (by decide) (by have := x.hN; omega)).mpr hlt
        omega
      dsimp only [a, natGe2ToSumInst]; omega
    have hInL : (encodeNatGe2 x).length = x.M := natGe2_enc_len x
    have hMidL : (eSummatoryInst a).length ≤ 20 * a.M' := (eSummatoryInst_len_bounds hM₀ a).2
    have hOutL : (eOut (target x)).length ≤ 3 * x.M + 3 := hTargetLen x
    have hInst_x := hInst a; have hQ_x := hQ x
    have hExp_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (c_t * (a.M' : ℝ) / Real.sqrt (Real.log (a.M' : ℝ))) :=
      one_le_two_rpow_subexp hc_pos hM'2
    have hM'r1 : (1 : ℝ) ≤ (a.M' : ℝ) := by exact_mod_cast (show 1 ≤ a.M' by omega)
    have hM'pow_t : (a.M' : ℝ) ^ d_t ≤ (a.M' : ℝ) ^ d_all :=
      pow_le_pow_right₀ hM'r1 (le_trans (le_max_left _ _) (le_max_left _ _))
    have hQpow_le : x.M ^ dq ≤ a.M' ^ d_all :=
      le_trans (Nat.pow_le_pow_left hM_le_M' dq)
        (Nat.pow_le_pow_right (by omega) (le_trans (le_max_right _ _) (le_max_left _ _)))
    have hM'1_le : a.M' ≤ a.M' ^ d_all := by
      simpa [pow_one] using Nat.pow_le_pow_right (show 1 ≤ a.M' by omega)
        (le_trans (by omega : 1 ≤ 2) (le_trans (le_max_right _ _) (le_max_right _ _)))
    have h1pow : 1 ≤ a.M' ^ d_all := one_le_pow₀ (by omega)
    have hComp : M_raw.timeOf x = 2 * (tmNatGe2ToSumInstB3 M₀).timeOf x + 2 * M_inst.timeOf a +
        4 * (encodeNatGe2 x).length + 4 * (eSummatoryInst a).length + 4 * (eOut (target x)).length + 18 :=
      tm2Spec_comp_timeOf (tmNatGe2ToSumInstB3 M₀) M_inst x
    have hRest_nat : 2 * (tmNatGe2ToSumInstB3 M₀).timeOf x + 4 * (encodeNatGe2 x).length +
        4 * (eSummatoryInst a).length + 4 * (eOut (target x)).length + 18 ≤
        (2 * Cq + 200) * a.M' ^ d_all := by
      have hCq : Cq * x.M ^ dq ≤ Cq * a.M' ^ d_all := Nat.mul_le_mul_left Cq hQpow_le
      have hring : (2 * Cq + 200) * a.M' ^ d_all = 2 * (Cq * a.M' ^ d_all) + 200 * a.M' ^ d_all := by ring
      omega
    have hInst_r : (M_inst.timeOf a : ℝ) ≤ (A_t : ℝ) * (a.M' : ℝ) ^ d_all *
        (2 : ℝ) ^ (c_t * (a.M' : ℝ) / Real.sqrt (Real.log (a.M' : ℝ))) :=
      le_trans hInst_x.1 (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hM'pow_t (Nat.cast_nonneg _)) (le_trans zero_le_one hExp_ge1))
    have hRest_r : (2 * ((tmNatGe2ToSumInstB3 M₀).timeOf x : ℝ) + 4 * (encodeNatGe2 x).length +
        4 * (eSummatoryInst a).length + 4 * (eOut (target x)).length + 18) ≤
        ((2 * Cq + 200 : ℕ) : ℝ) * (a.M' : ℝ) ^ d_all *
          (2 : ℝ) ^ (c_t * (a.M' : ℝ) / Real.sqrt (Real.log (a.M' : ℝ))) := by
      have hcast : (2 * ((tmNatGe2ToSumInstB3 M₀).timeOf x : ℝ) + 4 * (encodeNatGe2 x).length +
          4 * (eSummatoryInst a).length + 4 * (eOut (target x)).length + 18) ≤
          ((2 * Cq + 200 : ℕ) : ℝ) * (a.M' : ℝ) ^ d_all := by exact_mod_cast hRest_nat
      have hnn : (0 : ℝ) ≤ ((2 * Cq + 200 : ℕ) : ℝ) * (a.M' : ℝ) ^ d_all :=
        mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
      nlinarith only [hcast, hExp_ge1, hnn]
    have hT_nat : (M_raw.timeOf x : ℝ) ≤
        (A_time : ℝ) * (a.M' : ℝ) ^ d_all * (2 : ℝ) ^ (c_t * (a.M' : ℝ) / Real.sqrt (Real.log (a.M' : ℝ))) := by
      have hEqR : (M_raw.timeOf x : ℝ) = 2 * ((tmNatGe2ToSumInstB3 M₀).timeOf x : ℝ) + 2 * (M_inst.timeOf a : ℝ) +
          4 * (encodeNatGe2 x).length + 4 * (eSummatoryInst a).length + 4 * (eOut (target x)).length + 18 := by
        exact_mod_cast hComp
      have hcoeff : 2 * (A_t : ℝ) + ((2 * Cq + 200 : ℕ) : ℝ) ≤ (A_time : ℝ) := by
        dsimp only [A_time]; push_cast; linarith
      have hfac_nn : (0 : ℝ) ≤ (a.M' : ℝ) ^ d_all * (2 : ℝ) ^ (c_t * (a.M' : ℝ) / Real.sqrt (Real.log (a.M' : ℝ))) :=
        mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (le_trans zero_le_one hExp_ge1)
      rw [hEqR]; nlinarith only [hInst_r, hRest_r, hcoeff, hfac_nn]
    simpa only [Nat.cast_one, pow_zero, mul_one, one_mul] using le_trans hT_nat (hAbs x.M a.M' hM2 hM'2 hM'_le)
  · intro x
    set a := natGe2ToSumInst M₀ x
    have hM3 : 3 ≤ x.M := le_max_left 3 _
    have hM1 : 1 ≤ x.M := by omega
    have hM'_mul : a.M' ≤ (M₀ + 2) * x.M := by
      have := natGe2_natEnc_len_le_M x; dsimp only [a, natGe2ToSumInst]; nlinarith
    have hInL : (encodeNatGe2 x).length = x.M := natGe2_enc_len x
    have hMidL : (eSummatoryInst a).length ≤ 20 * a.M' := (eSummatoryInst_len_bounds hM₀ a).2
    have hOutL : (eOut (target x)).length ≤ 3 * x.M + 3 := hTargetLen x
    have hInst_x := hInst a; have hQ_x := hQ x
    have hComp : M_raw.spaceOf x ≤ (tmNatGe2ToSumInstB3 M₀).spaceOf x + M_inst.spaceOf a +
        2 * (encodeNatGe2 x).length + (eSummatoryInst a).length + 2 * (eOut (target x)).length + 1 :=
      tm2Spec_comp_spaceOf_le (tmNatGe2ToSumInstB3 M₀) M_inst x
    set U := (M₀ + 2) ^ (d_all + 1) * x.M ^ (d_all + 1)
    have hM'pow_s : a.M' ^ d_s ≤ U := by
      have h1 := Nat.pow_le_pow_left hM'_mul d_s; rw [mul_pow] at h1
      exact le_trans h1 (Nat.mul_le_mul
        (Nat.pow_le_pow_right (by omega) (by dsimp only [d_all]; omega))
        (Nat.pow_le_pow_right hM1 (by dsimp only [d_all]; omega)))
    have hQpow_s : x.M ^ dq ≤ U :=
      le_trans (Nat.pow_le_pow_right hM1 (by dsimp only [d_all]; omega))
        (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by omega)))
    have hM_s : x.M ≤ U :=
      le_trans (by simpa [pow_one] using Nat.pow_le_pow_right hM1 (show 1 ≤ d_all + 1 by omega))
        (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by omega)))
    have hM'_s : a.M' ≤ U := by
      have h1 := Nat.pow_le_pow_right (show 1 ≤ M₀ + 2 by omega) (show 1 ≤ d_all + 1 by omega)
      have h2 := Nat.pow_le_pow_right hM1 (show 1 ≤ d_all + 1 by omega)
      rw [pow_one] at h1 h2; exact le_trans hM'_mul (Nat.mul_le_mul h1 h2)
    have hU1 : 1 ≤ U := le_trans hM1 hM_s
    have hAs : M_inst.spaceOf a ≤ A_s * U := le_trans hInst_x.2 (Nat.mul_le_mul_left A_s hM'pow_s)
    have hCq : (tmNatGe2ToSumInstB3 M₀).spaceOf x ≤ Cq * U := le_trans hQ_x.2 (Nat.mul_le_mul_left Cq hQpow_s)
    have hCsU : C_sp * x.M ^ (d_all + 1) = 20 * (A_s * U) + 20 * (Cq * U) + 2000 * U := by
      dsimp only [C_sp, U]; ring
    rw [hCsU]; omega

end PrimeDirichletTM2.TM2.MultSummatory
