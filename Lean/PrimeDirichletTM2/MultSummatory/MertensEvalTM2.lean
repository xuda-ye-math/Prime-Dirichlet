import PrimeDirichletTM2.MultSummatory.PhaseSumEvalTM2
import PrimeDirichletTM2.MultSummatory.MertensBoxCircuitTM2

/-!
# End-to-End Mertens Function `M(N)` Evaluation Machine (`MertensEvalTM2`)

Instantiates the Stage B3 phase-only quadrature evaluation engine (`phaseSumEval_tm2`) with the
Stage B2 Mertens dyadic-box base circuit family (`MertensBoxCircuitTM2`) and adds the boundary term
`+ 1` (`μ(1) = 1`) to prove the 1st conjunct of `Model.Remark1_MultSummatory`:
- **`remark1_mertensSum_tm2`**: deterministic `FinTM2` machine with `TM2IODiscipline` computing
  `mertensSum x.N = ∑_{n ≤ N} μ(n)` (encoded via `Model.intBitEnc`) in bit time
  `2^(O(M / √(log M)))` and working space `poly(M)`.
-/

open scoped Classical BigOperators
open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory PrimeDirichletTM2.QuadratureMath
open PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines PrimeDirichletTM2.TM2.BTNEngine
open PrimeDirichletTM2.TM2.ArithSubroutines PrimeDirichletTM2.TM2.SubexpLeastPrime
open PrimeDirichletTM2.TM2.AffineCounting
open PrimeDirichletTM2.BTNMath PrimeDirichletTM2.BTNMath.CircuitState

namespace PrimeDirichletTM2.TM2.MultSummatory

set_option Elab.async false

/-! ## Section 1: Pure Identities and `[irreducible]` `+ 1` Post-Processor -/

private lemma mertensSum_eq_one_add_Icc2 {N : ℕ} (hN : 2 ≤ N) :
    mertensSum N = 1 + ∑ d ∈ Finset.Icc 2 N, (ArithmeticFunction.moebius d : ℤ) := by
  unfold mertensSum
  have hIcc : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp), ArithmeticFunction.moebius_apply_one]

private lemma mertensSum_natAbs_le (N : ℕ) : (mertensSum N).natAbs ≤ N := by
  unfold mertensSum
  have hle : ∀ (S : Finset ℕ) (f : ℕ → ℤ),
      (∑ i ∈ S, f i).natAbs ≤ ∑ i ∈ S, (f i).natAbs := fun S f => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx]
      exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)
  calc (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℤ)).natAbs
      ≤ ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℤ).natAbs := hle _ _
    _ ≤ ∑ _n ∈ Finset.Icc 1 N, (1 : ℕ) := by
        refine Finset.sum_le_sum fun n _ => ?_
        have hsq : (ArithmeticFunction.moebius n : ℤ) ^ 2 = if Squarefree n then 1 else 0 :=
          ArithmeticFunction.moebius_sq
        have h2 := congrArg Int.natAbs hsq
        rw [Int.natAbs_pow] at h2
        by_cases hsf : Squarefree n
        · simp only [hsf, ↓reduceIte, Int.natAbs_one] at h2; nlinarith
        · simp only [hsf, ↓reduceIte, Int.natAbs_zero] at h2; nlinarith
    _ = (Finset.Icc 1 N).card := by simp
    _ = N := by simp

private noncomputable def ptmIntAddOne : PTM2 intBitEnc intBitEnc (fun z : ℤ => (1 : ℤ) + z) :=
  ((PTM2.const intBitEnc intBitEnc (1 : ℤ)).pair (PTM2.id intBitEnc)).comp PTM2.intAdd
private noncomputable def tmIntAddOne := ptmIntAddOne.spec
private lemma polyTM2_intAddOne : PolyTM2 tmIntAddOne := ptmIntAddOne.poly
attribute [irreducible] tmIntAddOne

private lemma mem_baseSupport_gatesSat_mert {D : CircuitDesc} {w : Fin D.nWires → Bool}
    (hw : w ∈ baseSupport D) : GatesSat D.gates (extendWire D w) := by
  unfold baseSupport at hw
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
  intro g hg
  obtain ⟨i, rfl⟩ := List.get_of_mem hg
  have hi := hw i; rwa [CircuitDesc.readGate_eq_map] at hi

/-! ## Section 2: Instantiating `PhaseBoxCircuitFamily` for Mertens and Proving `remark1_mertensSum_tm2` -/

private def phaseBoxToMertInst {M₀ M₀_m : ℕ} (hle : M₀_m ≤ M₀) (b : PhaseBoxInst M₀) :
    MertensBoxInstance M₀_m where
  N := b.N
  M' := b.M'
  ℓ_d := b.ℓ_d
  hN2 := b.hN2
  hN_lt := b.hN_lt
  hℓd_lo := b.hℓd_lo
  hℓd_hi := b.hℓd_hi
  hM' := le_trans hle b.hM'

private noncomputable def tmMertBase {M₀_m : ℕ} (hM₀_m : 16 ≤ M₀_m) :
    TM2Spec (ePhaseBoxInst (M₀ := max 1024 M₀_m)) circuitDescEnc
      (fun b => mertensBoxCircuitDesc (phaseBoxToMertInst (le_max_right 1024 M₀_m) b)) :=
  let mBuild := (tmBuildMertensBoxCircuit hM₀_m).pullback (phaseBoxToMertInst (le_max_right 1024 M₀_m))
    (fun _ => rfl) (fun _ => rfl)
  let mRaw := TM2Spec.comp mBuild (TM2Spec.fst circuitDescEnc BTNEngine.natListBitEnc)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmMertBase_poly {M₀_m C_b d_b : ℕ} (hM₀_m : 16 ≤ M₀_m)
    (hPoly : ∀ a : MertensBoxInstance M₀_m,
      (tmBuildMertensBoxCircuit hM₀_m).timeOf a ≤ C_b * a.M' ^ d_b ∧
      (tmBuildMertensBoxCircuit hM₀_m).spaceOf a ≤ C_b * a.M' ^ d_b) :
    PolySize (fun b : PhaseBoxInst (max 1024 M₀_m) => b.M') (tmMertBase hM₀_m) := by
  let M₀ := max 1024 M₀_m
  have hM₀ : 1024 ≤ M₀ := le_max_left 1024 M₀_m
  let lift : PhaseBoxInst M₀ → MertensBoxInstance M₀_m := phaseBoxToMertInst (le_max_right 1024 M₀_m)
  have hSize2 : ∀ b : PhaseBoxInst M₀, 2 ≤ b.M' := fun b => by have := le_trans hM₀ b.hM'; omega
  have hInL : ∀ b : PhaseBoxInst M₀, (ePhaseBoxInst b).length ≤ 100 * b.M' ^ 1 := fun b => by
    have h := (ePhaseBoxInst_len_bounds (by omega : 16 ≤ M₀) b).2; rw [pow_one]; omega
  let mBuild := (tmBuildMertensBoxCircuit hM₀_m).pullback lift (fun _ => rfl) (fun _ => rfl)
  have hpBuild : PolySize (fun b : PhaseBoxInst M₀ => b.M') mBuild :=
    ⟨C_b, d_b, fun b => hPoly (lift b)⟩
  obtain ⟨C, d, h⟩ := polySize_comp_polyTM2 hSize2 hInL hpBuild (PolyTM2.fst circuitDescEnc BTNEngine.natListBitEnc)
  exact ⟨C, d, fun b => h b⟩

attribute [irreducible] tmMertBase

private noncomputable def mertensPhaseFamily (hL : Model.UnconditionalLinnik5)
    {M₀_m C_edge C_b d_b : ℕ} (hM₀_m : 16 ≤ M₀_m)
    (hSum : ∀ a : MertensBoxInstance M₀_m,
      (mertensBoxCircuitDesc a).IsIndicator ∧
      (mertensBoxCircuitDesc a).AllWiresUsed ∧
      (mertensBoxCircuitDesc a).edgeCount ≤ C_edge * a.M' ∧
      (mertensBoxCircuitDesc a).normalizeFanout.edgeCount ≤ 3 * C_edge * a.M' ∧
      (mertensBoxCircuitDesc a).maxGateArity ≤ ⌈((a.M' : ℝ) ^ (9 / 10 : ℝ))⌉₊ ∧
      (mertensBoxCircuitDesc a).normalizeFanout.toConcreteBTN.maxDegree ≤ ⌈((a.M' : ℝ) ^ (9 / 10 : ℝ))⌉₊ ∧
      (mertensBoxCircuitDesc a).nWires + (mertensBoxCircuitDesc a).gates.length ≤ 2 * C_edge * a.M' ∧
      (baseSupport (mertensBoxCircuitDesc a)).card = (mertensBoxWitnesses a).card ∧
      (mertensBoxDesignSupport hL a).card = (mertensBoxWitnesses a).card ∧
      (baseSupport (mertensBoxCircuitDesc a)).card ≤ 2 ^ (2 * a.M') ∧
      (mertensBoxCircuitDesc a).evalWireSum.val = (mertensBoxWitnesses a).card ∧
      (tmBuildMertensBoxCircuit hM₀_m).timeOf a ≤ C_b * a.M' ^ d_b ∧
      (tmBuildMertensBoxCircuit hM₀_m).spaceOf a ≤ C_b * a.M' ^ d_b) :
    PhaseBoxCircuitFamily (max 1024 M₀_m) (le_max_left 1024 M₀_m) where
  baseCirc := fun b => mertensBoxCircuitDesc (phaseBoxToMertInst (le_max_right 1024 M₀_m) b)
  M_base := tmMertBase hM₀_m
  hBasePoly := tmMertBase_poly hM₀_m (fun a => ⟨(hSum a).2.2.2.2.2.2.2.2.2.2.2.1, (hSum a).2.2.2.2.2.2.2.2.2.2.2.2⟩)
  hInd := fun b => (hSum (phaseBoxToMertInst (le_max_right 1024 M₀_m) b)).1
  hCov := fun b => (hSum (phaseBoxToMertInst (le_max_right 1024 M₀_m) b)).2.1
  hCard := fun b => le_trans (hSum (phaseBoxToMertInst (le_max_right 1024 M₀_m) b)).2.2.2.2.2.2.2.2.2.1
    (Nat.pow_le_pow_right (by decide) (by change 2 * b.M' ≤ 3 * b.M'; omega))
  C_edge := C_edge
  hEdge := fun b => (hSum (phaseBoxToMertInst (le_max_right 1024 M₀_m) b)).2.2.1
  hDeg := fun b => (hSum (phaseBoxToMertInst (le_max_right 1024 M₀_m) b)).2.2.2.2.1
  hVert := fun b => (hSum (phaseBoxToMertInst (le_max_right 1024 M₀_m) b)).2.2.2.2.2.2.1
  hNWires := fun b => le_trans (by omega : 2 * b.M' ≤ 4 * b.M')
    (mertensBoxCircuitState_extends hL (phaseBoxToMertInst (le_max_right 1024 M₀_m) b)).1
  hBox := fun b w hw => by
    let liftb := phaseBoxToMertInst (le_max_right 1024 M₀_m) b
    have hExt := mertensBoxCircuitState_extends hL liftb
    rcases hExt with ⟨_, gs, hgs, _, hex, _⟩
    have hgs_eq : (mertensBoxCircuitDesc liftb).gates = gs := by
      change (mertensBoxCircuitState liftb).gates = gs; rw [hgs]; rfl
    have hsat : GatesSat gs (extendWire (mertensBoxCircuitDesc liftb) w) := by
      rw [← hgs_eq]; exact mem_baseSupport_gatesSat_mert hw
    have hW := (hex (extendWire (mertensBoxCircuitDesc liftb) w)).mpr
      ⟨extendWire (mertensBoxCircuitDesc liftb) w, fun _ _ => rfl, hsat⟩
    rcases hW with ⟨_, _, hld1, hld2, hh1, hhd, _, _, _, _⟩
    exact ⟨hld1, hld2, hh1, hhd⟩
  target := fun a => ∑ d ∈ Finset.Icc 2 a.N, (ArithmeticFunction.moebius d : ℤ)
  hTarget := fun a => by
    have hbox : ∀ ℓ_d ∈ (Finset.Ico 1 a.M').attach,
        let b : PhaseBoxInst (max 1024 M₀_m) :=
          ⟨a.N, a.M', ℓ_d.1, a.hN2, a.hN_lt, (Finset.mem_Ico.mp ℓ_d.2).1, (Finset.mem_Ico.mp ℓ_d.2).2, a.hM'⟩
        let lb := phaseBoxToMertInst (le_max_right 1024 M₀_m) b
        (∑ w ∈ baseSupport (mertensBoxCircuitDesc lb),
          W_phase_exact
            (busVal (busAt a.M' 0) (extendWire (mertensBoxCircuitDesc lb) w))
            (busVal (busAt a.M' 1) (extendWire (mertensBoxCircuitDesc lb) w))) =
        ∑ d ∈ (Finset.Icc 2 a.N).filter (fun d => 2 ^ ℓ_d.1 ≤ d ∧ d < 2 ^ (ℓ_d.1 + 1)),
          (ArithmeticFunction.moebius d : ℂ) := by
      intro ℓ_d _
      let b : PhaseBoxInst (max 1024 M₀_m) :=
        ⟨a.N, a.M', ℓ_d.1, a.hN2, a.hN_lt, (Finset.mem_Ico.mp ℓ_d.2).1, (Finset.mem_Ico.mp ℓ_d.2).2, a.hM'⟩
      dsimp only
      exact (mertensBox_baseSupport_sum_eq hL hM₀_m (phaseBoxToMertInst (le_max_right 1024 M₀_m) b) W_phase_exact).trans
        (mertensBox_witness_sum_eq_moebius (phaseBoxToMertInst (le_max_right 1024 M₀_m) b))
    rw [Finset.sum_congr rfl hbox]
    have hun : (∑ ℓ_d ∈ (Finset.Ico 1 a.M').attach,
        ∑ d ∈ (Finset.Icc 2 a.N).filter (fun d => 2 ^ ℓ_d.1 ≤ d ∧ d < 2 ^ (ℓ_d.1 + 1)),
          (ArithmeticFunction.moebius d : ℂ)) =
        ∑ ℓ ∈ Finset.Ico 1 a.M',
          ∑ d ∈ (Finset.Icc 2 a.N).filter (fun d => 2 ^ ℓ ≤ d ∧ d < 2 ^ (ℓ + 1)),
            (ArithmeticFunction.moebius d : ℂ) :=
      Finset.sum_attach (Finset.Ico 1 a.M') (fun ℓ =>
        ∑ d ∈ (Finset.Icc 2 a.N).filter (fun d => 2 ^ ℓ ≤ d ∧ d < 2 ^ (ℓ + 1)),
          (ArithmeticFunction.moebius d : ℂ))
    rw [hun, dyadic_sum_Icc_eq a.hN_lt (fun d => (ArithmeticFunction.moebius d : ℂ))]
    push_cast; rfl

/-- **Remark 1 (`rem:mult-summatory`), 1st conjunct — Mertens Sum `M(N) = ∑_{n ≤ N} μ(n)`**:
Deterministic `FinTM2` machine with `TM2IODiscipline` computing `mertensSum x.N` in bit time
`2^(O(M / √(log M)))` and working space `poly(M)`. -/
theorem remark1_mertensSum_tm2
    (hBTN : Model.BTNOracleTM2) (hL : Model.UnconditionalLinnik5) (hTW : Model.TrefethenWeidemanInterface) :
    ∃ M₁ : TM2ComputableInTimeSpace encodeNatGe2 intBitEnc (fun x => mertensSum x.N),
      TM2IODiscipline M₁.tm ∧
      ∃ C_t C_s : ℝ, ∃ d_s : ℕ, 0 < C_t ∧ 0 < C_s ∧
        ∀ x : NatGe2,
          (M₁.time (encodeNatGe2 x).length : ℝ) ≤
            (2 : ℝ) ^ (C_t * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
          (M₁.space (encodeNatGe2 x).length : ℝ) ≤ C_s * (x.M : ℝ) ^ d_s := by
  obtain ⟨M₀_m, C_edge, C_b, d_b, hM₀_m, _, hSum⟩ := mertensBoxCircuit_summary hL
  set M₀ := max 1024 M₀_m
  have hM₀ : 1024 ≤ M₀ := le_max_left 1024 M₀_m
  let fam := mertensPhaseFamily hL hM₀_m hSum
  obtain ⟨M_sum, c_t, A_t, d_t, A_s, d_s, hc_pos, hEval⟩ := phaseSumEval_tm2 hBTN hTW hM₀ fam
  let M_comp := TM2Spec.comp M_sum tmIntAddOne
  let M_inst : TM2Spec (eSummatoryInst (M₀ := M₀)) intBitEnc (fun a => mertensSum a.N) :=
    M_comp.weaken (fun a => by
      change (1 : ℤ) + ∑ d ∈ Finset.Icc 2 a.N, (ArithmeticFunction.moebius d : ℤ) = mertensSum a.N
      exact (mertensSum_eq_one_add_Icc2 a.hN2).symm)
      M_comp.timeOf M_comp.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)
  rcases polyTM2_intAddOne with ⟨Ca, da, hAdd⟩
  set D0 := max 1 d_s
  set D_sp := max D0 (D0 * da)
  set Cadd := Ca * (A_s + 1) ^ da
  set AsAll := 20 * (A_s + Cadd + 25)
  set DtAll := max d_t D_sp
  set AtAll := 20 * (A_t + AsAll + 20)
  refine remark1_enc_from_inst_machine (by omega : 16 ≤ M₀) intBitEnc M_inst hc_pos AtAll DtAll AsAll D_sp ?_ ?_
  · intro a
    set M' := a.M'
    have hM1024 : 1024 ≤ M' := le_trans hM₀ a.hM'
    have hM2 : 2 ≤ M' := by omega
    have hM1 : 1 ≤ M' := by omega
    have hE1 : (1 : ℝ) ≤ (2 : ℝ) ^ (c_t * (M' : ℝ) / Real.sqrt (Real.log (M' : ℝ))) :=
      one_le_two_rpow_subexp hc_pos hM2
    set E := (2 : ℝ) ^ (c_t * (M' : ℝ) / Real.sqrt (Real.log (M' : ℝ)))
    have hE0 : (0 : ℝ) ≤ E := by linarith only [hE1]
    have hInL : (eSummatoryInst a).length ≤ 20 * M' := (eSummatoryInst_len_bounds (by omega : 16 ≤ M₀) a).2
    have hEv := hEval a
    have hM'1_0 : 1 ≤ M' ^ D0 := one_le_pow₀ hM1
    have hM'1_s : 1 ≤ M' ^ D_sp := one_le_pow₀ hM1
    have hD0s : M' ^ D0 ≤ M' ^ D_sp := Nat.pow_le_pow_right hM1 (le_max_left _ _)
    have hSumS : M_sum.spaceOf a ≤ A_s * M' ^ D0 :=
      le_trans hEv.2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (le_max_right _ _)))
    have hSumO : (intBitEnc (fam.target a)).length ≤ A_s * M' ^ D0 :=
      le_trans (tm2Spec_output_length_le_spaceOf M_sum a) hSumS
    have hAddIn : (intBitEnc (fam.target a)).length + 1 ≤ (A_s + 1) * M' ^ D0 := by
      have hr : (A_s + 1) * M' ^ D0 = A_s * M' ^ D0 + M' ^ D0 := by ring
      linarith only [hSumO, hM'1_0, hr]
    have hAddPow : ((intBitEnc (fam.target a)).length + 1) ^ da ≤ (A_s + 1) ^ da * M' ^ D_sp := by
      calc _ ≤ ((A_s + 1) * M' ^ D0) ^ da := Nat.pow_le_pow_left hAddIn da
        _ = (A_s + 1) ^ da * M' ^ (D0 * da) := by rw [mul_pow, ← pow_mul]
        _ ≤ (A_s + 1) ^ da * M' ^ D_sp := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (le_max_right _ _))
    have hAddT : tmIntAddOne.timeOf (fam.target a) ≤ Cadd * M' ^ D_sp := by
      simpa only [Cadd, mul_assoc] using le_trans (hAdd _).1 (Nat.mul_le_mul_left Ca hAddPow)
    have hAddS : tmIntAddOne.spaceOf (fam.target a) ≤ Cadd * M' ^ D_sp := by
      simpa only [Cadd, mul_assoc] using le_trans (hAdd _).2 (Nat.mul_le_mul_left Ca hAddPow)
    have hAddO : (intBitEnc ((1 : ℤ) + fam.target a)).length ≤ Cadd * M' ^ D_sp :=
      le_trans (tm2Spec_output_length_le_spaceOf tmIntAddOne (fam.target a)) hAddS
    have hInD : (eSummatoryInst a).length ≤ 20 * M' ^ D_sp :=
      le_trans hInL (Nat.mul_le_mul_left 20 (le_trans (by simpa only [pow_one] using Nat.pow_le_pow_right hM1 (le_max_left 1 d_s)) hD0s))
    have hSumS' : M_sum.spaceOf a ≤ A_s * M' ^ D_sp := le_trans hSumS (Nat.mul_le_mul_left _ hD0s)
    have hSumO' : (intBitEnc (fam.target a)).length ≤ A_s * M' ^ D_sp := le_trans hSumO (Nat.mul_le_mul_left _ hD0s)
    have hAsAll_eq : AsAll * M' ^ D_sp = 20 * (A_s * M' ^ D_sp) + 20 * (Cadd * M' ^ D_sp) + 500 * M' ^ D_sp := by
      dsimp only [AsAll]; ring
    have h0a : 0 ≤ A_s * M' ^ D_sp := Nat.zero_le _
    have h0c : 0 ≤ Cadd * M' ^ D_sp := Nat.zero_le _
    constructor
    · have hNat : M_inst.timeOf a ≤ 2 * M_sum.timeOf a + AsAll * M' ^ D_sp := by
        dsimp only [M_inst, M_comp]; rw [tm2Spec_weaken_timeOf, tm2Spec_comp_timeOf]
        linarith only [hAddT, hInD, hSumO', hAddO, hM'1_s, hAsAll_eq, h0a, h0c]
      have hM'r1 : (1 : ℝ) ≤ (M' : ℝ) := by exact_mod_cast hM1
      have hSumR : (M_sum.timeOf a : ℝ) ≤ (A_t : ℝ) * (M' : ℝ) ^ DtAll * E :=
        le_trans hEv.1 (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM'r1 (le_max_left _ _)) (Nat.cast_nonneg _)) hE0)
      have hSpR : ((AsAll * M' ^ D_sp : ℕ) : ℝ) ≤ (AsAll : ℝ) * (M' : ℝ) ^ DtAll * E := by
        push_cast
        have h1 : (M' : ℝ) ^ D_sp ≤ (M' : ℝ) ^ DtAll := pow_le_pow_right₀ hM'r1 (le_max_right _ _)
        exact le_trans (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))
          (le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)) hE1)
      have hNatR : (M_inst.timeOf a : ℝ) ≤ 2 * (M_sum.timeOf a : ℝ) + ((AsAll * M' ^ D_sp : ℕ) : ℝ) := by
        exact_mod_cast hNat
      have hAt_eq : (AtAll : ℝ) * (M' : ℝ) ^ DtAll * E =
          20 * ((A_t : ℝ) * (M' : ℝ) ^ DtAll * E) + 20 * ((AsAll : ℝ) * (M' : ℝ) ^ DtAll * E) +
          400 * ((M' : ℝ) ^ DtAll * E) := by dsimp only [AtAll]; push_cast; ring
      have hME : (0 : ℝ) ≤ (M' : ℝ) ^ DtAll * E := mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hE0
      have hP1 : (0 : ℝ) ≤ (A_t : ℝ) * (M' : ℝ) ^ DtAll * E := by rw [mul_assoc]; exact mul_nonneg (Nat.cast_nonneg _) hME
      have hP2 : (0 : ℝ) ≤ (AsAll : ℝ) * (M' : ℝ) ^ DtAll * E := by rw [mul_assoc]; exact mul_nonneg (Nat.cast_nonneg _) hME
      linarith only [hNatR, hSumR, hSpR, hAt_eq, hME, hP1, hP2]
    · dsimp only [M_inst, M_comp]; rw [tm2Spec_weaken_spaceOf]
      have h := tm2Spec_comp_spaceOf_le M_sum tmIntAddOne a
      linarith only [h, hSumS', hAddS, hInD, hSumO', hAddO, hM'1_s, hAsAll_eq, h0a, h0c]
  · intro x
    have hlt : (mertensSum x.N).natAbs ≤ 2 ^ x.M := le_trans (mertensSum_natAbs_le x.N) (le_of_lt (natGe2_N_lt_two_pow x))
    have hl := natEnc_length_le_of_le_two_pow hlt
    rw [intBitEnc_length]; omega

end PrimeDirichletTM2.TM2.MultSummatory
