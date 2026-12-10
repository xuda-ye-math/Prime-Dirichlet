import PrimeDirichletTM2.MultSummatory.PhaseSumEvalTM2
import PrimeDirichletTM2.MultSummatory.SquarefreeBoxCircuitTM2

/-!
# End-to-End Squarefree Count `Q(N)` Evaluation Machine (`SquarefreeEvalTM2`)

Instantiates the Stage B3 phase-only quadrature evaluation engine (`phaseSumEval_tm2`) with the
Stage B2 squarefree dyadic-box base circuit family (`SquarefreeBoxCircuitTM2`) and adds the
boundary term `N` (`d = 1`), taking `.natAbs` to prove the 2nd conjunct of
`Model.Remark1_MultSummatory`:
- **`remark1_squarefreeCount_tm2`**: deterministic `FinTM2` machine with `TM2IODiscipline`
  computing `squarefreeCount x.N = #{1 ≤ n ≤ N : Squarefree n}` (encoded via `Model.natBitEnc`)
  in bit time `2^(O(M / √(log M)))` and working space `poly(M)`.
-/

open scoped Classical BigOperators
open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory PrimeDirichletTM2.QuadratureMath
open PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines PrimeDirichletTM2.TM2.BTNEngine
open PrimeDirichletTM2.TM2.ArithSubroutines PrimeDirichletTM2.TM2.SubexpLeastPrime
open PrimeDirichletTM2.TM2.AffineCounting
open PrimeDirichletTM2.BTNMath PrimeDirichletTM2.BTNMath.CircuitState

namespace PrimeDirichletTM2.TM2.MultSummatory

set_option Elab.async false

/-! ## Section 1: Pure Identities and `[irreducible]` Post-Processing Primitives -/

private lemma squarefreeCount_le_N (N : ℕ) : squarefreeCount N ≤ N := by
  unfold squarefreeCount
  calc ((Finset.Icc 1 N).filter Squarefree).card ≤ (Finset.Icc 1 N).card := Finset.card_filter_le _ _
    _ = N := by simp

private lemma squarefreeCount_eq_natAbs_add (N : ℕ) :
    ((N : ℤ) +
      ∑ p ∈ ((Finset.Icc 2 N) ×ˢ (Finset.Icc 1 N)).filter (fun p => p.1 * p.1 * p.2 ≤ N),
        (ArithmeticFunction.moebius p.1 : ℤ)).natAbs = squarefreeCount N := by
  rw [← squarefreeCount_eq_N_add_sum N, Int.natAbs_natCast]

private noncomputable def ptmSumRawGetNInt : PTM2 sumRawEnc intBitEnc (fun p => (p.1.1 : ℤ)) :=
  ((PTM2.fst nat2Enc boolListBitEnc).comp (PTM2.fst natEnc natEnc)).comp
    ⟨tmNatToInt, AffineCounting.polyTM2_natToInt⟩
private noncomputable def tmSumRawGetNInt := ptmSumRawGetNInt.spec
private lemma polyTM2_sumRawGetNInt : PolyTM2 tmSumRawGetNInt := ptmSumRawGetNInt.poly
attribute [irreducible] tmSumRawGetNInt

private noncomputable def tmSumInstGetNInt (M₀ : ℕ) :
    TM2Spec (eSummatoryInst (M₀ := M₀)) intBitEnc (fun a => (a.N : ℤ)) :=
  tmSumRawGetNInt.pullback sumInstToRaw (fun _ => rfl) (fun _ => rfl)
private lemma tmSumInstGetNInt_ts (M₀ : ℕ) (a : SummatoryInstance M₀) :
    (tmSumInstGetNInt M₀).timeOf a = tmSumRawGetNInt.timeOf (sumInstToRaw a) ∧
    (tmSumInstGetNInt M₀).spaceOf a = tmSumRawGetNInt.spaceOf (sumInstToRaw a) := ⟨rfl, rfl⟩
attribute [irreducible] tmSumInstGetNInt

private noncomputable def ptmIntAddNatAbs :
    PTM2 (pairBitEnc intBitEnc intBitEnc) natEnc (fun p : ℤ × ℤ => (p.1 + p.2).natAbs) :=
  PTM2.intAdd.comp ⟨tmIntNatAbs, AffineCounting.polyTM2_intNatAbs⟩
private noncomputable def tmIntAddNatAbs := ptmIntAddNatAbs.spec
private lemma polyTM2_intAddNatAbs : PolyTM2 tmIntAddNatAbs := ptmIntAddNatAbs.poly
attribute [irreducible] tmIntAddNatAbs

private lemma mem_baseSupport_gatesSat_sf {D : CircuitDesc} {w : Fin D.nWires → Bool}
    (hw : w ∈ baseSupport D) : GatesSat D.gates (extendWire D w) := by
  unfold baseSupport at hw
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
  intro g hg
  obtain ⟨i, rfl⟩ := List.get_of_mem hg
  have hi := hw i; rwa [CircuitDesc.readGate_eq_map] at hi

/-! ## Section 2: Instantiating `PhaseBoxCircuitFamily` for Squarefree & Proving `remark1_squarefreeCount_tm2` -/

private def phaseBoxToSfInst {M₀ M₀_s : ℕ} (hle : M₀_s ≤ M₀) (b : PhaseBoxInst M₀) :
    SquarefreeBoxInstance M₀_s where
  N := b.N
  M' := b.M'
  ℓ_d := b.ℓ_d
  hN2 := b.hN2
  hN_lt := b.hN_lt
  hℓd_lo := b.hℓd_lo
  hℓd_hi := b.hℓd_hi
  hM' := le_trans hle b.hM'

private noncomputable def tmSfBase {M₀_s : ℕ} (hM₀_s : 16 ≤ M₀_s) :
    TM2Spec (ePhaseBoxInst (M₀ := max 1024 M₀_s)) circuitDescEnc
      (fun b => squarefreeBoxCircuitDesc (phaseBoxToSfInst (le_max_right 1024 M₀_s) b)) :=
  let mBuild := (tmBuildSquarefreeBoxCircuit hM₀_s).pullback (phaseBoxToSfInst (le_max_right 1024 M₀_s))
    (fun _ => rfl) (fun _ => rfl)
  let mRaw := TM2Spec.comp mBuild (TM2Spec.fst circuitDescEnc BTNEngine.natListBitEnc)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmSfBase_poly {M₀_s C_b d_b : ℕ} (hM₀_s : 16 ≤ M₀_s)
    (hPoly : ∀ a : SquarefreeBoxInstance M₀_s,
      (tmBuildSquarefreeBoxCircuit hM₀_s).timeOf a ≤ C_b * a.M' ^ d_b ∧
      (tmBuildSquarefreeBoxCircuit hM₀_s).spaceOf a ≤ C_b * a.M' ^ d_b) :
    PolySize (fun b : PhaseBoxInst (max 1024 M₀_s) => b.M') (tmSfBase hM₀_s) := by
  let M₀ := max 1024 M₀_s
  have hM₀ : 1024 ≤ M₀ := le_max_left 1024 M₀_s
  let lift : PhaseBoxInst M₀ → SquarefreeBoxInstance M₀_s := phaseBoxToSfInst (le_max_right 1024 M₀_s)
  have hSize2 : ∀ b : PhaseBoxInst M₀, 2 ≤ b.M' := fun b => by have := le_trans hM₀ b.hM'; omega
  have hInL : ∀ b : PhaseBoxInst M₀, (ePhaseBoxInst b).length ≤ 100 * b.M' ^ 1 := fun b => by
    have h := (ePhaseBoxInst_len_bounds (by omega : 16 ≤ M₀) b).2; rw [pow_one]; omega
  let mBuild := (tmBuildSquarefreeBoxCircuit hM₀_s).pullback lift (fun _ => rfl) (fun _ => rfl)
  have hpBuild : PolySize (fun b : PhaseBoxInst M₀ => b.M') mBuild :=
    ⟨C_b, d_b, fun b => hPoly (lift b)⟩
  obtain ⟨C, d, h⟩ := polySize_comp_polyTM2 hSize2 hInL hpBuild (PolyTM2.fst circuitDescEnc BTNEngine.natListBitEnc)
  exact ⟨C, d, fun b => h b⟩

attribute [irreducible] tmSfBase

private noncomputable def squarefreePhaseFamily (hL : Model.UnconditionalLinnik5)
    {M₀_s C_edge C_b d_b : ℕ} (hM₀_s : 16 ≤ M₀_s)
    (hSum : ∀ a : SquarefreeBoxInstance M₀_s,
      (squarefreeBoxCircuitDesc a).IsIndicator ∧
      (squarefreeBoxCircuitDesc a).AllWiresUsed ∧
      (squarefreeBoxCircuitDesc a).edgeCount ≤ C_edge * a.M' ∧
      (squarefreeBoxCircuitDesc a).normalizeFanout.edgeCount ≤ 3 * C_edge * a.M' ∧
      (squarefreeBoxCircuitDesc a).maxGateArity ≤ ⌈((a.M' : ℝ) ^ (9 / 10 : ℝ))⌉₊ ∧
      (squarefreeBoxCircuitDesc a).normalizeFanout.toConcreteBTN.maxDegree ≤ ⌈((a.M' : ℝ) ^ (9 / 10 : ℝ))⌉₊ ∧
      (squarefreeBoxCircuitDesc a).nWires + (squarefreeBoxCircuitDesc a).gates.length ≤ 2 * C_edge * a.M' ∧
      (baseSupport (squarefreeBoxCircuitDesc a)).card = (squarefreeBoxWitnesses a).card ∧
      (baseSupport (squarefreeBoxCircuitDesc a)).card ≤ 2 ^ (3 * a.M') ∧
      (squarefreeBoxCircuitDesc a).evalWireSum.val = (squarefreeBoxWitnesses a).card ∧
      (tmBuildSquarefreeBoxCircuit hM₀_s).timeOf a ≤ C_b * a.M' ^ d_b ∧
      (tmBuildSquarefreeBoxCircuit hM₀_s).spaceOf a ≤ C_b * a.M' ^ d_b) :
    PhaseBoxCircuitFamily (max 1024 M₀_s) (le_max_left 1024 M₀_s) where
  baseCirc := fun b => squarefreeBoxCircuitDesc (phaseBoxToSfInst (le_max_right 1024 M₀_s) b)
  M_base := tmSfBase hM₀_s
  hBasePoly := tmSfBase_poly hM₀_s (fun a => ⟨(hSum a).2.2.2.2.2.2.2.2.2.2.1, (hSum a).2.2.2.2.2.2.2.2.2.2.2⟩)
  hInd := fun b => (hSum (phaseBoxToSfInst (le_max_right 1024 M₀_s) b)).1
  hCov := fun b => (hSum (phaseBoxToSfInst (le_max_right 1024 M₀_s) b)).2.1
  hCard := fun b => (hSum (phaseBoxToSfInst (le_max_right 1024 M₀_s) b)).2.2.2.2.2.2.2.2.1
  C_edge := C_edge
  hEdge := fun b => (hSum (phaseBoxToSfInst (le_max_right 1024 M₀_s) b)).2.2.1
  hDeg := fun b => (hSum (phaseBoxToSfInst (le_max_right 1024 M₀_s) b)).2.2.2.2.1
  hVert := fun b => (hSum (phaseBoxToSfInst (le_max_right 1024 M₀_s) b)).2.2.2.2.2.2.1
  hNWires := fun b => le_trans (by omega : 2 * b.M' ≤ 5 * b.M')
    (squarefreeBoxCircuitDesc_nWires_ge hL (phaseBoxToSfInst (le_max_right 1024 M₀_s) b))
  hBox := fun b w hw => by
    let liftb := phaseBoxToSfInst (le_max_right 1024 M₀_s) b
    have hExt := squarefreeBoxCircuitState_extends hL liftb
    rcases hExt with ⟨_, gs, hgs, _, hex, _⟩
    have hgs_eq : (squarefreeBoxCircuitDesc liftb).gates = gs := by
      change (squarefreeBoxCircuitState liftb).gates = gs; rw [hgs]; rfl
    have hsat : GatesSat gs (extendWire (squarefreeBoxCircuitDesc liftb) w) := by
      rw [← hgs_eq]; exact mem_baseSupport_gatesSat_sf hw
    have hW := (hex (extendWire (squarefreeBoxCircuitDesc liftb) w)).mpr
      ⟨extendWire (squarefreeBoxCircuitDesc liftb) w, fun _ _ => rfl, hsat⟩
    rcases hW with ⟨_, _, _, hld1, hld2, hh1, hhd, _, _, _, _⟩
    exact ⟨hld1, hld2, hh1, hhd⟩
  target := fun a =>
    ∑ p ∈ ((Finset.Icc 2 a.N) ×ˢ (Finset.Icc 1 a.N)).filter (fun p => p.1 * p.1 * p.2 ≤ a.N),
      (ArithmeticFunction.moebius p.1 : ℤ)
  hTarget := fun a => by
    have hbox : ∀ ℓ_d ∈ (Finset.Ico 1 a.M').attach,
        let b : PhaseBoxInst (max 1024 M₀_s) :=
          ⟨a.N, a.M', ℓ_d.1, a.hN2, a.hN_lt, (Finset.mem_Ico.mp ℓ_d.2).1, (Finset.mem_Ico.mp ℓ_d.2).2, a.hM'⟩
        let lb := phaseBoxToSfInst (le_max_right 1024 M₀_s) b
        (∑ w ∈ baseSupport (squarefreeBoxCircuitDesc lb),
          W_phase_exact
            (busVal (busAt a.M' 0) (extendWire (squarefreeBoxCircuitDesc lb) w))
            (busVal (busAt a.M' 1) (extendWire (squarefreeBoxCircuitDesc lb) w))) =
        ∑ p ∈ ((Finset.Icc 2 a.N ×ˢ Finset.Icc 1 a.N).filter
            (fun p => p.1 * p.1 * p.2 ≤ a.N ∧ 2 ^ ℓ_d.1 ≤ p.1 ∧ p.1 < 2 ^ (ℓ_d.1 + 1))),
          (ArithmeticFunction.moebius p.1 : ℂ) := by
      intro ℓ_d _
      let b : PhaseBoxInst (max 1024 M₀_s) :=
        ⟨a.N, a.M', ℓ_d.1, a.hN2, a.hN_lt, (Finset.mem_Ico.mp ℓ_d.2).1, (Finset.mem_Ico.mp ℓ_d.2).2, a.hM'⟩
      dsimp only
      exact (squarefreeBox_baseSupport_sum_eq hL hM₀_s (phaseBoxToSfInst (le_max_right 1024 M₀_s) b) W_phase_exact).trans
        (squarefreeBox_witness_sum_eq_moebius (phaseBoxToSfInst (le_max_right 1024 M₀_s) b))
    rw [Finset.sum_congr rfl hbox]
    have hun : (∑ ℓ_d ∈ (Finset.Ico 1 a.M').attach,
        ∑ p ∈ ((Finset.Icc 2 a.N ×ˢ Finset.Icc 1 a.N).filter
            (fun p => p.1 * p.1 * p.2 ≤ a.N ∧ 2 ^ ℓ_d.1 ≤ p.1 ∧ p.1 < 2 ^ (ℓ_d.1 + 1))),
          (ArithmeticFunction.moebius p.1 : ℂ)) =
        ∑ ℓ ∈ Finset.Ico 1 a.M',
          ∑ p ∈ ((Finset.Icc 2 a.N ×ˢ Finset.Icc 1 a.N).filter
              (fun p => p.1 * p.1 * p.2 ≤ a.N ∧ 2 ^ ℓ ≤ p.1 ∧ p.1 < 2 ^ (ℓ + 1))),
            (ArithmeticFunction.moebius p.1 : ℂ) :=
      Finset.sum_attach (Finset.Ico 1 a.M') (fun ℓ =>
        ∑ p ∈ ((Finset.Icc 2 a.N ×ˢ Finset.Icc 1 a.N).filter
            (fun p => p.1 * p.1 * p.2 ≤ a.N ∧ 2 ^ ℓ ≤ p.1 ∧ p.1 < 2 ^ (ℓ + 1))),
          (ArithmeticFunction.moebius p.1 : ℂ))
    rw [hun, dyadic_sum_squarefree_eq a.hN_lt (fun p => (ArithmeticFunction.moebius p.1 : ℂ))]
    push_cast; rfl

/-- **Remark 1 (`rem:mult-summatory`), 2nd conjunct — Squarefree Count `Q(N) = ∑_{n ≤ N} μ(n)^2`**:
Deterministic `FinTM2` machine with `TM2IODiscipline` computing `squarefreeCount x.N` in bit time
`2^(O(M / √(log M)))` and working space `poly(M)`. -/
theorem remark1_squarefreeCount_tm2
    (hBTN : Model.BTNOracleTM2) (hL : Model.UnconditionalLinnik5) (hTW : Model.TrefethenWeidemanInterface) :
    ∃ M₂ : TM2ComputableInTimeSpace encodeNatGe2 natBitEnc (fun x => squarefreeCount x.N),
      TM2IODiscipline M₂.tm ∧
      ∃ C_t C_s : ℝ, ∃ d_s : ℕ, 0 < C_t ∧ 0 < C_s ∧
        ∀ x : NatGe2,
          (M₂.time (encodeNatGe2 x).length : ℝ) ≤
            (2 : ℝ) ^ (C_t * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
          (M₂.space (encodeNatGe2 x).length : ℝ) ≤ C_s * (x.M : ℝ) ^ d_s := by
  obtain ⟨M₀_s, C_edge, C_b, d_b, hM₀_s, _, hSum⟩ := squarefreeBoxCircuit_summary hL
  set M₀ := max 1024 M₀_s
  have hM₀ : 1024 ≤ M₀ := le_max_left 1024 M₀_s
  let fam := squarefreePhaseFamily hL hM₀_s hSum
  obtain ⟨M_sum, c_t, A_t, d_t, A_s, d_s, hc_pos, hEval⟩ := phaseSumEval_tm2 hBTN hTW hM₀ fam
  let mPair := TM2Spec.pair (tmSumInstGetNInt M₀) M_sum
  let mComp := TM2Spec.comp mPair tmIntAddNatAbs
  let M_inst : TM2Spec (eSummatoryInst (M₀ := M₀)) natBitEnc (fun a => squarefreeCount a.N) :=
    mComp.weaken (fun a => by
      change ((a.N : ℤ) +
        ∑ p ∈ ((Finset.Icc 2 a.N) ×ˢ (Finset.Icc 1 a.N)).filter (fun p => p.1 * p.1 * p.2 ≤ a.N),
          (ArithmeticFunction.moebius p.1 : ℤ)).natAbs = squarefreeCount a.N
      exact squarefreeCount_eq_natAbs_add a.N)
      mComp.timeOf mComp.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)
  rcases polyTM2_sumRawGetNInt with ⟨Cn, dn, hGetN⟩
  rcases polyTM2_intAddNatAbs with ⟨Ca, da, hAddAbs⟩
  set Cget := Cn * 21 ^ dn
  set D0 := max 1 (max dn d_s)
  set Bpair := 2 * Cget + A_s + 5
  set D_sp := max D0 (D0 * da)
  set Cadd := Ca * Bpair ^ da
  set AsAll := 40 * (Cget + A_s + Cadd + 100)
  set DtAll := max d_t D_sp
  set AtAll := 40 * (A_t + AsAll + 20)
  refine remark1_enc_from_inst_machine (by omega : 16 ≤ M₀) natBitEnc M_inst hc_pos AtAll DtAll AsAll D_sp ?_ ?_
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
    have hInP1 : (sumRawEnc (sumInstToRaw a)).length + 1 ≤ 21 * M' := by
      change (eSummatoryInst a).length + 1 ≤ 21 * M'; omega
    have hGetT0 : (tmSumInstGetNInt M₀).timeOf a ≤ Cget * M' ^ dn := by
      have hp := Nat.pow_le_pow_left hInP1 dn; rw [mul_pow] at hp
      rw [(tmSumInstGetNInt_ts M₀ a).1]
      simpa only [Cget, mul_assoc] using le_trans (hGetN (sumInstToRaw a)).1 (Nat.mul_le_mul_left Cn hp)
    have hGetS0 : (tmSumInstGetNInt M₀).spaceOf a ≤ Cget * M' ^ dn := by
      have hp := Nat.pow_le_pow_left hInP1 dn; rw [mul_pow] at hp
      rw [(tmSumInstGetNInt_ts M₀ a).2]
      simpa only [Cget, mul_assoc] using le_trans (hGetN (sumInstToRaw a)).2 (Nat.mul_le_mul_left Cn hp)
    have hEv := hEval a
    have hM'1_0 : 1 ≤ M' ^ D0 := one_le_pow₀ hM1
    have hM'1_s : 1 ≤ M' ^ D_sp := one_le_pow₀ hM1
    have hD0s : M' ^ D0 ≤ M' ^ D_sp := Nat.pow_le_pow_right hM1 (le_max_left _ _)
    have hGetT : (tmSumInstGetNInt M₀).timeOf a ≤ Cget * M' ^ D0 :=
      le_trans hGetT0 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (le_trans (le_max_left _ _) (le_max_right _ _))))
    have hGetS : (tmSumInstGetNInt M₀).spaceOf a ≤ Cget * M' ^ D0 :=
      le_trans hGetS0 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (le_trans (le_max_left _ _) (le_max_right _ _))))
    have hGetO : (intBitEnc (a.N : ℤ)).length ≤ Cget * M' ^ D0 :=
      le_trans (tm2Spec_output_length_le_spaceOf (tmSumInstGetNInt M₀) a) hGetS
    have hSumS : M_sum.spaceOf a ≤ A_s * M' ^ D0 :=
      le_trans hEv.2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (le_trans (le_max_right _ _) (le_max_right _ _))))
    have hSumO : (intBitEnc (fam.target a)).length ≤ A_s * M' ^ D0 :=
      le_trans (tm2Spec_output_length_le_spaceOf M_sum a) hSumS
    have hPairIn : (pairBitEnc intBitEnc intBitEnc ((a.N : ℤ), fam.target a)).length + 1 ≤ Bpair * M' ^ D0 := by
      rw [pairBitEnc_length]; dsimp only
      have hr : Bpair * M' ^ D0 = 2 * (Cget * M' ^ D0) + A_s * M' ^ D0 + 5 * M' ^ D0 := by dsimp only [Bpair]; ring
      linarith only [hGetO, hSumO, hM'1_0, hr]
    have hAddPow : ((pairBitEnc intBitEnc intBitEnc ((a.N : ℤ), fam.target a)).length + 1) ^ da ≤
        Bpair ^ da * M' ^ D_sp := by
      calc _ ≤ (Bpair * M' ^ D0) ^ da := Nat.pow_le_pow_left hPairIn da
        _ = Bpair ^ da * M' ^ (D0 * da) := by rw [mul_pow, ← pow_mul]
        _ ≤ Bpair ^ da * M' ^ D_sp := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (le_max_right _ _))
    have hAddT : tmIntAddNatAbs.timeOf ((a.N : ℤ), fam.target a) ≤ Cadd * M' ^ D_sp := by
      simpa only [Cadd, mul_assoc] using le_trans (hAddAbs _).1 (Nat.mul_le_mul_left Ca hAddPow)
    have hAddS : tmIntAddNatAbs.spaceOf ((a.N : ℤ), fam.target a) ≤ Cadd * M' ^ D_sp := by
      simpa only [Cadd, mul_assoc] using le_trans (hAddAbs _).2 (Nat.mul_le_mul_left Ca hAddPow)
    have hAddO : (natEnc ((a.N : ℤ) + fam.target a).natAbs).length ≤ Cadd * M' ^ D_sp :=
      le_trans (tm2Spec_output_length_le_spaceOf tmIntAddNatAbs ((a.N : ℤ), fam.target a)) hAddS
    have hInD : (eSummatoryInst a).length ≤ 20 * M' ^ D_sp :=
      le_trans hInL (Nat.mul_le_mul_left 20 (le_trans (by simpa only [pow_one] using Nat.pow_le_pow_right hM1 (le_max_left 1 _)) hD0s))
    have hGetT' : (tmSumInstGetNInt M₀).timeOf a ≤ Cget * M' ^ D_sp := le_trans hGetT (Nat.mul_le_mul_left _ hD0s)
    have hGetS' : (tmSumInstGetNInt M₀).spaceOf a ≤ Cget * M' ^ D_sp := le_trans hGetS (Nat.mul_le_mul_left _ hD0s)
    have hGetO' : (intBitEnc (a.N : ℤ)).length ≤ Cget * M' ^ D_sp := le_trans hGetO (Nat.mul_le_mul_left _ hD0s)
    have hSumS' : M_sum.spaceOf a ≤ A_s * M' ^ D_sp := le_trans hSumS (Nat.mul_le_mul_left _ hD0s)
    have hSumO' : (intBitEnc (fam.target a)).length ≤ A_s * M' ^ D_sp := le_trans hSumO (Nat.mul_le_mul_left _ hD0s)
    have hPairL : (pairBitEnc intBitEnc intBitEnc ((a.N : ℤ), fam.target a)).length ≤
        2 * (Cget * M' ^ D_sp) + A_s * M' ^ D_sp + 2 * M' ^ D_sp := by
      rw [pairBitEnc_length]; dsimp only; linarith only [hGetO', hSumO', hM'1_s]
    have hPairS : mPair.spaceOf a ≤
        Cget * M' ^ D_sp + A_s * M' ^ D_sp + 4 * (20 * M' ^ D_sp) +
        6 * (Cget * M' ^ D_sp) + 4 * (A_s * M' ^ D_sp) + 10 * M' ^ D_sp := by
      have h := tm2Spec_pair_spaceOf_le (tmSumInstGetNInt M₀) M_sum a
      linarith only [h, hGetS', hSumS', hInD, hGetO', hSumO', hPairL, hM'1_s]
    have hAsAll_eq : AsAll * M' ^ D_sp = 40 * (Cget * M' ^ D_sp) + 40 * (A_s * M' ^ D_sp) +
        40 * (Cadd * M' ^ D_sp) + 4000 * M' ^ D_sp := by dsimp only [AsAll]; ring
    have h0g : 0 ≤ Cget * M' ^ D_sp := Nat.zero_le _
    have h0a : 0 ≤ A_s * M' ^ D_sp := Nat.zero_le _
    have h0c : 0 ≤ Cadd * M' ^ D_sp := Nat.zero_le _
    constructor
    · have hNat : M_inst.timeOf a ≤ 4 * M_sum.timeOf a + AsAll * M' ^ D_sp := by
        dsimp only [M_inst, mComp, mPair]; rw [tm2Spec_weaken_timeOf, tm2Spec_comp_timeOf, tm2Spec_pair_timeOf]
        linarith only [hGetT', hAddT, hInD, hGetO', hSumO', hPairL, hAddO, hM'1_s, hAsAll_eq, h0g, h0a, h0c]
      have hM'r1 : (1 : ℝ) ≤ (M' : ℝ) := by exact_mod_cast hM1
      have hSumR : (M_sum.timeOf a : ℝ) ≤ (A_t : ℝ) * (M' : ℝ) ^ DtAll * E :=
        le_trans hEv.1 (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM'r1 (le_max_left _ _)) (Nat.cast_nonneg _)) hE0)
      have hSpR : ((AsAll * M' ^ D_sp : ℕ) : ℝ) ≤ (AsAll : ℝ) * (M' : ℝ) ^ DtAll * E := by
        push_cast
        have h1 : (M' : ℝ) ^ D_sp ≤ (M' : ℝ) ^ DtAll := pow_le_pow_right₀ hM'r1 (le_max_right _ _)
        exact le_trans (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))
          (le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)) hE1)
      have hNatR : (M_inst.timeOf a : ℝ) ≤ 4 * (M_sum.timeOf a : ℝ) + ((AsAll * M' ^ D_sp : ℕ) : ℝ) := by
        exact_mod_cast hNat
      have hAt_eq : (AtAll : ℝ) * (M' : ℝ) ^ DtAll * E =
          40 * ((A_t : ℝ) * (M' : ℝ) ^ DtAll * E) + 40 * ((AsAll : ℝ) * (M' : ℝ) ^ DtAll * E) +
          800 * ((M' : ℝ) ^ DtAll * E) := by dsimp only [AtAll]; push_cast; ring
      have hME : (0 : ℝ) ≤ (M' : ℝ) ^ DtAll * E := mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hE0
      have hP1 : (0 : ℝ) ≤ (A_t : ℝ) * (M' : ℝ) ^ DtAll * E := by rw [mul_assoc]; exact mul_nonneg (Nat.cast_nonneg _) hME
      have hP2 : (0 : ℝ) ≤ (AsAll : ℝ) * (M' : ℝ) ^ DtAll * E := by rw [mul_assoc]; exact mul_nonneg (Nat.cast_nonneg _) hME
      linarith only [hNatR, hSumR, hSpR, hAt_eq, hME, hP1, hP2]
    · dsimp only [M_inst, mComp]; rw [tm2Spec_weaken_spaceOf]
      have h := tm2Spec_comp_spaceOf_le mPair tmIntAddNatAbs a
      linarith only [h, hPairS, hAddS, hInD, hPairL, hAddO, hM'1_s, hAsAll_eq, h0g, h0a, h0c]
  · intro x
    have hlt : squarefreeCount x.N ≤ 2 ^ x.M := le_trans (squarefreeCount_le_N x.N) (le_of_lt (natGe2_N_lt_two_pow x))
    have hl := natEnc_length_le_of_le_two_pow hlt
    change (natEnc (squarefreeCount x.N)).length ≤ 3 * x.M + 3
    omega

end PrimeDirichletTM2.TM2.MultSummatory
