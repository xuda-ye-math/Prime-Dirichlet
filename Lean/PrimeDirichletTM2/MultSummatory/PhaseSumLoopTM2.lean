import PrimeDirichletTM2.MultSummatory.PhaseSumStepTM2
import PrimeDirichletTM2.MultSummatory.DivisorTotientTM2

/-!
# Generic Phase-Only Quadrature Outer Loop & Strict-IO Lifts (`PhaseSumLoopTM2`)

Completes the reusable Stage B3 phase-only quadrature engine (shared by Mertens and Squarefree):
1. Single-loop state machine (`PhaseLoopState`, `tmPhaseLoopStep`, `tmPhaseSumLoop`) iterating over
   all `1 ≤ ℓ_d < M'` and `0 ≤ idx < phaseTupleCard ℓ_d (20 * M')` in a single `tmLoopBounded`,
   accumulating `phaseTermInt` in a signed integer accumulator of bit-length `O((M')^2)`.
2. Final exact half-upward rounding (`tmRoundHalfUp` at shift `phaseShift M'`) and end-to-end
   generic theorem **`phaseSumEval_tm2`**: given any `PhaseBoxCircuitFamily M₀ hM₀` (`1024 ≤ M₀`),
   builds a `TM2Spec (eSummatoryInst (M₀ := M₀)) intBitEnc fam.target` in bit time
   `A_t * (M')^d_t * 2^(c_t * M' / √(log M'))` and working space `A_s * (M')^d_s`.
3. Shared strict-IO `NatGe2` wrappers (`remark1_int_from_inst_machine`,
   `remark1_nat_from_inst_machine`) for `intBitEnc` (Mertens) and `natBitEnc` (Squarefree).
-/

open scoped Classical BigOperators
open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory PrimeDirichletTM2.QuadratureMath
open PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines PrimeDirichletTM2.TM2.BTNEngine
open PrimeDirichletTM2.TM2.ArithSubroutines PrimeDirichletTM2.TM2.SubexpLeastPrime
open PrimeDirichletTM2.TM2.AffineCounting
open PrimeDirichletTM2.BTNMath PrimeDirichletTM2.BTNMath.CircuitState

namespace PrimeDirichletTM2.TM2.MultSummatory

set_option Elab.async false

/-! ## Section 1: Loop State, Clamped Query Projection, and `[irreducible]` Step Primitives -/

/-- Loop state `(a, ((ℓ_d, idx), acc))` for the single-loop phase-only quadrature accumulator. -/
abbrev PhaseLoopState (M₀ : ℕ) := SummatoryInstance M₀ × ((ℕ × ℕ) × ℤ)

def phaseLoopStateEnc {M₀ : ℕ} (s : PhaseLoopState M₀) : List Bool :=
  pairBitEnc (eSummatoryInst (M₀ := M₀)) (pairBitEnc nat2Enc intBitEnc) s

abbrev SumRaw := (ℕ × ℕ) × List Bool
abbrev sumRawEnc : SumRaw → List Bool := pairBitEnc nat2Enc boolListBitEnc
abbrev PhaseLoopRaw := SumRaw × ((ℕ × ℕ) × ℤ)
abbrev phaseLoopRawEnc : PhaseLoopRaw → List Bool :=
  pairBitEnc sumRawEnc (pairBitEnc nat2Enc intBitEnc)

def sumInstToRaw {M₀ : ℕ} (a : SummatoryInstance M₀) : SumRaw :=
  ((a.N, a.M'), List.replicate a.M' false)

def phaseLoopToRaw {M₀ : ℕ} (s : PhaseLoopState M₀) : PhaseLoopRaw :=
  (sumInstToRaw s.1, s.2)

/-- Clamped projection from any `PhaseLoopState M₀` to a valid `PhaseBoxQuery M₀`
(equals `(a, ℓ_d, idx)` whenever `1 ≤ ℓ_d < a.M'` and `idx < phaseTupleCard ℓ_d (phaseP1 a.M')`). -/
def loopStateToQuery {M₀ : ℕ} (hM₀ : 1024 ≤ M₀) (s : PhaseLoopState M₀) : PhaseBoxQuery M₀ :=
  let M' := s.1.M'
  let hM1024 : 1024 ≤ M' := le_trans hM₀ s.1.hM'
  let ℓ_eff := if 1 ≤ s.2.1.1 ∧ s.2.1.1 < M' then s.2.1.1 else 1
  have hℓ_lo : 1 ≤ ℓ_eff := by dsimp only [ℓ_eff]; split_ifs with h <;> omega
  have hℓ_hi : ℓ_eff < M' := by dsimp only [ℓ_eff]; split_ifs with h <;> omega
  let C := phaseTupleCard ℓ_eff (phaseP1 M')
  let idx_eff := if s.2.1.2 < C then s.2.1.2 else 0
  have hIdx : idx_eff < C := by
    dsimp only [idx_eff, C]
    split_ifs with h
    · exact h
    · exact phaseTupleCard_pos (by unfold phaseP1; omega)
  ⟨⟨s.1.N, M', ℓ_eff, s.1.hN2, s.1.hN_lt, hℓ_lo, hℓ_hi, s.1.hM'⟩, idx_eff, hIdx⟩

private def loopToQueryRawFn (p : PhaseLoopRaw) : PhaseQueryRaw :=
  let M' := p.1.1.2
  let ℓ_d := p.2.1.1
  let idx := p.2.1.2
  let ℓ_eff := if (decide (1 ≤ ℓ_d) && decide (ℓ_d < M')) then ℓ_d else 1
  let C := phaseTupleCard ℓ_eff (phaseP1 M')
  let idx_eff := if decide (idx < C) then idx else 0
  (((p.1.1, ℓ_eff), p.1.2), idx_eff)

private noncomputable def ptmLoopToQueryRaw :
    PTM2 phaseLoopRawEnc phaseQueryRawEnc loopToQueryRawFn :=
  let mInst := PTM2.fst sumRawEnc (pairBitEnc nat2Enc intBitEnc)
  let mRest := PTM2.snd sumRawEnc (pairBitEnc nat2Enc intBitEnc)
  let mNM := mInst.comp (PTM2.fst nat2Enc boolListBitEnc)
  let mWBus := mInst.comp (PTM2.snd nat2Enc boolListBitEnc)
  let mM := mNM.comp (PTM2.snd natEnc natEnc)
  let mLd := (mRest.comp (PTM2.fst nat2Enc intBitEnc)).comp (PTM2.fst natEnc natEnc)
  let mIdx := (mRest.comp (PTM2.fst nat2Enc intBitEnc)).comp (PTM2.snd natEnc natEnc)
  let mOkL := (((PTM2.const phaseLoopRawEnc natEnc 1).pair mLd).comp PTM2.natLe |>.pair
    ((mLd.pair mM).comp PTM2.natLt)).comp PTM2.boolAnd
  let mLeff := mOkL.cond mLd (PTM2.const phaseLoopRawEnc natEnc 1)
  let mP1 := ((PTM2.const phaseLoopRawEnc natEnc 20).pair mM).comp PTM2.natMul
  let mC := (mLeff.pair mP1).comp ⟨tmPhaseTupleCard, polyTM2_phaseTupleCard⟩
  let mIeff := ((mIdx.pair mC).comp PTM2.natLt).cond mIdx (PTM2.const phaseLoopRawEnc natEnc 0)
  (((mNM.pair mLeff).pair mWBus).pair mIeff).weaken (fun _ => rfl)

private noncomputable def tmLoopToQueryRaw := ptmLoopToQueryRaw.spec
private lemma polyTM2_loopToQueryRaw : PolyTM2 tmLoopToQueryRaw := ptmLoopToQueryRaw.poly
attribute [irreducible] tmLoopToQueryRaw

private noncomputable def tmLoopToQuery {M₀ : ℕ} (hM₀ : 1024 ≤ M₀) :
    TM2Spec (phaseLoopStateEnc (M₀ := M₀)) (ePhaseBoxQuery (M₀ := M₀)) (loopStateToQuery hM₀) :=
  tmLoopToQueryRaw.pullback phaseLoopToRaw (fun _ => rfl) (fun s => by
    unfold ePhaseBoxQuery ePhaseBoxInst phaseQueryRawEnc phaseBoxRawEnc
    dsimp only [loopStateToQuery, loopToQueryRawFn, phaseLoopToRaw, sumInstToRaw]
    have hcond : (decide (1 ≤ s.2.1.1) && decide (s.2.1.1 < s.1.M')) =
        decide (1 ≤ s.2.1.1 ∧ s.2.1.1 < s.1.M') := by
      by_cases h1 : 1 ≤ s.2.1.1 <;> by_cases h2 : s.2.1.1 < s.1.M' <;> simp [h1, h2]
    rw [hcond]
    by_cases hL : 1 ≤ s.2.1.1 ∧ s.2.1.1 < s.1.M' <;> simp [hL, pairBitEnc])

private lemma tmLoopToQuery_timeOf {M₀ : ℕ} (hM₀ : 1024 ≤ M₀) (s : PhaseLoopState M₀) :
    (tmLoopToQuery hM₀).timeOf s = tmLoopToQueryRaw.timeOf (phaseLoopToRaw s) := rfl
private lemma tmLoopToQuery_spaceOf {M₀ : ℕ} (hM₀ : 1024 ≤ M₀) (s : PhaseLoopState M₀) :
    (tmLoopToQuery hM₀).spaceOf s = tmLoopToQueryRaw.spaceOf (phaseLoopToRaw s) := rfl
attribute [irreducible] tmLoopToQuery

private noncomputable def ptmLoopDoneCondRaw :
    PTM2 phaseLoopRawEnc boolBitEnc (fun p => decide (p.2.1.1 = 0 ∨ p.1.1.2 ≤ p.2.1.1)) :=
  let mM := ((PTM2.fst sumRawEnc (pairBitEnc nat2Enc intBitEnc)).comp
    (PTM2.fst nat2Enc boolListBitEnc)).comp (PTM2.snd natEnc natEnc)
  let mLd := ((PTM2.snd sumRawEnc (pairBitEnc nat2Enc intBitEnc)).comp
    (PTM2.fst nat2Enc intBitEnc)).comp (PTM2.fst natEnc natEnc)
  let mZ := (mLd.pair (PTM2.const phaseLoopRawEnc natEnc 0)).comp PTM2.natLe
  let mGe := (mM.pair mLd).comp PTM2.natLe
  (mZ.cond (PTM2.const phaseLoopRawEnc boolBitEnc true) mGe).weaken (fun p => by
    by_cases h0 : p.2.1.1 = 0 <;> by_cases h1 : p.1.1.2 ≤ p.2.1.1 <;> simp [h0, h1])
private noncomputable def tmLoopDoneCondRaw := ptmLoopDoneCondRaw.spec
private lemma polyTM2_loopDoneCondRaw : PolyTM2 tmLoopDoneCondRaw := ptmLoopDoneCondRaw.poly
attribute [irreducible] tmLoopDoneCondRaw

private noncomputable def ptmLoopRollCondRaw :
    PTM2 phaseLoopRawEnc boolBitEnc (fun p => decide (phaseTupleCard p.2.1.1 (phaseP1 p.1.1.2) ≤ p.2.1.2)) :=
  let mM := ((PTM2.fst sumRawEnc (pairBitEnc nat2Enc intBitEnc)).comp
    (PTM2.fst nat2Enc boolListBitEnc)).comp (PTM2.snd natEnc natEnc)
  let mLI := (PTM2.snd sumRawEnc (pairBitEnc nat2Enc intBitEnc)).comp (PTM2.fst nat2Enc intBitEnc)
  let mLd := mLI.comp (PTM2.fst natEnc natEnc)
  let mIdx := mLI.comp (PTM2.snd natEnc natEnc)
  let mP1 := ((PTM2.const phaseLoopRawEnc natEnc 20).pair mM).comp PTM2.natMul
  let mC := (mLd.pair mP1).comp ⟨tmPhaseTupleCard, polyTM2_phaseTupleCard⟩
  (mC.pair mIdx).comp PTM2.natLe
private noncomputable def tmLoopRollCondRaw := ptmLoopRollCondRaw.spec
private lemma polyTM2_loopRollCondRaw : PolyTM2 tmLoopRollCondRaw := ptmLoopRollCondRaw.poly
attribute [irreducible] tmLoopRollCondRaw

private noncomputable def ptmLoopDoneOutRaw :
    PTM2 phaseLoopRawEnc (sumBitEnc phaseLoopRawEnc intBitEnc) (fun p => Sum.inr p.2.2) :=
  ((PTM2.snd sumRawEnc (pairBitEnc nat2Enc intBitEnc)).comp (PTM2.snd nat2Enc intBitEnc)).comp
    (PTM2.inr phaseLoopRawEnc intBitEnc)
private noncomputable def tmLoopDoneOutRaw := ptmLoopDoneOutRaw.spec
private lemma polyTM2_loopDoneOutRaw : PolyTM2 tmLoopDoneOutRaw := ptmLoopDoneOutRaw.poly
attribute [irreducible] tmLoopDoneOutRaw

private noncomputable def ptmLoopRollOutRaw :
    PTM2 phaseLoopRawEnc (sumBitEnc phaseLoopRawEnc intBitEnc)
      (fun p => Sum.inl (p.1, ((p.2.1.1 + 1, 0), p.2.2))) :=
  let mInst := PTM2.fst sumRawEnc (pairBitEnc nat2Enc intBitEnc)
  let mRest := PTM2.snd sumRawEnc (pairBitEnc nat2Enc intBitEnc)
  let mLd := (mRest.comp (PTM2.fst nat2Enc intBitEnc)).comp (PTM2.fst natEnc natEnc)
  let mAcc := mRest.comp (PTM2.snd nat2Enc intBitEnc)
  (mInst.pair (((mLd.comp (PTM2.addConst 1)).pair (PTM2.const phaseLoopRawEnc natEnc 0)).pair mAcc)).comp
    (PTM2.inl phaseLoopRawEnc intBitEnc)
private noncomputable def tmLoopRollOutRaw := ptmLoopRollOutRaw.spec
private lemma polyTM2_loopRollOutRaw : PolyTM2 tmLoopRollOutRaw := ptmLoopRollOutRaw.poly
attribute [irreducible] tmLoopRollOutRaw

private noncomputable def ptmLoopAddTermRaw :
    PTM2 (pairBitEnc phaseLoopRawEnc intBitEnc) (sumBitEnc phaseLoopRawEnc intBitEnc)
      (fun q => Sum.inl (q.1.1, ((q.1.2.1.1, q.1.2.1.2 + 1), q.1.2.2 + q.2))) :=
  let mS := PTM2.fst phaseLoopRawEnc intBitEnc
  let mT := PTM2.snd phaseLoopRawEnc intBitEnc
  let mInst := mS.comp (PTM2.fst sumRawEnc (pairBitEnc nat2Enc intBitEnc))
  let mRest := mS.comp (PTM2.snd sumRawEnc (pairBitEnc nat2Enc intBitEnc))
  let mLI := mRest.comp (PTM2.fst nat2Enc intBitEnc)
  let mLd := mLI.comp (PTM2.fst natEnc natEnc)
  let mIdx := mLI.comp (PTM2.snd natEnc natEnc)
  let mAcc := mRest.comp (PTM2.snd nat2Enc intBitEnc)
  let mAcc' := (mAcc.pair mT).comp PTM2.intAdd
  (mInst.pair ((mLd.pair (mIdx.comp (PTM2.addConst 1))).pair mAcc')).comp
    (PTM2.inl phaseLoopRawEnc intBitEnc)
private noncomputable def tmLoopAddTermRaw := ptmLoopAddTermRaw.spec
private lemma polyTM2_loopAddTermRaw : PolyTM2 tmLoopAddTermRaw := ptmLoopAddTermRaw.poly
attribute [irreducible] tmLoopAddTermRaw

/-! ## Section 2: Loop Step Machine `tmPhaseLoopStep` and Cost Bound -/

/-- Exact one-step transition function of the phase-only quadrature outer loop. -/
noncomputable def phaseLoopStepFn {M₀ : ℕ} {hM₀ : 1024 ≤ M₀} {fam : PhaseBoxCircuitFamily M₀ hM₀}
    (ora : PhaseTermOracle M₀ hM₀ fam) (s : PhaseLoopState M₀) : PhaseLoopState M₀ ⊕ ℤ :=
  if s.2.1.1 = 0 ∨ s.1.M' ≤ s.2.1.1 then Sum.inr s.2.2
  else if phaseTupleCard s.2.1.1 (phaseP1 s.1.M') ≤ s.2.1.2 then
    Sum.inl (s.1, ((s.2.1.1 + 1, 0), s.2.2))
  else
    let q := loopStateToQuery hM₀ s
    Sum.inl (s.1, ((s.2.1.1, s.2.1.2 + 1), s.2.2 + phaseTermInt q.box.ℓ_d q.box.M' q.idx (ora.Zof q)))

/-- Size parameter `loopW s = M' + |ℓ_d| + |idx| + |acc|` controlling every step bit-length. -/
def loopW {M₀ : ℕ} (s : PhaseLoopState M₀) : ℕ :=
  s.1.M' + (natEnc s.2.1.1).length + (natEnc s.2.1.2).length + (intBitEnc s.2.2).length

lemma phaseLoopStateEnc_len_le {M₀ : ℕ} (hM₀ : 1024 ≤ M₀) (s : PhaseLoopState M₀) :
    (phaseLoopStateEnc s).length ≤ 60 * loopW s := by
  have hS := (eSummatoryInst_len_bounds (by omega : 16 ≤ M₀) s.1).2
  have hM : 1024 ≤ s.1.M' := le_trans hM₀ s.1.hM'
  unfold phaseLoopStateEnc loopW
  simp only [pairBitEnc_length, nat2Enc]
  omega

private noncomputable def tmLoopDoneC (M₀ : ℕ) :
    TM2Spec (phaseLoopStateEnc (M₀ := M₀)) boolBitEnc (fun s => decide (s.2.1.1 = 0 ∨ s.1.M' ≤ s.2.1.1)) :=
  tmLoopDoneCondRaw.pullback phaseLoopToRaw (fun _ => rfl) (fun _ => rfl)
private noncomputable def tmLoopRollC (M₀ : ℕ) :
    TM2Spec (phaseLoopStateEnc (M₀ := M₀)) boolBitEnc
      (fun s => decide (phaseTupleCard s.2.1.1 (phaseP1 s.1.M') ≤ s.2.1.2)) :=
  tmLoopRollCondRaw.pullback phaseLoopToRaw (fun _ => rfl) (fun _ => rfl)
private noncomputable def tmLoopDoneO (M₀ : ℕ) :
    TM2Spec (phaseLoopStateEnc (M₀ := M₀)) (sumBitEnc (phaseLoopStateEnc (M₀ := M₀)) intBitEnc)
      (fun s => Sum.inr s.2.2) :=
  tmLoopDoneOutRaw.pullback phaseLoopToRaw (fun _ => rfl) (fun _ => rfl)
private noncomputable def tmLoopRollO (M₀ : ℕ) :
    TM2Spec (phaseLoopStateEnc (M₀ := M₀)) (sumBitEnc (phaseLoopStateEnc (M₀ := M₀)) intBitEnc)
      (fun s => Sum.inl (s.1, ((s.2.1.1 + 1, 0), s.2.2))) :=
  tmLoopRollOutRaw.pullback phaseLoopToRaw (fun _ => rfl) (fun _ => rfl)
private noncomputable def tmLoopAdd (M₀ : ℕ) :
    TM2Spec (pairBitEnc (phaseLoopStateEnc (M₀ := M₀)) intBitEnc)
      (sumBitEnc (phaseLoopStateEnc (M₀ := M₀)) intBitEnc)
      (fun p => Sum.inl (p.1.1, ((p.1.2.1.1, p.1.2.1.2 + 1), p.1.2.2 + p.2))) :=
  tmLoopAddTermRaw.pullback (fun p => (phaseLoopToRaw p.1, p.2)) (fun _ => rfl) (fun _ => rfl)

private lemma tmLoopDoneC_ts (M₀ : ℕ) (s : PhaseLoopState M₀) :
    (tmLoopDoneC M₀).timeOf s = tmLoopDoneCondRaw.timeOf (phaseLoopToRaw s) ∧
    (tmLoopDoneC M₀).spaceOf s = tmLoopDoneCondRaw.spaceOf (phaseLoopToRaw s) := ⟨rfl, rfl⟩
private lemma tmLoopRollC_ts (M₀ : ℕ) (s : PhaseLoopState M₀) :
    (tmLoopRollC M₀).timeOf s = tmLoopRollCondRaw.timeOf (phaseLoopToRaw s) ∧
    (tmLoopRollC M₀).spaceOf s = tmLoopRollCondRaw.spaceOf (phaseLoopToRaw s) := ⟨rfl, rfl⟩
private lemma tmLoopDoneO_ts (M₀ : ℕ) (s : PhaseLoopState M₀) :
    (tmLoopDoneO M₀).timeOf s = tmLoopDoneOutRaw.timeOf (phaseLoopToRaw s) ∧
    (tmLoopDoneO M₀).spaceOf s = tmLoopDoneOutRaw.spaceOf (phaseLoopToRaw s) := ⟨rfl, rfl⟩
private lemma tmLoopRollO_ts (M₀ : ℕ) (s : PhaseLoopState M₀) :
    (tmLoopRollO M₀).timeOf s = tmLoopRollOutRaw.timeOf (phaseLoopToRaw s) ∧
    (tmLoopRollO M₀).spaceOf s = tmLoopRollOutRaw.spaceOf (phaseLoopToRaw s) := ⟨rfl, rfl⟩
private lemma tmLoopAdd_ts (M₀ : ℕ) (p : PhaseLoopState M₀ × ℤ) :
    (tmLoopAdd M₀).timeOf p = tmLoopAddTermRaw.timeOf (phaseLoopToRaw p.1, p.2) ∧
    (tmLoopAdd M₀).spaceOf p = tmLoopAddTermRaw.spaceOf (phaseLoopToRaw p.1, p.2) := ⟨rfl, rfl⟩
attribute [irreducible] tmLoopDoneC tmLoopRollC tmLoopDoneO tmLoopRollO tmLoopAdd

private noncomputable def tmLoopCont {M₀ : ℕ} {hM₀ : 1024 ≤ M₀} {fam : PhaseBoxCircuitFamily M₀ hM₀}
    (ora : PhaseTermOracle M₀ hM₀ fam) :
    TM2Spec (phaseLoopStateEnc (M₀ := M₀)) (sumBitEnc (phaseLoopStateEnc (M₀ := M₀)) intBitEnc)
      (fun s =>
        let q := loopStateToQuery hM₀ s
        Sum.inl (s.1, ((s.2.1.1, s.2.1.2 + 1), s.2.2 + phaseTermInt q.box.ℓ_d q.box.M' q.idx (ora.Zof q)))) :=
  let m := TM2Spec.comp (TM2Spec.pair (TM2Spec.id (phaseLoopStateEnc (M₀ := M₀)))
    (TM2Spec.comp (tmLoopToQuery hM₀) ora.M_term)) (tmLoopAdd M₀)
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmLoopCont_timeOf {M₀ : ℕ} {hM₀ : 1024 ≤ M₀} {fam : PhaseBoxCircuitFamily M₀ hM₀}
    (ora : PhaseTermOracle M₀ hM₀ fam) (s : PhaseLoopState M₀) :
    (tmLoopCont ora).timeOf s =
      (TM2Spec.comp (TM2Spec.pair (TM2Spec.id (phaseLoopStateEnc (M₀ := M₀)))
        (TM2Spec.comp (tmLoopToQuery hM₀) ora.M_term)) (tmLoopAdd M₀)).timeOf s := rfl

private lemma tmLoopCont_spaceOf {M₀ : ℕ} {hM₀ : 1024 ≤ M₀} {fam : PhaseBoxCircuitFamily M₀ hM₀}
    (ora : PhaseTermOracle M₀ hM₀ fam) (s : PhaseLoopState M₀) :
    (tmLoopCont ora).spaceOf s =
      (TM2Spec.comp (TM2Spec.pair (TM2Spec.id (phaseLoopStateEnc (M₀ := M₀)))
        (TM2Spec.comp (tmLoopToQuery hM₀) ora.M_term)) (tmLoopAdd M₀)).spaceOf s := rfl

attribute [irreducible] tmLoopCont

/-- Constructive `FinTM2` step machine for `phaseLoopStepFn ora`. -/
noncomputable def tmPhaseLoopStep {M₀ : ℕ} {hM₀ : 1024 ≤ M₀} {fam : PhaseBoxCircuitFamily M₀ hM₀}
    (ora : PhaseTermOracle M₀ hM₀ fam) :
    TM2Spec (phaseLoopStateEnc (M₀ := M₀)) (sumBitEnc (phaseLoopStateEnc (M₀ := M₀)) intBitEnc)
      (phaseLoopStepFn ora) :=
  let mElse := TM2Spec.cond (tmLoopRollC M₀) (tmLoopRollO M₀) (tmLoopCont ora)
  let mFull := TM2Spec.cond (tmLoopDoneC M₀) (tmLoopDoneO M₀) mElse
  mFull.weaken (fun s => by
    unfold phaseLoopStepFn
    by_cases h1 : s.2.1.1 = 0 ∨ s.1.M' ≤ s.2.1.1
    · simp [h1]
    · by_cases h2 : phaseTupleCard s.2.1.1 (phaseP1 s.1.M') ≤ s.2.1.2
      · simp [h1, h2]
      · simp [h1, h2])
    mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

/-- Helper: polynomial bound for `M_poly` pulled back along `phaseLoopToRaw` in terms of `loopW s`. -/
private lemma poly_on_loopW {M₀ : ℕ} {β : Type} {eb : β → List Bool} {f : PhaseLoopRaw → β}
    (hM₀ : 1024 ≤ M₀) {M : TM2Spec phaseLoopRawEnc eb f} (hM : PolyTM2 M) :
    ∃ C d : ℕ, ∀ s : PhaseLoopState M₀,
      M.timeOf (phaseLoopToRaw s) ≤ C * (loopW s) ^ d ∧
      M.spaceOf (phaseLoopToRaw s) ≤ C * (loopW s) ^ d := by
  rcases hM with ⟨C, d, h⟩
  refine ⟨C * 61 ^ d, d, fun s => ?_⟩
  have hL := phaseLoopStateEnc_len_le hM₀ s
  have hW1 : 1 ≤ loopW s := by unfold loopW; have := le_trans hM₀ s.1.hM'; omega
  have h1 : (phaseLoopRawEnc (phaseLoopToRaw s)).length + 1 ≤ 61 * loopW s := by
    change (phaseLoopStateEnc s).length + 1 ≤ 61 * loopW s; omega
  have hp : ((phaseLoopRawEnc (phaseLoopToRaw s)).length + 1) ^ d ≤ 61 ^ d * (loopW s) ^ d := by
    calc _ ≤ (61 * loopW s) ^ d := Nat.pow_le_pow_left h1 d
      _ = 61 ^ d * (loopW s) ^ d := mul_pow 61 _ d
  exact ⟨by simpa only [mul_assoc] using le_trans (h _).1 (Nat.mul_le_mul_left C hp),
         by simpa only [mul_assoc] using le_trans (h _).2 (Nat.mul_le_mul_left C hp)⟩

private lemma tmPhaseLoopStep_space_aux {M₀ : ℕ} {hM₀ : 1024 ≤ M₀} {fam : PhaseBoxCircuitFamily M₀ hM₀}
    (ora : PhaseTermOracle M₀ hM₀ fam) (s : PhaseLoopState M₀)
    {WDs Cq Cdc Crc Cdo Cro Cadd Ksp : ℕ} (hWs_1 : 1 ≤ WDs)
    (hStL' : (phaseLoopStateEnc s).length ≤ 60 * WDs)
    (hQs' : tmLoopToQueryRaw.spaceOf (phaseLoopToRaw s) ≤ Cq * WDs)
    (hDCs' : tmLoopDoneCondRaw.spaceOf (phaseLoopToRaw s) ≤ Cdc * WDs)
    (hRCs' : tmLoopRollCondRaw.spaceOf (phaseLoopToRaw s) ≤ Crc * WDs)
    (hDOs' : tmLoopDoneOutRaw.spaceOf (phaseLoopToRaw s) ≤ Cdo * WDs)
    (hROs' : tmLoopRollOutRaw.spaceOf (phaseLoopToRaw s) ≤ Cro * WDs)
    (hTermS' : ora.M_term.spaceOf (loopStateToQuery hM₀ s) ≤ ora.A_s * WDs)
    (hTermO' : (intBitEnc (phaseTermInt (loopStateToQuery hM₀ s).box.ℓ_d (loopStateToQuery hM₀ s).box.M'
      (loopStateToQuery hM₀ s).idx (ora.Zof (loopStateToQuery hM₀ s)))).length ≤ ora.A_s * WDs)
    (hQL' : (ePhaseBoxQuery (loopStateToQuery hM₀ s)).length ≤ 100 * WDs)
    (hAddS : tmLoopAddTermRaw.spaceOf (phaseLoopToRaw s, phaseTermInt (loopStateToQuery hM₀ s).box.ℓ_d
      (loopStateToQuery hM₀ s).box.M' (loopStateToQuery hM₀ s).idx (ora.Zof (loopStateToQuery hM₀ s))) ≤ Cadd * WDs)
    (hDOo : (sumBitEnc (phaseLoopStateEnc (M₀ := M₀)) intBitEnc (Sum.inr s.2.2)).length ≤ Cdo * WDs)
    (hROo : (sumBitEnc (phaseLoopStateEnc (M₀ := M₀)) intBitEnc (Sum.inl (s.1, ((s.2.1.1 + 1, 0), s.2.2)))).length ≤ Cro * WDs)
    (hAddO : (sumBitEnc (phaseLoopStateEnc (M₀ := M₀)) intBitEnc
      (Sum.inl (s.1, ((s.2.1.1, s.2.1.2 + 1), s.2.2 + phaseTermInt (loopStateToQuery hM₀ s).box.ℓ_d
        (loopStateToQuery hM₀ s).box.M' (loopStateToQuery hM₀ s).idx (ora.Zof (loopStateToQuery hM₀ s)))))).length ≤ Cadd * WDs)
    (hKsp_eq : Ksp * WDs = 320 * (60 * WDs) + 320 * (Cq * WDs) + 320 * (Cdc * WDs) +
      320 * (Crc * WDs) + 320 * (Cdo * WDs) + 320 * (Cro * WDs) + 320 * (ora.A_s * WDs) +
      320 * (Cadd * WDs) + 32000 * WDs) :
    (tmPhaseLoopStep ora).spaceOf s ≤ Ksp * WDs := by
  set q := loopStateToQuery hM₀ s
  set tVal := phaseTermInt q.box.ℓ_d q.box.M' q.idx (ora.Zof q)
  have hTermOnS_S : (TM2Spec.comp (tmLoopToQuery hM₀) ora.M_term).spaceOf s ≤
      Cq * WDs + ora.A_s * WDs + 2 * (60 * WDs) + 100 * WDs + 2 * (ora.A_s * WDs) + WDs := by
    have h := tm2Spec_comp_spaceOf_le (tmLoopToQuery hM₀) ora.M_term s
    rw [tmLoopToQuery_spaceOf] at h
    linarith only [h, hQs', hTermS', hStL', hQL', hTermO', hWs_1]
  have hPairL : (pairBitEnc (phaseLoopStateEnc (M₀ := M₀)) intBitEnc (s, tVal)).length ≤
      2 * (60 * WDs) + ora.A_s * WDs + 2 * WDs := by
    rw [pairBitEnc_length]; dsimp only; linarith only [hStL', hTermO', hWs_1]
  have hPairS : (TM2Spec.pair (TM2Spec.id (phaseLoopStateEnc (M₀ := M₀)))
      (TM2Spec.comp (tmLoopToQuery hM₀) ora.M_term)).spaceOf s ≤
      Cq * WDs + 5 * (ora.A_s * WDs) + 12 * (60 * WDs) + 100 * WDs + 20 * WDs := by
    have h := tm2Spec_pair_spaceOf_le (TM2Spec.id (phaseLoopStateEnc (M₀ := M₀)))
      (TM2Spec.comp (tmLoopToQuery hM₀) ora.M_term) s
    rw [tm2Spec_id_spaceOf] at h
    linarith only [h, hTermOnS_S, hStL', hTermO', hPairL, hWs_1]
  have hContS : (tmLoopCont ora).spaceOf s ≤
      Cq * WDs + 6 * (ora.A_s * WDs) + 16 * (60 * WDs) + 100 * WDs + 3 * (Cadd * WDs) + 30 * WDs := by
    rw [tmLoopCont_spaceOf]
    have h := tm2Spec_comp_spaceOf_le (TM2Spec.pair (TM2Spec.id (phaseLoopStateEnc (M₀ := M₀)))
      (TM2Spec.comp (tmLoopToQuery hM₀) ora.M_term)) (tmLoopAdd M₀) s
    rw [(tmLoopAdd_ts M₀ _).2] at h; dsimp only at h
    linarith only [h, hPairS, hAddS, hStL', hPairL, hAddO, hWs_1]
  have hnn : 0 ≤ Cq * WDs ∧ 0 ≤ Cdc * WDs ∧ 0 ≤ Crc * WDs ∧ 0 ≤ Cdo * WDs ∧
      0 ≤ Cro * WDs ∧ 0 ≤ ora.A_s * WDs ∧ 0 ≤ Cadd * WDs :=
    ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  unfold tmPhaseLoopStep; rw [tm2Spec_weaken_spaceOf]
  have h1 := tm2Spec_cond_spaceOf_le (tmLoopDoneC M₀) (tmLoopDoneO M₀)
    (TM2Spec.cond (tmLoopRollC M₀) (tmLoopRollO M₀) (tmLoopCont ora)) s
  have h2 := tm2Spec_cond_spaceOf_le (tmLoopRollC M₀) (tmLoopRollO M₀) (tmLoopCont ora) s
  rw [(tmLoopDoneC_ts M₀ s).2, (tmLoopDoneO_ts M₀ s).2] at h1
  rw [(tmLoopRollC_ts M₀ s).2, (tmLoopRollO_ts M₀ s).2] at h2
  by_cases hc1 : s.2.1.1 = 0 ∨ s.1.M' ≤ s.2.1.1
  · simp only [hc1, decide_true, ↓reduceIte] at h1
    linarith only [h1, hDCs', hDOs', hStL', hDOo, hWs_1, hKsp_eq,
      hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2.1, hnn.2.2.2.2.1, hnn.2.2.2.2.2.1, hnn.2.2.2.2.2.2]
  · simp only [hc1, decide_false, Bool.false_eq_true, ↓reduceIte] at h1
    by_cases hc2 : phaseTupleCard s.2.1.1 (phaseP1 s.1.M') ≤ s.2.1.2
    · simp only [hc2, decide_true, ↓reduceIte] at h1 h2
      have h2' := le_trans h2 (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hRCs' hROs')
        (Nat.mul_le_mul_left 3 hStL')) (Nat.mul_le_mul_left 2 hROo)) 1)
      have h1' := le_trans h1 (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hDCs' h2')
        (Nat.mul_le_mul_left 3 hStL')) (Nat.mul_le_mul_left 2 hROo)) 1)
      exact le_trans h1' (by linarith only [hWs_1, hKsp_eq,
        hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2.1, hnn.2.2.2.2.1, hnn.2.2.2.2.2.1, hnn.2.2.2.2.2.2])
    · simp only [hc2, decide_false, Bool.false_eq_true, ↓reduceIte] at h1 h2
      have h2' := le_trans h2 (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hRCs' hContS)
        (Nat.mul_le_mul_left 3 hStL')) (Nat.mul_le_mul_left 2 hAddO)) 1)
      have h1' := le_trans h1 (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hDCs' h2')
        (Nat.mul_le_mul_left 3 hStL')) (Nat.mul_le_mul_left 2 hAddO)) 1)
      exact le_trans h1' (by linarith only [hWs_1, hKsp_eq,
        hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2.1, hnn.2.2.2.2.1, hnn.2.2.2.2.2.1, hnn.2.2.2.2.2.2])

private lemma tmPhaseLoopStep_cost {M₀ : ℕ} {hM₀ : 1024 ≤ M₀} {fam : PhaseBoxCircuitFamily M₀ hM₀}
    (ora : PhaseTermOracle M₀ hM₀ fam) :
    ∃ A_t d_t A_s d_s : ℕ, ∀ s : PhaseLoopState M₀,
      ((tmPhaseLoopStep ora).timeOf s : ℝ) ≤ (A_t : ℝ) * (loopW s : ℝ) ^ d_t *
        (2 : ℝ) ^ (ora.c_t * (s.1.M' : ℝ) / Real.sqrt (Real.log (s.1.M' : ℝ))) ∧
      (tmPhaseLoopStep ora).spaceOf s ≤ A_s * (loopW s) ^ d_s := by
  obtain ⟨Cq, dq, hQ⟩ := poly_on_loopW hM₀ polyTM2_loopToQueryRaw
  obtain ⟨Cdc, ddc, hDC⟩ := poly_on_loopW hM₀ polyTM2_loopDoneCondRaw
  obtain ⟨Crc, drc, hRC⟩ := poly_on_loopW hM₀ polyTM2_loopRollCondRaw
  obtain ⟨Cdo, ddo, hDO⟩ := poly_on_loopW hM₀ polyTM2_loopDoneOutRaw
  obtain ⟨Cro, dro, hRO⟩ := poly_on_loopW hM₀ polyTM2_loopRollOutRaw
  rcases polyTM2_loopAddTermRaw with ⟨Ca, da, hAdd⟩
  set D0 := max (max (max dq ddc) (max drc ddo)) (max (max dro ora.d_s) 1)
  set Badd := 2 * (60 + ora.A_s) + 10
  set Ds := max D0 (D0 * da)
  set Cadd := Ca * Badd ^ da
  set Ksp := 320 * (60 + Cq + Cdc + Crc + Cdo + Cro + ora.A_s + Cadd + 100)
  set Dt := max Ds ora.d_t
  set Ktm := 40 * (ora.A_t + Ksp + 20)
  refine ⟨Ktm, Dt, Ksp, Ds, fun s => ?_⟩
  set M := s.1.M'
  set W := loopW s
  have hM1024 : 1024 ≤ M := le_trans hM₀ s.1.hM'
  have hMW : M ≤ W := by dsimp only [W, loopW]; omega
  have hW1 : 1 ≤ W := by omega
  have hW0_1 : 1 ≤ W ^ D0 := one_le_pow₀ hW1
  have hWs_1 : 1 ≤ W ^ Ds := one_le_pow₀ hW1
  have hD0s : W ^ D0 ≤ W ^ Ds := Nat.pow_le_pow_right hW1 (le_max_left _ _)
  have h1D0 : 1 ≤ D0 := le_trans (le_max_right _ _) (le_max_right _ _)
  have hW_D0 : W ≤ W ^ D0 := by simpa only [pow_one] using Nat.pow_le_pow_right hW1 h1D0
  have hStL : (phaseLoopStateEnc s).length ≤ 60 * W ^ D0 :=
    le_trans (phaseLoopStateEnc_len_le hM₀ s) (Nat.mul_le_mul_left 60 hW_D0)
  have hPow0 : ∀ {C d}, d ≤ D0 → C * W ^ d ≤ C * W ^ D0 := fun hd =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 hd)
  have hQt : tmLoopToQueryRaw.timeOf (phaseLoopToRaw s) ≤ Cq * W ^ D0 :=
    le_trans (hQ s).1 (hPow0 (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)))
  have hQs : tmLoopToQueryRaw.spaceOf (phaseLoopToRaw s) ≤ Cq * W ^ D0 :=
    le_trans (hQ s).2 (hPow0 (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)))
  have hDCt : tmLoopDoneCondRaw.timeOf (phaseLoopToRaw s) ≤ Cdc * W ^ D0 :=
    le_trans (hDC s).1 (hPow0 (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)))
  have hDCs : tmLoopDoneCondRaw.spaceOf (phaseLoopToRaw s) ≤ Cdc * W ^ D0 :=
    le_trans (hDC s).2 (hPow0 (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)))
  have hRCt : tmLoopRollCondRaw.timeOf (phaseLoopToRaw s) ≤ Crc * W ^ D0 :=
    le_trans (hRC s).1 (hPow0 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)))
  have hRCs : tmLoopRollCondRaw.spaceOf (phaseLoopToRaw s) ≤ Crc * W ^ D0 :=
    le_trans (hRC s).2 (hPow0 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)))
  have hDOt : tmLoopDoneOutRaw.timeOf (phaseLoopToRaw s) ≤ Cdo * W ^ D0 :=
    le_trans (hDO s).1 (hPow0 (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)))
  have hDOs : tmLoopDoneOutRaw.spaceOf (phaseLoopToRaw s) ≤ Cdo * W ^ D0 :=
    le_trans (hDO s).2 (hPow0 (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)))
  have hROt : tmLoopRollOutRaw.timeOf (phaseLoopToRaw s) ≤ Cro * W ^ D0 :=
    le_trans (hRO s).1 (hPow0 (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)))
  have hROs : tmLoopRollOutRaw.spaceOf (phaseLoopToRaw s) ≤ Cro * W ^ D0 :=
    le_trans (hRO s).2 (hPow0 (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)))
  set q := loopStateToQuery hM₀ s
  have hqM : q.box.M' = M := rfl
  have hTermS : ora.M_term.spaceOf q ≤ ora.A_s * W ^ D0 := by
    have h1 := (ora.hCost q).2; rw [hqM] at h1
    exact le_trans h1 (Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_left hMW ora.d_s)
      (Nat.pow_le_pow_right hW1 (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)))))
  have hTermO : (intBitEnc (phaseTermInt q.box.ℓ_d q.box.M' q.idx (ora.Zof q))).length ≤ ora.A_s * W ^ D0 :=
    le_trans (tm2Spec_output_length_le_spaceOf ora.M_term q) hTermS
  have hQL : (ePhaseBoxQuery q).length ≤ 100 * W ^ D0 :=
    le_trans (ePhaseBoxQuery_len_le (by omega : 16 ≤ M₀) q) (by rw [hqM]; exact Nat.mul_le_mul_left 100 (le_trans hMW hW_D0))
  set tVal := phaseTermInt q.box.ℓ_d q.box.M' q.idx (ora.Zof q)
  have hAddInL : (pairBitEnc phaseLoopRawEnc intBitEnc (phaseLoopToRaw s, tVal)).length + 1 ≤ Badd * W ^ D0 := by
    rw [pairBitEnc_length]; dsimp only
    change 2 * (phaseLoopStateEnc s).length + 2 + (intBitEnc tVal).length + 1 ≤ _
    have hr : Badd * W ^ D0 = 2 * (60 * W ^ D0) + 2 * (ora.A_s * W ^ D0) + 10 * W ^ D0 := by dsimp only [Badd]; ring
    have h0a : 0 ≤ ora.A_s * W ^ D0 := Nat.zero_le _
    linarith only [hStL, hTermO, hW0_1, hr, h0a]
  have hAddPow : ((pairBitEnc phaseLoopRawEnc intBitEnc (phaseLoopToRaw s, tVal)).length + 1) ^ da ≤ Badd ^ da * W ^ Ds := by
    calc _ ≤ (Badd * W ^ D0) ^ da := Nat.pow_le_pow_left hAddInL da
      _ = Badd ^ da * W ^ (D0 * da) := by rw [mul_pow, ← pow_mul]
      _ ≤ Badd ^ da * W ^ Ds := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (le_max_right _ _))
  have hAddT : tmLoopAddTermRaw.timeOf (phaseLoopToRaw s, tVal) ≤ Cadd * W ^ Ds := by
    simpa only [Cadd, mul_assoc] using le_trans (hAdd _).1 (Nat.mul_le_mul_left Ca hAddPow)
  have hAddS : tmLoopAddTermRaw.spaceOf (phaseLoopToRaw s, tVal) ≤ Cadd * W ^ Ds := by
    simpa only [Cadd, mul_assoc] using le_trans (hAdd _).2 (Nat.mul_le_mul_left Ca hAddPow)
  have hLift : ∀ {C x}, x ≤ C * W ^ D0 → x ≤ C * W ^ Ds := fun h => le_trans h (Nat.mul_le_mul_left _ hD0s)
  have hStL' := hLift hStL; have hQt' := hLift hQt; have hQs' := hLift hQs
  have hDCt' := hLift hDCt; have hDCs' := hLift hDCs; have hRCt' := hLift hRCt; have hRCs' := hLift hRCs
  have hDOt' := hLift hDOt; have hDOs' := hLift hDOs; have hROt' := hLift hROt; have hROs' := hLift hROs
  have hTermS' := hLift hTermS; have hTermO' := hLift hTermO; have hQL' := hLift hQL
  have hDOo : (sumBitEnc (phaseLoopStateEnc (M₀ := M₀)) intBitEnc (Sum.inr s.2.2)).length ≤ Cdo * W ^ Ds :=
    le_trans (tm2Spec_output_length_le_spaceOf tmLoopDoneOutRaw (phaseLoopToRaw s)) hDOs'
  have hROo : (sumBitEnc (phaseLoopStateEnc (M₀ := M₀)) intBitEnc (Sum.inl (s.1, ((s.2.1.1 + 1, 0), s.2.2)))).length ≤ Cro * W ^ Ds :=
    le_trans (tm2Spec_output_length_le_spaceOf tmLoopRollOutRaw (phaseLoopToRaw s)) hROs'
  have hAddO : (sumBitEnc (phaseLoopStateEnc (M₀ := M₀)) intBitEnc
      (Sum.inl (s.1, ((s.2.1.1, s.2.1.2 + 1), s.2.2 + tVal)))).length ≤ Cadd * W ^ Ds :=
    le_trans (tm2Spec_output_length_le_spaceOf tmLoopAddTermRaw (phaseLoopToRaw s, tVal)) hAddS
  have hPairL : (pairBitEnc (phaseLoopStateEnc (M₀ := M₀)) intBitEnc (s, tVal)).length ≤
      2 * (60 * W ^ Ds) + ora.A_s * W ^ Ds + 2 * W ^ Ds := by
    rw [pairBitEnc_length]; dsimp only; linarith only [hStL', hTermO', hWs_1]
  have hKsp_eq : Ksp * W ^ Ds = 320 * (60 * W ^ Ds) + 320 * (Cq * W ^ Ds) + 320 * (Cdc * W ^ Ds) +
      320 * (Crc * W ^ Ds) + 320 * (Cdo * W ^ Ds) + 320 * (Cro * W ^ Ds) + 320 * (ora.A_s * W ^ Ds) +
      320 * (Cadd * W ^ Ds) + 32000 * W ^ Ds := by dsimp only [Ksp]; ring
  have hnn_all : 0 ≤ Cq * W ^ Ds ∧ 0 ≤ Cdc * W ^ Ds ∧ 0 ≤ Crc * W ^ Ds ∧ 0 ≤ Cdo * W ^ Ds ∧
      0 ≤ Cro * W ^ Ds ∧ 0 ≤ ora.A_s * W ^ Ds ∧ 0 ≤ Cadd * W ^ Ds :=
    ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  constructor
  · have hContT : (tmLoopCont ora).timeOf s ≤
        8 * ora.M_term.timeOf q + 8 * (Cq * W ^ Ds) + 60 * (60 * W ^ Ds) +
        20 * (100 * W ^ Ds) + 40 * (ora.A_s * W ^ Ds) + 8 * (Cadd * W ^ Ds) + 300 * W ^ Ds := by
      rw [tmLoopCont_timeOf, tm2Spec_comp_timeOf, tm2Spec_pair_timeOf, tm2Spec_comp_timeOf, tm2Spec_id_timeOf,
        tmLoopToQuery_timeOf, (tmLoopAdd_ts M₀ _).1]
      dsimp only
      linarith only [hQt', hAddT, hStL', hQL', hTermO', hPairL, hAddO, hWs_1]
    have hStepNat : (tmPhaseLoopStep ora).timeOf s ≤ 32 * ora.M_term.timeOf q + Ksp * W ^ Ds := by
      unfold tmPhaseLoopStep
      rw [tm2Spec_weaken_timeOf, tm2Spec_cond_timeOf]
      have h0q : 0 ≤ ora.M_term.timeOf q := Nat.zero_le _
      by_cases hc1 : s.2.1.1 = 0 ∨ s.1.M' ≤ s.2.1.1
      · simp only [hc1, decide_true, ↓reduceIte, (tmLoopDoneC_ts M₀ s).1, (tmLoopDoneO_ts M₀ s).1]
        linarith only [hDCt', hDOt', hStL', hDOo, hWs_1, hKsp_eq, h0q,
          hnn_all.1, hnn_all.2.1, hnn_all.2.2.1, hnn_all.2.2.2.1, hnn_all.2.2.2.2.1, hnn_all.2.2.2.2.2.1, hnn_all.2.2.2.2.2.2]
      · simp only [hc1, decide_false, Bool.false_eq_true, ↓reduceIte, (tmLoopDoneC_ts M₀ s).1]
        rw [tm2Spec_cond_timeOf]
        by_cases hc2 : phaseTupleCard s.2.1.1 (phaseP1 s.1.M') ≤ s.2.1.2
        · simp only [hc2, decide_true, ↓reduceIte, (tmLoopRollC_ts M₀ s).1, (tmLoopRollO_ts M₀ s).1]
          linarith only [hDCt', hRCt', hROt', hStL', hROo, hWs_1, hKsp_eq, h0q,
            hnn_all.1, hnn_all.2.1, hnn_all.2.2.1, hnn_all.2.2.2.1, hnn_all.2.2.2.2.1, hnn_all.2.2.2.2.2.1, hnn_all.2.2.2.2.2.2]
        · simp only [hc2, decide_false, Bool.false_eq_true, ↓reduceIte, (tmLoopRollC_ts M₀ s).1]
          linarith only [hDCt', hRCt', hContT, hStL', hAddO, hWs_1, hKsp_eq, h0q,
            hnn_all.1, hnn_all.2.1, hnn_all.2.2.1, hnn_all.2.2.2.1, hnn_all.2.2.2.2.1, hnn_all.2.2.2.2.2.1, hnn_all.2.2.2.2.2.2]
    have hM2 : 2 ≤ M := by omega
    have hW1r : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW1
    have hE1 : (1 : ℝ) ≤ (2 : ℝ) ^ (ora.c_t * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))) :=
      one_le_two_rpow_subexp ora.hc_pos hM2
    set E := (2 : ℝ) ^ (ora.c_t * (M : ℝ) / Real.sqrt (Real.log (M : ℝ)))
    have hE0 : (0 : ℝ) ≤ E := by linarith only [hE1]
    have hWDt0 : (0 : ℝ) ≤ (W : ℝ) ^ Dt := pow_nonneg (Nat.cast_nonneg W) Dt
    have hTermR : (ora.M_term.timeOf q : ℝ) ≤ (ora.A_t : ℝ) * (W : ℝ) ^ Dt * E := by
      have h1 := (ora.hCost q).1; rw [hqM] at h1
      have hMWr : (M : ℝ) ^ ora.d_t ≤ (W : ℝ) ^ Dt :=
        le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hMW) _)
          (pow_le_pow_right₀ hW1r (le_max_right _ _))
      exact le_trans h1 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMWr (Nat.cast_nonneg _)) hE0)
    have hKspR : ((Ksp * W ^ Ds : ℕ) : ℝ) ≤ (Ksp : ℝ) * (W : ℝ) ^ Dt * E := by
      push_cast
      calc (Ksp : ℝ) * (W : ℝ) ^ Ds ≤ (Ksp : ℝ) * (W : ℝ) ^ Dt :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hW1r (le_max_left _ _)) (Nat.cast_nonneg _)
        _ ≤ (Ksp : ℝ) * (W : ℝ) ^ Dt * E := le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg _) hWDt0) hE1
    have hNatR : ((tmPhaseLoopStep ora).timeOf s : ℝ) ≤ 32 * (ora.M_term.timeOf q : ℝ) + ((Ksp * W ^ Ds : ℕ) : ℝ) := by
      exact_mod_cast hStepNat
    have hKtm_nat : Ktm = 40 * ora.A_t + 40 * Ksp + 800 := by dsimp only [Ktm]; ring
    have hKtm_eq : (Ktm : ℝ) * (W : ℝ) ^ Dt * E =
        40 * ((ora.A_t : ℝ) * (W : ℝ) ^ Dt * E) + 40 * ((Ksp : ℝ) * (W : ℝ) ^ Dt * E) +
        800 * ((W : ℝ) ^ Dt * E) := by rw [hKtm_nat]; push_cast; ring
    have hPos3 : (0 : ℝ) ≤ (W : ℝ) ^ Dt * E := mul_nonneg hWDt0 hE0
    have hPos1 : (0 : ℝ) ≤ (ora.A_t : ℝ) * (W : ℝ) ^ Dt * E := by rw [mul_assoc]; exact mul_nonneg (Nat.cast_nonneg _) hPos3
    have hPos2 : (0 : ℝ) ≤ (Ksp : ℝ) * (W : ℝ) ^ Dt * E := by rw [mul_assoc]; exact mul_nonneg (Nat.cast_nonneg _) hPos3
    linarith only [hNatR, hTermR, hKspR, hKtm_eq, hPos1, hPos2, hPos3]
  · exact tmPhaseLoopStep_space_aux ora s hWs_1 hStL' hQs' hDCs' hRCs' hDOs' hROs'
      hTermS' hTermO' hQL' hAddS hDOo hROo hAddO hKsp_eq

attribute [irreducible] tmPhaseLoopStep

/-! ## Section 3: Remaining Sum, Remaining Steps, and `tmPhaseSumLoop` -/

/-- Exact partial sum of `phaseTermInt` over `lo ≤ idx < phaseTupleCard ℓ_d (20 * M')` in box `ℓ_d`. -/
noncomputable def phaseBoxSum {M₀ : ℕ} {hM₀ : 1024 ≤ M₀} {fam : PhaseBoxCircuitFamily M₀ hM₀}
    (ora : PhaseTermOracle M₀ hM₀ fam) (a : SummatoryInstance M₀)
    (ℓ_d : ℕ) (hlo : 1 ≤ ℓ_d) (hhi : ℓ_d < a.M') (lo : ℕ) : ℤ :=
  ∑ idx ∈ (Finset.Ico lo (phaseTupleCard ℓ_d (phaseP1 a.M'))).attach,
    let q : PhaseBoxQuery M₀ :=
      ⟨⟨a.N, a.M', ℓ_d, a.hN2, a.hN_lt, hlo, hhi, a.hM'⟩, idx.1, (Finset.mem_Ico.mp idx.2).2⟩
    phaseTermInt ℓ_d a.M' idx.1 (ora.Zof q)

/-- Exact target accumulator returned by `tmPhaseSumLoop` from state `s`. -/
noncomputable def phaseLoopFinal {M₀ : ℕ} {hM₀ : 1024 ≤ M₀} {fam : PhaseBoxCircuitFamily M₀ hM₀}
    (ora : PhaseTermOracle M₀ hM₀ fam) (s : PhaseLoopState M₀) : ℤ :=
  s.2.2 +
  if h : 1 ≤ s.2.1.1 ∧ s.2.1.1 < s.1.M' then
    phaseBoxSum ora s.1 s.2.1.1 h.1 h.2 s.2.1.2 +
    ∑ ℓ ∈ (Finset.Ico (s.2.1.1 + 1) s.1.M').attach,
      phaseBoxSum ora s.1 ℓ.1 (by have := (Finset.mem_Ico.mp ℓ.2).1; omega) (Finset.mem_Ico.mp ℓ.2).2 0
  else 0

/-- Exact number of remaining steps from `(ℓ_d, idx)` to termination (`ℓ_d = 0 ∨ a.M' ≤ ℓ_d`). -/
def phaseRemSteps {M₀ : ℕ} (a : SummatoryInstance M₀) (ℓ_d idx : ℕ) : ℕ :=
  if ℓ_d = 0 ∨ a.M' ≤ ℓ_d then 0
  else (phaseTupleCard ℓ_d (phaseP1 a.M') - idx + 1) +
    ∑ ℓ ∈ Finset.Ico (ℓ_d + 1) a.M', (phaseTupleCard ℓ (phaseP1 a.M') + 1)

lemma phaseRemSteps_le_total {M₀ : ℕ} (hM₀ : 1024 ≤ M₀) (a : SummatoryInstance M₀) (ℓ_d idx : ℕ) :
    phaseRemSteps a ℓ_d idx ≤ 2 ^ 22 * a.M' ^ 5 := by
  have hM1 : 1 ≤ a.M' := by have := le_trans hM₀ a.hM'; omega
  unfold phaseRemSteps
  split_ifs with hge
  · exact Nat.zero_le _
  · have hlt : ℓ_d < a.M' := by omega
    have h1 : phaseTupleCard ℓ_d (phaseP1 a.M') - idx + 1 ≤ 2 ^ 22 * a.M' ^ 4 := by
      have hc := phaseTupleCard_le hlt hM1
      have h4 : 1 ≤ a.M' ^ 4 := one_le_pow₀ hM1
      have h22 : 2 ^ 22 * a.M' ^ 4 = 2 ^ 21 * a.M' ^ 4 + 2 ^ 21 * a.M' ^ 4 := by ring
      omega
    have h2 : ∑ ℓ ∈ Finset.Ico (ℓ_d + 1) a.M', (phaseTupleCard ℓ (phaseP1 a.M') + 1) ≤
        (a.M' - 1) * (2 ^ 22 * a.M' ^ 4) := by
      calc _ ≤ ∑ _ℓ ∈ Finset.Ico (ℓ_d + 1) a.M', (2 ^ 22 * a.M' ^ 4) := by
            refine Finset.sum_le_sum fun ℓ hℓ => ?_
            have hc := phaseTupleCard_le (Finset.mem_Ico.mp hℓ).2 hM1
            have h4 : 1 ≤ a.M' ^ 4 := one_le_pow₀ hM1
            have h22 : 2 ^ 22 * a.M' ^ 4 = 2 ^ 21 * a.M' ^ 4 + 2 ^ 21 * a.M' ^ 4 := by ring
            omega
        _ = (Finset.Ico (ℓ_d + 1) a.M').card * (2 ^ 22 * a.M' ^ 4) := by simp
        _ ≤ (a.M' - 1) * (2 ^ 22 * a.M' ^ 4) := by
            refine Nat.mul_le_mul_right _ ?_; simp; omega
    have hmul : 2 ^ 22 * a.M' ^ 5 = 2 ^ 22 * a.M' ^ 4 + (a.M' - 1) * (2 ^ 22 * a.M' ^ 4) := by
      have : a.M' = 1 + (a.M' - 1) := by omega
      calc 2 ^ 22 * a.M' ^ 5 = a.M' * (2 ^ 22 * a.M' ^ 4) := by ring
        _ = (1 + (a.M' - 1)) * (2 ^ 22 * a.M' ^ 4) := by rw [← this]
        _ = 2 ^ 22 * a.M' ^ 4 + (a.M' - 1) * (2 ^ 22 * a.M' ^ 4) := by ring
    omega

private lemma phaseLoopFinal_roll {M₀ : ℕ} {hM₀ : 1024 ≤ M₀} {fam : PhaseBoxCircuitFamily M₀ hM₀}
    (ora : PhaseTermOracle M₀ hM₀ fam) (a : SummatoryInstance M₀)
    {ℓ_d idx : ℕ} (hlo : 1 ≤ ℓ_d) (hhi : ℓ_d < a.M')
    (hge : phaseTupleCard ℓ_d (phaseP1 a.M') ≤ idx) (acc : ℤ) :
    phaseLoopFinal ora (a, ((ℓ_d + 1, 0), acc)) = phaseLoopFinal ora (a, ((ℓ_d, idx), acc)) := by
  unfold phaseLoopFinal; dsimp only
  have hcur : 1 ≤ ℓ_d ∧ ℓ_d < a.M' := ⟨hlo, hhi⟩
  rw [dite_eq_left_of_eq_true (eq_true hcur)]
  have hempty : phaseBoxSum ora a ℓ_d hlo hhi idx = 0 := by
    unfold phaseBoxSum
    exact Finset.sum_eq_zero fun x _ => by
      have hx := Finset.mem_Ico.mp x.2; omega
  rw [hempty, zero_add]
  by_cases hnext : ℓ_d + 1 < a.M'
  · have hnext' : 1 ≤ ℓ_d + 1 ∧ ℓ_d + 1 < a.M' := ⟨by omega, hnext⟩
    rw [dite_eq_left_of_eq_true (eq_true hnext')]
    congr 1
    have hsplit : Finset.Ico (ℓ_d + 1) a.M' = insert (ℓ_d + 1) (Finset.Ico (ℓ_d + 2) a.M') := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hsum : ∑ ℓ ∈ (Finset.Ico (ℓ_d + 1) a.M').attach,
          phaseBoxSum ora a ℓ.1 (by have := (Finset.mem_Ico.mp ℓ.2).1; omega) (Finset.mem_Ico.mp ℓ.2).2 0 =
        phaseBoxSum ora a (ℓ_d + 1) (by omega) hnext 0 +
        ∑ ℓ ∈ (Finset.Ico (ℓ_d + 2) a.M').attach,
          phaseBoxSum ora a ℓ.1 (by have := (Finset.mem_Ico.mp ℓ.2).1; omega) (Finset.mem_Ico.mp ℓ.2).2 0 := by
      let f : ℕ → ℤ := fun ℓ =>
        if h : 1 ≤ ℓ ∧ ℓ < a.M' then phaseBoxSum ora a ℓ h.1 h.2 0 else 0
      have h1 : ∀ (S : Finset ℕ) (hS : ∀ ℓ ∈ S, 1 ≤ ℓ ∧ ℓ < a.M'),
          (∑ ℓ ∈ S.attach, phaseBoxSum ora a ℓ.1 (hS ℓ.1 ℓ.2).1 (hS ℓ.1 ℓ.2).2 0) =
          ∑ ℓ ∈ S, f ℓ := fun S hS => by
        rw [← Finset.sum_attach S f]
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        dsimp only [f]; rw [dite_eq_left_of_eq_true (eq_true (hS ℓ.1 ℓ.2))]
      have hA := h1 (Finset.Ico (ℓ_d + 1) a.M') (fun ℓ hℓ => ⟨by have := (Finset.mem_Ico.mp hℓ).1; omega, (Finset.mem_Ico.mp hℓ).2⟩)
      have hB := h1 (Finset.Ico (ℓ_d + 2) a.M') (fun ℓ hℓ => ⟨by have := (Finset.mem_Ico.mp hℓ).1; omega, (Finset.mem_Ico.mp hℓ).2⟩)
      rw [hA, hB, hsplit, Finset.sum_insert (by simp)]
      congr 1; dsimp only [f]; rw [dite_eq_left_of_eq_true (eq_true hnext')]
    exact hsum.symm
  · have hnot : ¬ (1 ≤ ℓ_d + 1 ∧ ℓ_d + 1 < a.M') := by omega
    rw [dite_eq_right_of_eq_false (eq_false hnot)]
    have he : Finset.Ico (ℓ_d + 1) a.M' = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    have hzero : (∑ ℓ ∈ (Finset.Ico (ℓ_d + 1) a.M').attach,
        phaseBoxSum ora a ℓ.1 (by have := (Finset.mem_Ico.mp ℓ.2).1; omega) (Finset.mem_Ico.mp ℓ.2).2 0) = 0 :=
      Finset.sum_eq_zero fun ℓ _ => by
        have hℓ := Finset.mem_Ico.mp ℓ.2; omega
    rw [hzero]

private lemma phaseLoopFinal_step {M₀ : ℕ} {hM₀ : 1024 ≤ M₀} {fam : PhaseBoxCircuitFamily M₀ hM₀}
    (ora : PhaseTermOracle M₀ hM₀ fam) (a : SummatoryInstance M₀)
    {ℓ_d idx : ℕ} (hlo : 1 ≤ ℓ_d) (hhi : ℓ_d < a.M')
    (hlt : idx < phaseTupleCard ℓ_d (phaseP1 a.M')) (acc : ℤ) :
    let q : PhaseBoxQuery M₀ := ⟨⟨a.N, a.M', ℓ_d, a.hN2, a.hN_lt, hlo, hhi, a.hM'⟩, idx, hlt⟩
    phaseLoopFinal ora (a, ((ℓ_d, idx + 1), acc + phaseTermInt ℓ_d a.M' idx (ora.Zof q))) =
      phaseLoopFinal ora (a, ((ℓ_d, idx), acc)) := by
  intro q
  unfold phaseLoopFinal; dsimp only
  have hcur : 1 ≤ ℓ_d ∧ ℓ_d < a.M' := ⟨hlo, hhi⟩
  rw [dite_eq_left_of_eq_true (eq_true hcur), dite_eq_left_of_eq_true (eq_true hcur)]
  have hsplit : phaseBoxSum ora a ℓ_d hlo hhi idx =
      phaseTermInt ℓ_d a.M' idx (ora.Zof q) + phaseBoxSum ora a ℓ_d hlo hhi (idx + 1) := by
    let f : ℕ → ℤ := fun i =>
      if hi : i < phaseTupleCard ℓ_d (phaseP1 a.M') then
        phaseTermInt ℓ_d a.M' i (ora.Zof ⟨⟨a.N, a.M', ℓ_d, a.hN2, a.hN_lt, hlo, hhi, a.hM'⟩, i, hi⟩)
      else 0
    have hrew : ∀ lo, phaseBoxSum ora a ℓ_d hlo hhi lo =
        ∑ i ∈ Finset.Ico lo (phaseTupleCard ℓ_d (phaseP1 a.M')), f i := fun lo => by
      unfold phaseBoxSum
      rw [← Finset.sum_attach (Finset.Ico lo (phaseTupleCard ℓ_d (phaseP1 a.M'))) f]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [f]; rw [dite_eq_left_of_eq_true (eq_true (Finset.mem_Ico.mp i.2).2)]
    rw [hrew idx, hrew (idx + 1), Finset.sum_eq_sum_Ico_succ_bot hlt]
    congr 1; dsimp only [f]; rw [dite_eq_left_of_eq_true (eq_true hlt)]
  rw [hsplit]; ring

private lemma phaseRemSteps_roll {M₀ : ℕ} (a : SummatoryInstance M₀)
    {ℓ_d idx : ℕ} (hlo : 1 ≤ ℓ_d) (hhi : ℓ_d < a.M') (hge : phaseTupleCard ℓ_d (phaseP1 a.M') ≤ idx) :
    phaseRemSteps a (ℓ_d + 1) 0 < phaseRemSteps a ℓ_d idx := by
  unfold phaseRemSteps
  have hnot : ¬ (ℓ_d = 0 ∨ a.M' ≤ ℓ_d) := by omega
  simp only [hnot, ↓reduceIte]
  by_cases hnext : ℓ_d + 1 = 0 ∨ a.M' ≤ ℓ_d + 1
  · simp only [hnext, ↓reduceIte]; omega
  · simp only [hnext, ↓reduceIte]
    have hsplit : Finset.Ico (ℓ_d + 1) a.M' = insert (ℓ_d + 1) (Finset.Ico (ℓ_d + 1 + 1) a.M') := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    omega

private lemma phaseRemSteps_step {M₀ : ℕ} (a : SummatoryInstance M₀)
    {ℓ_d idx : ℕ} (hlo : 1 ≤ ℓ_d) (hhi : ℓ_d < a.M') (hlt : idx < phaseTupleCard ℓ_d (phaseP1 a.M')) :
    phaseRemSteps a ℓ_d (idx + 1) < phaseRemSteps a ℓ_d idx := by
  unfold phaseRemSteps
  have hnot : ¬ (ℓ_d = 0 ∨ a.M' ≤ ℓ_d) := by omega
  simp only [hnot, ↓reduceIte]; omega

noncomputable def stepAt {M₀ : ℕ} {hM₀ : 1024 ≤ M₀} {fam : PhaseBoxCircuitFamily M₀ hM₀}
    (ora : PhaseTermOracle M₀ hM₀ fam) : ℕ :=
  Classical.choose (tmPhaseLoopStep_cost ora)
noncomputable def stepDt {M₀ : ℕ} {hM₀ : 1024 ≤ M₀} {fam : PhaseBoxCircuitFamily M₀ hM₀}
    (ora : PhaseTermOracle M₀ hM₀ fam) : ℕ :=
  Classical.choose (Classical.choose_spec (tmPhaseLoopStep_cost ora))
noncomputable def stepAs {M₀ : ℕ} {hM₀ : 1024 ≤ M₀} {fam : PhaseBoxCircuitFamily M₀ hM₀}
    (ora : PhaseTermOracle M₀ hM₀ fam) : ℕ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (tmPhaseLoopStep_cost ora)))
noncomputable def stepDs {M₀ : ℕ} {hM₀ : 1024 ≤ M₀} {fam : PhaseBoxCircuitFamily M₀ hM₀}
    (ora : PhaseTermOracle M₀ hM₀ fam) : ℕ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (tmPhaseLoopStep_cost ora))))

private lemma tmPhaseLoopStep_spec {M₀ : ℕ} {hM₀ : 1024 ≤ M₀} {fam : PhaseBoxCircuitFamily M₀ hM₀}
    (ora : PhaseTermOracle M₀ hM₀ fam) (s : PhaseLoopState M₀) :
    ((tmPhaseLoopStep ora).timeOf s : ℝ) ≤ (stepAt ora : ℝ) * (loopW s : ℝ) ^ stepDt ora *
      (2 : ℝ) ^ (ora.c_t * (s.1.M' : ℝ) / Real.sqrt (Real.log (s.1.M' : ℝ))) ∧
    (tmPhaseLoopStep ora).spaceOf s ≤ stepAs ora * (loopW s) ^ stepDs ora :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (tmPhaseLoopStep_cost ora)))) s

def phaseLoopW0 {M₀ : ℕ} (s0 : PhaseLoopState M₀) : ℕ :=
  10000 * (loopW s0) ^ 2

noncomputable def phaseLoopStepT {M₀ : ℕ} {hM₀ : 1024 ≤ M₀} {fam : PhaseBoxCircuitFamily M₀ hM₀}
    (ora : PhaseTermOracle M₀ hM₀ fam) (s0 : PhaseLoopState M₀) : ℕ :=
  let W0 := phaseLoopW0 s0
  6 * (W0 ^ stepDt ora * expBudget ora.c_t (stepAt ora) 0 s0.1.M') + 2000 * W0 + 40

noncomputable def phaseLoopStepS {M₀ : ℕ} {hM₀ : 1024 ≤ M₀} {fam : PhaseBoxCircuitFamily M₀ hM₀}
    (ora : PhaseTermOracle M₀ hM₀ fam) (s0 : PhaseLoopState M₀) : ℕ :=
  let W0 := phaseLoopW0 s0
  stepAs ora * W0 ^ stepDs ora + 1000 * W0 + 40

/-- Full single-loop phase-only quadrature accumulator machine `tmPhaseSumLoop`. -/
noncomputable def tmPhaseSumLoop {M₀ : ℕ} {hM₀ : 1024 ≤ M₀} {fam : PhaseBoxCircuitFamily M₀ hM₀}
    (ora : PhaseTermOracle M₀ hM₀ fam) :
    TM2Spec (phaseLoopStateEnc (M₀ := M₀)) intBitEnc (phaseLoopFinal ora) :=
  tmLoopBounded (phaseLoopFinal ora) (tmPhaseLoopStep ora)
    (fun s0 => (phaseRemSteps s0.1 s0.2.1.1 s0.2.1.2 + 1) * phaseLoopStepT ora s0)
    (phaseLoopStepS ora)
    (fun s0 => by
      set M := s0.1.M'
      set W0 := phaseLoopW0 s0
      have hM1024 : 1024 ≤ M := le_trans hM₀ s0.1.hM'
      have hM16 : 16 ≤ M := by omega
      have hM1 : 1 ≤ M := by omega
      have hSh := (phaseShift_bounds hM16).2
      let invar : PhaseLoopState M₀ → Prop := fun s =>
        phaseLoopFinal ora s = phaseLoopFinal ora s0 ∧
        s.1 = s0.1 ∧
        (s = s0 ∨ (1 ≤ s.2.1.1 ∧ s.2.1.1 ≤ M ∧
          s.2.1.2 ≤ phaseTupleCard s.2.1.1 (phaseP1 M))) ∧
        phaseRemSteps s.1 s.2.1.1 s.2.1.2 ≤ phaseRemSteps s0.1 s0.2.1.1 s0.2.1.2 ∧
        s.2.2.natAbs ≤ s0.2.2.natAbs +
          (phaseRemSteps s0.1 s0.2.1.1 s0.2.1.2 - phaseRemSteps s.1 s.2.1.1 s.2.1.2) *
            2 ^ (phaseShift M + 1220 * M)
      refine loopTrace_of_measure_le invar
        (fun s => phaseRemSteps s.1 s.2.1.1 s.2.1.2) (phaseLoopFinal ora)
        (phaseRemSteps s0.1 s0.2.1.1 s0.2.1.2 + 1) (phaseLoopStepT ora s0) (phaseLoopStepS ora s0)
        (fun s ⟨hfin, ha, hbd, hrem_le, hacc_le⟩ => by
          have hM_s : s.1.M' = M := congrArg SummatoryInstance.M' ha
          -- Bound `loopW s ≤ W0`
          have hWs_le : loopW s ≤ W0 := by
            have hLdL : (natEnc s.2.1.1).length ≤ (natEnc s0.2.1.1).length + M := by
              rcases hbd with rfl | ⟨_, hle, _⟩
              · omega
              · have := natEnc_length_le_self s.2.1.1; omega
            have hIdxL : (natEnc s.2.1.2).length ≤ (natEnc s0.2.1.2).length + 4 * M + 30 := by
              rcases hbd with rfl | ⟨_, hle, hidx⟩
              · omega
              · have h1 : s.2.1.2 ≤ 2 ^ 21 * (M + 1) ^ 4 := by
                  have hc : phaseTupleCard s.2.1.1 (phaseP1 M) ≤ 2 ^ 21 * (M + 1) ^ 4 := by
                    have := phaseTupleCard_le (ℓ_d := s.2.1.1) (M' := M + 1) (by omega) (by omega)
                    have hmono : phaseTupleCard s.2.1.1 (phaseP1 M) ≤ phaseTupleCard s.2.1.1 (phaseP1 (M + 1)) := by
                      unfold phaseTupleCard phaseP1 cauchyL1 laplaceL0
                      exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)))
                    exact le_trans hmono this
                  exact le_trans hidx hc
                have h2 : (M + 1) ^ 4 ≤ 2 ^ (4 * M + 4) := by
                  have hlt : M + 1 ≤ 2 ^ (M + 1) := le_of_lt Nat.lt_two_pow_self
                  calc (M + 1) ^ 4 ≤ (2 ^ (M + 1)) ^ 4 := Nat.pow_le_pow_left hlt 4
                    _ = 2 ^ (4 * M + 4) := by rw [← pow_mul]; congr 1; ring
                have h3 : s.2.1.2 ≤ 2 ^ (4 * M + 25) := by
                  calc s.2.1.2 ≤ 2 ^ 21 * 2 ^ (4 * M + 4) := le_trans h1 (Nat.mul_le_mul_left _ h2)
                    _ = 2 ^ (4 * M + 25) := by rw [← pow_add]; congr 1; ring
                have := natEnc_length_le_of_le_two_pow h3; omega
            have hAccL : (intBitEnc s.2.2).length ≤ (intBitEnc s0.2.2).length + 8000 * M ^ 2 + 30 := by
              have hsteps : phaseRemSteps s0.1 s0.2.1.1 s0.2.1.2 - phaseRemSteps s.1 s.2.1.1 s.2.1.2 ≤ 2 ^ 22 * M ^ 5 :=
                le_trans (Nat.sub_le _ _) (phaseRemSteps_le_total hM₀ s0.1 _ _)
              have hM5 : M ^ 5 ≤ 2 ^ (5 * M) := by
                calc M ^ 5 ≤ (2 ^ M) ^ 5 := Nat.pow_le_pow_left (le_of_lt Nat.lt_two_pow_self) 5
                  _ = 2 ^ (5 * M) := by rw [← pow_mul]; congr 1; ring
              have hprod : (phaseRemSteps s0.1 s0.2.1.1 s0.2.1.2 - phaseRemSteps s.1 s.2.1.1 s.2.1.2) *
                  2 ^ (phaseShift M + 1220 * M) ≤ 2 ^ (8000 * M ^ 2 + 22) := by
                have hexp : 22 + 5 * M + (phaseShift M + 1220 * M) ≤ 8000 * M ^ 2 + 22 := by
                  have hMsq : M ≤ M ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) M
                  nlinarith only [hSh, hMsq, hM1024]
                calc _ ≤ (2 ^ 22 * 2 ^ (5 * M)) * 2 ^ (phaseShift M + 1220 * M) :=
                      Nat.mul_le_mul_right _ (le_trans hsteps (Nat.mul_le_mul_left _ hM5))
                  _ = 2 ^ (22 + 5 * M + (phaseShift M + 1220 * M)) := by rw [← pow_add, ← pow_add]
                  _ ≤ 2 ^ (8000 * M ^ 2 + 22) := Nat.pow_le_pow_right (by decide) hexp
              have h1 : s.2.2.natAbs ≤ s0.2.2.natAbs + 2 ^ (8000 * M ^ 2 + 22) :=
                le_trans hacc_le (Nat.add_le_add_left hprod _)
              have h2 := le_trans (natEnc_length_mono h1) (natEnc_length_add_le _ _)
              have h3 := natEnc_length_le_of_le_two_pow (le_refl (2 ^ (8000 * M ^ 2 + 22)))
              rw [intBitEnc_length, intBitEnc_length]; omega
            have hMW0 : M ≤ loopW s0 := by unfold loopW; omega
            have hW0_sq : loopW s0 ≤ (loopW s0) ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) _
            have hM2_W : M ^ 2 ≤ (loopW s0) ^ 2 := Nat.pow_le_pow_left hMW0 2
            unfold loopW; rw [hM_s]
            have hW0def : W0 = 10000 * (loopW s0) ^ 2 := rfl
            have hLw : (natEnc s0.2.1.1).length + (natEnc s0.2.1.2).length + (intBitEnc s0.2.2).length ≤ loopW s0 := by
              unfold loopW; omega
            nlinarith only [hLdL, hIdxL, hAccL, hMW0, hW0_sq, hM2_W, hW0def, hLw, hM1024]
          have hStL : (phaseLoopStateEnc s).length ≤ 60 * W0 :=
            le_trans (phaseLoopStateEnc_len_le hM₀ s) (Nat.mul_le_mul_left 60 hWs_le)
          -- Step time/space bounds
          have hStep := tmPhaseLoopStep_spec ora s; rw [hM_s] at hStep
          have hStepT_le : (tmPhaseLoopStep ora).timeOf s ≤ W0 ^ stepDt ora * expBudget ora.c_t (stepAt ora) 0 M := by
            have h1 : ((tmPhaseLoopStep ora).timeOf s : ℝ) ≤
                ((W0 ^ stepDt ora * expBudget ora.c_t (stepAt ora) 0 M : ℕ) : ℝ) := by
              have hWpow : (loopW s : ℝ) ^ stepDt ora ≤ (W0 : ℝ) ^ stepDt ora :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hWs_le) _
              have hEB : (stepAt ora : ℝ) * (2 : ℝ) ^ (ora.c_t * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))) ≤
                  (expBudget ora.c_t (stepAt ora) 0 M : ℝ) := by
                unfold expBudget; simp only [pow_zero, mul_one]
                have hc := Nat.le_ceil ((stepAt ora : ℝ) *
                  (2 : ℝ) ^ (ora.c_t * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))))
                push_cast; linarith only [hc]
              push_cast
              have hE0 : (0 : ℝ) ≤ (2 : ℝ) ^ (ora.c_t * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))) :=
                le_trans zero_le_one (one_le_two_rpow_subexp ora.hc_pos (by omega : 2 ≤ M))
              calc ((tmPhaseLoopStep ora).timeOf s : ℝ)
                  ≤ (stepAt ora : ℝ) * (loopW s : ℝ) ^ stepDt ora *
                      (2 : ℝ) ^ (ora.c_t * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))) := hStep.1
                _ = (loopW s : ℝ) ^ stepDt ora * ((stepAt ora : ℝ) *
                      (2 : ℝ) ^ (ora.c_t * (M : ℝ) / Real.sqrt (Real.log (M : ℝ)))) := by ring
                _ ≤ (W0 : ℝ) ^ stepDt ora * (expBudget ora.c_t (stepAt ora) 0 M : ℝ) :=
                    mul_le_mul hWpow hEB (mul_nonneg (Nat.cast_nonneg _) hE0) (pow_nonneg (Nat.cast_nonneg _) _)
            exact Nat.cast_le.mp h1
          have hStepS_le : (tmPhaseLoopStep ora).spaceOf s ≤ stepAs ora * W0 ^ stepDs ora :=
            le_trans hStep.2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hWs_le _))
          -- Step output length bound
          have hOutL : (match phaseLoopStepFn ora s with
              | .inl x' => (phaseLoopStateEnc x').length
              | .inr b => (intBitEnc b).length) ≤ 100 * W0 := by
            have hW0_ge : 10000 * M ^ 2 ≤ W0 := by
              have hMW0 : M ≤ loopW s0 := by unfold loopW; omega
              exact Nat.mul_le_mul_left 10000 (Nat.pow_le_pow_left hMW0 2)
            unfold phaseLoopStepFn; dsimp only
            split_ifs with h1 h2
            · dsimp only; have : (intBitEnc s.2.2).length ≤ loopW s := by unfold loopW; omega
              omega
            · dsimp only
              have hSt' := phaseLoopStateEnc_len_le hM₀ (s.1, ((s.2.1.1 + 1, 0), s.2.2))
              have hW' : loopW (s.1, ((s.2.1.1 + 1, 0), s.2.2)) ≤ loopW s + 2 := by
                have hsucc := BTNEngine.natEnc_length_succ_le s.2.1.1
                have h0 : (natEnc 0).length = 0 := rfl
                unfold loopW; dsimp only; rw [h0]; omega
              have hW0_100 : 10000 ≤ W0 := by nlinarith only [hW0_ge, hM1024]
              omega
            · dsimp only; set q := loopStateToQuery hM₀ s
              have htb := (phaseTerm_err_and_bound (le_trans hM₀ q.box.hM') q.box.hℓd_hi q.hIdx
                (fam.hNWires q.box) (fam.hCard q.box) (ora.Zof q) (ora.hZ q)).2.2.2
              have hqM : q.box.M' = M := hM_s
              rw [hqM] at htb
              have htLen : (natEnc (phaseTermInt q.box.ℓ_d q.box.M' q.idx (ora.Zof q)).natAbs).length ≤
                  phaseShift M + 1220 * M + 1 := by
                rw [hqM]; exact natEnc_length_le_of_le_two_pow htb
              have hAcc' : (intBitEnc (s.2.2 + phaseTermInt q.box.ℓ_d q.box.M' q.idx (ora.Zof q))).length ≤
                  (intBitEnc s.2.2).length + phaseShift M + 1220 * M + 3 := by
                have ha1 := natEnc_length_mono (Int.natAbs_add_le s.2.2 (phaseTermInt q.box.ℓ_d q.box.M' q.idx (ora.Zof q)))
                have ha2 := natEnc_length_add_le s.2.2.natAbs (phaseTermInt q.box.ℓ_d q.box.M' q.idx (ora.Zof q)).natAbs
                rw [intBitEnc_length, intBitEnc_length]; omega
              have hSt' := phaseLoopStateEnc_len_le hM₀ (s.1, ((s.2.1.1, s.2.1.2 + 1), s.2.2 + phaseTermInt q.box.ℓ_d q.box.M' q.idx (ora.Zof q)))
              have hW' : loopW (s.1, ((s.2.1.1, s.2.1.2 + 1), s.2.2 + phaseTermInt q.box.ℓ_d q.box.M' q.idx (ora.Zof q))) ≤
                  loopW s + phaseShift M + 1220 * M + 5 := by
                have hsucc := BTNEngine.natEnc_length_succ_le s.2.1.2
                unfold loopW; dsimp only; omega
              have hMsq : M ≤ M ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) M
              have hBig : 60 * (phaseShift M + 1220 * M + 5) ≤ 40 * W0 := by
                nlinarith only [hSh, hMsq, hW0_ge, hM1024]
              nlinarith only [hSt', hW', hWs_le, hBig]
          refine ⟨by
              unfold phaseLoopStepT; dsimp only
              have hnn1 : 0 ≤ W0 ^ stepDt ora * expBudget ora.c_t (stepAt ora) 0 M := Nat.zero_le _
              have hnn2 : 0 ≤ W0 := Nat.zero_le _
              cases hst : phaseLoopStepFn ora s <;> rw [hst] at hOutL <;> dsimp only at hOutL ⊢ <;>
                linarith only [hStepT_le, hStL, hOutL, hnn1, hnn2],
            by
              unfold phaseLoopStepS; dsimp only
              have hnn1 : 0 ≤ stepAs ora * W0 ^ stepDs ora := Nat.zero_le _
              have hnn2 : 0 ≤ W0 := Nat.zero_le _
              cases hst : phaseLoopStepFn ora s <;> rw [hst] at hOutL <;> dsimp only at hOutL ⊢ <;>
                exact max_le (by linarith only [hStepS_le, hnn1, hnn2])
                  (max_le (by linarith only [hStL, hnn1, hnn2]) (by linarith only [hOutL, hnn1, hnn2])), ?_⟩
          -- Transition correctness
          unfold phaseLoopStepFn; dsimp only
          by_cases h1 : s.2.1.1 = 0 ∨ s.1.M' ≤ s.2.1.1
          · simp only [h1, ↓reduceIte]
            unfold phaseLoopFinal; simp only [show ¬ (1 ≤ s.2.1.1 ∧ s.2.1.1 < s.1.M') by omega, ↓reduceDIte]; ring
          · simp only [h1, ↓reduceIte]
            have hlo1 : 1 ≤ s.2.1.1 := by omega
            have hltM : s.2.1.1 < s.1.M' := by omega
            by_cases h2 : phaseTupleCard s.2.1.1 (phaseP1 s.1.M') ≤ s.2.1.2
            · simp only [h2, ↓reduceIte]
              have hMeas := phaseRemSteps_roll s.1 hlo1 hltM h2
              have hF := phaseLoopFinal_roll ora s.1 hlo1 hltM h2 s.2.2
              refine ⟨⟨hF.trans hfin, ha, Or.inr ⟨by dsimp only; omega, by dsimp only; rw [← hM_s]; omega, Nat.zero_le _⟩,
                le_trans (le_of_lt hMeas) hrem_le, ?_⟩, hF, hMeas⟩
              dsimp only
              exact le_trans hacc_le (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
            · simp only [h2, ↓reduceIte]
              have hltIdx : s.2.1.2 < phaseTupleCard s.2.1.1 (phaseP1 s.1.M') := by omega
              have hMeas := phaseRemSteps_step s.1 hlo1 hltM hltIdx
              set q := loopStateToQuery hM₀ s
              have hq_eq : q = ⟨⟨s.1.N, s.1.M', s.2.1.1, s.1.hN2, s.1.hN_lt, hlo1, hltM, s.1.hM'⟩, s.2.1.2, hltIdx⟩ := by
                have hcondL : 1 ≤ s.2.1.1 ∧ s.2.1.1 < s.1.M' := ⟨hlo1, hltM⟩
                have hbox : q.box = ⟨s.1.N, s.1.M', s.2.1.1, s.1.hN2, s.1.hN_lt, hlo1, hltM, s.1.hM'⟩ := by
                  cases hb : q.box
                  have h1' : q.box.N = s.1.N := rfl
                  have h2' : q.box.M' = s.1.M' := rfl
                  have h3' : q.box.ℓ_d = s.2.1.1 := by dsimp only [q, loopStateToQuery]; simp [hcondL]
                  rw [hb] at h1' h2' h3'; dsimp only at h1' h2' h3'; subst h1' h2' h3'; rfl
                have hidx_eq : q.idx = s.2.1.2 := by
                  dsimp only [q, loopStateToQuery]
                  simp only [hcondL, and_self, ↓reduceIte, hltIdx]
                cases hq : q with
                | mk bx ix hix =>
                  rw [hq] at hbox hidx_eq; dsimp only at hbox hidx_eq; subst hbox hidx_eq; rfl
              have hF0 := phaseLoopFinal_step ora s.1 hlo1 hltM hltIdx s.2.2
              have hF : phaseLoopFinal ora (s.1, ((s.2.1.1, s.2.1.2 + 1),
                  s.2.2 + phaseTermInt q.box.ℓ_d q.box.M' q.idx (ora.Zof q))) = phaseLoopFinal ora s := by
                rw [hq_eq]; exact hF0
              have htb0 := (phaseTerm_err_and_bound (le_trans hM₀ q.box.hM') q.box.hℓd_hi q.hIdx
                (fam.hNWires q.box) (fam.hCard q.box) (ora.Zof q) (ora.hZ q)).2.2.2
              have hqM : q.box.M' = M := hM_s
              have htb : (phaseTermInt q.box.ℓ_d q.box.M' q.idx (ora.Zof q)).natAbs ≤ 2 ^ (phaseShift M + 1220 * M) := by
                simpa only [hqM] using htb0
              refine ⟨⟨hF.trans hfin, ha, Or.inr ⟨hlo1, by dsimp only; rw [← hM_s]; omega, by dsimp only; rw [← hM_s]; omega⟩,
                le_trans (le_of_lt hMeas) hrem_le, ?_⟩, hF, hMeas⟩
              dsimp only
              have hstep_sub : phaseRemSteps s0.1 s0.2.1.1 s0.2.1.2 - phaseRemSteps s.1 s.2.1.1 (s.2.1.2 + 1) ≥
                  (phaseRemSteps s0.1 s0.2.1.1 s0.2.1.2 - phaseRemSteps s.1 s.2.1.1 s.2.1.2) + 1 := by omega
              have hmul_le : ((phaseRemSteps s0.1 s0.2.1.1 s0.2.1.2 - phaseRemSteps s.1 s.2.1.1 s.2.1.2) + 1) *
                  2 ^ (phaseShift M + 1220 * M) ≤
                  (phaseRemSteps s0.1 s0.2.1.1 s0.2.1.2 - phaseRemSteps s.1 s.2.1.1 (s.2.1.2 + 1)) *
                  2 ^ (phaseShift M + 1220 * M) := Nat.mul_le_mul_right _ hstep_sub
              calc (s.2.2 + phaseTermInt q.box.ℓ_d q.box.M' q.idx (ora.Zof q)).natAbs
                  ≤ s.2.2.natAbs + (phaseTermInt q.box.ℓ_d q.box.M' q.idx (ora.Zof q)).natAbs := Int.natAbs_add_le _ _
                _ ≤ (s0.2.2.natAbs + (phaseRemSteps s0.1 s0.2.1.1 s0.2.1.2 - phaseRemSteps s.1 s.2.1.1 s.2.1.2) *
                      2 ^ (phaseShift M + 1220 * M)) + 2 ^ (phaseShift M + 1220 * M) :=
                    Nat.add_le_add hacc_le htb
                _ = s0.2.2.natAbs + ((phaseRemSteps s0.1 s0.2.1.1 s0.2.1.2 - phaseRemSteps s.1 s.2.1.1 s.2.1.2) + 1) *
                      2 ^ (phaseShift M + 1220 * M) := by ring
                _ ≤ s0.2.2.natAbs + (phaseRemSteps s0.1 s0.2.1.1 s0.2.1.2 - phaseRemSteps s.1 s.2.1.1 (s.2.1.2 + 1)) *
                      2 ^ (phaseShift M + 1220 * M) := Nat.add_le_add_left hmul_le _)
        s0 ⟨rfl, rfl, Or.inl rfl, le_rfl, by simp⟩ le_rfl)

lemma tmPhaseSumLoop_timeOf {M₀ : ℕ} {hM₀ : 1024 ≤ M₀} {fam : PhaseBoxCircuitFamily M₀ hM₀}
    (ora : PhaseTermOracle M₀ hM₀ fam) (s0 : PhaseLoopState M₀) :
    (tmPhaseSumLoop ora).timeOf s0 =
      4 * (phaseLoopStateEnc s0).length +
      (phaseRemSteps s0.1 s0.2.1.1 s0.2.1.2 + 1) * phaseLoopStepT ora s0 +
      4 * (intBitEnc (phaseLoopFinal ora s0)).length + 14 := rfl

lemma tmPhaseSumLoop_spaceOf {M₀ : ℕ} {hM₀ : 1024 ≤ M₀} {fam : PhaseBoxCircuitFamily M₀ hM₀}
    (ora : PhaseTermOracle M₀ hM₀ fam) (s0 : PhaseLoopState M₀) :
    (tmPhaseSumLoop ora).spaceOf s0 =
      max (phaseLoopStepS ora s0) (max (phaseLoopStateEnc s0).length (intBitEnc (phaseLoopFinal ora s0)).length) + 1 +
      (phaseLoopStateEnc s0).length + (intBitEnc (phaseLoopFinal ora s0)).length := rfl

attribute [irreducible] tmPhaseSumLoop

lemma phaseLoopFinal_start {M₀ : ℕ} {hM₀ : 1024 ≤ M₀} {fam : PhaseBoxCircuitFamily M₀ hM₀}
    (ora : PhaseTermOracle M₀ hM₀ fam) (a : SummatoryInstance M₀) :
    phaseLoopFinal ora (a, ((1, 0), (0 : ℤ))) =
      ∑ ℓ_d ∈ (Finset.Ico 1 a.M').attach,
        ∑ idx ∈ (Finset.range (phaseTupleCard ℓ_d.1 (phaseP1 a.M'))).attach,
          phaseTermInt ℓ_d.1 a.M' idx.1
            (ora.Zof ⟨⟨a.N, a.M', ℓ_d.1, a.hN2, a.hN_lt, (Finset.mem_Ico.mp ℓ_d.2).1,
              (Finset.mem_Ico.mp ℓ_d.2).2, a.hM'⟩, idx.1, Finset.mem_range.mp idx.2⟩) := by
  have h1M : 1 < a.M' := by have := le_trans hM₀ a.hM'; omega
  have hcur : 1 ≤ 1 ∧ 1 < a.M' := ⟨le_rfl, h1M⟩
  unfold phaseLoopFinal; dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hcur), zero_add]
  have hbox_eq : ∀ (ℓ : ℕ) (hlo : 1 ≤ ℓ) (hhi : ℓ < a.M'),
      phaseBoxSum ora a ℓ hlo hhi 0 =
        ∑ idx ∈ (Finset.range (phaseTupleCard ℓ (phaseP1 a.M'))).attach,
          phaseTermInt ℓ a.M' idx.1
            (ora.Zof ⟨⟨a.N, a.M', ℓ, a.hN2, a.hN_lt, hlo, hhi, a.hM'⟩, idx.1, Finset.mem_range.mp idx.2⟩) := by
    intro ℓ hlo hhi
    unfold phaseBoxSum
    let f : ℕ → ℤ := fun i =>
      if hi : i < phaseTupleCard ℓ (phaseP1 a.M') then
        phaseTermInt ℓ a.M' i (ora.Zof ⟨⟨a.N, a.M', ℓ, a.hN2, a.hN_lt, hlo, hhi, a.hM'⟩, i, hi⟩)
      else 0
    have hA : (∑ idx ∈ (Finset.Ico 0 (phaseTupleCard ℓ (phaseP1 a.M'))).attach,
        phaseTermInt ℓ a.M' idx.1
          (ora.Zof ⟨⟨a.N, a.M', ℓ, a.hN2, a.hN_lt, hlo, hhi, a.hM'⟩, idx.1, (Finset.mem_Ico.mp idx.2).2⟩)) =
        ∑ i ∈ Finset.Ico 0 (phaseTupleCard ℓ (phaseP1 a.M')), f i := by
      rw [← Finset.sum_attach _ f]
      refine Finset.sum_congr rfl fun idx _ => by dsimp only [f]; rw [dite_eq_left_of_eq_true (eq_true (Finset.mem_Ico.mp idx.2).2)]
    have hB : (∑ idx ∈ (Finset.range (phaseTupleCard ℓ (phaseP1 a.M'))).attach,
        phaseTermInt ℓ a.M' idx.1
          (ora.Zof ⟨⟨a.N, a.M', ℓ, a.hN2, a.hN_lt, hlo, hhi, a.hM'⟩, idx.1, Finset.mem_range.mp idx.2⟩)) =
        ∑ i ∈ Finset.range (phaseTupleCard ℓ (phaseP1 a.M')), f i := by
      rw [← Finset.sum_attach _ f]
      refine Finset.sum_congr rfl fun idx _ => by dsimp only [f]; rw [dite_eq_left_of_eq_true (eq_true (Finset.mem_range.mp idx.2))]
    rw [hA, hB, Nat.Ico_zero_eq_range]
  let g : ℕ → ℤ := fun ℓ =>
    if h : 1 ≤ ℓ ∧ ℓ < a.M' then phaseBoxSum ora a ℓ h.1 h.2 0 else 0
  have hSplit : Finset.Ico 1 a.M' = insert 1 (Finset.Ico (1 + 1) a.M') := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have h1 : ∀ (S : Finset ℕ) (hS : ∀ ℓ ∈ S, 1 ≤ ℓ ∧ ℓ < a.M'),
      (∑ ℓ ∈ S.attach, phaseBoxSum ora a ℓ.1 (hS ℓ.1 ℓ.2).1 (hS ℓ.1 ℓ.2).2 0) =
      ∑ ℓ ∈ S, g ℓ := fun S hS => by
    rw [← Finset.sum_attach S g]
    refine Finset.sum_congr rfl fun ℓ _ => by dsimp only [g]; rw [dite_eq_left_of_eq_true (eq_true (hS ℓ.1 ℓ.2))]
  have hR : (∑ ℓ_d ∈ (Finset.Ico 1 a.M').attach,
      ∑ idx ∈ (Finset.range (phaseTupleCard ℓ_d.1 (phaseP1 a.M'))).attach,
        phaseTermInt ℓ_d.1 a.M' idx.1
          (ora.Zof ⟨⟨a.N, a.M', ℓ_d.1, a.hN2, a.hN_lt, (Finset.mem_Ico.mp ℓ_d.2).1,
            (Finset.mem_Ico.mp ℓ_d.2).2, a.hM'⟩, idx.1, Finset.mem_range.mp idx.2⟩)) =
      ∑ ℓ ∈ Finset.Ico 1 a.M', g ℓ := by
    rw [← h1 (Finset.Ico 1 a.M') (fun _ h => Finset.mem_Ico.mp h)]
    refine Finset.sum_congr rfl fun ℓ _ => (hbox_eq ℓ.1 (Finset.mem_Ico.mp ℓ.2).1 (Finset.mem_Ico.mp ℓ.2).2).symm
  rw [hR, hSplit, Finset.sum_insert (by simp)]
  have hTail := h1 (Finset.Ico (1 + 1) a.M') (fun ℓ hℓ => ⟨by have := (Finset.mem_Ico.mp hℓ).1; omega, (Finset.mem_Ico.mp hℓ).2⟩)
  rw [hTail]
  congr 1; dsimp only [g]; rw [dite_eq_left_of_eq_true (eq_true hcur)]

end PrimeDirichletTM2.TM2.MultSummatory
