import PrimeDirichletTM2.AffineCounting.GoldbachBoxBijection
import PrimeDirichletTM2.AffineCounting.CoupledStageBuildersTM2
import PrimeDirichletTM2.BTNEngine.CircuitEvalTM2
import PrimeDirichletTM2.BTNEngine.QuadWeightsCore
import PrimeDirichletTM2.SubexpLeastPrime.S1CircuitTM2

/-!
# Constructive `FinTM2` Circuit Builders & `Σ_∅` Evaluator for Goldbach `r = 2` (`GoldbachBoxCircuitTM2`)

Completes Paper Lemma 12(c) (Goldbach `r = 2` BTN circuit families):
1. Constructive `[irreducible]` `PTM2` base-stage builder `ptmGoldbachBaseStage`.
2. Empty-subset (`I = ∅`, `Σ_∅`):
   - `[irreducible]` `tmBuildGoldbachEmptyCircuit` & `tmBuildGoldbachEmptyCircuit_poly`,
   - **`goldbachEmptyEvalMachine_exists`**: genuine `FinTM2` with `TM2IODiscipline` on
     `encodeGoldbachEvalInput` computing exact `(goldbachEmptySet p.val.1 p.val.2.1 p.val.2.2).card`
     in bit time `2^(C_t * M / √(log M))` and working space `C_s * M ^ d_s` via `contractCircuitFamilyTM2 hBTN`.
3. Dyadic-box (`I ≠ ∅`, `Σ_I`):
   - `[irreducible]` `tmBuildGoldbachBoxCircuit` emitting
     `(goldbachBoxCircuitDesc a, goldbachBoxDesignatedWires a)` & `tmBuildGoldbachBoxCircuit_poly`,
   - **`goldbachBoxCircuit_summary`**: unified summary theorem exporting `IsIndicator`, `AllWiresUsed`,
     raw `maxGateArity`, `normalizeFanout.maxDegree`, `edgeCount`, `nWires + gates.length`,
     support cardinality `≤ 2^((2*|I|+1)*M') ≤ 2^(5*M') ≤ 2^(6*M')`, designated wire bounds, and
     poly builder time/space, ready to plug straight into `BTNEngine.matrixChain_driver_tm2` in Stage B2.
-/

open scoped Classical
open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory
open PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines PrimeDirichletTM2.TM2.BTNEngine
open PrimeDirichletTM2.TM2.SubexpLeastPrime PrimeDirichletTM2.TM2.MultSummatory
open PrimeDirichletTM2.BTNMath PrimeDirichletTM2.BTNMath.CircuitState

namespace PrimeDirichletTM2.TM2.AffineCounting

set_option Elab.async false

/-! ## Section 1: Constructive `PTM2` Builder for `goldbachBaseStage` -/

private abbrev GoldbachBaseRawIn :=
  ((RawState × List Bool) × ((ℕ × ℕ) × (ℕ × ℕ))) ×
  (((List ℕ × List ℕ) × (List ℕ × List ℕ)) × FFTTable)

private abbrev goldbachBaseRawInEnc : GoldbachBaseRawIn → List Bool :=
  pairBitEnc
    (pairBitEnc (pairBitEnc rawStateEnc boolListBitEnc) (pairBitEnc nat2Enc nat2Enc))
    (pairBitEnc
      (pairBitEnc (pairBitEnc BTNEngine.natListBitEnc BTNEngine.natListBitEnc)
        (pairBitEnc BTNEngine.natListBitEnc BTNEngine.natListBitEnc))
      fftTableEnc)

private def rawGoldbachSumStage (q : GoldbachBaseRawIn) : RawState :=
  let s := q.1.1.1; let wBus := q.1.1.2
  let N := q.1.2.1.1; let N₀ := q.1.2.1.2
  let n1Bus := q.2.1.1.1; let n2Bus := q.2.1.1.2
  let y1Bus := q.2.1.2.1; let y2Bus := q.2.1.2.2
  let M' := wBus.length
  let s1 := rawRange s n1Bus 2 N₀
  let s2 := rawRange s1 n2Bus 0 N
  let NBus := rangeFrom s2.1 M'
  let s3 : RawState := (s2.1 + M', s2.2)
  let s4 := rawClampConst s3 NBus N
  let s5 := rawAdd s4 n1Bus n2Bus NBus
  let s6 := rawRange s5 y1Bus 4 N
  rawRange s6 y2Bus 4 N

private def rawGoldbachBaseStage (q : GoldbachBaseRawIn) : RawState :=
  let j₁ := q.1.2.2.1; let j₂ := q.1.2.2.2
  let n1Bus := q.2.1.1.1; let n2Bus := q.2.1.1.2
  let y1Bus := q.2.1.2.1; let y2Bus := q.2.1.2.2; let tbl := q.2.2
  let s7 := rawGoldbachSumStage q
  let s8 := rawExactPower j₁ s7 y1Bus n1Bus tbl
  rawExactPower j₂ s8 y2Bus n2Bus tbl

private lemma rawGoldbachBaseStage_eq (s : CircuitState) (N N₀ j₁ j₂ M' Nfft : ℕ)
    (h2MN : 2 * M' ≤ Nfft) (hj1 : 1 ≤ j₁) (hj2 : 1 ≤ j₂) (hM2 : 2 ≤ M')
    (hj1M : j₁ ≤ M') (hj2M : j₂ ≤ M')
    (n1Bus n2Bus y1Bus y2Bus : List ℕ)
    (hn1L : n1Bus.length = M') (hn2L : n2Bus.length = M')
    (hy1L : y1Bus.length = M') (hy2L : y2Bus.length = M')
    (hn1 : ∀ w ∈ n1Bus, w < s.nWires) (hn2 : ∀ w ∈ n2Bus, w < s.nWires)
    (hy1 : ∀ w ∈ y1Bus, w < s.nWires) (hy2 : ∀ w ∈ y2Bus, w < s.nWires) :
    rawGoldbachBaseStage
      (((stateToRaw s, List.replicate M' false), ((N, N₀), (j₁, j₂))),
       (((n1Bus, n2Bus), (y1Bus, y2Bus)), fftTable Nfft)) =
      stateToRaw (goldbachBaseStage s N N₀ j₁ j₂ M' hj1 hj2 hM2 hj1M hj2M
        n1Bus n2Bus y1Bus y2Bus hn1L hn2L hy1L hy2L hn1 hn2 hy1 hy2) := by
  unfold rawGoldbachBaseStage rawGoldbachSumStage goldbachBaseStage; dsimp only
  rw [List.length_replicate]
  rw [rawRange_eq s n1Bus hn1 2 N₀]
  set s1 := rangeGadget s n1Bus hn1 2 N₀
  have hs01 : s.nWires ≤ s1.nWires := (rangeGadget_spec s n1Bus hn1 2 N₀).1.1
  have hn2_1 : ∀ w ∈ n2Bus, w < s1.nWires := fun w hw => lt_of_lt_of_le (hn2 w hw) hs01
  rw [rawRange_eq s1 n2Bus hn2_1 0 N]
  set s2 := rangeGadget s1 n2Bus hn2_1 0 N
  have hs12 : s1.nWires ≤ s2.nWires := (rangeGadget_spec s1 n2Bus hn2_1 0 N).1.1
  have hs02 : s.nWires ≤ s2.nWires := le_trans hs01 hs12
  have hNBus : rangeFrom (stateToRaw s2).1 M' = (s2.allocBus M').1 := rfl
  have hs3 : (((stateToRaw s2).1 + M', (stateToRaw s2).2) : RawState) = stateToRaw (s2.allocBus M').2 := rfl
  rw [hNBus, hs3]
  set NBus := (s2.allocBus M').1; set s3 := (s2.allocBus M').2
  have hNL : NBus.length = M' := allocBus_length M' s2
  have hN3 : ∀ w ∈ NBus, w < s3.nWires := fun w hw => (allocBus_bounds M' s2 w hw).2
  rw [rawClampConst_eq s3 NBus hN3 N]
  set s4 := clampConstGadget s3 NBus hN3 N
  have hs34 : s3.nWires ≤ s4.nWires := (clampConstGadget_spec s3 NBus hN3 N).1.1
  have hs04 : s.nWires ≤ s4.nWires := le_trans hs02 (le_trans (Nat.le_add_right _ _) hs34)
  have hn1_4 : ∀ w ∈ n1Bus, w < s4.nWires := fun w hw => lt_of_lt_of_le (hn1 w hw) hs04
  have hn2_4 : ∀ w ∈ n2Bus, w < s4.nWires := fun w hw => lt_of_lt_of_le (hn2 w hw) hs04
  have hN_4 : ∀ w ∈ NBus, w < s4.nWires := fun w hw => lt_of_lt_of_le (hN3 w hw) hs34
  rw [rawAdd_eq s4 n1Bus n2Bus NBus (by rw [hn1L, hn2L]) (by rw [hn1L, hNL]) hn1_4 hn2_4 hN_4]
  set s5 := addGadget s4 n1Bus n2Bus NBus (by rw [hn1L, hn2L]) (by rw [hn1L, hNL]) hn1_4 hn2_4 hN_4
  have hs05 : s.nWires ≤ s5.nWires := le_trans hs04 (addGadget_spec s4 n1Bus n2Bus NBus _ _ hn1_4 hn2_4 hN_4).1.1
  have hy1_5 : ∀ w ∈ y1Bus, w < s5.nWires := fun w hw => lt_of_lt_of_le (hy1 w hw) hs05
  rw [rawRange_eq s5 y1Bus hy1_5 4 N]
  set s6 := rangeGadget s5 y1Bus hy1_5 4 N
  have hs06 : s.nWires ≤ s6.nWires := le_trans hs05 (rangeGadget_spec s5 y1Bus hy1_5 4 N).1.1
  have hy2_6 : ∀ w ∈ y2Bus, w < s6.nWires := fun w hw => lt_of_lt_of_le (hy2 w hw) hs06
  rw [rawRange_eq s6 y2Bus hy2_6 4 N]
  set s7 := rangeGadget s6 y2Bus hy2_6 4 N
  have hs07 : s.nWires ≤ s7.nWires := le_trans hs06 (rangeGadget_spec s6 y2Bus hy2_6 4 N).1.1
  have hy1_7 : ∀ w ∈ y1Bus, w < s7.nWires := fun w hw => lt_of_lt_of_le (hy1 w hw) hs07
  have hn1_7 : ∀ w ∈ n1Bus, w < s7.nWires := fun w hw => lt_of_lt_of_le (hn1 w hw) hs07
  rw [rawExactPower_eq j₁ hj1 s7 y1Bus n1Bus Nfft (by rw [hy1L]; exact h2MN)
    (by rw [hy1L]; exact hM2) (by rw [hy1L]; exact hj1M) (by rw [hy1L, hn1L]) hy1_7 hn1_7]
  set s8 := exactPowerGadget j₁ hj1 s7 y1Bus n1Bus (by rw [hy1L]; exact hM2) (by rw [hy1L]; exact hj1M)
    (by rw [hy1L, hn1L]) hy1_7 hn1_7
  have hs08 : s.nWires ≤ s8.nWires := le_trans hs07 (exactPowerGadget_nWires_le j₁ hj1 s7 y1Bus n1Bus _ _ _ hy1_7 hn1_7)
  exact rawExactPower_eq j₂ hj2 s8 y2Bus n2Bus Nfft (by rw [hy2L]; exact h2MN)
    (by rw [hy2L]; exact hM2) (by rw [hy2L]; exact hj2M) (by rw [hy2L, hn2L])
    (fun w hw => lt_of_lt_of_le (hy2 w hw) hs08) (fun w hw => lt_of_lt_of_le (hn2 w hw) hs08)

private noncomputable def ptmGoldbachSumStage :
    PTM2 goldbachBaseRawInEnc rawStateEnc rawGoldbachSumStage := by
  let swE := pairBitEnc rawStateEnc boolListBitEnc
  let nnE := pairBitEnc nat2Enc nat2Enc
  let lE := pairBitEnc swE nnE
  let b2E := pairBitEnc BTNEngine.natListBitEnc BTNEngine.natListBitEnc
  let b4E := pairBitEnc b2E b2E
  let rE := pairBitEnc b4E fftTableEnc
  let mL := PTM2.fst lE rE; let mR := PTM2.snd lE rE
  let mSW := mL.comp (PTM2.fst swE nnE); let mNN := mL.comp (PTM2.snd swE nnE)
  let mS := mSW.comp (PTM2.fst rawStateEnc boolListBitEnc)
  let mWBus := mSW.comp (PTM2.snd rawStateEnc boolListBitEnc)
  let mNPair := mNN.comp (PTM2.fst nat2Enc nat2Enc)
  let mN := mNPair.comp (PTM2.fst natEnc natEnc); let mN0 := mNPair.comp (PTM2.snd natEnc natEnc)
  let mB4 := mR.comp (PTM2.fst b4E fftTableEnc)
  let mN12 := mB4.comp (PTM2.fst b2E b2E); let mY12 := mB4.comp (PTM2.snd b2E b2E)
  let mN1 := mN12.comp (PTM2.fst BTNEngine.natListBitEnc BTNEngine.natListBitEnc)
  let mN2 := mN12.comp (PTM2.snd BTNEngine.natListBitEnc BTNEngine.natListBitEnc)
  let mY1 := mY12.comp (PTM2.fst BTNEngine.natListBitEnc BTNEngine.natListBitEnc)
  let mY2 := mY12.comp (PTM2.snd BTNEngine.natListBitEnc BTNEngine.natListBitEnc)
  let mM := mWBus.comp (PTM2.listLength boolBitEnc false)
  let mS1 := (mS.pair (mN1.pair ((PTM2.const goldbachBaseRawInEnc natEnc 2).pair mN0))).comp ptmRange
  let mS2 := (mS1.pair (mN2.pair ((PTM2.const goldbachBaseRawInEnc natEnc 0).pair mN))).comp ptmRange
  let mNW2 := mS2.comp (PTM2.fst natEnc rawGateListEnc); let mGs2 := mS2.comp (PTM2.snd natEnc rawGateListEnc)
  let mNBus := (mNW2.pair mWBus).comp ptmRangeFromBool
  let mS3 := ((mNW2.pair mM).comp PTM2.natAdd).pair mGs2
  let mS4 := (mS3.pair (mNBus.pair mN)).comp ptmClampConst
  let mS5 := (mS4.pair (mN1.pair (mN2.pair mNBus))).comp ptmAdd
  let mS6 := (mS5.pair (mY1.pair ((PTM2.const goldbachBaseRawInEnc natEnc 4).pair mN))).comp ptmRange
  let mS7 := (mS6.pair (mY2.pair ((PTM2.const goldbachBaseRawInEnc natEnc 4).pair mN))).comp ptmRange
  exact mS7.weaken (fun _ => rfl)
attribute [irreducible] ptmGoldbachSumStage

private noncomputable def ptmGoldbachBaseStage :
    PTM2 goldbachBaseRawInEnc rawStateEnc rawGoldbachBaseStage := by
  let swE := pairBitEnc rawStateEnc boolListBitEnc
  let nnE := pairBitEnc nat2Enc nat2Enc
  let lE := pairBitEnc swE nnE
  let b2E := pairBitEnc BTNEngine.natListBitEnc BTNEngine.natListBitEnc
  let b4E := pairBitEnc b2E b2E
  let rE := pairBitEnc b4E fftTableEnc
  let mL := PTM2.fst lE rE; let mR := PTM2.snd lE rE
  let mJPair := (mL.comp (PTM2.snd swE nnE)).comp (PTM2.snd nat2Enc nat2Enc)
  let mJ1 := mJPair.comp (PTM2.fst natEnc natEnc); let mJ2 := mJPair.comp (PTM2.snd natEnc natEnc)
  let mB4 := mR.comp (PTM2.fst b4E fftTableEnc); let mTbl := mR.comp (PTM2.snd b4E fftTableEnc)
  let mN12 := mB4.comp (PTM2.fst b2E b2E); let mY12 := mB4.comp (PTM2.snd b2E b2E)
  let mN1 := mN12.comp (PTM2.fst BTNEngine.natListBitEnc BTNEngine.natListBitEnc)
  let mN2 := mN12.comp (PTM2.snd BTNEngine.natListBitEnc BTNEngine.natListBitEnc)
  let mY1 := mY12.comp (PTM2.fst BTNEngine.natListBitEnc BTNEngine.natListBitEnc)
  let mY2 := mY12.comp (PTM2.snd BTNEngine.natListBitEnc BTNEngine.natListBitEnc)
  let mS7 := ptmGoldbachSumStage
  let mS8 := (((mJ1.pair mS7).pair (mY1.pair mN1)).pair mTbl).comp ptmExactPower
  let mS9 := (((mJ2.pair mS8).pair (mY2.pair mN2)).pair mTbl).comp ptmExactPower
  exact mS9.weaken (fun _ => rfl)
attribute [irreducible] ptmGoldbachBaseStage

/-! ## Section 2: Goldbach Empty-Subset (`I = ∅`) Builder & `goldbachEmptyEvalMachine_exists` -/

private abbrev GoldbachEmptyRawInst := ((((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × List Bool)
private abbrev goldbachEmptyRawInstEnc : GoldbachEmptyRawInst → List Bool :=
  pairBitEnc (pairBitEnc (pairBitEnc nat2Enc nat2Enc) natEnc) boolListBitEnc
private abbrev GoldbachEmptyRawIn := GoldbachEmptyRawInst × FFTTable
private abbrev goldbachEmptyRawInEnc : GoldbachEmptyRawIn → List Bool :=
  pairBitEnc goldbachEmptyRawInstEnc fftTableEnc

private def goldbachEmptyToRawInst {M₀ : ℕ} (a : GoldbachEmptyInstance M₀) : GoldbachEmptyRawInst :=
  ((((a.x.N, a.x.N₀), (a.j₁, a.j₂)), a.M'), List.replicate a.M' false)

private def rawGoldbachEmptyCircuit (q : GoldbachEmptyRawIn) : RawCircuit :=
  let nn := q.1.1.1; let M' := q.1.1.2; let wBus := q.1.2; let tbl := q.2
  let M := wBus.length
  let s0 : RawState := (4 * M, [])
  let s1 := rawGoldbachBaseStage
    (((s0, wBus), nn),
     (((rangeFrom 0 M, rangeFrom M M), (rangeFrom (2 * M) M, rangeFrom (3 * M) M)), tbl))
  ((2 * M', s1.1), s1.2)

private lemma rawGoldbachEmptyCircuit_eq {M₀ : ℕ} (a : GoldbachEmptyInstance M₀) :
    rawGoldbachEmptyCircuit (goldbachEmptyToRawInst a, fftTable (2 * a.M')) =
      circuitDescToRaw (goldbachEmptyCircuitDesc a) := by
  unfold rawGoldbachEmptyCircuit goldbachEmptyCircuitDesc goldbachEmptyCircuitState
  dsimp only [goldbachEmptyToRawInst]
  rw [stateToRaw_toCircuitDesc, List.length_replicate]
  have hs0 : ((4 * a.M', []) : RawState) = stateToRaw (initBusState 4 a.M') := rfl
  have hb0 : rangeFrom 0 a.M' = busAt a.M' 0 := by simp [busAt, rangeFrom]
  have hb1 : rangeFrom a.M' a.M' = busAt a.M' 1 := by simp [busAt, rangeFrom]
  have hb2 : rangeFrom (2 * a.M') a.M' = busAt a.M' 2 := by simp [busAt, rangeFrom]
  have hb3 : rangeFrom (3 * a.M') a.M' = busAt a.M' 3 := by simp [busAt, rangeFrom]
  rw [hs0, hb0, hb1, hb2, hb3]
  have hbase := rawGoldbachBaseStage_eq (initBusState 4 a.M') a.x.N a.x.N₀ a.j₁ a.j₂ a.M' (2 * a.M') le_rfl
    a.hj1_lo a.hj2_lo (by have := goldbachPrefixInput_M_ge_3 a.x; have := a.hM'_x; omega)
    (by have := a.hj1_hi; have := a.hM'_x; omega) (by have := a.hj2_hi; have := a.hM'_x; omega)
    (busAt a.M' 0) (busAt a.M' 1) (busAt a.M' 2) (busAt a.M' 3)
    (busAt_length a.M' 0) (busAt_length a.M' 1) (busAt_length a.M' 2) (busAt_length a.M' 3)
    (busAt_bounds (by decide)) (busAt_bounds (by decide))
    (busAt_bounds (by decide)) (busAt_bounds (by decide))
  rw [hbase]

private noncomputable def ptmGoldbachEmptyCircuitRaw :
    PTM2 goldbachEmptyRawInEnc rawCircuitEnc rawGoldbachEmptyCircuit := by
  let nnE := pairBitEnc nat2Enc nat2Enc
  let hdrE := pairBitEnc nnE natEnc
  let mInst := PTM2.fst goldbachEmptyRawInstEnc fftTableEnc
  let mTbl := PTM2.snd goldbachEmptyRawInstEnc fftTableEnc
  let mHdr := mInst.comp (PTM2.fst hdrE boolListBitEnc)
  let mWBus := mInst.comp (PTM2.snd hdrE boolListBitEnc)
  let mNN := mHdr.comp (PTM2.fst nnE natEnc)
  let mM' := mHdr.comp (PTM2.snd nnE natEnc)
  let mM := mWBus.comp (PTM2.listLength boolBitEnc false)
  let mS0 := (((PTM2.const goldbachEmptyRawInEnc natEnc 4).pair mM).comp PTM2.natMul).pair
    (PTM2.listNil goldbachEmptyRawInEnc rawGateEnc)
  let mB0 := ((PTM2.const goldbachEmptyRawInEnc natEnc 0).pair mWBus).comp ptmRangeFromBool
  let mB1 := (mM.pair mWBus).comp ptmRangeFromBool
  let mB2 := ((mM.comp PTM2.natShiftL1).pair mWBus).comp ptmRangeFromBool
  let mB3 := ((((PTM2.const goldbachEmptyRawInEnc natEnc 3).pair mM).comp PTM2.natMul).pair mWBus).comp ptmRangeFromBool
  let mS1 := (((mS0.pair mWBus).pair mNN).pair (((mB0.pair mB1).pair (mB2.pair mB3)).pair mTbl)).comp ptmGoldbachBaseStage
  let mP := mM'.comp PTM2.natShiftL1
  exact ((mP.pair (mS1.comp (PTM2.fst natEnc rawGateListEnc))).pair
    (mS1.comp (PTM2.snd natEnc rawGateListEnc))).weaken (fun _ => rfl)
attribute [irreducible] ptmGoldbachEmptyCircuitRaw

private noncomputable def ptmGoldbachEmptyGet2M : PTM2 goldbachEmptyRawInstEnc natEnc (fun p => 2 * p.1.2) :=
  let nnE := pairBitEnc nat2Enc nat2Enc
  let hdrE := pairBitEnc nnE natEnc
  ((PTM2.fst hdrE boolListBitEnc).comp (PTM2.snd nnE natEnc)).comp PTM2.natShiftL1
attribute [irreducible] ptmGoldbachEmptyGet2M

private noncomputable def tmGoldbachEmptyAttachFFT :
    TM2Spec goldbachEmptyRawInstEnc goldbachEmptyRawInEnc (fun p => (p, fftTable (2 * p.1.2))) :=
  TM2Spec.pair (TM2Spec.id goldbachEmptyRawInstEnc) (TM2Spec.comp ptmGoldbachEmptyGet2M.spec tmBuildFFTTable)
attribute [irreducible] tmGoldbachEmptyAttachFFT

private lemma goldbachEmptyCircuit_out_eq {M₀ : ℕ} (a : GoldbachEmptyInstance M₀) :
    rawCircuitEnc (rawGoldbachEmptyCircuit (goldbachEmptyToRawInst a, fftTable (2 * (goldbachEmptyToRawInst a).1.2))) =
      circuitDescEnc (goldbachEmptyCircuitDesc a) := by
  unfold circuitDescEnc; exact congrArg rawCircuitEnc (rawGoldbachEmptyCircuit_eq a)

/-- Constructive `[irreducible]` `FinTM2` circuit builder for `goldbachEmptyCircuitDesc`. -/
noncomputable def tmBuildGoldbachEmptyCircuit {M₀ : ℕ} :
    TM2Spec (eGoldbachEmptyInst (M₀ := M₀)) circuitDescEnc (goldbachEmptyCircuitDesc (M₀ := M₀)) :=
  tmReencOut
    (TM2Spec.comp (tmComap tmGoldbachEmptyAttachFFT goldbachEmptyToRawInst (fun _ => rfl))
      ptmGoldbachEmptyCircuitRaw.spec)
    (goldbachEmptyCircuitDesc (M₀ := M₀))
    goldbachEmptyCircuit_out_eq
attribute [irreducible] tmBuildGoldbachEmptyCircuit

lemma tmBuildGoldbachEmptyCircuit_poly (hL : Model.UnconditionalLinnik5) {M₀ : ℕ} (hM₀ : 16 ≤ M₀) :
    ∃ (C_b d_b : ℕ), ∀ a : GoldbachEmptyInstance M₀,
      (tmBuildGoldbachEmptyCircuit (M₀ := M₀)).timeOf a ≤ C_b * (2 * a.M') ^ d_b ∧
      (tmBuildGoldbachEmptyCircuit (M₀ := M₀)).spaceOf a ≤ C_b * (2 * a.M') ^ d_b := by
  obtain ⟨C, d, hB⟩ := attachFFT_comp_poly hL ptmGoldbachEmptyGet2M ptmGoldbachEmptyCircuitRaw
    (goldbachEmptyToRawInst (M₀ := M₀)) (fun a => 2 * a.M')
    (fun a => by have := le_trans hM₀ a.hM'; omega)
    25 (fun a => by change (eGoldbachEmptyInst a).length ≤ 25 * (2 * a.M'); have hb := (eGoldbachEmptyInst_len_bounds hM₀ a).2; omega)
    1 (fun a => by dsimp only [goldbachEmptyToRawInst]; omega)
  refine ⟨C, d, fun a => ?_⟩
  have h := hB a
  unfold tmBuildGoldbachEmptyCircuit
  rw [tmReencOut_timeOf, tmReencOut_spaceOf]
  have hcT : (TM2Spec.comp (tmComap tmGoldbachEmptyAttachFFT goldbachEmptyToRawInst (fun _ => rfl))
      ptmGoldbachEmptyCircuitRaw.spec).timeOf a =
      (TM2Spec.comp tmGoldbachEmptyAttachFFT ptmGoldbachEmptyCircuitRaw.spec).timeOf (goldbachEmptyToRawInst a) := by
    simp only [tm2Spec_comp_timeOf, tmComap_timeOf]
  have hcS : (TM2Spec.comp (tmComap tmGoldbachEmptyAttachFFT goldbachEmptyToRawInst (fun _ => rfl))
      ptmGoldbachEmptyCircuitRaw.spec).spaceOf a =
      (TM2Spec.comp tmGoldbachEmptyAttachFFT ptmGoldbachEmptyCircuitRaw.spec).spaceOf (goldbachEmptyToRawInst a) := by
    simp only [TM2Spec.comp, tmComap_spaceOf]; rfl
  rw [hcT, hcS]; unfold tmGoldbachEmptyAttachFFT; exact h

/-- Lift `GoldbachEvalInput` to `GoldbachEmptyInstance M₀` with `M' = p.val.1.M + 1 + M₀`. -/
def goldbachEvalToEmptyInst (M₀ : ℕ) (p : GoldbachEvalInput) : GoldbachEmptyInstance M₀ where
  x := p.val.1
  j₁ := p.val.2.1
  j₂ := p.val.2.2
  M' := p.val.1.M + 1 + M₀
  hj1_lo := p.property.1
  hj1_hi := p.property.2.1
  hj2_lo := p.property.2.2.1
  hj2_hi := p.property.2.2.2
  hM'_x := by omega
  hM' := by omega

private abbrev GoldbachEvalRawIn := (ℕ × ℕ) × (ℕ × ℕ)
private abbrev goldbachEvalRawInEnc : GoldbachEvalRawIn → List Bool := pairBitEnc nat2Enc nat2Enc

private noncomputable def ptmGoldbachEvalGetM' (M₀ : ℕ) :
    PTM2 goldbachEvalRawInEnc natEnc (fun q => (natEnc q.1.1).length + (1 + M₀)) :=
  let mN := (PTM2.fst nat2Enc nat2Enc).comp (PTM2.fst natEnc natEnc)
  let mLen : PTM2 goldbachEvalRawInEnc natEnc (fun q => (natEnc q.1.1).length) :=
    mN.comp ⟨tmNatEncLen, polyTM2_natEncLen⟩
  mLen.comp (PTM2.addConst (1 + M₀))
attribute [irreducible] ptmGoldbachEvalGetM'

private noncomputable def ptmGoldbachEvalPackEmpty :
    PTM2 (pairBitEnc goldbachEvalRawInEnc boolListBitEnc) goldbachEmptyRawInstEnc
      (fun q => ((q.1, q.2.length), q.2)) :=
  let m1 := PTM2.fst goldbachEvalRawInEnc boolListBitEnc
  let mZ := PTM2.snd goldbachEvalRawInEnc boolListBitEnc
  let mLen := mZ.comp (PTM2.listLength boolBitEnc false)
  (m1.pair mLen).pair mZ
attribute [irreducible] ptmGoldbachEvalPackEmpty

private noncomputable def tmGoldbachEvalToEmptyRaw (M₀ : ℕ) :
    TM2Spec goldbachEvalRawInEnc goldbachEmptyRawInstEnc
      (fun q =>
        let z := List.replicate ((natEnc q.1.1).length + (1 + M₀)) false
        ((q, z.length), z)) :=
  TM2Spec.comp
    (TM2Spec.pair (TM2Spec.id goldbachEvalRawInEnc) (TM2Spec.comp (ptmGoldbachEvalGetM' M₀).spec tmReplicateFalse))
    ptmGoldbachEvalPackEmpty.spec
attribute [irreducible] tmGoldbachEvalToEmptyRaw

private noncomputable def tmGoldbachEvalToEmptyInst (M₀ : ℕ) :
    TM2Spec encodeGoldbachEvalInput (eGoldbachEmptyInst (M₀ := M₀)) (goldbachEvalToEmptyInst M₀) :=
  tmReencOut
    (tmComap (tmGoldbachEvalToEmptyRaw M₀) (fun p : GoldbachEvalInput => ((p.val.1.N, p.val.1.N₀), p.val.2))
      (fun _ => rfl))
    (goldbachEvalToEmptyInst M₀)
    (fun p => by
      have hN1 : 1 ≤ p.val.1.N := by have := p.val.1.hN; omega
      have hNL : (natEnc p.val.1.N).length = p.val.1.M := natEnc_length_eq_bitLen hN1
      change goldbachEmptyRawInstEnc
        ((((p.val.1.N, p.val.1.N₀), p.val.2),
          (List.replicate ((natEnc p.val.1.N).length + (1 + M₀)) false).length),
         List.replicate ((natEnc p.val.1.N).length + (1 + M₀)) false) =
        eGoldbachEmptyInst (goldbachEvalToEmptyInst M₀ p)
      rw [hNL, List.length_replicate, show p.val.1.M + (1 + M₀) = p.val.1.M + 1 + M₀ by omega]; rfl)
attribute [irreducible] tmGoldbachEvalToEmptyInst

private lemma tmGoldbachEvalToEmptyInst_poly (M₀ : ℕ) :
    ∃ (C_q d_q : ℕ), ∀ p : GoldbachEvalInput,
      (tmGoldbachEvalToEmptyInst M₀).timeOf p ≤ C_q * p.val.1.M ^ d_q ∧
      (tmGoldbachEvalToEmptyInst M₀).spaceOf p ≤ C_q * p.val.1.M ^ d_q := by
  obtain ⟨Cr, dr, hRep⟩ := tmReplicateFalse_poly
  obtain ⟨Cg, dg, hGet⟩ := (ptmGoldbachEvalGetM' M₀).poly
  obtain ⟨Cp, dp, hPack⟩ := ptmGoldbachEvalPackEmpty.poly
  let C_in := 16
  let C_m := M₀ + 2
  let B1 := (C_in + 1) ^ dg * Cg + (C_m + 1) ^ dr * Cr + C_in + C_m + 10
  let d1 := max (max dg dr) 1
  let B2 := 4 * B1 + 10
  let d2 := max (d1 * dp) d1
  let C_all := 200 * (B1 + Cp * B2 ^ dp + B2 + 100)
  refine ⟨C_all, d2, fun p => ?_⟩
  set q : GoldbachEvalRawIn := ((p.val.1.N, p.val.1.N₀), p.val.2)
  set S := p.val.1.M
  have hS3 : 3 ≤ S := goldbachPrefixInput_M_ge_3 p.val.1
  have hS1 : 1 ≤ S := by omega
  have hInL : (goldbachEvalRawInEnc q).length ≤ C_in * S := by
    have h1 := encodeGoldbachEvalInput_length_le p
    change (encodeGoldbachEvalInput p).length ≤ 16 * S; omega
  have hNL : (natEnc p.val.1.N).length = S := natEnc_length_eq_bitLen (by have := p.val.1.hN; omega)
  set mVal := (natEnc q.1.1).length + (1 + M₀)
  have hFM : mVal ≤ C_m * S := by
    have hm : mVal = S + (1 + M₀) := by dsimp only [mVal, q]; rw [hNL]
    have hr : C_m * S = M₀ * S + 2 * S := by dsimp only [C_m]; ring
    have : M₀ ≤ M₀ * S := Nat.le_mul_of_pos_right M₀ hS1
    omega
  have hS_d1 : S ≤ S ^ d1 := by simpa only [pow_one] using Nat.pow_le_pow_right hS1 (le_max_right (max dg dr) 1)
  have h1_d1 : 1 ≤ S ^ d1 := one_le_pow₀ hS1
  have hGetTS : (ptmGoldbachEvalGetM' M₀).spec.timeOf q ≤ B1 * S ^ d1 ∧ (ptmGoldbachEvalGetM' M₀).spec.spaceOf q ≤ B1 * S ^ d1 := by
    have hg := hGet q
    have h1 : (goldbachEvalRawInEnc q).length + 1 ≤ (C_in + 1) * S := by
      have : (C_in + 1) * S = C_in * S + S := by ring
      omega
    have h4 : Cg * ((goldbachEvalRawInEnc q).length + 1) ^ dg ≤ B1 * S ^ d1 := by
      calc _ ≤ Cg * ((C_in + 1) ^ dg * S ^ dg) := Nat.mul_le_mul_left Cg (by rw [← mul_pow]; exact Nat.pow_le_pow_left h1 dg)
        _ = ((C_in + 1) ^ dg * Cg) * S ^ dg := by ring
        _ ≤ B1 * S ^ d1 := Nat.mul_le_mul (by dsimp only [B1]; omega) (Nat.pow_le_pow_right hS1 (le_trans (le_max_left _ _) (le_max_left _ _)))
    exact ⟨le_trans hg.1 h4, le_trans hg.2 h4⟩
  have hRepTS : tmReplicateFalse.timeOf mVal ≤ B1 * S ^ d1 ∧ tmReplicateFalse.spaceOf mVal ≤ B1 * S ^ d1 := by
    have hr' := hRep mVal
    have h1 : mVal + 1 ≤ (C_m + 1) * S := by
      have : (C_m + 1) * S = C_m * S + S := by ring
      omega
    have h4 : Cr * (mVal + 1) ^ dr ≤ B1 * S ^ d1 := by
      calc _ ≤ Cr * ((C_m + 1) ^ dr * S ^ dr) := Nat.mul_le_mul_left Cr (by rw [← mul_pow]; exact Nat.pow_le_pow_left h1 dr)
        _ = ((C_m + 1) ^ dr * Cr) * S ^ dr := by ring
        _ ≤ B1 * S ^ d1 := Nat.mul_le_mul (by dsimp only [B1]; omega) (Nat.pow_le_pow_right hS1 (le_trans (le_max_right _ _) (le_max_left _ _)))
    exact ⟨le_trans hr'.1 h4, le_trans hr'.2 h4⟩
  have hInL_d1 : (goldbachEvalRawInEnc q).length ≤ B1 * S ^ d1 := le_trans hInL (Nat.mul_le_mul (by dsimp only [B1]; omega) hS_d1)
  have hMidL_d1 : (natEnc mVal).length ≤ B1 * S ^ d1 :=
    le_trans (le_trans (natEnc_length_le_self _) hFM) (Nat.mul_le_mul (by dsimp only [B1]; omega) hS_d1)
  have hRepL_d1 : (boolListBitEnc (List.replicate mVal false)).length ≤ B1 * S ^ d1 :=
    le_trans (tm2Spec_output_length_le_spaceOf tmReplicateFalse mVal) hRepTS.2
  have hComp1 := ArithSubroutines.comp_ts (ptmGoldbachEvalGetM' M₀).spec tmReplicateFalse q hGetTS hRepTS
  dsimp only [mVal] at hComp1 hMidL_d1 hRepL_d1
  have hComp1B : (TM2Spec.comp (ptmGoldbachEvalGetM' M₀).spec tmReplicateFalse).timeOf q ≤ 16 * (B1 * S ^ d1) + 18 ∧
      (TM2Spec.comp (ptmGoldbachEvalGetM' M₀).spec tmReplicateFalse).spaceOf q ≤ 7 * (B1 * S ^ d1) + 1 :=
    ⟨hComp1.1.trans (by omega), hComp1.2.trans (by omega)⟩
  have hPair := ArithSubroutines.pair_ts (TM2Spec.id goldbachEvalRawInEnc)
    (TM2Spec.comp (ptmGoldbachEvalGetM' M₀).spec tmReplicateFalse) q ⟨le_rfl, le_rfl⟩ hComp1B
  simp only [tm2Spec_id_timeOf, tm2Spec_id_spaceOf] at hPair
  have hPairB : (TM2Spec.pair (TM2Spec.id goldbachEvalRawInEnc)
        (TM2Spec.comp (ptmGoldbachEvalGetM' M₀).spec tmReplicateFalse)).timeOf q ≤ 54 * (B1 * S ^ d1) + 70 ∧
      (TM2Spec.pair (TM2Spec.id goldbachEvalRawInEnc)
        (TM2Spec.comp (ptmGoldbachEvalGetM' M₀).spec tmReplicateFalse)).spaceOf q ≤ 18 * (B1 * S ^ d1) + 5 :=
    ⟨hPair.1.trans (by omega), hPair.2.trans (by omega)⟩
  have hPackInL : (pairBitEnc goldbachEvalRawInEnc boolListBitEnc (q, List.replicate mVal false)).length + 1 ≤ B2 * S ^ d1 := by
    rw [pairBitEnc_length]; dsimp only [mVal]
    have hr' : B2 * S ^ d1 = 4 * (B1 * S ^ d1) + 10 * S ^ d1 := by dsimp only [B2]; ring
    omega
  have hPackTS : ptmGoldbachEvalPackEmpty.spec.timeOf (q, List.replicate mVal false) ≤ (Cp * B2 ^ dp) * S ^ d2 ∧
      ptmGoldbachEvalPackEmpty.spec.spaceOf (q, List.replicate mVal false) ≤ (Cp * B2 ^ dp) * S ^ d2 := by
    have hp' := hPack (q, List.replicate mVal false)
    have hB : Cp * ((pairBitEnc goldbachEvalRawInEnc boolListBitEnc (q, List.replicate mVal false)).length + 1) ^ dp ≤ (Cp * B2 ^ dp) * S ^ d2 := by
      calc _ ≤ Cp * ((B2 * S ^ d1) ^ dp) := Nat.mul_le_mul_left Cp (Nat.pow_le_pow_left hPackInL dp)
        _ = (Cp * B2 ^ dp) * S ^ (d1 * dp) := by rw [mul_pow, ← pow_mul]; ring
        _ ≤ (Cp * B2 ^ dp) * S ^ d2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hS1 (le_max_left _ _))
    exact ⟨le_trans hp'.1 hB, le_trans hp'.2 hB⟩
  have hOutL : (goldbachEmptyRawInstEnc ((q, (List.replicate mVal false).length), List.replicate mVal false)).length ≤ (Cp * B2 ^ dp) * S ^ d2 :=
    le_trans (tm2Spec_output_length_le_spaceOf ptmGoldbachEvalPackEmpty.spec (q, List.replicate mVal false)) hPackTS.2
  have hFin := ArithSubroutines.comp_ts
    (TM2Spec.pair (TM2Spec.id goldbachEvalRawInEnc) (TM2Spec.comp (ptmGoldbachEvalGetM' M₀).spec tmReplicateFalse))
    ptmGoldbachEvalPackEmpty.spec q hPairB hPackTS
  have hSd1_d2 : S ^ d1 ≤ S ^ d2 := Nat.pow_le_pow_right hS1 (le_max_right _ _)
  have h1_d2 : 1 ≤ S ^ d2 := one_le_pow₀ hS1
  have hB1_d2 : B1 * S ^ d1 ≤ B1 * S ^ d2 := Nat.mul_le_mul_left B1 hSd1_d2
  have hB2_d2 : B2 * S ^ d1 ≤ B2 * S ^ d2 := Nat.mul_le_mul_left B2 hSd1_d2
  have hRing : C_all * S ^ d2 = 200 * (B1 * S ^ d2) + 200 * ((Cp * B2 ^ dp) * S ^ d2) +
      200 * (B2 * S ^ d2) + 20000 * S ^ d2 := by dsimp only [C_all]; ring
  unfold tmGoldbachEvalToEmptyInst
  rw [tmReencOut_timeOf, tmReencOut_spaceOf, tmComap_timeOf, tmComap_spaceOf]
  unfold tmGoldbachEvalToEmptyRaw
  dsimp only [mVal] at hFin hPackInL hOutL
  exact ⟨hFin.1.trans (by omega), hFin.2.trans (by omega)⟩

private lemma goldbachEmpty_time_space_bound {M₀ A_t d_t A_s d_s Cq dq M_val S : ℕ}
    {c_t C_t : ℝ} (hM3 : 3 ≤ M_val) (hS2 : 2 ≤ S) (hM_le_S : M_val ≤ S)
    (hS_lin : S ≤ 2 * M_val + 2 * (M₀ + 1)) (hc_pos : 0 < c_t)
    (hAbs : ∀ M S' : ℕ, 2 ≤ M → 2 ≤ S' → S' ≤ 2 * M + 2 * (M₀ + 1) →
      ((100 * (A_t + Cq + 1000) : ℕ) : ℝ) * (S' : ℝ) ^ (max (max d_t dq) (max d_s 2)) *
        (2 : ℝ) ^ (c_t * (S' : ℝ) / Real.sqrt (Real.log (S' : ℝ))) ≤
      (2 : ℝ) ^ (C_t * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))))
    {tInst sInst tQ sQ inL midL outL : ℕ}
    (htInst : (tInst : ℝ) ≤ (A_t : ℝ) * (S : ℝ) ^ d_t * (2 : ℝ) ^ (c_t * (S : ℝ) / Real.sqrt (Real.log (S : ℝ))))
    (hsInst : sInst ≤ A_s * S ^ d_s) (htQ : tQ ≤ Cq * M_val ^ dq) (hsQ : sQ ≤ Cq * M_val ^ dq)
    (hInL : inL ≤ 16 * M_val) (hMidL : midL ≤ 25 * S) (hOutL : outL ≤ M_val + 1) :
    let d_all := max (max d_t dq) (max d_s 2)
    let C_s := 100 * (A_s + Cq + 200) * (2 * (M₀ + 3)) ^ (d_all + 1)
    ((2 * (2 * tQ + 2 * tInst + 4 * inL + 4 * midL + 4 * outL + 18) + 4 * inL + 4 * outL + 12 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (C_t * (M_val : ℝ) / Real.sqrt (Real.log (M_val : ℝ))) ∧
    max (sQ + sInst + 2 * inL + midL + 2 * outL + 1) (max inL outL) + 1 + inL + outL ≤ C_s * M_val ^ (d_all + 1) := by
  intro d_all C_s
  have hM1 : 1 ≤ M_val := by omega
  have hS_mul : S ≤ (2 * (M₀ + 3)) * M_val := by
    have h1 : 2 * (M₀ + 1) ≤ 2 * (M₀ + 2) * M_val :=
      le_trans (Nat.mul_le_mul_left 2 (by omega)) (Nat.le_mul_of_pos_right _ hM1)
    have h' : (2 * (M₀ + 3)) * M_val = 2 * M_val + 2 * (M₀ + 2) * M_val := by ring
    omega
  constructor
  · have hExp_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (c_t * (S : ℝ) / Real.sqrt (Real.log (S : ℝ))) := by
      apply Real.one_le_rpow (by norm_num)
      have : 0 < Real.log (S : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < S by omega))
      positivity
    have hSr1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast (show 1 ≤ S by omega)
    have hSpow_t : (S : ℝ) ^ d_t ≤ (S : ℝ) ^ d_all :=
      pow_le_pow_right₀ hSr1 (le_trans (le_max_left _ _) (le_max_left _ _))
    have hQpow_le : M_val ^ dq ≤ S ^ d_all :=
      le_trans (Nat.pow_le_pow_left hM_le_S dq) (Nat.pow_le_pow_right (by omega) (le_trans (le_max_right _ _) (le_max_left _ _)))
    have hS1_le : S ≤ S ^ d_all := by
      simpa only [pow_one] using Nat.pow_le_pow_right (show 1 ≤ S by omega)
        (le_trans (by omega : 1 ≤ 2) (le_trans (le_max_right _ _) (le_max_right _ _)))
    have hInst_r : (tInst : ℝ) ≤ (A_t : ℝ) * (S : ℝ) ^ d_all * (2 : ℝ) ^ (c_t * (S : ℝ) / Real.sqrt (Real.log (S : ℝ))) :=
      le_trans htInst (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSpow_t (by positivity)) (by positivity))
    have hRest_nat : 4 * tQ + 12 * inL + 8 * midL + 12 * outL + 48 ≤ (4 * Cq + 500) * S ^ d_all := by
      have h1pow : 1 ≤ S ^ d_all := one_le_pow₀ (by omega)
      have hCq : Cq * M_val ^ dq ≤ Cq * S ^ d_all := Nat.mul_le_mul_left Cq hQpow_le
      have hring : (4 * Cq + 500) * S ^ d_all = 4 * (Cq * S ^ d_all) + 500 * S ^ d_all := by ring
      omega
    have hRest_r : ((4 * tQ + 12 * inL + 8 * midL + 12 * outL + 48 : ℕ) : ℝ) ≤
        ((4 * Cq + 500 : ℕ) : ℝ) * (S : ℝ) ^ d_all * (2 : ℝ) ^ (c_t * (S : ℝ) / Real.sqrt (Real.log (S : ℝ))) := by
      have hcast : ((4 * tQ + 12 * inL + 8 * midL + 12 * outL + 48 : ℕ) : ℝ) ≤ ((4 * Cq + 500 : ℕ) : ℝ) * (S : ℝ) ^ d_all := by exact_mod_cast hRest_nat
      have hnn : (0 : ℝ) ≤ ((4 * Cq + 500 : ℕ) : ℝ) * (S : ℝ) ^ d_all := by positivity
      nlinarith only [hcast, hExp_ge1, hnn]
    have h1 : ((2 * (2 * tQ + 2 * tInst + 4 * inL + 4 * midL + 4 * outL + 18) + 4 * inL + 4 * outL + 12 : ℕ) : ℝ) =
        4 * (tInst : ℝ) + ((4 * tQ + 12 * inL + 8 * midL + 12 * outL + 48 : ℕ) : ℝ) := by push_cast; ring
    have hcoeff : (4 : ℝ) * (A_t : ℝ) + ((4 * Cq + 500 : ℕ) : ℝ) ≤ ((100 * (A_t + Cq + 1000) : ℕ) : ℝ) := by push_cast; linarith
    have hfac_nn : (0 : ℝ) ≤ (S : ℝ) ^ d_all * (2 : ℝ) ^ (c_t * (S : ℝ) / Real.sqrt (Real.log (S : ℝ))) := by positivity
    exact le_trans (by nlinarith only [h1, hInst_r, hRest_r, hcoeff, hfac_nn]) (hAbs M_val S (by omega) hS2 hS_lin)
  · set U := (2 * (M₀ + 3)) ^ (d_all + 1) * M_val ^ (d_all + 1)
    have hrM1 : 1 ≤ 2 * (M₀ + 3) := by omega
    have hSpow_s : S ^ d_s ≤ U := by
      have h1 := Nat.pow_le_pow_left hS_mul d_s; rw [mul_pow] at h1
      exact le_trans h1 (Nat.mul_le_mul (Nat.pow_le_pow_right hrM1 (by dsimp only [d_all]; omega)) (Nat.pow_le_pow_right hM1 (by dsimp only [d_all]; omega)))
    have hQpow_s : M_val ^ dq ≤ U := le_trans (Nat.pow_le_pow_right hM1 (by dsimp only [d_all]; omega)) (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hrM1))
    have hM_s : M_val ≤ U := le_trans (by simpa only [pow_one] using Nat.pow_le_pow_right hM1 (show 1 ≤ d_all + 1 by omega)) (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hrM1))
    have hS_s : S ≤ U := le_trans hS_mul (Nat.mul_le_mul (by simpa only [pow_one] using Nat.pow_le_pow_right hrM1 (show 1 ≤ d_all + 1 by omega)) (by simpa only [pow_one] using Nat.pow_le_pow_right hM1 (show 1 ≤ d_all + 1 by omega)))
    have hU1 : 1 ≤ U := le_trans hM1 hM_s
    have hCsU : C_s * M_val ^ (d_all + 1) = 100 * (A_s * U) + 100 * (Cq * U) + 20000 * U := by dsimp only [C_s, U]; ring
    have hAs : sInst ≤ A_s * U := le_trans hsInst (Nat.mul_le_mul_left A_s hSpow_s)
    have hCq : sQ ≤ Cq * U := le_trans hsQ (Nat.mul_le_mul_left Cq hQpow_s)
    rw [hCsU]; omega

/-- **Paper Lemma 12(c), `I = ∅` (`Σ_∅` exact evaluator for Goldbach `r = 2`)**:
Given `Model.BTNOracleTM2` and `Model.UnconditionalLinnik5`, there exists a genuine `FinTM2` machine
with `TM2IODiscipline` on `encodeGoldbachEvalInput` computing exact
`(goldbachEmptySet p.val.1 p.val.2.1 p.val.2.2).card` in bit time `2^(C_t * M / √(log M))` and
working space `C_s * M ^ d_s`. -/
theorem goldbachEmptyEvalMachine_exists (hBTN : Model.BTNOracleTM2) (hL : Model.UnconditionalLinnik5) :
    ∃ (M : TM2Spec encodeGoldbachEvalInput natEnc (fun p => (goldbachEmptySet p.val.1 p.val.2.1 p.val.2.2).card))
      (C_t : ℝ) (C_s d_s : ℕ),
      0 < C_t ∧
      Model.TM2IODiscipline M.tm ∧
      ∀ p : GoldbachEvalInput,
        (M.timeOf p : ℝ) ≤ (2 : ℝ) ^ (C_t * (p.val.1.M : ℝ) / Real.sqrt (Real.log (p.val.1.M : ℝ))) ∧
        M.spaceOf p ≤ C_s * p.val.1.M ^ d_s := by
  obtain ⟨M₀, C_edge, hM₀_1024, hCedge, hBnd⟩ := goldbachEmptyCircuitDesc_bounds hL
  have hM₀ : 16 ≤ M₀ := by omega
  obtain ⟨Cb, db, hBuild⟩ := tmBuildGoldbachEmptyCircuit_poly hL hM₀
  have hNonempty : ∀ a : GoldbachEmptyInstance M₀,
      0 < (goldbachEmptyCircuitDesc a).nWires ∨ 0 < (goldbachEmptyCircuitDesc a).gates.length := fun a =>
    Or.inl (lt_of_lt_of_le (by change 0 < 4 * a.M'; have := le_trans hM₀ a.hM'; omega)
      (goldbachEmptyCircuitState_extends hL a).1)
  obtain ⟨M_inst, c_t, A_t, d_t, A_s, d_s, hc_pos, _, hInst⟩ :=
    contractCircuitFamilyTM2 hBTN
      (α := GoldbachEmptyInstance M₀) (eInst := eGoldbachEmptyInst) (size := fun a => 2 * a.M')
      (fun a => by have := le_trans hM₀ a.hM'; omega)
      25 1 (fun a => by simp only [pow_one]; have hb := (eGoldbachEmptyInst_len_bounds hM₀ a).2; omega)
      (goldbachEmptyCircuitDesc (M₀ := M₀)) (tmBuildGoldbachEmptyCircuit (M₀ := M₀))
      Cb db Cb db (fun a => (hBuild a).1) (fun a => (hBuild a).2)
      (goldbachEmptyCircuitDesc_allWiresUsed hM₀) hNonempty
      (2 * C_edge) 1 (fun a => by simpa only [pow_one] using (hBnd a).2.2.2.2.1)
      (fun a => by change 1 ≤ 2 * a.M'; have := le_trans hM₀ a.hM'; omega)
      ((3 * C_edge : ℕ) : ℝ) (by positivity)
      (fun a => by exact_mod_cast (hBnd a).2.1)
      (fun a => (hBnd a).2.2.2.1)
      (fun a => by
        change ((2 * a.M' : ℕ) : ℝ) ≤ ((3 * C_edge : ℕ) : ℝ) * ((2 * a.M' : ℕ) : ℝ)
        have hnat : 2 * a.M' ≤ 3 * C_edge * (2 * a.M') := by nlinarith
        exact_mod_cast hnat)
  obtain ⟨Cq, dq, hQ⟩ := tmGoldbachEvalToEmptyInst_poly M₀
  let M_raw := TM2Spec.comp (tmGoldbachEvalToEmptyInst M₀) M_inst
  have hfg : ∀ p : GoldbachEvalInput,
      (goldbachEmptyCircuitDesc (goldbachEvalToEmptyInst M₀ p)).evalWireSum.val =
        (goldbachEmptySet p.val.1 p.val.2.1 p.val.2.2).card := fun p =>
    goldbachEmptyCircuitDesc_evalWireSum hL hM₀ (goldbachEvalToEmptyInst M₀ p)
  let M_comp : TM2Spec encodeGoldbachEvalInput natEnc (fun p => (goldbachEmptySet p.val.1 p.val.2.1 p.val.2.2).card) :=
    M_raw.weaken hfg M_raw.timeOf M_raw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)
  let M_io := tm2SpecToStrictIO_perInstance M_comp
  let M : TM2Spec encodeGoldbachEvalInput natEnc (fun p => (goldbachEmptySet p.val.1 p.val.2.1 p.val.2.2).card) :=
    TM2Spec.of_perInstanceOutputs M_io.machine M_io.io M_io.timeOf M_io.spaceOf (fun p => ⟨M_io.runs p⟩)
  let d_all := max (max d_t dq) (max d_s 2)
  let A_time := 100 * (A_t + Cq + 1000)
  obtain ⟨C_t, hCt_pos, hAbs⟩ := subexp_time_absorb A_time d_all c_t hc_pos 2 (2 * (M₀ + 1))
  let C_s := 100 * (A_s + Cq + 200) * (2 * (M₀ + 3)) ^ (d_all + 1)
  refine ⟨M, C_t, C_s, d_all + 1, hCt_pos, M_io.io, fun p => ?_⟩
  set a := goldbachEvalToEmptyInst M₀ p
  set S := 2 * a.M'
  have hM3 : 3 ≤ p.val.1.M := goldbachPrefixInput_M_ge_3 p.val.1
  have hS2 : 2 ≤ S := by have := le_trans hM₀ a.hM'; omega
  have hM_le_S : p.val.1.M ≤ S := by change p.val.1.M ≤ 2 * (p.val.1.M + 1 + M₀); omega
  have hS_lin : S ≤ 2 * p.val.1.M + 2 * (M₀ + 1) := by change 2 * (p.val.1.M + 1 + M₀) ≤ _; omega
  have hInL : (encodeGoldbachEvalInput p).length ≤ 16 * p.val.1.M := by
    have h1 := encodeGoldbachEvalInput_length_le p; omega
  have hMidL : (eGoldbachEmptyInst a).length ≤ 25 * S := by
    have hb := (eGoldbachEmptyInst_len_bounds hM₀ a).2; dsimp only [S]; omega
  have hOutL : (natEnc (goldbachEmptySet p.val.1 p.val.2.1 p.val.2.2).card).length ≤ p.val.1.M + 1 := by
    have hcard_le : (goldbachEmptySet p.val.1 p.val.2.1 p.val.2.2).card ≤ 2 ^ p.val.1.M := by
      have h1 : (goldbachEmptySet p.val.1 p.val.2.1 p.val.2.2).card ≤ p.val.1.N := by
        calc _ ≤ (Finset.Icc 2 p.val.1.N₀).card := Finset.card_filter_le _ _
          _ ≤ p.val.1.N₀ := by rw [Nat.card_Icc]; omega
          _ ≤ p.val.1.N := le_trans p.val.1.hN₀_hi (Nat.div_le_self p.val.1.N 2)
      exact le_trans h1 (le_of_lt (goldbachPrefixInput_N_lt_two_pow p.val.1))
    exact natEnc_length_le_of_le_two_pow hcard_le
  have hOutEq : (natEnc (goldbachEmptyCircuitDesc a).evalWireSum.val).length =
      (natEnc (goldbachEmptySet p.val.1 p.val.2.1 p.val.2.2).card).length := by rw [hfg p]
  have hBndTS := goldbachEmpty_time_space_bound hM3 hS2 hM_le_S hS_lin hc_pos hAbs
    (hInst a).1 (hInst a).2 (hQ p).1 (hQ p).2 hInL hMidL hOutL
  constructor
  · have hTime_eq : M.timeOf p = 2 * M_raw.timeOf p + 4 * (encodeGoldbachEvalInput p).length +
        4 * (natEnc (goldbachEmptySet p.val.1 p.val.2.1 p.val.2.2).card).length + 12 := rfl
    have hComp_eq := tm2Spec_comp_timeOf (tmGoldbachEvalToEmptyInst M₀) M_inst p
    rw [hOutEq] at hComp_eq
    rw [hTime_eq, hComp_eq]
    exact hBndTS.1
  · change M_io.spaceOf p + (encodeGoldbachEvalInput p).length +
      (natEnc (goldbachEmptySet p.val.1 p.val.2.1 p.val.2.2).card).length ≤ _
    have hSp_io : M_io.spaceOf p = max (M_raw.spaceOf p)
        (max (encodeGoldbachEvalInput p).length
          (natEnc (goldbachEmptySet p.val.1 p.val.2.1 p.val.2.2).card).length) + 1 := rfl
    have hComp_le : M_raw.spaceOf p ≤ (tmGoldbachEvalToEmptyInst M₀).spaceOf p + M_inst.spaceOf a +
        2 * (encodeGoldbachEvalInput p).length + (eGoldbachEmptyInst a).length +
        2 * (natEnc (goldbachEmptySet p.val.1 p.val.2.1 p.val.2.2).card).length + 1 := by
      have h := tm2Spec_comp_spaceOf_le (tmGoldbachEvalToEmptyInst M₀) M_inst p
      change M_raw.spaceOf p ≤ _ at h; rw [hOutEq] at h; exact h
    rw [hSp_io]
    have hmax : max (M_raw.spaceOf p) (max (encodeGoldbachEvalInput p).length
          (natEnc (goldbachEmptySet p.val.1 p.val.2.1 p.val.2.2).card).length) ≤
        max ((tmGoldbachEvalToEmptyInst M₀).spaceOf p + M_inst.spaceOf a +
          2 * (encodeGoldbachEvalInput p).length + (eGoldbachEmptyInst a).length +
          2 * (natEnc (goldbachEmptySet p.val.1 p.val.2.1 p.val.2.2).card).length + 1)
          (max (encodeGoldbachEvalInput p).length
            (natEnc (goldbachEmptySet p.val.1 p.val.2.1 p.val.2.2).card).length) :=
      max_le_max_right _ hComp_le
    exact le_trans (by omega) hBndTS.2

/-! ## Section 3: Goldbach Dyadic-Box (`I ≠ ∅`) Builder & Unified Summary -/

private abbrev GoldbachBoxRawInst :=
  (((((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) ×
    ((Bool × Bool) × ((ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))))) × List Bool)
private abbrev goldbachBoxRawInstEnc : GoldbachBoxRawInst → List Bool :=
  pairBitEnc
    (pairBitEnc (pairBitEnc (pairBitEnc nat2Enc nat2Enc) natEnc)
      (pairBitEnc (pairBitEnc boolBitEnc boolBitEnc)
        (pairBitEnc (pairBitEnc natEnc (pairBitEnc natEnc natEnc))
          (pairBitEnc natEnc (pairBitEnc natEnc natEnc)))))
    boolListBitEnc
private abbrev GoldbachBoxRawIn := GoldbachBoxRawInst × FFTTable
private abbrev goldbachBoxRawInEnc : GoldbachBoxRawIn → List Bool :=
  pairBitEnc goldbachBoxRawInstEnc fftTableEnc

private def goldbachBoxToRawInst {M₀ : ℕ} (a : GoldbachBoxInstance M₀) : GoldbachBoxRawInst :=
  (((((a.x.N, a.x.N₀), (a.j₁, a.j₂)), a.M'),
    ((a.mask₁, a.mask₂), ((a.ℓd₁, (a.ℓm₁, a.ℓy₁)), (a.ℓd₂, (a.ℓm₂, a.ℓy₂))))),
   List.replicate a.M' false)

private def rawGoldbachBoxCircuit (q : GoldbachBoxRawIn) : RawCircuit × List ℕ :=
  let nn := q.1.1.1.1; let N := nn.1.1; let M' := q.1.1.1.2
  let mask₁ := q.1.1.2.1.1; let mask₂ := q.1.1.2.1.2
  let l1 := q.1.1.2.2.1; let l2 := q.1.1.2.2.2
  let wBus := q.1.2; let tbl := q.2
  let M := wBus.length
  let s0 : RawState := (14 * M, [])
  let b := fun k => rangeFrom (k * M) M
  let s1 := rawGoldbachBaseStage (((s0, wBus), nn), (((b 0, b 1), (b 5, b 11)), tbl))
  let s2 :=
    if mask₁ then
      rawCoordBoxStage (((s1, wBus), (N, l1)), (((b 2, b 3), ((b 4, b 5), (b 6, b 7))), tbl))
    else
      rawCoordInactiveStage (s1, ((b 2, b 3), (b 4, (b 6, b 7))))
  let s3 :=
    if mask₂ then
      rawCoordBoxStage (((s2, wBus), (N, l2)), (((b 8, b 9), ((b 10, b 11), (b 12, b 13))), tbl))
    else
      rawCoordInactiveStage (s2, ((b 8, b 9), (b 10, (b 12, b 13))))
  let des :=
    (if mask₁ then b 2 ++ b 3 ++ b 4 ++ b 5 else []) ++
    (if mask₂ then b 8 ++ b 9 ++ b 10 ++ b 11 else [])
  (((8 * M', s3.1), s3.2), des)

private lemma rawGoldbachBoxCircuit_eq {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : GoldbachBoxInstance M₀) :
    rawGoldbachBoxCircuit (goldbachBoxToRawInst a, fftTable (2 * a.M')) =
      (circuitDescToRaw (goldbachBoxCircuitDesc a), goldbachBoxDesignatedWires a) := by
  have hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
  unfold rawGoldbachBoxCircuit goldbachBoxCircuitDesc goldbachBoxCircuitState goldbachBoxDesignatedWires
  dsimp only [goldbachBoxToRawInst]
  rw [stateToRaw_toCircuitDesc, List.length_replicate]
  have hbus : ∀ k : ℕ, rangeFrom (k * a.M') a.M' = busAt a.M' k := fun k => rfl
  simp only [hbus]
  congr 1
  set s0 := initBusState 14 a.M'
  have hs0 : ((14 * a.M', []) : RawState) = stateToRaw s0 := rfl
  rw [hs0]
  rw [rawGoldbachBaseStage_eq s0 a.x.N a.x.N₀ a.j₁ a.j₂ a.M' (2 * a.M') le_rfl
    a.hj1_lo a.hj2_lo (by omega) (by have := a.hj1_hi; have := a.hM'_x; omega)
    (by have := a.hj2_hi; have := a.hM'_x; omega)
    (busAt a.M' 0) (busAt a.M' 1) (busAt a.M' 5) (busAt a.M' 11)
    (busAt_length a.M' 0) (busAt_length a.M' 1) (busAt_length a.M' 5) (busAt_length a.M' 11)
    (busAt_bounds (by decide)) (busAt_bounds (by decide))
    (busAt_bounds (by decide)) (busAt_bounds (by decide))]
  set s1 := goldbachBaseStage s0 a.x.N a.x.N₀ a.j₁ a.j₂ a.M' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hs01 : s0.nWires ≤ s1.nWires := goldbachBaseStage_nWires_le s0 a.x.N a.x.N₀ a.j₁ a.j₂ a.M'
    a.hj1_lo a.hj2_lo (by omega) (by have := a.hj1_hi; have := a.hM'_x; omega)
    (by have := a.hj2_hi; have := a.hM'_x; omega)
    (busAt a.M' 0) (busAt a.M' 1) (busAt a.M' 5) (busAt a.M' 11)
    (busAt_length a.M' 0) (busAt_length a.M' 1) (busAt_length a.M' 5) (busAt_length a.M' 11)
    (busAt_bounds (by decide)) (busAt_bounds (by decide))
    (busAt_bounds (by decide)) (busAt_bounds (by decide))
  have hb1 : ∀ k < 14, ∀ w ∈ busAt a.M' k, w < s1.nWires := fun k hk w hw =>
    lt_of_lt_of_le (busAt_bounds (k := 14) hk w hw) hs01
  set s2 := if a.mask₁ then
      coordBoxStage s1 a.M' a.x.N a.ℓd₁ a.ℓm₁ a.ℓy₁
        (busAt a.M' 2) (busAt a.M' 3) (busAt a.M' 4) (busAt a.M' 5) (busAt a.M' 6) (busAt a.M' 7)
        (busAt_length a.M' 2) (busAt_length a.M' 3) (busAt_length a.M' 4)
        (busAt_length a.M' 5) (busAt_length a.M' 6) (busAt_length a.M' 7)
        (hb1 2 (by decide)) (hb1 3 (by decide)) (hb1 4 (by decide))
        (hb1 5 (by decide)) (hb1 6 (by decide)) (hb1 7 (by decide))
    else
      coordInactiveStage s1 (busAt a.M' 2) (busAt a.M' 3) (busAt a.M' 4) (busAt a.M' 6) (busAt a.M' 7)
        (hb1 2 (by decide)) (hb1 3 (by decide)) (hb1 4 (by decide)) (hb1 6 (by decide)) (hb1 7 (by decide))
  have hs2Eq : (if a.mask₁ = true then
        rawCoordBoxStage (((stateToRaw s1, List.replicate a.M' false), (a.x.N, (a.ℓd₁, (a.ℓm₁, a.ℓy₁)))),
          (((busAt a.M' 2, busAt a.M' 3), ((busAt a.M' 4, busAt a.M' 5), (busAt a.M' 6, busAt a.M' 7))),
           fftTable (2 * a.M')))
      else
        rawCoordInactiveStage (stateToRaw s1, ((busAt a.M' 2, busAt a.M' 3), (busAt a.M' 4, (busAt a.M' 6, busAt a.M' 7))))) =
      stateToRaw s2 := by
    dsimp only [s2]; by_cases hm : a.mask₁ = true
    · simp only [hm, ↓reduceIte]
      exact rawCoordBoxStage_eq s1 a.M' a.x.N a.ℓd₁ a.ℓm₁ a.ℓy₁ (2 * a.M') hM16 (by omega)
        a.hℓd₁_lt a.hℓm₁_lt a.hℓy₁_lt
        (busAt a.M' 2) (busAt a.M' 3) (busAt a.M' 4) (busAt a.M' 5) (busAt a.M' 6) (busAt a.M' 7)
        (busAt_length a.M' 2) (busAt_length a.M' 3) (busAt_length a.M' 4)
        (busAt_length a.M' 5) (busAt_length a.M' 6) (busAt_length a.M' 7)
        (hb1 2 (by decide)) (hb1 3 (by decide)) (hb1 4 (by decide))
        (hb1 5 (by decide)) (hb1 6 (by decide)) (hb1 7 (by decide))
    · have hmf : a.mask₁ = false := Bool.eq_false_iff.mpr hm
      simp only [hmf, Bool.false_eq_true, ↓reduceIte]
      exact rawCoordInactiveStage_eq s1 (busAt a.M' 2) (busAt a.M' 3) (busAt a.M' 4) (busAt a.M' 6) (busAt a.M' 7)
        (hb1 2 (by decide)) (hb1 3 (by decide)) (hb1 4 (by decide)) (hb1 6 (by decide)) (hb1 7 (by decide))
  have hs12 : s1.nWires ≤ s2.nWires := by
    have h2N : 2 ≤ a.x.N := by have := a.x.hN; omega
    have hNlt : a.x.N < 2 ^ a.M' :=
      lt_of_lt_of_le (goldbachPrefixInput_N_lt_two_pow a.x)
        (Nat.pow_le_pow_right (by decide) (by have := a.hM'_x; omega))
    dsimp only [s2]; by_cases hm : a.mask₁ = true
    · simp only [hm, ↓reduceIte]
      exact (coordBoxStage_ext s1 a.M' a.x.N a.ℓd₁ a.ℓm₁ a.ℓy₁ hM16 h2N hNlt
        (busAt a.M' 2) (busAt a.M' 3) (busAt a.M' 4) (busAt a.M' 5) (busAt a.M' 6) (busAt a.M' 7)
        (busAt_length a.M' 2) (busAt_length a.M' 3) (busAt_length a.M' 4)
        (busAt_length a.M' 5) (busAt_length a.M' 6) (busAt_length a.M' 7)
        (hb1 2 (by decide)) (hb1 3 (by decide)) (hb1 4 (by decide))
        (hb1 5 (by decide)) (hb1 6 (by decide)) (hb1 7 (by decide))).1.nw_le
    · have hmf : a.mask₁ = false := Bool.eq_false_iff.mpr hm
      simp only [hmf, Bool.false_eq_true, ↓reduceIte]
      exact (coordInactiveStage_extends s1 (busAt a.M' 2) (busAt a.M' 3) (busAt a.M' 4) (busAt a.M' 6) (busAt a.M' 7)
        (hb1 2 (by decide)) (hb1 3 (by decide)) (hb1 4 (by decide)) (hb1 6 (by decide)) (hb1 7 (by decide))).1
  have hb2 : ∀ k < 14, ∀ w ∈ busAt a.M' k, w < s2.nWires := fun k hk w hw =>
    lt_of_lt_of_le (hb1 k hk w hw) hs12
  rw [hs2Eq]
  by_cases hm2 : a.mask₂ = true
  · simp only [hm2, ↓reduceIte]
    have h3 := rawCoordBoxStage_eq s2 a.M' a.x.N a.ℓd₂ a.ℓm₂ a.ℓy₂ (2 * a.M') hM16 (by omega)
      a.hℓd₂_lt a.hℓm₂_lt a.hℓy₂_lt
      (busAt a.M' 8) (busAt a.M' 9) (busAt a.M' 10) (busAt a.M' 11) (busAt a.M' 12) (busAt a.M' 13)
      (busAt_length a.M' 8) (busAt_length a.M' 9) (busAt_length a.M' 10)
      (busAt_length a.M' 11) (busAt_length a.M' 12) (busAt_length a.M' 13)
      (hb2 8 (by decide)) (hb2 9 (by decide)) (hb2 10 (by decide))
      (hb2 11 (by decide)) (hb2 12 (by decide)) (hb2 13 (by decide))
    rw [h3]
  · have hmf2 : a.mask₂ = false := Bool.eq_false_iff.mpr hm2
    simp only [hmf2, Bool.false_eq_true, ↓reduceIte]
    have h3 := rawCoordInactiveStage_eq s2 (busAt a.M' 8) (busAt a.M' 9) (busAt a.M' 10) (busAt a.M' 12) (busAt a.M' 13)
      (hb2 8 (by decide)) (hb2 9 (by decide)) (hb2 10 (by decide)) (hb2 12 (by decide)) (hb2 13 (by decide))
    rw [h3]

private noncomputable def ptmGoldbachBoxCircuitRaw :
    PTM2 goldbachBoxRawInEnc (pairBitEnc rawCircuitEnc BTNEngine.natListBitEnc) rawGoldbachBoxCircuit := by
  let nnE := pairBitEnc nat2Enc nat2Enc
  let a1E := pairBitEnc nnE natEnc
  let b2E := pairBitEnc boolBitEnc boolBitEnc
  let l3E := pairBitEnc natEnc (pairBitEnc natEnc natEnc)
  let l6E := pairBitEnc l3E l3E
  let a2E := pairBitEnc b2E l6E
  let hdrE := pairBitEnc a1E a2E
  let mInst := PTM2.fst goldbachBoxRawInstEnc fftTableEnc
  let mTbl := PTM2.snd goldbachBoxRawInstEnc fftTableEnc
  let mHdr := mInst.comp (PTM2.fst hdrE boolListBitEnc)
  let mWBus := mInst.comp (PTM2.snd hdrE boolListBitEnc)
  let mA1 := mHdr.comp (PTM2.fst a1E a2E); let mA2 := mHdr.comp (PTM2.snd a1E a2E)
  let mNN := mA1.comp (PTM2.fst nnE natEnc); let mM' := mA1.comp (PTM2.snd nnE natEnc)
  let mN := (mNN.comp (PTM2.fst nat2Enc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let mMasks := mA2.comp (PTM2.fst b2E l6E); let mLs := mA2.comp (PTM2.snd b2E l6E)
  let mMask1 := mMasks.comp (PTM2.fst boolBitEnc boolBitEnc)
  let mMask2 := mMasks.comp (PTM2.snd boolBitEnc boolBitEnc)
  let mL1 := mLs.comp (PTM2.fst l3E l3E); let mL2 := mLs.comp (PTM2.snd l3E l3E)
  let mM := mWBus.comp (PTM2.listLength boolBitEnc false)
  let mS0 := (((PTM2.const goldbachBoxRawInEnc natEnc 14).pair mM).comp PTM2.natMul).pair
    (PTM2.listNil goldbachBoxRawInEnc rawGateEnc)
  let mkBus := fun k : ℕ =>
    ((((PTM2.const goldbachBoxRawInEnc natEnc k).pair mM).comp PTM2.natMul).pair mWBus).comp ptmRangeFromBool
  let mS1 := (((mS0.pair mWBus).pair mNN).pair
    ((((mkBus 0).pair (mkBus 1)).pair ((mkBus 5).pair (mkBus 11))).pair mTbl)).comp ptmGoldbachBaseStage
  let mBox1 := (((mS1.pair mWBus).pair (mN.pair mL1)).pair
    ((((mkBus 2).pair (mkBus 3)).pair (((mkBus 4).pair (mkBus 5)).pair ((mkBus 6).pair (mkBus 7)))).pair mTbl)).comp
      ptmCoordBoxStage
  let mInact1 := (mS1.pair (((mkBus 2).pair (mkBus 3)).pair ((mkBus 4).pair ((mkBus 6).pair (mkBus 7))))).comp
    ptmCoordInactiveStage
  let mS2 := mMask1.cond mBox1 mInact1
  let mBox2 := (((mS2.pair mWBus).pair (mN.pair mL2)).pair
    ((((mkBus 8).pair (mkBus 9)).pair (((mkBus 10).pair (mkBus 11)).pair ((mkBus 12).pair (mkBus 13)))).pair mTbl)).comp
      ptmCoordBoxStage
  let mInact2 := (mS2.pair (((mkBus 8).pair (mkBus 9)).pair ((mkBus 10).pair ((mkBus 12).pair (mkBus 13))))).comp
    ptmCoordInactiveStage
  let mS3 := mMask2.cond mBox2 mInact2
  let mDes1Bus := ((((mkBus 2).pair (mkBus 3)).comp (PTM2.listAppend natEnc 0)).pair (mkBus 4) |>.comp
    (PTM2.listAppend natEnc 0)).pair (mkBus 5) |>.comp (PTM2.listAppend natEnc 0)
  let mDes2Bus := ((((mkBus 8).pair (mkBus 9)).comp (PTM2.listAppend natEnc 0)).pair (mkBus 10) |>.comp
    (PTM2.listAppend natEnc 0)).pair (mkBus 11) |>.comp (PTM2.listAppend natEnc 0)
  let mDes1 := mMask1.cond mDes1Bus (PTM2.listNil goldbachBoxRawInEnc natEnc)
  let mDes2 := mMask2.cond mDes2Bus (PTM2.listNil goldbachBoxRawInEnc natEnc)
  let mDes := (mDes1.pair mDes2).comp (PTM2.listAppend natEnc 0)
  let mP := ((PTM2.const goldbachBoxRawInEnc natEnc 8).pair mM').comp PTM2.natMul
  let mCirc := (mP.pair (mS3.comp (PTM2.fst natEnc rawGateListEnc))).pair
    (mS3.comp (PTM2.snd natEnc rawGateListEnc))
  exact (mCirc.pair mDes).weaken (fun q => by
    unfold rawGoldbachBoxCircuit; dsimp only
    cases q.1.1.2.1.1 <;> cases q.1.1.2.1.2 <;> simp [rangeFrom])
attribute [irreducible] ptmGoldbachBoxCircuitRaw

private noncomputable def ptmGoldbachBoxGet2M : PTM2 goldbachBoxRawInstEnc natEnc (fun p => 2 * p.1.1.2) :=
  let nnE := pairBitEnc nat2Enc nat2Enc
  let a1E := pairBitEnc nnE natEnc
  let b2E := pairBitEnc boolBitEnc boolBitEnc
  let l3E := pairBitEnc natEnc (pairBitEnc natEnc natEnc)
  let a2E := pairBitEnc b2E (pairBitEnc l3E l3E)
  let hdrE := pairBitEnc a1E a2E
  (((PTM2.fst hdrE boolListBitEnc).comp (PTM2.fst a1E a2E)).comp (PTM2.snd nnE natEnc)).comp PTM2.natShiftL1
attribute [irreducible] ptmGoldbachBoxGet2M

private noncomputable def tmGoldbachBoxAttachFFT :
    TM2Spec goldbachBoxRawInstEnc goldbachBoxRawInEnc (fun p => (p, fftTable (2 * p.1.1.2))) :=
  TM2Spec.pair (TM2Spec.id goldbachBoxRawInstEnc) (TM2Spec.comp ptmGoldbachBoxGet2M.spec tmBuildFFTTable)
attribute [irreducible] tmGoldbachBoxAttachFFT

private lemma eGoldbachBoxInst_eq_raw {M₀ : ℕ} (a : GoldbachBoxInstance M₀) :
    eGoldbachBoxInst a = goldbachBoxRawInstEnc (goldbachBoxToRawInst a) := rfl

private lemma goldbachBoxCircuit_out_eq {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : GoldbachBoxInstance M₀) :
    pairBitEnc rawCircuitEnc BTNEngine.natListBitEnc
        (rawGoldbachBoxCircuit (goldbachBoxToRawInst a, fftTable (2 * (goldbachBoxToRawInst a).1.1.2))) =
      pairBitEnc circuitDescEnc BTNEngine.natListBitEnc
        (goldbachBoxCircuitDesc a, goldbachBoxDesignatedWires a) := by
  have heq := rawGoldbachBoxCircuit_eq hM₀ a
  have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
  unfold pairBitEnc circuitDescEnc; dsimp only [goldbachBoxToRawInst] at h1 h2 ⊢; rw [h1, h2]

/-- Constructive `[irreducible]` `FinTM2` circuit builder for `goldbachBoxCircuitDesc`, emitting
`(goldbachBoxCircuitDesc a, goldbachBoxDesignatedWires a)` ready for `BTNEngine.matrixChain_driver_tm2`. -/
noncomputable def tmBuildGoldbachBoxCircuit {M₀ : ℕ} (hM₀ : 16 ≤ M₀) :
    TM2Spec (eGoldbachBoxInst (M₀ := M₀)) (pairBitEnc circuitDescEnc BTNEngine.natListBitEnc)
      (fun a => (goldbachBoxCircuitDesc a, goldbachBoxDesignatedWires a)) :=
  tmReencOut
    (TM2Spec.comp (tmComap tmGoldbachBoxAttachFFT goldbachBoxToRawInst eGoldbachBoxInst_eq_raw)
      ptmGoldbachBoxCircuitRaw.spec)
    (fun a => (goldbachBoxCircuitDesc a, goldbachBoxDesignatedWires a))
    (goldbachBoxCircuit_out_eq hM₀)
attribute [irreducible] tmBuildGoldbachBoxCircuit

private lemma comp_tmComap_ts {α β γ δ : Type} {eα : α → List Bool} {eβ : β → List Bool}
    {eγ : γ → List Bool} {eδ : δ → List Bool} {f : β → γ} {g : γ → δ}
    (M₁ : TM2Spec eβ eγ f) (M₂ : TM2Spec eγ eδ g)
    (ι : α → β) (hι : ∀ a, eα a = eβ (ι a)) (a : α) :
    (TM2Spec.comp (tmComap M₁ ι hι) M₂).timeOf a = (TM2Spec.comp M₁ M₂).timeOf (ι a) ∧
    (TM2Spec.comp (tmComap M₁ ι hι) M₂).spaceOf a = (TM2Spec.comp M₁ M₂).spaceOf (ι a) := by
  refine ⟨?_, ?_⟩
  · simp only [tm2Spec_comp_timeOf, tmComap_timeOf, hι]
  · simp only [TM2Spec.comp, TM2Spec.of_stackProg, tmComap_spaceOf, hι]

lemma tmBuildGoldbachBoxCircuit_poly (hL : Model.UnconditionalLinnik5) {M₀ : ℕ} (hM₀ : 16 ≤ M₀) :
    ∃ (C_b d_b : ℕ), ∀ a : GoldbachBoxInstance M₀,
      (tmBuildGoldbachBoxCircuit (M₀ := M₀) hM₀).timeOf a ≤ C_b * (2 * a.M') ^ d_b ∧
      (tmBuildGoldbachBoxCircuit (M₀ := M₀) hM₀).spaceOf a ≤ C_b * (2 * a.M') ^ d_b := by
  obtain ⟨C, d, hB⟩ := attachFFT_comp_poly hL ptmGoldbachBoxGet2M ptmGoldbachBoxCircuitRaw
    (goldbachBoxToRawInst (M₀ := M₀)) (fun a => 2 * a.M')
    (fun a => by have := le_trans hM₀ a.hM'; omega)
    60 (fun a => by rw [← eGoldbachBoxInst_eq_raw]; have hb := (eGoldbachBoxInst_len_bounds hM₀ a).2; omega)
    1 (fun a => by dsimp only [goldbachBoxToRawInst]; omega)
  refine ⟨C, d, fun a => ?_⟩
  have h := hB a
  unfold tmBuildGoldbachBoxCircuit
  rw [tmReencOut_timeOf, tmReencOut_spaceOf]
  have hc := comp_tmComap_ts tmGoldbachBoxAttachFFT ptmGoldbachBoxCircuitRaw.spec
    goldbachBoxToRawInst eGoldbachBoxInst_eq_raw a
  rw [hc.1, hc.2]; unfold tmGoldbachBoxAttachFFT; exact h

/-- Unified Goldbach `r = 2` dyadic-box base circuit summary theorem (Paper Lemma 12(c), `I ≠ ∅`),
exporting every hypothesis required by `BTNEngine.matrixChain_driver_tm2` in Stage B2. -/
theorem goldbachBoxCircuit_summary (hL : Model.UnconditionalLinnik5) :
    ∃ (M₀ C_edge C_b d_b : ℕ) (hM₀ : 16 ≤ M₀), 1024 ≤ M₀ ∧ 1 ≤ C_edge ∧
      ∀ a : GoldbachBoxInstance M₀,
        (goldbachBoxCircuitDesc a).IsIndicator ∧
        (goldbachBoxCircuitDesc a).AllWiresUsed ∧
        (goldbachBoxCircuitDesc a).edgeCount ≤ C_edge * (2 * a.M') ∧
        (goldbachBoxCircuitDesc a).normalizeFanout.edgeCount ≤ 3 * C_edge * (2 * a.M') ∧
        (goldbachBoxCircuitDesc a).maxGateArity ≤ ⌈(((2 * a.M' : ℕ) : ℝ) ^ (9 / 10 : ℝ))⌉₊ ∧
        (goldbachBoxCircuitDesc a).normalizeFanout.toConcreteBTN.maxDegree ≤
          ⌈(((2 * a.M' : ℕ) : ℝ) ^ (9 / 10 : ℝ))⌉₊ ∧
        (goldbachBoxCircuitDesc a).nWires + (goldbachBoxCircuitDesc a).gates.length ≤
          2 * C_edge * (2 * a.M') ∧
        (baseSupport (goldbachBoxCircuitDesc a)).card = (goldbachBoxWitnesses a).card ∧
        (baseSupport (goldbachBoxCircuitDesc a)).card ≤ 2 ^ ((2 * goldbachActiveCount a + 1) * a.M') ∧
        (baseSupport (goldbachBoxCircuitDesc a)).card ≤ 2 ^ (5 * a.M') ∧
        (baseSupport (goldbachBoxCircuitDesc a)).card ≤ 2 ^ (6 * a.M') ∧
        (goldbachBoxCircuitDesc a).evalWireSum.val = (goldbachBoxWitnesses a).card ∧
        (1 ≤ (goldbachBoxDesignatedWires a).length ∧
          (goldbachBoxDesignatedWires a).length ≤ 8 * a.M' ∧
          ∀ w ∈ goldbachBoxDesignatedWires a, w < (goldbachBoxCircuitDesc a).nWires) ∧
        (tmBuildGoldbachBoxCircuit hM₀).timeOf a ≤ C_b * (2 * a.M') ^ d_b ∧
        (tmBuildGoldbachBoxCircuit hM₀).spaceOf a ≤ C_b * (2 * a.M') ^ d_b := by
  obtain ⟨M₀, C_edge, hM₀_1024, hCe, hBnd⟩ := goldbachBoxCircuitDesc_bounds hL
  have hM₀ : 16 ≤ M₀ := by omega
  obtain ⟨C_b, d_b, hPoly⟩ := tmBuildGoldbachBoxCircuit_poly hL hM₀
  refine ⟨M₀, C_edge, C_b, d_b, hM₀, hM₀_1024, hCe, fun a => ?_⟩
  have hb := hBnd a
  have hbij := goldbachBox_bijection_and_support_card hL hM₀ a
  have hdes := goldbachBoxDesignatedWires_bounds (by omega) a
  have hp := hPoly a
  exact ⟨goldbachBoxCircuitDesc_isIndicator hL hM₀ a, goldbachBoxCircuitDesc_allWiresUsed hM₀ a,
    hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1,
    hbij.1, hbij.2.1, hbij.2.2.1, hbij.2.2.2.1, hbij.2.2.2.2, hdes.2, hp.1, hp.2⟩

end PrimeDirichletTM2.TM2.AffineCounting
