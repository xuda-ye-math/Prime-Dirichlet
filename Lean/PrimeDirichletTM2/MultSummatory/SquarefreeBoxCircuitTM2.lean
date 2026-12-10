import PrimeDirichletTM2.MultSummatory.SquarefreeBoxSpec
import PrimeDirichletTM2.MultSummatory.DivisorTotientTM2
import PrimeDirichletTM2.SubexpLeastPrime.SigmaBoxCircuitTM2

/-!
# Squarefree Dyadic-Box `FinTM2` Circuit Builder (`SquarefreeBoxCircuitTM2`)

Completes the constructive polynomial-time, polynomial-space `FinTM2` circuit builder for
`squarefreeBoxCircuitDesc` (`SquarefreeBoxSpec`), ready for Stage B3 phase-only
`QuadratureMachine` + `matrixChain_driver_tm2`:

1. Two-stage raw mirror (`rawSquarefreeBoxStage1`, `rawSquarefreeBoxCircuit`) and irreducible
   `PTM2` builders (`ptmSquarefreeBoxStage1`, `ptmSquarefreeBoxCircuitRaw`) emitting
   `(squarefreeBoxCircuitDesc a, squarefreeBoxDesignatedWires a)`.
2. `tmBuildSquarefreeBoxCircuit` (`attribute [irreducible]`): calls `tmFindFFTPrime` once on
   `a.M'` and runs `ptmSquarefreeBoxCircuitRaw`, with polynomial time & space certificate
   `tmBuildSquarefreeBoxCircuit_poly` under `Model.UnconditionalLinnik5`.
3. `squarefreeBoxCircuit_summary`: unified Remark 1 squarefree dyadic-box theorem combining
   `IsIndicator`, `AllWiresUsed`, edge/degree/vertex bounds, exact witness bijection, support
   cardinality `|D| ≤ 2^(3 * M')`, exact contraction, and polynomial-time/space `FinTM2`
   construction.
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines
open PrimeDirichletTM2.TM2.BTNEngine PrimeDirichletTM2.TM2.SubexpLeastPrime
open PrimeDirichletTM2.BTNMath PrimeDirichletTM2.BTNMath.CircuitState

namespace PrimeDirichletTM2.TM2.MultSummatory

set_option Elab.async false

/-! ## Section 1: Raw Mirror & `PTM2` Builders for `squarefreeBoxCircuitDesc` -/

private abbrev sfRawInst := ((ℕ × ℕ) × ℕ) × List Bool
private abbrev sfRawInstEnc : sfRawInst → List Bool :=
  pairBitEnc (pairBitEnc nat2Enc natEnc) boolListBitEnc
private abbrev sfRawIn := sfRawInst × (ℕ × (ℕ × ℕ))
private abbrev sfRawInEnc : sfRawIn → List Bool := pairBitEnc sfRawInstEnc fftTripleEnc
private abbrev sfNat4BitEnc : (ℕ × ℕ) × (ℕ × ℕ) → List Bool := pairBitEnc nat2Enc nat2Enc

private def sfToRawInst {M₀ : ℕ} (a : SquarefreeBoxInstance M₀) : sfRawInst :=
  (((a.N, a.M'), a.ℓ_d), List.replicate a.M' false)

private lemma sf_rangeFrom_two_eq (M' : ℕ) :
    rangeFrom 0 M' ++ rangeFrom M' M' = List.range (2 * M') := by
  apply List.ext_getElem
  · simp [rangeFrom]; omega
  · intro i _ hi2
    have hi : i < 2 * M' := by simpa using hi2
    by_cases hlt : i < M'
    · rw [List.getElem_append_left (by simp [rangeFrom]; omega)]; simp [rangeFrom]
    · rw [List.getElem_append_right (by simp [rangeFrom]; omega)]
      simp only [rangeFrom, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
      omega

private def rawSquarefreeBoxStage1 (q : sfRawIn) : RawState :=
  let N := q.1.1.1.1; let ℓ_d := q.1.1.2; let wBus := q.1.2; let M' := wBus.length; let fft := q.2
  let dBus := rangeFrom 0 M'; let mBus := rangeFrom (2 * M') M'
  let s0 : RawState := (5 * M', [])
  let s1 := rawRange s0 dBus 2 N
  let s2 := rawRange s1 dBus (twoPowCapped ℓ_d wBus) (twoPowCapped (ℓ_d + 1) wBus - 1)
  let s3 := rawRange s2 mBus 1 N
  let d2Bus := rangeFrom s3.1 M'
  let s4n := s3.1 + M'
  let zeroPad := rangeFrom s4n M'
  let s5 : RawState := (s4n + M', s3.2)
  let s6 := rawClampConst s5 zeroPad 0
  let s7 := fftMulFn ((s6, (dBus, (dBus, d2Bus ++ zeroPad))), fft)
  let s8 := rawRange s7 d2Bus 1 N
  let pBus := rangeFrom s8.1 (2 * M')
  let s9 : RawState := (s8.1 + 2 * M', s8.2)
  let s10 := fftMulFn ((s9, (d2Bus, (mBus, pBus))), fft)
  rawRange s10 pBus 1 N

private def rawSquarefreeBoxCircuit (q : sfRawIn) : RawCircuit × List ℕ :=
  let N := q.1.1.1.1; let wBus := q.1.2; let M' := wBus.length; let fft := q.2
  let dBus := rangeFrom 0 M'; let hBus := rangeFrom M' M'
  let uBus := rangeFrom (3 * M') M'; let vBus := rangeFrom (4 * M') M'
  let s11 := rawSquarefreeBoxStage1 q
  let s12 := rawBezoutStage (((s11, (N, wBus)), ((dBus, hBus), (uBus, vBus))), fft)
  (((3 * M' + 1, s12.1), s12.2), dBus ++ hBus)

private lemma rawSquarefreeBoxStage1_eq {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : SquarefreeBoxInstance M₀) :
    let hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
    let F := leastFFTPrimeData hM16
    rawSquarefreeBoxStage1 (sfToRawInst a, (F.p, (F.ρ.val, F.D_inv.val))) =
      stateToRaw (squarefreeBoxStage1 a) := by
  have hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
  dsimp only
  unfold rawSquarefreeBoxStage1 squarefreeBoxStage1; dsimp only [sfToRawInst]
  rw [List.length_replicate]
  set M' := a.M'; set s0 := initBusState 5 M'
  have hbd : rangeFrom 0 M' = busAt M' 0 := by simp [busAt, rangeFrom]
  have hbm : rangeFrom (2 * M') M' = busAt M' 2 := rfl
  have hs0r : ((5 * M', []) : RawState) = stateToRaw s0 := rfl
  have htp1 : twoPowCapped a.ℓ_d (List.replicate M' false) = 2 ^ a.ℓ_d := by
    unfold twoPowCapped; simp [show a.ℓ_d ≤ M' by have := a.hℓd_hi; omega]
  have htp2 : twoPowCapped (a.ℓ_d + 1) (List.replicate M' false) = 2 ^ (a.ℓ_d + 1) := by
    unfold twoPowCapped; simp [show a.ℓ_d + 1 ≤ M' by have := a.hℓd_hi; omega]
  rw [hbd, hbm, hs0r, htp1, htp2]
  have hd0 : ∀ w ∈ busAt M' 0, w < s0.nWires := busAt_bounds (by decide)
  have hm0 : ∀ w ∈ busAt M' 2, w < s0.nWires := busAt_bounds (by decide)
  rw [rawRange_eq s0 (busAt M' 0) hd0 2 a.N]
  set s1 := rangeGadget s0 (busAt M' 0) hd0 2 a.N
  have hs01 : s0.nWires ≤ s1.nWires := (rangeGadget_spec s0 _ hd0 2 a.N).1.1
  have hd1 : ∀ w ∈ busAt M' 0, w < s1.nWires := fun w hw => lt_of_lt_of_le (hd0 w hw) hs01
  rw [rawRange_eq s1 (busAt M' 0) hd1 (2 ^ a.ℓ_d) (2 ^ (a.ℓ_d + 1) - 1)]
  set s2 := rangeGadget s1 (busAt M' 0) hd1 (2 ^ a.ℓ_d) (2 ^ (a.ℓ_d + 1) - 1)
  have hs02 : s0.nWires ≤ s2.nWires := le_trans hs01 (rangeGadget_spec s1 _ hd1 _ _).1.1
  have hm2 : ∀ w ∈ busAt M' 2, w < s2.nWires := fun w hw => lt_of_lt_of_le (hm0 w hw) hs02
  rw [rawRange_eq s2 (busAt M' 2) hm2 1 a.N]
  set s3 := rangeGadget s2 (busAt M' 2) hm2 1 a.N
  have hs03 : s0.nWires ≤ s3.nWires := le_trans hs02 (rangeGadget_spec s2 _ hm2 1 a.N).1.1
  set d2Bus := (s3.allocBus M').1; set s4 := (s3.allocBus M').2
  set zeroPad := (s4.allocBus M').1; set s5 := (s4.allocBus M').2
  have hd2_eq : rangeFrom (stateToRaw s3).1 M' = d2Bus := rfl
  have hz_eq : rangeFrom ((stateToRaw s3).1 + M') M' = zeroPad := rfl
  have hs5r : (((stateToRaw s3).1 + M' + M', (stateToRaw s3).2) : RawState) = stateToRaw s5 := rfl
  rw [hd2_eq, hz_eq, hs5r]
  have hd2_5 : ∀ w ∈ d2Bus, w < s5.nWires := fun w hw =>
    lt_of_lt_of_le (allocBus_bounds M' s3 w hw).2 (Nat.le_add_right _ _)
  have hz5 : ∀ w ∈ zeroPad, w < s5.nWires := fun w hw => (allocBus_bounds M' s4 w hw).2
  rw [rawClampConst_eq s5 zeroPad hz5 0]
  set s6 := clampConstGadget s5 zeroPad hz5 0
  have hs56 : s5.nWires ≤ s6.nWires := (clampConstGadget_spec s5 zeroPad hz5 0).1.1
  have hs06 : s0.nWires ≤ s6.nWires :=
    le_trans hs03 (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) hs56))
  have hm1 := fftMulFn_eq_mulGadget s6 (busAt M' 0) (busAt M' 0) (d2Bus ++ zeroPad)
    (by rw [busAt_length]; exact hM16) (by simp [busAt_length])
    (by simp [d2Bus, zeroPad, busAt_length, allocBus_length]; omega)
    (fun w hw => lt_of_lt_of_le (hd0 w hw) hs06)
    (fun w hw => lt_of_lt_of_le (hd0 w hw) hs06)
    (fun w hw => by
      rcases List.mem_append.mp hw with h | h
      · exact lt_of_lt_of_le (hd2_5 w h) hs56
      · exact lt_of_lt_of_le (hz5 w h) hs56)
  dsimp only at hm1
  rw [fftTriple_congr (busAt_length M' 0) _ hM16] at hm1
  rw [hm1]
  set s7 := mulGadget s6 (busAt M' 0) (busAt M' 0) (d2Bus ++ zeroPad) _ _ _ _ _
  have hs67 : s6.nWires ≤ s7.nWires := mulGadget_nWires_le s6 _ _ _ _ _ _ _ _
  have hd2_7 : ∀ w ∈ d2Bus, w < s7.nWires := fun w hw => lt_of_lt_of_le (hd2_5 w hw) (le_trans hs56 hs67)
  rw [rawRange_eq s7 d2Bus hd2_7 1 a.N]
  set s8 := rangeGadget s7 d2Bus hd2_7 1 a.N
  have hs78 : s7.nWires ≤ s8.nWires := (rangeGadget_spec s7 d2Bus hd2_7 1 a.N).1.1
  set pBus := (s8.allocBus (2 * M')).1; set s9 := (s8.allocBus (2 * M')).2
  have hp_eq : rangeFrom (stateToRaw s8).1 (2 * M') = pBus := rfl
  have hs9r : (((stateToRaw s8).1 + 2 * M', (stateToRaw s8).2) : RawState) = stateToRaw s9 := rfl
  rw [hp_eq, hs9r]
  have hs59 : s5.nWires ≤ s9.nWires := le_trans hs56 (le_trans hs67 (le_trans hs78 (Nat.le_add_right _ _)))
  have hs09 : s0.nWires ≤ s9.nWires := le_trans hs06 (le_trans hs67 (le_trans hs78 (Nat.le_add_right _ _)))
  have hp9 : ∀ w ∈ pBus, w < s9.nWires := fun w hw => (allocBus_bounds (2 * M') s8 w hw).2
  have hm2 := fftMulFn_eq_mulGadget s9 d2Bus (busAt M' 2) pBus
    (by rw [allocBus_length]; exact hM16) (by simp [d2Bus, busAt_length, allocBus_length])
    (by simp [d2Bus, pBus, allocBus_length])
    (fun w hw => lt_of_lt_of_le (hd2_5 w hw) hs59) (fun w hw => lt_of_lt_of_le (hm0 w hw) hs09) hp9
  dsimp only at hm2
  rw [fftTriple_congr (allocBus_length M' s3) _ hM16] at hm2
  rw [hm2]
  set s10 := mulGadget s9 d2Bus (busAt M' 2) pBus _ _ _ _ _
  have hs910 : s9.nWires ≤ s10.nWires := mulGadget_nWires_le s9 d2Bus _ pBus _ _ _ _ _
  exact rawRange_eq s10 pBus (fun w hw => lt_of_lt_of_le (hp9 w hw) hs910) 1 a.N

private lemma rawSquarefreeBoxCircuit_eq {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : SquarefreeBoxInstance M₀) :
    let hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
    let F := leastFFTPrimeData hM16
    rawSquarefreeBoxCircuit (sfToRawInst a, (F.p, (F.ρ.val, F.D_inv.val))) =
      (circuitDescToRaw (squarefreeBoxCircuitDesc a), squarefreeBoxDesignatedWires a) := by
  have hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
  dsimp only
  unfold rawSquarefreeBoxCircuit squarefreeBoxCircuitDesc squarefreeBoxCircuitState squarefreeBoxDesignatedWires
  dsimp only [sfToRawInst]
  rw [stateToRaw_toCircuitDesc, List.length_replicate, sf_rangeFrom_two_eq a.M']
  congr 1
  have hs11 := rawSquarefreeBoxStage1_eq hM₀ a
  dsimp only [sfToRawInst] at hs11
  rw [hs11]
  have hbd : rangeFrom 0 a.M' = busAt a.M' 0 := by simp [busAt, rangeFrom]
  have hbh : rangeFrom a.M' a.M' = busAt a.M' 1 := by simp [busAt, rangeFrom]
  have hbu : rangeFrom (3 * a.M') a.M' = busAt a.M' 3 := rfl
  have hbv : rangeFrom (4 * a.M') a.M' = busAt a.M' 4 := rfl
  rw [hbd, hbh, hbu, hbv]
  rw [rawBezoutStage_eq (squarefreeBoxStage1 a) a.M' a.N hM16
    (busAt a.M' 0) (busAt a.M' 1) (busAt a.M' 3) (busAt a.M' 4)
    (busAt_length a.M' 0) (busAt_length a.M' 1) (busAt_length a.M' 3) (busAt_length a.M' 4)
    (fun w hw => lt_of_lt_of_le (busAt_bounds (by decide) w hw) (squarefreeBoxStage1_nWires_le a))
    (fun w hw => lt_of_lt_of_le (busAt_bounds (by decide) w hw) (squarefreeBoxStage1_nWires_le a))
    (fun w hw => lt_of_lt_of_le (busAt_bounds (by decide) w hw) (squarefreeBoxStage1_nWires_le a))
    (fun w hw => lt_of_lt_of_le (busAt_bounds (by decide) w hw) (squarefreeBoxStage1_nWires_le a))]

private noncomputable def ptmSquarefreeBoxStage1 :
    PTM2 sfRawInEnc rawStateEnc rawSquarefreeBoxStage1 := by
  let hdrE := pairBitEnc nat2Enc natEnc
  let mInst := PTM2.fst sfRawInstEnc fftTripleEnc
  let mFft := PTM2.snd sfRawInstEnc fftTripleEnc
  let mHdr := mInst.comp (PTM2.fst hdrE boolListBitEnc)
  let mWBus := mInst.comp (PTM2.snd hdrE boolListBitEnc)
  let mN := (mHdr.comp (PTM2.fst nat2Enc natEnc)).comp (PTM2.fst natEnc natEnc)
  let mLd := mHdr.comp (PTM2.snd nat2Enc natEnc)
  let mM := mWBus.comp (PTM2.listLength boolBitEnc false)
  let m2M := mM.comp PTM2.natShiftL1
  let m4M := m2M.comp PTM2.natShiftL1
  let m5M := (m4M.pair mM).comp PTM2.natAdd
  let mWBus2 := (mWBus.pair mWBus).comp (PTM2.listAppend boolBitEnc false)
  let mDBus := ((PTM2.const sfRawInEnc natEnc 0).pair mWBus).comp ptmRangeFromBool
  let mMBus := (m2M.pair mWBus).comp ptmRangeFromBool
  let mS0 := m5M.pair (PTM2.listNil sfRawInEnc rawGateEnc)
  let mS1 := (mS0.pair (mDBus.pair ((PTM2.const sfRawInEnc natEnc 2).pair mN))).comp ptmRange
  let mLoD := (mLd.pair mWBus).comp ptmTwoPowCapped
  let mHiD := (((mLd.comp (PTM2.addConst 1)).pair mWBus).comp ptmTwoPowCapped).comp (PTM2.subConst 1)
  let mS2 := (mS1.pair (mDBus.pair (mLoD.pair mHiD))).comp ptmRange
  let mS3 := (mS2.pair (mMBus.pair ((PTM2.const sfRawInEnc natEnc 1).pair mN))).comp ptmRange
  let mNW3 := mS3.comp (PTM2.fst natEnc rawGateListEnc)
  let mGs3 := mS3.comp (PTM2.snd natEnc rawGateListEnc)
  let mD2Bus := (mNW3.pair mWBus).comp ptmRangeFromBool
  let mNW4 := (mNW3.pair mM).comp PTM2.natAdd
  let mZeroPad := (mNW4.pair mWBus).comp ptmRangeFromBool
  let mNW5 := (mNW4.pair mM).comp PTM2.natAdd
  let mS5 := mNW5.pair mGs3
  let mS6 := (mS5.pair (mZeroPad.pair (PTM2.const sfRawInEnc natEnc 0))).comp ptmClampConst
  let mD2Z := (mD2Bus.pair mZeroPad).comp (PTM2.listAppend natEnc 0)
  let mS7 := ((mS6.pair (mDBus.pair (mDBus.pair mD2Z))).pair mFft).comp ptmFftMul
  let mS8 := (mS7.pair (mD2Bus.pair ((PTM2.const sfRawInEnc natEnc 1).pair mN))).comp ptmRange
  let mNW8 := mS8.comp (PTM2.fst natEnc rawGateListEnc)
  let mGs8 := mS8.comp (PTM2.snd natEnc rawGateListEnc)
  let mPBus := (mNW8.pair mWBus2).comp ptmRangeFromBool
  let mS9 := ((mNW8.pair m2M).comp PTM2.natAdd).pair mGs8
  let mS10 := ((mS9.pair (mD2Bus.pair (mMBus.pair mPBus))).pair mFft).comp ptmFftMul
  let mS11 := (mS10.pair (mPBus.pair ((PTM2.const sfRawInEnc natEnc 1).pair mN))).comp ptmRange
  exact mS11.weaken (fun q => by
    unfold rawSquarefreeBoxStage1; dsimp only
    have h5 : 5 * q.1.2.length = 2 * (2 * q.1.2.length) + q.1.2.length := by ring
    have hlen2 : (q.1.2 ++ q.1.2).length = 2 * q.1.2.length := by rw [List.length_append]; ring
    simp only [rangeFrom, h5, hlen2])
attribute [irreducible] ptmSquarefreeBoxStage1

private noncomputable def ptmSquarefreeBoxCircuitRaw :
    PTM2 sfRawInEnc (pairBitEnc rawCircuitEnc BTNEngine.natListBitEnc) rawSquarefreeBoxCircuit := by
  let hdrE := pairBitEnc nat2Enc natEnc
  let mInst := PTM2.fst sfRawInstEnc fftTripleEnc
  let mFft := PTM2.snd sfRawInstEnc fftTripleEnc
  let mHdr := mInst.comp (PTM2.fst hdrE boolListBitEnc)
  let mWBus := mInst.comp (PTM2.snd hdrE boolListBitEnc)
  let mN := (mHdr.comp (PTM2.fst nat2Enc natEnc)).comp (PTM2.fst natEnc natEnc)
  let mM := mWBus.comp (PTM2.listLength boolBitEnc false)
  let m2M := mM.comp PTM2.natShiftL1
  let m3M := (m2M.pair mM).comp PTM2.natAdd
  let m4M := m2M.comp PTM2.natShiftL1
  let mDBus := ((PTM2.const sfRawInEnc natEnc 0).pair mWBus).comp ptmRangeFromBool
  let mHBus := (mM.pair mWBus).comp ptmRangeFromBool
  let mUBus := (m3M.pair mWBus).comp ptmRangeFromBool
  let mVBus := (m4M.pair mWBus).comp ptmRangeFromBool
  let mS11 := ptmSquarefreeBoxStage1
  let mBezIn := (((mS11.pair (mN.pair mWBus)).pair ((mDBus.pair mHBus).pair (mUBus.pair mVBus))).pair mFft)
  let mS12 := mBezIn.comp ptmBezoutStage
  let mP := m3M.comp (PTM2.addConst 1)
  let mCirc := (mP.pair (mS12.comp (PTM2.fst natEnc rawGateListEnc))).pair
    (mS12.comp (PTM2.snd natEnc rawGateListEnc))
  let mDes := (mDBus.pair mHBus).comp (PTM2.listAppend natEnc 0)
  exact (mCirc.pair mDes).weaken (fun q => by
    unfold rawSquarefreeBoxCircuit; dsimp only
    have h3 : 3 * q.1.2.length = 2 * q.1.2.length + q.1.2.length := by ring
    have h4 : 4 * q.1.2.length = 2 * (2 * q.1.2.length) := by ring
    simp only [rangeFrom, h3, h4])
attribute [irreducible] ptmSquarefreeBoxCircuitRaw

/-! ## Section 2: Full `FinTM2` Builder (`tmBuildSquarefreeBoxCircuit`) & Summary Theorem -/

private noncomputable def ptmSfGetM : PTM2 sfRawInstEnc natEnc (fun p => p.1.1.2) :=
  ((PTM2.fst (pairBitEnc nat2Enc natEnc) boolListBitEnc).comp (PTM2.fst nat2Enc natEnc)).comp
    (PTM2.snd natEnc natEnc)
attribute [irreducible] ptmSfGetM

private noncomputable def ptmSfDropOmega :
    PTM2 sfNat4BitEnc fftTripleEnc (fun t => (t.1.1, (t.1.2, t.2.1))) :=
  ((PTM2.fst nat2Enc nat2Enc).comp (PTM2.fst natEnc natEnc)).pair
    (((PTM2.fst nat2Enc nat2Enc).comp (PTM2.snd natEnc natEnc)).pair
      ((PTM2.snd nat2Enc nat2Enc).comp (PTM2.fst natEnc natEnc)))
attribute [irreducible] ptmSfDropOmega

private noncomputable def tmSfAttachFFT :
    TM2Spec sfRawInstEnc sfRawInEnc
      (fun p => let t := findFFTPrimeTuple p.1.1.2; (p, (t.1.1, (t.1.2, t.2.1)))) :=
  TM2Spec.pair (TM2Spec.id sfRawInstEnc)
    (TM2Spec.comp (TM2Spec.comp ptmSfGetM.spec tmFindFFTPrime) ptmSfDropOmega.spec)
attribute [irreducible] tmSfAttachFFT

/-- Constructive `[irreducible]` `FinTM2` circuit builder for `squarefreeBoxCircuitDesc`, emitting
`(squarefreeBoxCircuitDesc a, squarefreeBoxDesignatedWires a)`. -/
noncomputable def tmBuildSquarefreeBoxCircuit {M₀ : ℕ} (hM₀ : 16 ≤ M₀) :
    TM2Spec (eSquarefreeBoxInst (M₀ := M₀)) (pairBitEnc circuitDescEnc BTNEngine.natListBitEnc)
      (fun a => (squarefreeBoxCircuitDesc a, squarefreeBoxDesignatedWires a)) :=
  tmReencOut
    (TM2Spec.comp (tmComap tmSfAttachFFT sfToRawInst (fun _ => rfl)) ptmSquarefreeBoxCircuitRaw.spec)
    (fun a => (squarefreeBoxCircuitDesc a, squarefreeBoxDesignatedWires a))
    (fun a => by
      have hspec := findFFTPrimeTuple_spec (le_trans hM₀ a.hM')
      have hraw : rawSquarefreeBoxCircuit (let t := findFFTPrimeTuple (sfToRawInst a).1.1.2;
          (sfToRawInst a, (t.1.1, (t.1.2, t.2.1)))) =
          (circuitDescToRaw (squarefreeBoxCircuitDesc a), squarefreeBoxDesignatedWires a) := by
        dsimp only [sfToRawInst]
        rw [hspec.1, hspec.2.1, hspec.2.2.1]
        exact rawSquarefreeBoxCircuit_eq hM₀ a
      rw [hraw]; rfl)
attribute [irreducible] tmBuildSquarefreeBoxCircuit

theorem tmBuildSquarefreeBoxCircuit_poly (hL : Model.UnconditionalLinnik5) {M₀ : ℕ} (hM₀ : 16 ≤ M₀) :
    ∃ C d, ∀ a : SquarefreeBoxInstance M₀,
      (tmBuildSquarefreeBoxCircuit hM₀).timeOf a ≤ C * a.M' ^ d ∧
      (tmBuildSquarefreeBoxCircuit hM₀).spaceOf a ≤ C * a.M' ^ d := by
  obtain ⟨Cg, dg, hGet⟩ := ptmSfGetM.poly
  obtain ⟨Cd, dd, hDrp⟩ := ptmSfDropOmega.poly
  obtain ⟨Cf, df, hFft⟩ := tmFindFFTPrime_poly_time_space hL
  obtain ⟨Cr, dr, hRaw⟩ := ptmSquarefreeBoxCircuitRaw.poly
  let D0 := max (max dg dd) (max df dr) + 1
  let B0 := 200 * (Cf + 100)
  let D := (df + 1) * (D0 + 1) + D0 + 2
  let K0 := 10000 * (Cg + Cd + Cf + Cr + 100)
  refine ⟨K0 * B0 ^ (D0 + 1), D, fun a => ?_⟩
  have hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
  have hM1 : 1 ≤ a.M' := by omega
  have hIn := eSquarefreeBoxInst_len_bounds hM₀ a
  have hFt := hFft a.M' hM16
  set t := findFFTPrimeTuple a.M'
  set B := B0 ^ (D0 + 1) * a.M' ^ D
  have hB0_1 : 1 ≤ B0 := by dsimp only [B0]; omega
  have hMpow : ∀ k, k ≤ D → a.M' ^ k ≤ a.M' ^ D := fun k hk => Nat.pow_le_pow_right hM1 hk
  have hScale : ∀ x k, x ≤ B0 * a.M' ^ (df + 1) → k ≤ D0 → x ^ k ≤ B := fun x k hx hk => by
    have h1 := Nat.pow_le_pow_left hx k; rw [mul_pow, ← pow_mul] at h1
    have h2 : B0 ^ k ≤ B0 ^ (D0 + 1) := Nat.pow_le_pow_right hB0_1 (by omega)
    have h3 : a.M' ^ ((df + 1) * k) ≤ a.M' ^ D :=
      hMpow _ (by have := Nat.mul_le_mul_left (df + 1) (show k ≤ D0 + 1 by omega); dsimp only [D]; omega)
    exact le_trans h1 (Nat.mul_le_mul h2 h3)
  have hM_le_B : a.M' ≤ B := by
    have h1 : a.M' ≤ B0 * a.M' ^ (df + 1) :=
      le_trans (by simpa [pow_one] using Nat.pow_le_pow_right hM1 (show 1 ≤ df + 1 by omega))
        (Nat.le_mul_of_pos_left _ hB0_1)
    simpa [pow_one] using hScale a.M' 1 h1 (by dsimp only [D0]; omega)
  have h1B : 1 ≤ B := le_trans hM1 hM_le_B
  have hIn_le : (eSquarefreeBoxInst a).length + 1 ≤ B0 * a.M' ^ (df + 1) := by
    have h1 : a.M' ≤ a.M' ^ (df + 1) := by simpa [pow_one] using Nat.pow_le_pow_right hM1 (show 1 ≤ df + 1 by omega)
    have h2 : 1 ≤ a.M' ^ (df + 1) := Nat.one_le_pow _ _ hM1
    dsimp only [B0]; nlinarith only [hIn.2, h1, h2]
  have hInB : (eSquarefreeBoxInst a).length ≤ B := by
    have := hScale ((eSquarefreeBoxInst a).length + 1) 1 hIn_le (by dsimp only [D0]; omega)
    rw [pow_one] at this; omega
  have hFftOut : (sfNat4BitEnc t).length ≤ Cf * a.M' ^ df :=
    le_trans (tm2Spec_output_length_le_spaceOf tmFindFFTPrime a.M') hFt.2
  have hFftOut_le : (sfNat4BitEnc t).length + 1 ≤ B0 * a.M' ^ (df + 1) := by
    have h1 : a.M' ^ df ≤ a.M' ^ (df + 1) := Nat.pow_le_pow_right hM1 (by omega)
    have h2 : 1 ≤ a.M' ^ (df + 1) := Nat.one_le_pow _ _ hM1
    have h3 : Cf * a.M' ^ df ≤ Cf * a.M' ^ (df + 1) := Nat.mul_le_mul_left Cf h1
    dsimp only [B0]; nlinarith only [hFftOut, h2, h3]
  have hFftOutB : (sfNat4BitEnc t).length ≤ B := by
    have := hScale ((sfNat4BitEnc t).length + 1) 1 hFftOut_le (by dsimp only [D0]; omega)
    rw [pow_one] at this; omega
  have hDropLen : (fftTripleEnc (t.1.1, (t.1.2, t.2.1))).length ≤ 2 * (sfNat4BitEnc t).length + 10 := by
    simp only [fftTripleEnc, sfNat4BitEnc, nat2Enc, pairBitEnc_length]; omega
  have hRawIn_le : (sfRawInEnc (sfToRawInst a, (t.1.1, (t.1.2, t.2.1)))).length + 1 ≤ B0 * a.M' ^ (df + 1) := by
    have hL : (sfRawInEnc (sfToRawInst a, (t.1.1, (t.1.2, t.2.1)))).length =
        2 * (eSquarefreeBoxInst a).length + 2 + (fftTripleEnc (t.1.1, (t.1.2, t.2.1))).length :=
      pairBitEnc_length sfRawInstEnc fftTripleEnc _
    have h1 : a.M' ≤ a.M' ^ (df + 1) := by simpa [pow_one] using Nat.pow_le_pow_right hM1 (show 1 ≤ df + 1 by omega)
    have h2 : a.M' ^ df ≤ a.M' ^ (df + 1) := Nat.pow_le_pow_right hM1 (by omega)
    have h3 : 1 ≤ a.M' ^ (df + 1) := Nat.one_le_pow _ _ hM1
    have h4 : Cf * a.M' ^ df ≤ Cf * a.M' ^ (df + 1) := Nat.mul_le_mul_left Cf h2
    dsimp only [B0]; nlinarith only [hL, hIn.2, hDropLen, hFftOut, h1, h3, h4]
  have hRawInB : (sfRawInEnc (sfToRawInst a, (t.1.1, (t.1.2, t.2.1)))).length ≤ B := by
    have := hScale ((sfRawInEnc (sfToRawInst a, (t.1.1, (t.1.2, t.2.1)))).length + 1) 1 hRawIn_le (by dsimp only [D0]; omega)
    rw [pow_one] at this; omega
  have hGetTS : ptmSfGetM.spec.timeOf (sfToRawInst a) ≤ Cg * B ∧ ptmSfGetM.spec.spaceOf (sfToRawInst a) ≤ Cg * B := by
    have hc := hGet (sfToRawInst a)
    have hp := hScale ((sfRawInstEnc (sfToRawInst a)).length + 1) dg hIn_le (by dsimp only [D0]; omega)
    exact ⟨le_trans hc.1 (Nat.mul_le_mul_left Cg hp), le_trans hc.2 (Nat.mul_le_mul_left Cg hp)⟩
  have hFtTS : tmFindFFTPrime.timeOf a.M' ≤ Cf * B ∧ tmFindFFTPrime.spaceOf a.M' ≤ Cf * B := by
    have hp : a.M' ^ df ≤ B :=
      le_trans (hMpow df (by dsimp only [D, D0]; omega)) (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hB0_1))
    exact ⟨le_trans hFt.1 (Nat.mul_le_mul_left Cf hp), le_trans hFt.2 (Nat.mul_le_mul_left Cf hp)⟩
  have hDrpTS : ptmSfDropOmega.spec.timeOf t ≤ Cd * B ∧ ptmSfDropOmega.spec.spaceOf t ≤ Cd * B := by
    have hc := hDrp t
    have hp := hScale ((sfNat4BitEnc t).length + 1) dd hFftOut_le (by dsimp only [D0]; omega)
    exact ⟨le_trans hc.1 (Nat.mul_le_mul_left Cd hp), le_trans hc.2 (Nat.mul_le_mul_left Cd hp)⟩
  have hRawTS : ptmSquarefreeBoxCircuitRaw.spec.timeOf (sfToRawInst a, (t.1.1, (t.1.2, t.2.1))) ≤ Cr * B ∧
      ptmSquarefreeBoxCircuitRaw.spec.spaceOf (sfToRawInst a, (t.1.1, (t.1.2, t.2.1))) ≤ Cr * B := by
    have hc := hRaw (sfToRawInst a, (t.1.1, (t.1.2, t.2.1)))
    have hp := hScale ((sfRawInEnc (sfToRawInst a, (t.1.1, (t.1.2, t.2.1)))).length + 1) dr hRawIn_le (by dsimp only [D0]; omega)
    exact ⟨le_trans hc.1 (Nat.mul_le_mul_left Cr hp), le_trans hc.2 (Nat.mul_le_mul_left Cr hp)⟩
  have hRawOutB : (pairBitEnc rawCircuitEnc BTNEngine.natListBitEnc
      (rawSquarefreeBoxCircuit (sfToRawInst a, (t.1.1, (t.1.2, t.2.1))))).length ≤ Cr * B :=
    le_trans (tm2Spec_output_length_le_spaceOf ptmSquarefreeBoxCircuitRaw.spec _) hRawTS.2
  have hM'_L : (natEnc a.M').length ≤ B := le_trans (natEnc_length_le_self a.M') hM_le_B
  have hInstLen : (sfRawInstEnc (sfToRawInst a)).length = (eSquarefreeBoxInst a).length := rfl
  have hK0B : K0 * B0 ^ (D0 + 1) * a.M' ^ D =
      10000 * (Cg * B) + 10000 * (Cd * B) + 10000 * (Cf * B) + 10000 * (Cr * B) + 1000000 * B := by
    dsimp only [K0, B]; ring
  unfold tmBuildSquarefreeBoxCircuit; dsimp only
  rw [tmReencOut_timeOf, tmReencOut_spaceOf, hK0B]
  have hStep1 : (TM2Spec.comp ptmSfGetM.spec tmFindFFTPrime).timeOf (sfToRawInst a) ≤
      4 * (Cg * B) + 4 * (Cf * B) + 200 * B ∧
      (TM2Spec.comp ptmSfGetM.spec tmFindFFTPrime).spaceOf (sfToRawInst a) ≤ Cg * B + Cf * B + 100 * B := by
    have hc := ArithSubroutines.comp_ts ptmSfGetM.spec tmFindFFTPrime (sfToRawInst a) hGetTS hFtTS
    have hftEq : (BTNEngine.nat4Enc (findFFTPrimeTuple (sfToRawInst a).1.1.2)).length = (sfNat4BitEnc t).length := rfl
    have hmEq : (natEnc (sfToRawInst a).1.1.2).length = (natEnc a.M').length := rfl
    rw [hInstLen, hftEq, hmEq] at hc; exact ⟨hc.1.trans (by omega), hc.2.trans (by omega)⟩
  have hStep2 : (TM2Spec.comp (TM2Spec.comp ptmSfGetM.spec tmFindFFTPrime) ptmSfDropOmega.spec).timeOf (sfToRawInst a) ≤
      16 * (Cg * B) + 16 * (Cf * B) + 4 * (Cd * B) + 1000 * B ∧
      (TM2Spec.comp (TM2Spec.comp ptmSfGetM.spec tmFindFFTPrime) ptmSfDropOmega.spec).spaceOf (sfToRawInst a) ≤
      Cg * B + Cf * B + Cd * B + 400 * B := by
    have hc := ArithSubroutines.comp_ts (TM2Spec.comp ptmSfGetM.spec tmFindFFTPrime) ptmSfDropOmega.spec (sfToRawInst a) hStep1 hDrpTS
    rw [hInstLen] at hc
    have hftEq : (sfNat4BitEnc (findFFTPrimeTuple (sfToRawInst a).1.1.2)).length = (sfNat4BitEnc t).length := rfl
    have hdrEq : (fftTripleEnc ((findFFTPrimeTuple (sfToRawInst a).1.1.2).1.1,
        ((findFFTPrimeTuple (sfToRawInst a).1.1.2).1.2, (findFFTPrimeTuple (sfToRawInst a).1.1.2).2.1))).length =
        (fftTripleEnc (t.1.1, (t.1.2, t.2.1))).length := rfl
    rw [hftEq, hdrEq] at hc; exact ⟨hc.1.trans (by omega), hc.2.trans (by omega)⟩
  have hAttach : (tmComap tmSfAttachFFT sfToRawInst (fun _ => rfl)).timeOf a ≤
      64 * (Cg * B) + 64 * (Cf * B) + 16 * (Cd * B) + 5000 * B ∧
      (tmComap tmSfAttachFFT sfToRawInst (fun _ => rfl)).spaceOf a ≤ Cg * B + Cf * B + Cd * B + 1000 * B := by
    rw [tmComap_timeOf, tmComap_spaceOf]; unfold tmSfAttachFFT
    have hc := ArithSubroutines.pair_ts (TM2Spec.id sfRawInstEnc) _ (sfToRawInst a) ⟨le_rfl, le_rfl⟩ hStep2
    have hdrEq : (fftTripleEnc ((findFFTPrimeTuple (sfToRawInst a).1.1.2).1.1,
        ((findFFTPrimeTuple (sfToRawInst a).1.1.2).1.2, (findFFTPrimeTuple (sfToRawInst a).1.1.2).2.1))).length =
        (fftTripleEnc (t.1.1, (t.1.2, t.2.1))).length := rfl
    simp only [tm2Spec_id_timeOf, tm2Spec_id_spaceOf, hInstLen, hdrEq] at hc
    exact ⟨hc.1.trans (by omega), hc.2.trans (by omega)⟩
  have hFinal := ArithSubroutines.comp_ts (tmComap tmSfAttachFFT sfToRawInst (fun _ => rfl))
    ptmSquarefreeBoxCircuitRaw.spec a hAttach hRawTS
  have hRawInEq : (sfRawInEnc (let t' := findFFTPrimeTuple (sfToRawInst a).1.1.2; (sfToRawInst a, (t'.1.1, (t'.1.2, t'.2.1))))).length =
      (sfRawInEnc (sfToRawInst a, (t.1.1, (t.1.2, t.2.1)))).length := rfl
  have hRawOutEq : (pairBitEnc rawCircuitEnc BTNEngine.natListBitEnc
      (rawSquarefreeBoxCircuit (let t' := findFFTPrimeTuple (sfToRawInst a).1.1.2; (sfToRawInst a, (t'.1.1, (t'.1.2, t'.2.1)))))).length =
      (pairBitEnc rawCircuitEnc BTNEngine.natListBitEnc
      (rawSquarefreeBoxCircuit (sfToRawInst a, (t.1.1, (t.1.2, t.2.1))))).length := rfl
  rw [hRawInEq, hRawOutEq] at hFinal
  exact ⟨hFinal.1.trans (by omega), hFinal.2.trans (by omega)⟩

/-- Unified Remark 1 squarefree dyadic-box base circuit summary theorem ready for Stage B3. -/
theorem squarefreeBoxCircuit_summary (hL : Model.UnconditionalLinnik5) :
    ∃ (M₀ C_edge C_b d_b : ℕ) (hM₀ : 16 ≤ M₀), 1 ≤ C_edge ∧
      ∀ a : SquarefreeBoxInstance M₀,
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
        (tmBuildSquarefreeBoxCircuit hM₀).timeOf a ≤ C_b * a.M' ^ d_b ∧
        (tmBuildSquarefreeBoxCircuit hM₀).spaceOf a ≤ C_b * a.M' ^ d_b := by
  obtain ⟨M₀, C_edge, hM₀, hCe, hBnd⟩ := squarefreeBoxCircuitDesc_bounds hL
  obtain ⟨C_b, d_b, hPoly⟩ := tmBuildSquarefreeBoxCircuit_poly hL hM₀
  refine ⟨M₀, C_edge, C_b, d_b, hM₀, hCe, fun a => ?_⟩
  have hb := hBnd a
  have hbij := squarefreeBox_bijection_and_support_card hL hM₀ a
  have hp := hPoly a
  exact ⟨squarefreeBoxCircuitDesc_isIndicator hL a, squarefreeBoxCircuitDesc_allWiresUsed hM₀ a,
    hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1,
    hbij.1, hbij.2.1, hbij.2.2, hp.1, hp.2⟩

end PrimeDirichletTM2.TM2.MultSummatory
