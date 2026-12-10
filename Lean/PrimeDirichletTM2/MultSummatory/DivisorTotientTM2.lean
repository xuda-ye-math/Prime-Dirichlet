import PrimeDirichletTM2.MultSummatory.DivisorTotientCircuits
import PrimeDirichletTM2.BTNEngine.CircuitEvalTM2
import PrimeDirichletTM2.BTNEngine.FFTPrimeMachine
import PrimeDirichletTM2.ArithSubroutines.CombinatorCosts
import PrimeDirichletTM2.AffineCounting.SubexpBoundsTM2
import PrimeDirichletTM2.AffineCounting.Cor4PiAPTM2

/-!
# End-to-End Subexponential `FinTM2` Machines for Divisor Sum & Totient Sum (`DivisorTotientTM2`)

Completes the 3rd and 4th conjuncts of `Model.Remark1_MultSummatory`:
1. Reusable raw mirror & `[irreducible]` `PTM2` builder `rawBezoutStage` / `ptmBezoutStage`
   (also reused by `MertensBoxCircuitTM2` and `SquarefreeBoxCircuitTM2`).
2. Constructive polynomial-time `FinTM2` circuit builders `tmBuildDivisorCircuit` and
   `tmBuildTotientCircuit` (both `attribute [irreducible]`) with polynomial time/space bounds
   under `Model.UnconditionalLinnik5`.
3. `tmNatGe2ToSumInst`: polynomial-time `FinTM2` adapter parsing `encodeNatGe2 x` into
   `eSummatoryInst (natGe2ToSumInst M₀ x)`.
4. `remark1_divisorSum_tm2` & `remark1_totientSum_tm2`: exact 3rd and 4th conjuncts of
   `Model.Remark1_MultSummatory` via `contractCircuitFamilyTM2` + `strictIO_of_tm2Spec_subexp`.
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory PrimeDirichletTM2.QuadratureMath
open PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines PrimeDirichletTM2.TM2.BTNEngine
open PrimeDirichletTM2.TM2.SubexpLeastPrime
open PrimeDirichletTM2.TM2.AffineCounting
open PrimeDirichletTM2.BTNMath PrimeDirichletTM2.BTNMath.CircuitState

namespace PrimeDirichletTM2.TM2.MultSummatory

set_option Elab.async false

/-! ## Section 1: Reusable Raw Bézout Stage Mirror & `PTM2` Builder -/

lemma fftTriple_congr {W₁ W₂ : ℕ} (hEq : W₁ = W₂) (h1 : 16 ≤ W₁) (h2 : 16 ≤ W₂) :
    ((leastFFTPrimeData h1).p, ((leastFFTPrimeData h1).ρ.val, (leastFFTPrimeData h1).D_inv.val)) =
      ((leastFFTPrimeData h2).p, ((leastFFTPrimeData h2).ρ.val, (leastFFTPrimeData h2).D_inv.val)) := by
  subst hEq; rfl

/-- Raw input bundle for `rawBezoutStage`:
`((s, (N, wBus)), ((dBus, hBus), (uBus, vBus)), fft)`. -/
abbrev BezoutRawIn :=
  ((RawState × (ℕ × List Bool)) × ((List ℕ × List ℕ) × (List ℕ × List ℕ))) × (ℕ × (ℕ × ℕ))

abbrev bezoutRawInEnc : BezoutRawIn → List Bool :=
  pairBitEnc
    (pairBitEnc
      (pairBitEnc rawStateEnc (pairBitEnc natEnc boolListBitEnc))
      (pairBitEnc (pairBitEnc natListBitEnc natListBitEnc) (pairBitEnc natListBitEnc natListBitEnc)))
    fftTripleEnc

/-- Raw mirror of `bezoutStage`. -/
def rawBezoutStage (q : BezoutRawIn) : RawState :=
  let s := q.1.1.1; let N := q.1.1.2.1; let wBus := q.1.1.2.2; let M' := wBus.length
  let dBus := q.1.2.1.1; let hBus := q.1.2.1.2
  let uBus := q.1.2.2.1; let vBus := q.1.2.2.2
  let fft := q.2
  let s1 := rawRange s hBus 1 N
  let s2 := rawOrder true s1 hBus dBus
  let s3 := rawRange s2 uBus 1 N
  let s4 := rawOrder true s3 uBus dBus
  let s5 := rawOrder true s4 vBus hBus
  let uhBus := rangeFrom s5.1 (2 * M')
  let s6n := s5.1 + 2 * M'
  let vdBus := rangeFrom s6n (2 * M')
  let s7 : RawState := (s6n + 2 * M', s5.2)
  let s8 := fftMulFn ((s7, (uBus, (hBus, uhBus))), fft)
  let s9 := fftMulFn ((s8, (vBus, (dBus, vdBus))), fft)
  rawAffineShiftPos s9 vdBus uhBus 1

lemma rawBezoutStage_eq (s : CircuitState) (M' N : ℕ) (hM16 : 16 ≤ M')
    (dBus hBus uBus vBus : List ℕ)
    (hdL : dBus.length = M') (hhL : hBus.length = M')
    (huL : uBus.length = M') (hvL : vBus.length = M')
    (hd : ∀ w ∈ dBus, w < s.nWires) (hh : ∀ w ∈ hBus, w < s.nWires)
    (hu : ∀ w ∈ uBus, w < s.nWires) (hv : ∀ w ∈ vBus, w < s.nWires) :
    let F := leastFFTPrimeData hM16
    rawBezoutStage (((stateToRaw s, (N, List.replicate M' false)),
        ((dBus, hBus), (uBus, vBus))), (F.p, (F.ρ.val, F.D_inv.val))) =
      stateToRaw (bezoutStage s M' N dBus hBus uBus vBus hdL hhL huL hvL hd hh hu hv) := by
  dsimp only
  unfold rawBezoutStage bezoutStage; dsimp only
  rw [List.length_replicate]
  rw [rawRange_eq s hBus hh 1 N]
  set s1 := rangeGadget s hBus hh 1 N
  have hs01 : s.nWires ≤ s1.nWires := (rangeGadget_spec s hBus hh 1 N).1.1
  have hh1 : ∀ w ∈ hBus, w < s1.nWires := fun w hw => lt_of_lt_of_le (hh w hw) hs01
  have hd1 : ∀ w ∈ dBus, w < s1.nWires := fun w hw => lt_of_lt_of_le (hd w hw) hs01
  rw [rawOrder_eq true s1 hBus dBus (by rw [hhL, hdL]) hh1 hd1]
  set s2 := ltGadget s1 hBus dBus (by rw [hhL, hdL]) hh1 hd1
  have hs12 : s1.nWires ≤ s2.nWires := (orderGadget_spec true s1 hBus dBus _ hh1 hd1).1.1
  have hu2 : ∀ w ∈ uBus, w < s2.nWires := fun w hw => lt_of_lt_of_le (hu w hw) (le_trans hs01 hs12)
  rw [rawRange_eq s2 uBus hu2 1 N]
  set s3 := rangeGadget s2 uBus hu2 1 N
  have hs23 : s2.nWires ≤ s3.nWires := (rangeGadget_spec s2 uBus hu2 1 N).1.1
  have hu3 : ∀ w ∈ uBus, w < s3.nWires := fun w hw => lt_of_lt_of_le (hu2 w hw) hs23
  have hd3 : ∀ w ∈ dBus, w < s3.nWires := fun w hw => lt_of_lt_of_le (hd1 w hw) (le_trans hs12 hs23)
  rw [rawOrder_eq true s3 uBus dBus (by rw [huL, hdL]) hu3 hd3]
  set s4 := ltGadget s3 uBus dBus (by rw [huL, hdL]) hu3 hd3
  have hs34 : s3.nWires ≤ s4.nWires := (orderGadget_spec true s3 uBus dBus _ hu3 hd3).1.1
  have hv4 : ∀ w ∈ vBus, w < s4.nWires := fun w hw =>
    lt_of_lt_of_le (hv w hw) (le_trans hs01 (le_trans hs12 (le_trans hs23 hs34)))
  have hh4 : ∀ w ∈ hBus, w < s4.nWires := fun w hw =>
    lt_of_lt_of_le (hh1 w hw) (le_trans hs12 (le_trans hs23 hs34))
  rw [rawOrder_eq true s4 vBus hBus (by rw [hvL, hhL]) hv4 hh4]
  set s5 := ltGadget s4 vBus hBus (by rw [hvL, hhL]) hv4 hh4
  have hs05 : s.nWires ≤ s5.nWires :=
    le_trans hs01 (le_trans hs12 (le_trans hs23 (le_trans hs34 (orderGadget_spec true s4 vBus hBus _ hv4 hh4).1.1)))
  set uhBus := (s5.allocBus (2 * M')).1; set s6 := (s5.allocBus (2 * M')).2
  set vdBus := (s6.allocBus (2 * M')).1; set s7 := (s6.allocBus (2 * M')).2
  have huh_eq : rangeFrom (stateToRaw s5).1 (2 * M') = uhBus := rfl
  have hvd_eq : rangeFrom ((stateToRaw s5).1 + 2 * M') (2 * M') = vdBus := rfl
  have hs7r : (((stateToRaw s5).1 + 2 * M' + 2 * M', (stateToRaw s5).2) : RawState) = stateToRaw s7 := rfl
  rw [huh_eq, hvd_eq, hs7r]
  have hs07 : s.nWires ≤ s7.nWires := le_trans hs05 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have huh7 : ∀ w ∈ uhBus, w < s7.nWires := fun w hw =>
    lt_of_lt_of_le (allocBus_bounds (2 * M') s5 w hw).2 (Nat.le_add_right _ _)
  have hvd7 : ∀ w ∈ vdBus, w < s7.nWires := fun w hw => (allocBus_bounds (2 * M') s6 w hw).2
  have hm1 := fftMulFn_eq_mulGadget s7 uBus hBus uhBus (by omega) (by rw [huL, hhL])
    (by rw [huL, allocBus_length])
    (fun w hw => lt_of_lt_of_le (hu w hw) hs07)
    (fun w hw => lt_of_lt_of_le (hh w hw) hs07) huh7
  dsimp only at hm1
  rw [fftTriple_congr huL _ hM16] at hm1
  rw [hm1]
  set s8 := mulGadget s7 uBus hBus uhBus _ _ _ _ _
  have hs78 : s7.nWires ≤ s8.nWires := mulGadget_nWires_le s7 uBus hBus uhBus _ _ _ _ _
  have hm2 := fftMulFn_eq_mulGadget s8 vBus dBus vdBus (by omega) (by rw [hvL, hdL])
    (by rw [hvL, allocBus_length])
    (fun w hw => lt_of_lt_of_le (hv w hw) (le_trans hs07 hs78))
    (fun w hw => lt_of_lt_of_le (hd w hw) (le_trans hs07 hs78))
    (fun w hw => lt_of_lt_of_le (hvd7 w hw) hs78)
  dsimp only at hm2
  rw [fftTriple_congr hvL _ hM16] at hm2
  rw [hm2]
  set s9 := mulGadget s8 vBus dBus vdBus _ _ _ _ _
  have hs89 : s8.nWires ≤ s9.nWires := mulGadget_nWires_le s8 vBus dBus vdBus _ _ _ _ _
  exact rawAffineShiftPos_eq s9 vdBus uhBus (by rw [allocBus_length, allocBus_length])
    (fun w hw => lt_of_lt_of_le (hvd7 w hw) (le_trans hs78 hs89))
    (fun w hw => lt_of_lt_of_le (huh7 w hw) (le_trans hs78 hs89)) 1

/-- Constructive `[irreducible]` `PTM2` builder for `rawBezoutStage`. -/
noncomputable def ptmBezoutStage : PTM2 bezoutRawInEnc rawStateEnc rawBezoutStage := by
  let leftE := pairBitEnc rawStateEnc (pairBitEnc natEnc boolListBitEnc)
  let bus2E := pairBitEnc natListBitEnc natListBitEnc
  let bus4E := pairBitEnc bus2E bus2E
  let mainE := pairBitEnc leftE bus4E
  let mMain := PTM2.fst mainE fftTripleEnc
  let mFft := PTM2.snd mainE fftTripleEnc
  let mLeft := mMain.comp (PTM2.fst leftE bus4E)
  let mBuses := mMain.comp (PTM2.snd leftE bus4E)
  let mS := mLeft.comp (PTM2.fst rawStateEnc (pairBitEnc natEnc boolListBitEnc))
  let mNW_in := mLeft.comp (PTM2.snd rawStateEnc (pairBitEnc natEnc boolListBitEnc))
  let mN := mNW_in.comp (PTM2.fst natEnc boolListBitEnc)
  let mWBus := mNW_in.comp (PTM2.snd natEnc boolListBitEnc)
  let mDH := mBuses.comp (PTM2.fst bus2E bus2E)
  let mUV := mBuses.comp (PTM2.snd bus2E bus2E)
  let mDBus := mDH.comp (PTM2.fst natListBitEnc natListBitEnc)
  let mHBus := mDH.comp (PTM2.snd natListBitEnc natListBitEnc)
  let mUBus := mUV.comp (PTM2.fst natListBitEnc natListBitEnc)
  let mVBus := mUV.comp (PTM2.snd natListBitEnc natListBitEnc)
  let mM := mWBus.comp (PTM2.listLength boolBitEnc false)
  let m2M := mM.comp PTM2.natShiftL1
  let mWBus2 := (mWBus.pair mWBus).comp (PTM2.listAppend boolBitEnc false)
  let mS1 := (mS.pair (mHBus.pair ((PTM2.const bezoutRawInEnc natEnc 1).pair mN))).comp ptmRange
  let mS2 := ((PTM2.const bezoutRawInEnc boolBitEnc true).pair (mS1.pair (mHBus.pair mDBus))).comp ptmOrder
  let mS3 := (mS2.pair (mUBus.pair ((PTM2.const bezoutRawInEnc natEnc 1).pair mN))).comp ptmRange
  let mS4 := ((PTM2.const bezoutRawInEnc boolBitEnc true).pair (mS3.pair (mUBus.pair mDBus))).comp ptmOrder
  let mS5 := ((PTM2.const bezoutRawInEnc boolBitEnc true).pair (mS4.pair (mVBus.pair mHBus))).comp ptmOrder
  let mNW5 := mS5.comp (PTM2.fst natEnc rawGateListEnc)
  let mGs5 := mS5.comp (PTM2.snd natEnc rawGateListEnc)
  let mUhBus := (mNW5.pair mWBus2).comp ptmRangeFromBool
  let mNW6 := (mNW5.pair m2M).comp PTM2.natAdd
  let mVdBus := (mNW6.pair mWBus2).comp ptmRangeFromBool
  let mNW7 := (mNW6.pair m2M).comp PTM2.natAdd
  let mS7 := mNW7.pair mGs5
  let mS8 := ((mS7.pair (mUBus.pair (mHBus.pair mUhBus))).pair mFft).comp ptmFftMul
  let mS9 := ((mS8.pair (mVBus.pair (mDBus.pair mVdBus))).pair mFft).comp ptmFftMul
  let mS10 := (mS9.pair ((mVdBus.pair mUhBus).pair (PTM2.const bezoutRawInEnc natEnc 1))).comp ptmAffineShiftPos
  exact mS10.weaken (fun q => by
    unfold rawBezoutStage; dsimp only
    have hlen2 : (q.1.1.2.2 ++ q.1.1.2.2).length = 2 * q.1.1.2.2.length := by rw [List.length_append]; ring
    simp only [rangeFrom, hlen2])
attribute [irreducible] ptmBezoutStage

/-! ## Section 2: `FinTM2` Circuit Builders for Divisor Sum & Totient Sum -/

private abbrev sumRawInst := (ℕ × ℕ) × List Bool
private abbrev sumRawInstEnc : sumRawInst → List Bool := pairBitEnc nat2Enc boolListBitEnc
private abbrev sumRawIn := sumRawInst × (ℕ × (ℕ × ℕ))
private abbrev sumRawInEnc : sumRawIn → List Bool := pairBitEnc sumRawInstEnc fftTripleEnc
private abbrev nat4BitEnc : (ℕ × ℕ) × (ℕ × ℕ) → List Bool := pairBitEnc nat2Enc nat2Enc

private def sumToRawInst {M₀ : ℕ} (a : SummatoryInstance M₀) : sumRawInst :=
  ((a.N, a.M'), List.replicate a.M' false)

private def rawDivisorCircuit (q : sumRawIn) : RawCircuit :=
  let N := q.1.1.1; let wBus := q.1.2; let M' := wBus.length; let fft := q.2
  let dBus := rangeFrom 0 M'; let mBus := rangeFrom M' M'
  let s0 : RawState := (2 * M', [])
  let s1 := rawRange s0 dBus 1 N
  let s2 := rawRange s1 mBus 1 N
  let pBus := rangeFrom s2.1 (2 * M')
  let s3 : RawState := (s2.1 + 2 * M', s2.2)
  let s4 := fftMulFn ((s3, (dBus, (mBus, pBus))), fft)
  let s5 := rawRange s4 pBus 1 N
  ((2 * M' + 1, s5.1), s5.2)

private lemma rawDivisorCircuit_eq {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : SummatoryInstance M₀) :
    let hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
    let F := leastFFTPrimeData hM16
    rawDivisorCircuit (sumToRawInst a, (F.p, (F.ρ.val, F.D_inv.val))) =
      circuitDescToRaw (divisorCircuitDesc a) := by
  have hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
  dsimp only
  unfold rawDivisorCircuit divisorCircuitDesc divisorCircuitState; dsimp only [sumToRawInst]
  rw [stateToRaw_toCircuitDesc, List.length_replicate]
  set M' := a.M'; set s0 := initBusState 2 M'
  have hbd : rangeFrom 0 M' = busAt M' 0 := by simp [busAt, rangeFrom]
  have hbm : rangeFrom M' M' = busAt M' 1 := by simp [busAt, rangeFrom]
  have hs0r : ((2 * M', []) : RawState) = stateToRaw s0 := rfl
  rw [hbd, hbm, hs0r]
  have hd0 : ∀ w ∈ busAt M' 0, w < s0.nWires := busAt_bounds (by decide)
  have hm0 : ∀ w ∈ busAt M' 1, w < s0.nWires := busAt_bounds (by decide)
  rw [rawRange_eq s0 (busAt M' 0) hd0 1 a.N]
  set s1 := rangeGadget s0 (busAt M' 0) hd0 1 a.N
  have hs01 : s0.nWires ≤ s1.nWires := (rangeGadget_spec s0 _ hd0 1 a.N).1.1
  have hm1 : ∀ w ∈ busAt M' 1, w < s1.nWires := fun w hw => lt_of_lt_of_le (hm0 w hw) hs01
  rw [rawRange_eq s1 (busAt M' 1) hm1 1 a.N]
  set s2 := rangeGadget s1 (busAt M' 1) hm1 1 a.N
  have hs12 : s1.nWires ≤ s2.nWires := (rangeGadget_spec s1 _ hm1 1 a.N).1.1
  set pBus := (s2.allocBus (2 * M')).1; set s3 := (s2.allocBus (2 * M')).2
  have hp_eq : rangeFrom (stateToRaw s2).1 (2 * M') = pBus := rfl
  have hs3r : (((stateToRaw s2).1 + 2 * M', (stateToRaw s2).2) : RawState) = stateToRaw s3 := rfl
  rw [hp_eq, hs3r]
  have hs03 : s0.nWires ≤ s3.nWires := le_trans (le_trans hs01 hs12) (Nat.le_add_right _ _)
  have hp3 : ∀ w ∈ pBus, w < s3.nWires := fun w hw => (allocBus_bounds (2 * M') s2 w hw).2
  have hmul := fftMulFn_eq_mulGadget s3 (busAt M' 0) (busAt M' 1) pBus
    (by rw [busAt_length]; exact hM16) (by simp [busAt_length])
    (by simp [pBus, busAt_length, allocBus_length])
    (fun w hw => lt_of_lt_of_le (hd0 w hw) hs03) (fun w hw => lt_of_lt_of_le (hm0 w hw) hs03) hp3
  dsimp only at hmul
  rw [fftTriple_congr (busAt_length M' 0) _ hM16] at hmul
  rw [hmul]
  set s4 := mulGadget s3 (busAt M' 0) (busAt M' 1) pBus _ _ _ _ _
  have hs34 : s3.nWires ≤ s4.nWires := mulGadget_nWires_le s3 _ _ pBus _ _ _ _ _
  rw [rawRange_eq s4 pBus (fun w hw => lt_of_lt_of_le (hp3 w hw) hs34) 1 a.N]

private noncomputable def ptmDivisorCircuitRaw : PTM2 sumRawInEnc rawCircuitEnc rawDivisorCircuit := by
  let mInst := PTM2.fst sumRawInstEnc fftTripleEnc
  let mFft := PTM2.snd sumRawInstEnc fftTripleEnc
  let mNM := mInst.comp (PTM2.fst nat2Enc boolListBitEnc)
  let mWBus := mInst.comp (PTM2.snd nat2Enc boolListBitEnc)
  let mN := mNM.comp (PTM2.fst natEnc natEnc)
  let mM := mWBus.comp (PTM2.listLength boolBitEnc false)
  let m2M := mM.comp PTM2.natShiftL1
  let mWBus2 := (mWBus.pair mWBus).comp (PTM2.listAppend boolBitEnc false)
  let mDBus := ((PTM2.const sumRawInEnc natEnc 0).pair mWBus).comp ptmRangeFromBool
  let mMBus := (mM.pair mWBus).comp ptmRangeFromBool
  let mS0 := m2M.pair (PTM2.listNil sumRawInEnc rawGateEnc)
  let mS1 := (mS0.pair (mDBus.pair ((PTM2.const sumRawInEnc natEnc 1).pair mN))).comp ptmRange
  let mS2 := (mS1.pair (mMBus.pair ((PTM2.const sumRawInEnc natEnc 1).pair mN))).comp ptmRange
  let mNW2 := mS2.comp (PTM2.fst natEnc rawGateListEnc)
  let mGs2 := mS2.comp (PTM2.snd natEnc rawGateListEnc)
  let mPBus := (mNW2.pair mWBus2).comp ptmRangeFromBool
  let mS3 := ((mNW2.pair m2M).comp PTM2.natAdd).pair mGs2
  let mS4 := ((mS3.pair (mDBus.pair (mMBus.pair mPBus))).pair mFft).comp ptmFftMul
  let mS5 := (mS4.pair (mPBus.pair ((PTM2.const sumRawInEnc natEnc 1).pair mN))).comp ptmRange
  let mP := m2M.comp (PTM2.addConst 1)
  exact ((mP.pair (mS5.comp (PTM2.fst natEnc rawGateListEnc))).pair
    (mS5.comp (PTM2.snd natEnc rawGateListEnc))).weaken (fun q => by
      unfold rawDivisorCircuit; dsimp only
      have hlen2 : (q.1.2 ++ q.1.2).length = 2 * q.1.2.length := by rw [List.length_append]; ring
      simp only [rangeFrom, hlen2])
attribute [irreducible] ptmDivisorCircuitRaw

private def rawTotientCircuit (q : sumRawIn) : RawCircuit :=
  let N := q.1.1.1; let wBus := q.1.2; let M' := wBus.length; let fft := q.2
  let dBus := rangeFrom 0 M'; let hBus := rangeFrom M' M'
  let uBus := rangeFrom (2 * M') M'; let vBus := rangeFrom (3 * M') M'
  let s0 : RawState := (4 * M', [])
  let s1 := rawRange s0 dBus 2 N
  let s2 := rawBezoutStage (((s1, (N, wBus)), ((dBus, hBus), (uBus, vBus))), fft)
  ((2 * M' + 1, s2.1), s2.2)

private lemma rawTotientCircuit_eq {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : SummatoryInstance M₀) :
    let hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
    let F := leastFFTPrimeData hM16
    rawTotientCircuit (sumToRawInst a, (F.p, (F.ρ.val, F.D_inv.val))) =
      circuitDescToRaw (totientCircuitDesc a) := by
  have hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
  dsimp only
  unfold rawTotientCircuit totientCircuitDesc totientCircuitState; dsimp only [sumToRawInst]
  rw [stateToRaw_toCircuitDesc, List.length_replicate]
  set M' := a.M'; set s0 := initBusState 4 M'
  have hbd : rangeFrom 0 M' = busAt M' 0 := by simp [busAt, rangeFrom]
  have hbh : rangeFrom M' M' = busAt M' 1 := by simp [busAt, rangeFrom]
  have hbu : rangeFrom (2 * M') M' = busAt M' 2 := rfl
  have hbv : rangeFrom (3 * M') M' = busAt M' 3 := rfl
  have hs0r : ((4 * M', []) : RawState) = stateToRaw s0 := rfl
  rw [hbd, hbh, hbu, hbv, hs0r]
  have hd0 : ∀ w ∈ busAt M' 0, w < s0.nWires := busAt_bounds (by decide)
  have hh0 : ∀ w ∈ busAt M' 1, w < s0.nWires := busAt_bounds (by decide)
  have hu0 : ∀ w ∈ busAt M' 2, w < s0.nWires := busAt_bounds (by decide)
  have hv0 : ∀ w ∈ busAt M' 3, w < s0.nWires := busAt_bounds (by decide)
  rw [rawRange_eq s0 (busAt M' 0) hd0 2 a.N]
  set s1 := rangeGadget s0 (busAt M' 0) hd0 2 a.N
  have hs01 : s0.nWires ≤ s1.nWires := (rangeGadget_spec s0 _ hd0 2 a.N).1.1
  rw [rawBezoutStage_eq s1 M' a.N hM16 (busAt M' 0) (busAt M' 1) (busAt M' 2) (busAt M' 3)
    (busAt_length M' 0) (busAt_length M' 1) (busAt_length M' 2) (busAt_length M' 3)
    (fun w hw => lt_of_lt_of_le (hd0 w hw) hs01)
    (fun w hw => lt_of_lt_of_le (hh0 w hw) hs01)
    (fun w hw => lt_of_lt_of_le (hu0 w hw) hs01)
    (fun w hw => lt_of_lt_of_le (hv0 w hw) hs01)]

private noncomputable def ptmTotientCircuitRaw : PTM2 sumRawInEnc rawCircuitEnc rawTotientCircuit := by
  let mInst := PTM2.fst sumRawInstEnc fftTripleEnc
  let mFft := PTM2.snd sumRawInstEnc fftTripleEnc
  let mNM := mInst.comp (PTM2.fst nat2Enc boolListBitEnc)
  let mWBus := mInst.comp (PTM2.snd nat2Enc boolListBitEnc)
  let mN := mNM.comp (PTM2.fst natEnc natEnc)
  let mM := mWBus.comp (PTM2.listLength boolBitEnc false)
  let m2M := mM.comp PTM2.natShiftL1
  let m3M := (m2M.pair mM).comp PTM2.natAdd
  let m4M := m2M.comp PTM2.natShiftL1
  let mDBus := ((PTM2.const sumRawInEnc natEnc 0).pair mWBus).comp ptmRangeFromBool
  let mHBus := (mM.pair mWBus).comp ptmRangeFromBool
  let mUBus := (m2M.pair mWBus).comp ptmRangeFromBool
  let mVBus := (m3M.pair mWBus).comp ptmRangeFromBool
  let mS0 := m4M.pair (PTM2.listNil sumRawInEnc rawGateEnc)
  let mS1 := (mS0.pair (mDBus.pair ((PTM2.const sumRawInEnc natEnc 2).pair mN))).comp ptmRange
  let mBezIn := (((mS1.pair (mN.pair mWBus)).pair ((mDBus.pair mHBus).pair (mUBus.pair mVBus))).pair mFft)
  let mS2 := mBezIn.comp ptmBezoutStage
  let mP := m2M.comp (PTM2.addConst 1)
  exact ((mP.pair (mS2.comp (PTM2.fst natEnc rawGateListEnc))).pair
    (mS2.comp (PTM2.snd natEnc rawGateListEnc))).weaken (fun q => by
      unfold rawTotientCircuit; dsimp only
      have h3 : 3 * q.1.2.length = 2 * q.1.2.length + q.1.2.length := by ring
      have h4 : 4 * q.1.2.length = 2 * (2 * q.1.2.length) := by ring
      simp only [rangeFrom, h3, h4])
attribute [irreducible] ptmTotientCircuitRaw

private noncomputable def ptmSumGetM : PTM2 sumRawInstEnc natEnc (fun p => p.1.2) :=
  (PTM2.fst nat2Enc boolListBitEnc).comp (PTM2.snd natEnc natEnc)
attribute [irreducible] ptmSumGetM

private noncomputable def ptmSumDropOmega :
    PTM2 nat4BitEnc fftTripleEnc (fun t => (t.1.1, (t.1.2, t.2.1))) :=
  ((PTM2.fst nat2Enc nat2Enc).comp (PTM2.fst natEnc natEnc)).pair
    (((PTM2.fst nat2Enc nat2Enc).comp (PTM2.snd natEnc natEnc)).pair
      ((PTM2.snd nat2Enc nat2Enc).comp (PTM2.fst natEnc natEnc)))
attribute [irreducible] ptmSumDropOmega

private noncomputable def tmSumAttachFFT :
    TM2Spec sumRawInstEnc sumRawInEnc
      (fun p => let t := findFFTPrimeTuple p.1.2; (p, (t.1.1, (t.1.2, t.2.1)))) :=
  TM2Spec.pair (TM2Spec.id sumRawInstEnc)
    (TM2Spec.comp (TM2Spec.comp ptmSumGetM.spec tmFindFFTPrime) ptmSumDropOmega.spec)
attribute [irreducible] tmSumAttachFFT

/-- Shared polynomial time/space proof for any `PTM2 sumRawInEnc rawCircuitEnc` circuit builder
composed with `tmSumAttachFFT`. -/
private lemma tmBuildSumCircuit_poly_of_raw (hL : Model.UnconditionalLinnik5) {M₀ : ℕ} (hM₀ : 16 ≤ M₀)
    {rawFn : sumRawIn → RawCircuit} (ptmRaw : PTM2 sumRawInEnc rawCircuitEnc rawFn) :
    ∃ C d, ∀ a : SummatoryInstance M₀,
      (TM2Spec.comp (tmComap tmSumAttachFFT sumToRawInst (fun _ => rfl)) ptmRaw.spec).timeOf a ≤ C * a.M' ^ d ∧
      (TM2Spec.comp (tmComap tmSumAttachFFT sumToRawInst (fun _ => rfl)) ptmRaw.spec).spaceOf a ≤ C * a.M' ^ d := by
  obtain ⟨Cg, dg, hGet⟩ := ptmSumGetM.poly
  obtain ⟨Cd, dd, hDrp⟩ := ptmSumDropOmega.poly
  obtain ⟨Cf, df, hFft⟩ := tmFindFFTPrime_poly_time_space hL
  obtain ⟨Cr, dr, hRaw⟩ := ptmRaw.poly
  let D0 := max (max dg dd) (max df dr) + 1
  let B0 := 200 * (Cf + 100)
  let D := (df + 1) * (D0 + 1) + D0 + 2
  let K0 := 10000 * (Cg + Cd + Cf + Cr + 100)
  refine ⟨K0 * B0 ^ (D0 + 1), D, fun a => ?_⟩
  have hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
  have hM1 : 1 ≤ a.M' := by omega
  have hIn := eSummatoryInst_len_bounds hM₀ a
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
  have hIn_le : (eSummatoryInst a).length + 1 ≤ B0 * a.M' ^ (df + 1) := by
    have h1 : a.M' ≤ a.M' ^ (df + 1) := by simpa [pow_one] using Nat.pow_le_pow_right hM1 (show 1 ≤ df + 1 by omega)
    have h2 : 1 ≤ a.M' ^ (df + 1) := Nat.one_le_pow _ _ hM1
    dsimp only [B0]; nlinarith only [hIn.2, h1, h2]
  have hInB : (eSummatoryInst a).length ≤ B := by
    have := hScale ((eSummatoryInst a).length + 1) 1 hIn_le (by dsimp only [D0]; omega)
    rw [pow_one] at this; omega
  have hFftOut : (nat4BitEnc t).length ≤ Cf * a.M' ^ df :=
    le_trans (tm2Spec_output_length_le_spaceOf tmFindFFTPrime a.M') hFt.2
  have hFftOut_le : (nat4BitEnc t).length + 1 ≤ B0 * a.M' ^ (df + 1) := by
    have h1 : a.M' ^ df ≤ a.M' ^ (df + 1) := Nat.pow_le_pow_right hM1 (by omega)
    have h2 : 1 ≤ a.M' ^ (df + 1) := Nat.one_le_pow _ _ hM1
    have h3 : Cf * a.M' ^ df ≤ Cf * a.M' ^ (df + 1) := Nat.mul_le_mul_left Cf h1
    dsimp only [B0]; nlinarith only [hFftOut, h2, h3]
  have hFftOutB : (nat4BitEnc t).length ≤ B := by
    have := hScale ((nat4BitEnc t).length + 1) 1 hFftOut_le (by dsimp only [D0]; omega)
    rw [pow_one] at this; omega
  have hDropLen : (fftTripleEnc (t.1.1, (t.1.2, t.2.1))).length ≤ 2 * (nat4BitEnc t).length + 10 := by
    simp only [fftTripleEnc, nat4BitEnc, nat2Enc, pairBitEnc_length]; omega
  have hRawIn_le : (sumRawInEnc (sumToRawInst a, (t.1.1, (t.1.2, t.2.1)))).length + 1 ≤ B0 * a.M' ^ (df + 1) := by
    have hL : (sumRawInEnc (sumToRawInst a, (t.1.1, (t.1.2, t.2.1)))).length =
        2 * (eSummatoryInst a).length + 2 + (fftTripleEnc (t.1.1, (t.1.2, t.2.1))).length :=
      pairBitEnc_length sumRawInstEnc fftTripleEnc _
    have h1 : a.M' ≤ a.M' ^ (df + 1) := by simpa [pow_one] using Nat.pow_le_pow_right hM1 (show 1 ≤ df + 1 by omega)
    have h2 : a.M' ^ df ≤ a.M' ^ (df + 1) := Nat.pow_le_pow_right hM1 (by omega)
    have h3 : 1 ≤ a.M' ^ (df + 1) := Nat.one_le_pow _ _ hM1
    have h4 : Cf * a.M' ^ df ≤ Cf * a.M' ^ (df + 1) := Nat.mul_le_mul_left Cf h2
    dsimp only [B0]; nlinarith only [hL, hIn.2, hDropLen, hFftOut, h1, h3, h4]
  have hRawInB : (sumRawInEnc (sumToRawInst a, (t.1.1, (t.1.2, t.2.1)))).length ≤ B := by
    have := hScale ((sumRawInEnc (sumToRawInst a, (t.1.1, (t.1.2, t.2.1)))).length + 1) 1 hRawIn_le (by dsimp only [D0]; omega)
    rw [pow_one] at this; omega
  have hGetTS : ptmSumGetM.spec.timeOf (sumToRawInst a) ≤ Cg * B ∧ ptmSumGetM.spec.spaceOf (sumToRawInst a) ≤ Cg * B := by
    have hc := hGet (sumToRawInst a)
    have hp := hScale ((sumRawInstEnc (sumToRawInst a)).length + 1) dg hIn_le (by dsimp only [D0]; omega)
    exact ⟨le_trans hc.1 (Nat.mul_le_mul_left Cg hp), le_trans hc.2 (Nat.mul_le_mul_left Cg hp)⟩
  have hFtTS : tmFindFFTPrime.timeOf a.M' ≤ Cf * B ∧ tmFindFFTPrime.spaceOf a.M' ≤ Cf * B := by
    have hp : a.M' ^ df ≤ B :=
      le_trans (hMpow df (by dsimp only [D, D0]; omega)) (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hB0_1))
    exact ⟨le_trans hFt.1 (Nat.mul_le_mul_left Cf hp), le_trans hFt.2 (Nat.mul_le_mul_left Cf hp)⟩
  have hDrpTS : ptmSumDropOmega.spec.timeOf t ≤ Cd * B ∧ ptmSumDropOmega.spec.spaceOf t ≤ Cd * B := by
    have hc := hDrp t
    have hp := hScale ((nat4BitEnc t).length + 1) dd hFftOut_le (by dsimp only [D0]; omega)
    exact ⟨le_trans hc.1 (Nat.mul_le_mul_left Cd hp), le_trans hc.2 (Nat.mul_le_mul_left Cd hp)⟩
  have hRawTS : ptmRaw.spec.timeOf (sumToRawInst a, (t.1.1, (t.1.2, t.2.1))) ≤ Cr * B ∧
      ptmRaw.spec.spaceOf (sumToRawInst a, (t.1.1, (t.1.2, t.2.1))) ≤ Cr * B := by
    have hc := hRaw (sumToRawInst a, (t.1.1, (t.1.2, t.2.1)))
    have hp := hScale ((sumRawInEnc (sumToRawInst a, (t.1.1, (t.1.2, t.2.1)))).length + 1) dr hRawIn_le (by dsimp only [D0]; omega)
    exact ⟨le_trans hc.1 (Nat.mul_le_mul_left Cr hp), le_trans hc.2 (Nat.mul_le_mul_left Cr hp)⟩
  have hRawOutB : (rawCircuitEnc (rawFn (sumToRawInst a, (t.1.1, (t.1.2, t.2.1))))).length ≤ Cr * B :=
    le_trans (tm2Spec_output_length_le_spaceOf ptmRaw.spec _) hRawTS.2
  have hM'_L : (natEnc a.M').length ≤ B := le_trans (natEnc_length_le_self a.M') hM_le_B
  have hInstLen : (sumRawInstEnc (sumToRawInst a)).length = (eSummatoryInst a).length := rfl
  have hK0B : K0 * B0 ^ (D0 + 1) * a.M' ^ D =
      10000 * (Cg * B) + 10000 * (Cd * B) + 10000 * (Cf * B) + 10000 * (Cr * B) + 1000000 * B := by
    dsimp only [K0, B]; ring
  rw [hK0B]
  have hStep1 : (TM2Spec.comp ptmSumGetM.spec tmFindFFTPrime).timeOf (sumToRawInst a) ≤
      4 * (Cg * B) + 4 * (Cf * B) + 200 * B ∧
      (TM2Spec.comp ptmSumGetM.spec tmFindFFTPrime).spaceOf (sumToRawInst a) ≤ Cg * B + Cf * B + 100 * B := by
    have hc := ArithSubroutines.comp_ts ptmSumGetM.spec tmFindFFTPrime (sumToRawInst a) hGetTS hFtTS
    have hftEq : (BTNEngine.nat4Enc (findFFTPrimeTuple (sumToRawInst a).1.2)).length = (nat4BitEnc t).length := rfl
    have hmEq : (natEnc (sumToRawInst a).1.2).length = (natEnc a.M').length := rfl
    rw [hInstLen, hftEq, hmEq] at hc; exact ⟨hc.1.trans (by omega), hc.2.trans (by omega)⟩
  have hStep2 : (TM2Spec.comp (TM2Spec.comp ptmSumGetM.spec tmFindFFTPrime) ptmSumDropOmega.spec).timeOf (sumToRawInst a) ≤
      16 * (Cg * B) + 16 * (Cf * B) + 4 * (Cd * B) + 1000 * B ∧
      (TM2Spec.comp (TM2Spec.comp ptmSumGetM.spec tmFindFFTPrime) ptmSumDropOmega.spec).spaceOf (sumToRawInst a) ≤
      Cg * B + Cf * B + Cd * B + 400 * B := by
    have hc := ArithSubroutines.comp_ts (TM2Spec.comp ptmSumGetM.spec tmFindFFTPrime) ptmSumDropOmega.spec (sumToRawInst a) hStep1 hDrpTS
    rw [hInstLen] at hc
    have hftEq : (nat4BitEnc (findFFTPrimeTuple (sumToRawInst a).1.2)).length = (nat4BitEnc t).length := rfl
    have hdrEq : (fftTripleEnc ((findFFTPrimeTuple (sumToRawInst a).1.2).1.1,
        ((findFFTPrimeTuple (sumToRawInst a).1.2).1.2, (findFFTPrimeTuple (sumToRawInst a).1.2).2.1))).length =
        (fftTripleEnc (t.1.1, (t.1.2, t.2.1))).length := rfl
    rw [hftEq, hdrEq] at hc; exact ⟨hc.1.trans (by omega), hc.2.trans (by omega)⟩
  have hAttach : (tmComap tmSumAttachFFT sumToRawInst (fun _ => rfl)).timeOf a ≤
      64 * (Cg * B) + 64 * (Cf * B) + 16 * (Cd * B) + 5000 * B ∧
      (tmComap tmSumAttachFFT sumToRawInst (fun _ => rfl)).spaceOf a ≤ Cg * B + Cf * B + Cd * B + 1000 * B := by
    rw [tmComap_timeOf, tmComap_spaceOf]; unfold tmSumAttachFFT
    have hc := ArithSubroutines.pair_ts (TM2Spec.id sumRawInstEnc) _ (sumToRawInst a) ⟨le_rfl, le_rfl⟩ hStep2
    have hdrEq : (fftTripleEnc ((findFFTPrimeTuple (sumToRawInst a).1.2).1.1,
        ((findFFTPrimeTuple (sumToRawInst a).1.2).1.2, (findFFTPrimeTuple (sumToRawInst a).1.2).2.1))).length =
        (fftTripleEnc (t.1.1, (t.1.2, t.2.1))).length := rfl
    simp only [tm2Spec_id_timeOf, tm2Spec_id_spaceOf, hInstLen, hdrEq] at hc
    exact ⟨hc.1.trans (by omega), hc.2.trans (by omega)⟩
  have hFinal := ArithSubroutines.comp_ts (tmComap tmSumAttachFFT sumToRawInst (fun _ => rfl)) ptmRaw.spec a hAttach hRawTS
  have hRawInEq : (sumRawInEnc (let t' := findFFTPrimeTuple (sumToRawInst a).1.2; (sumToRawInst a, (t'.1.1, (t'.1.2, t'.2.1))))).length =
      (sumRawInEnc (sumToRawInst a, (t.1.1, (t.1.2, t.2.1)))).length := rfl
  have hRawOutEq : (rawCircuitEnc (rawFn (let t' := findFFTPrimeTuple (sumToRawInst a).1.2; (sumToRawInst a, (t'.1.1, (t'.1.2, t'.2.1)))))).length =
      (rawCircuitEnc (rawFn (sumToRawInst a, (t.1.1, (t.1.2, t.2.1))))).length := rfl
  rw [hRawInEq, hRawOutEq] at hFinal
  exact ⟨hFinal.1.trans (by omega), hFinal.2.trans (by omega)⟩

/-- Constructive `[irreducible]` `FinTM2` circuit builder for `divisorCircuitDesc`. -/
noncomputable def tmBuildDivisorCircuit {M₀ : ℕ} (hM₀ : 16 ≤ M₀) :
    TM2Spec (eSummatoryInst (M₀ := M₀)) circuitDescEnc (divisorCircuitDesc (M₀ := M₀)) :=
  tmReencOut
    (TM2Spec.comp (tmComap tmSumAttachFFT sumToRawInst (fun _ => rfl)) ptmDivisorCircuitRaw.spec)
    (divisorCircuitDesc (M₀ := M₀)) (fun a => by
      dsimp only [sumToRawInst, circuitDescEnc]
      have hspec := findFFTPrimeTuple_spec (le_trans hM₀ a.hM')
      rw [hspec.1, hspec.2.1, hspec.2.2.1]
      exact congrArg rawCircuitEnc (rawDivisorCircuit_eq hM₀ a))
attribute [irreducible] tmBuildDivisorCircuit

theorem tmBuildDivisorCircuit_poly (hL : Model.UnconditionalLinnik5) {M₀ : ℕ} (hM₀ : 16 ≤ M₀) :
    ∃ C d, ∀ a : SummatoryInstance M₀,
      (tmBuildDivisorCircuit hM₀).timeOf a ≤ C * a.M' ^ d ∧
      (tmBuildDivisorCircuit hM₀).spaceOf a ≤ C * a.M' ^ d := by
  obtain ⟨C, d, h⟩ := tmBuildSumCircuit_poly_of_raw hL hM₀ ptmDivisorCircuitRaw
  refine ⟨C, d, fun a => ?_⟩
  unfold tmBuildDivisorCircuit; rw [tmReencOut_timeOf, tmReencOut_spaceOf]; exact h a

/-- Constructive `[irreducible]` `FinTM2` circuit builder for `totientCircuitDesc`. -/
noncomputable def tmBuildTotientCircuit {M₀ : ℕ} (hM₀ : 16 ≤ M₀) :
    TM2Spec (eSummatoryInst (M₀ := M₀)) circuitDescEnc (totientCircuitDesc (M₀ := M₀)) :=
  tmReencOut
    (TM2Spec.comp (tmComap tmSumAttachFFT sumToRawInst (fun _ => rfl)) ptmTotientCircuitRaw.spec)
    (totientCircuitDesc (M₀ := M₀)) (fun a => by
      dsimp only [sumToRawInst, circuitDescEnc]
      have hspec := findFFTPrimeTuple_spec (le_trans hM₀ a.hM')
      rw [hspec.1, hspec.2.1, hspec.2.2.1]
      exact congrArg rawCircuitEnc (rawTotientCircuit_eq hM₀ a))
attribute [irreducible] tmBuildTotientCircuit

theorem tmBuildTotientCircuit_poly (hL : Model.UnconditionalLinnik5) {M₀ : ℕ} (hM₀ : 16 ≤ M₀) :
    ∃ C d, ∀ a : SummatoryInstance M₀,
      (tmBuildTotientCircuit hM₀).timeOf a ≤ C * a.M' ^ d ∧
      (tmBuildTotientCircuit hM₀).spaceOf a ≤ C * a.M' ^ d := by
  obtain ⟨C, d, h⟩ := tmBuildSumCircuit_poly_of_raw hL hM₀ ptmTotientCircuitRaw
  refine ⟨C, d, fun a => ?_⟩
  unfold tmBuildTotientCircuit; rw [tmReencOut_timeOf, tmReencOut_spaceOf]; exact h a

/-! ## Section 3: `NatGe2 → SummatoryInstance M₀` Adapter & Remark 1 Theorems -/

lemma natGe2_N_lt_two_pow (x : NatGe2) : x.N < 2 ^ x.M :=
  lt_of_lt_of_le (lt_two_pow_bitLen x.N) (Nat.pow_le_pow_right (by decide) (le_max_right 3 _))

lemma natGe2_enc_len (x : NatGe2) : (encodeNatGe2 x).length = x.M := by
  simp [encodeNatGe2, fixedWidthBits]

lemma natGe2_natEnc_len_le_M (x : NatGe2) : (natEnc x.N).length ≤ x.M := by
  have h1 := natEnc_length_le_log2_add_one x.N
  have h2 : bitLen x.N ≤ x.M := le_max_right 3 _
  unfold bitLen at h2; omega

/-- Map `x : NatGe2` to a validated `SummatoryInstance M₀` with padded width `M' = |N| + M₀ + 1`. -/
def natGe2ToSumInst (M₀ : ℕ) (x : NatGe2) : SummatoryInstance M₀ where
  N := x.N
  M' := (natEnc x.N).length + M₀ + 1
  hN2 := x.hN
  hN_lt := lt_of_lt_of_le (lt_two_pow_natEnc_length x.N)
    (Nat.pow_le_pow_right (by decide) (by omega))
  hM' := by omega

private noncomputable def ptmRawBitsToSumRawInst (M₀ : ℕ) :
    PTM2 (fun l : List Bool => l) sumRawInstEnc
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
attribute [irreducible] ptmRawBitsToSumRawInst

private noncomputable def tmNatGe2ToSumInst (M₀ : ℕ) :
    TM2Spec encodeNatGe2 (eSummatoryInst (M₀ := M₀)) (natGe2ToSumInst M₀) :=
  tmReencOut
    (tmComap (ptmRawBitsToSumRawInst M₀).spec encodeNatGe2 (fun _ => rfl))
    (natGe2ToSumInst M₀) (fun x => by
      have hn : bitsToNatList (encodeNatGe2 x) = x.N :=
        bitsToNatList_fixedWidthBits (natGe2_N_lt_two_pow x)
      have hrep : List.replicate (natEnc x.N).length false ++ List.replicate (M₀ + 1) false =
          List.replicate ((natEnc x.N).length + M₀ + 1) false := by
        rw [← List.replicate_add]; congr 1
      change sumRawInstEnc
        ((bitsToNatList (encodeNatGe2 x),
          (List.replicate (natEnc (bitsToNatList (encodeNatGe2 x))).length false ++
            List.replicate (M₀ + 1) false).length),
          List.replicate (natEnc (bitsToNatList (encodeNatGe2 x))).length false ++
            List.replicate (M₀ + 1) false) = eSummatoryInst (natGe2ToSumInst M₀ x)
      rw [hn, hrep, List.length_replicate]; rfl)
attribute [irreducible] tmNatGe2ToSumInst

private lemma tmNatGe2ToSumInst_poly (M₀ : ℕ) :
    ∃ C d, ∀ x : NatGe2,
      (tmNatGe2ToSumInst M₀).timeOf x ≤ C * x.M ^ d ∧
      (tmNatGe2ToSumInst M₀).spaceOf x ≤ C * x.M ^ d := by
  obtain ⟨Cr, dr, hR⟩ := (ptmRawBitsToSumRawInst M₀).poly
  refine ⟨Cr * 2 ^ dr, dr, fun x => ?_⟩
  have hM3 : 3 ≤ x.M := le_max_left 3 _
  have hLen : (encodeNatGe2 x).length + 1 ≤ 2 * x.M := by rw [natGe2_enc_len]; omega
  have hPow : ((encodeNatGe2 x).length + 1) ^ dr ≤ 2 ^ dr * x.M ^ dr := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hLen dr
  unfold tmNatGe2ToSumInst
  rw [tmReencOut_timeOf, tmReencOut_spaceOf, tmComap_timeOf, tmComap_spaceOf]
  have hc := hR (encodeNatGe2 x)
  exact ⟨le_trans hc.1 (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left Cr hPow),
         le_trans hc.2 (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left Cr hPow)⟩

/-- Shared strict-IO subexponential wrapper from a contracted `SummatoryInstance M₀` machine
to a `TM2ComputableInTimeSpace encodeNatGe2 natBitEnc target` matching `Model.Remark1_MultSummatory`. -/
private theorem remark1_from_inst_machine
    {M₀ : ℕ} (hM₀ : 16 ≤ M₀)
    {target : NatGe2 → ℕ}
    (M_inst : TM2Spec (eSummatoryInst (M₀ := M₀)) natEnc (fun a => target ⟨a.N, a.hN2⟩))
    {c_t : ℝ} (hc_pos : 0 < c_t) (A_t d_t A_s d_s : ℕ)
    (hInst : ∀ a : SummatoryInstance M₀,
      (M_inst.timeOf a : ℝ) ≤ (A_t : ℝ) * (a.M' : ℝ) ^ d_t *
        (2 : ℝ) ^ (c_t * (a.M' : ℝ) / Real.sqrt (Real.log (a.M' : ℝ))) ∧
      M_inst.spaceOf a ≤ A_s * a.M' ^ d_s)
    (hTargetLen : ∀ x : NatGe2, (natEnc (target x)).length ≤ 3 * x.M + 3) :
    ∃ M : TM2ComputableInTimeSpace encodeNatGe2 natBitEnc target,
      TM2IODiscipline M.tm ∧
      ∃ C_t C_s : ℝ, ∃ d_s' : ℕ, 0 < C_t ∧ 0 < C_s ∧
        ∀ x : NatGe2,
          (M.time (encodeNatGe2 x).length : ℝ) ≤
            (2 : ℝ) ^ (C_t * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
          (M.space (encodeNatGe2 x).length : ℝ) ≤ C_s * (x.M : ℝ) ^ d_s' := by
  obtain ⟨Cq, dq, hQ⟩ := tmNatGe2ToSumInst_poly M₀
  let M_raw : TM2Spec encodeNatGe2 natBitEnc target :=
    (TM2Spec.comp (tmNatGe2ToSumInst M₀) M_inst).weaken (fun _ => rfl) _ _ (fun _ => le_rfl) (fun _ => le_rfl)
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
    have hOutL : (natEnc (target x)).length ≤ 3 * x.M + 3 := hTargetLen x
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
    have hComp : M_raw.timeOf x = 2 * (tmNatGe2ToSumInst M₀).timeOf x + 2 * M_inst.timeOf a +
        4 * (encodeNatGe2 x).length + 4 * (eSummatoryInst a).length + 4 * (natEnc (target x)).length + 18 :=
      tm2Spec_comp_timeOf (tmNatGe2ToSumInst M₀) M_inst x
    have hRest_nat : 2 * (tmNatGe2ToSumInst M₀).timeOf x + 4 * (encodeNatGe2 x).length +
        4 * (eSummatoryInst a).length + 4 * (natEnc (target x)).length + 18 ≤
        (2 * Cq + 200) * a.M' ^ d_all := by
      have hCq : Cq * x.M ^ dq ≤ Cq * a.M' ^ d_all := Nat.mul_le_mul_left Cq hQpow_le
      have hring : (2 * Cq + 200) * a.M' ^ d_all = 2 * (Cq * a.M' ^ d_all) + 200 * a.M' ^ d_all := by ring
      omega
    have hInst_r : (M_inst.timeOf a : ℝ) ≤ (A_t : ℝ) * (a.M' : ℝ) ^ d_all *
        (2 : ℝ) ^ (c_t * (a.M' : ℝ) / Real.sqrt (Real.log (a.M' : ℝ))) :=
      le_trans hInst_x.1 (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hM'pow_t (by positivity)) (by positivity))
    have hRest_r : (2 * ((tmNatGe2ToSumInst M₀).timeOf x : ℝ) + 4 * (encodeNatGe2 x).length +
        4 * (eSummatoryInst a).length + 4 * (natEnc (target x)).length + 18) ≤
        ((2 * Cq + 200 : ℕ) : ℝ) * (a.M' : ℝ) ^ d_all *
          (2 : ℝ) ^ (c_t * (a.M' : ℝ) / Real.sqrt (Real.log (a.M' : ℝ))) := by
      have hcast : (2 * ((tmNatGe2ToSumInst M₀).timeOf x : ℝ) + 4 * (encodeNatGe2 x).length +
          4 * (eSummatoryInst a).length + 4 * (natEnc (target x)).length + 18) ≤
          ((2 * Cq + 200 : ℕ) : ℝ) * (a.M' : ℝ) ^ d_all := by exact_mod_cast hRest_nat
      have hnn : (0 : ℝ) ≤ ((2 * Cq + 200 : ℕ) : ℝ) * (a.M' : ℝ) ^ d_all := by positivity
      nlinarith only [hcast, hExp_ge1, hnn]
    have hT_nat : (M_raw.timeOf x : ℝ) ≤
        (A_time : ℝ) * (a.M' : ℝ) ^ d_all * (2 : ℝ) ^ (c_t * (a.M' : ℝ) / Real.sqrt (Real.log (a.M' : ℝ))) := by
      have hEqR : (M_raw.timeOf x : ℝ) = 2 * ((tmNatGe2ToSumInst M₀).timeOf x : ℝ) + 2 * (M_inst.timeOf a : ℝ) +
          4 * (encodeNatGe2 x).length + 4 * (eSummatoryInst a).length + 4 * (natEnc (target x)).length + 18 := by
        exact_mod_cast hComp
      have hcoeff : 2 * (A_t : ℝ) + ((2 * Cq + 200 : ℕ) : ℝ) ≤ (A_time : ℝ) := by
        dsimp only [A_time]; push_cast; linarith
      have hfac_nn : (0 : ℝ) ≤ (a.M' : ℝ) ^ d_all * (2 : ℝ) ^ (c_t * (a.M' : ℝ) / Real.sqrt (Real.log (a.M' : ℝ))) := by
        positivity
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
    have hOutL : (natEnc (target x)).length ≤ 3 * x.M + 3 := hTargetLen x
    have hInst_x := hInst a; have hQ_x := hQ x
    have hComp : M_raw.spaceOf x ≤ (tmNatGe2ToSumInst M₀).spaceOf x + M_inst.spaceOf a +
        2 * (encodeNatGe2 x).length + (eSummatoryInst a).length + 2 * (natEnc (target x)).length + 1 :=
      tm2Spec_comp_spaceOf_le (tmNatGe2ToSumInst M₀) M_inst x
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
    have hCq : (tmNatGe2ToSumInst M₀).spaceOf x ≤ Cq * U := le_trans hQ_x.2 (Nat.mul_le_mul_left Cq hQpow_s)
    have hCsU : C_sp * x.M ^ (d_all + 1) = 20 * (A_s * U) + 20 * (Cq * U) + 2000 * U := by
      dsimp only [C_sp, U]; ring
    rw [hCsU]; omega

/-- **Remark 1 (`rem:mult-summatory`), 3rd conjunct — Divisor Sum `D(N) = ∑_{d ≤ N} ⌊N / d⌋`**:
Deterministic `FinTM2` machine with `TM2IODiscipline` computing `divisorSum x.N` in bit time
`2^(O(M / √(log M)))` and working space `poly(M)`. -/
theorem remark1_divisorSum_tm2 (hBTN : Model.BTNOracleTM2) (hL : Model.UnconditionalLinnik5) :
    ∃ M₃ : TM2ComputableInTimeSpace encodeNatGe2 natBitEnc (fun x => divisorSum x.N),
      TM2IODiscipline M₃.tm ∧
      ∃ C_t C_s : ℝ, ∃ d_s : ℕ, 0 < C_t ∧ 0 < C_s ∧
        ∀ x : NatGe2,
          (M₃.time (encodeNatGe2 x).length : ℝ) ≤
            (2 : ℝ) ^ (C_t * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
          (M₃.space (encodeNatGe2 x).length : ℝ) ≤ C_s * (x.M : ℝ) ^ d_s := by
  obtain ⟨M₀, C_edge, hM₀, hCedge, hBnd⟩ := divisorCircuitDesc_bounds hL
  obtain ⟨Cb, db, hBuild⟩ := tmBuildDivisorCircuit_poly hL hM₀
  obtain ⟨M_inst0, c_t, A_t, d_t, A_s, d_s, hc_pos, _, hInst⟩ :=
    contractCircuitFamilyTM2 hBTN
      (α := SummatoryInstance M₀) (eInst := eSummatoryInst) (size := fun a => a.M')
      (fun a => by have := le_trans hM₀ a.hM'; omega)
      20 1 (fun a => by simpa only [pow_one] using (eSummatoryInst_len_bounds hM₀ a).2)
      (divisorCircuitDesc (M₀ := M₀)) (tmBuildDivisorCircuit hM₀)
      Cb db Cb db (fun a => (hBuild a).1) (fun a => (hBuild a).2)
      (divisorCircuitDesc_allWiresUsed hM₀) (divisorCircuitDesc_nonempty hM₀)
      (2 * C_edge) 1 (fun a => by simpa only [pow_one] using (hBnd a).2.2.2)
      (fun a => by change 1 ≤ 2 * a.M' + 1; omega)
      ((3 * C_edge : ℕ) : ℝ) (by positivity)
      (fun a => by exact_mod_cast (hBnd a).2.1)
      (fun a => (hBnd a).2.2.1)
      (fun a => by
        change ((2 * a.M' + 1 : ℕ) : ℝ) ≤ ((3 * C_edge : ℕ) : ℝ) * (a.M' : ℝ)
        have hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
        have hnat : 2 * a.M' + 1 ≤ 3 * C_edge * a.M' := by nlinarith
        exact_mod_cast hnat)
  let M_inst : TM2Spec (eSummatoryInst (M₀ := M₀)) natEnc (fun a => divisorSum a.N) :=
    M_inst0.weaken (fun a => divisorCircuitDesc_evalWireSum hL hM₀ a)
      M_inst0.timeOf M_inst0.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)
  refine remark1_from_inst_machine hM₀ M_inst hc_pos A_t d_t A_s d_s hInst (fun x => ?_)
  have hle : divisorSum x.N ≤ 2 ^ (2 * x.M) := by
    rw [divisorSum_eq_card_pairs]
    have h1 := Finset.card_filter_le ((Finset.Icc 1 x.N) ×ˢ (Finset.Icc 1 x.N)) (fun p => p.1 * p.2 ≤ x.N)
    have h2 : ((Finset.Icc 1 x.N) ×ˢ (Finset.Icc 1 x.N)).card = x.N * x.N := by simp
    have h3 : x.N * x.N < 2 ^ x.M * 2 ^ x.M := Nat.mul_lt_mul'' (natGe2_N_lt_two_pow x) (natGe2_N_lt_two_pow x)
    have h4 : 2 ^ x.M * 2 ^ x.M = 2 ^ (2 * x.M) := by rw [← pow_add, two_mul]
    omega
  have := natEnc_length_le_of_le_two_pow hle; omega

/-- **Remark 1 (`rem:mult-summatory`), 4th conjunct — Totient Sum `Φ(N) = ∑_{d ≤ N} φ(d)`**:
Deterministic `FinTM2` machine with `TM2IODiscipline` computing `totientSum x.N` in bit time
`2^(O(M / √(log M)))` and working space `poly(M)`. -/
theorem remark1_totientSum_tm2 (hBTN : Model.BTNOracleTM2) (hL : Model.UnconditionalLinnik5) :
    ∃ M₄ : TM2ComputableInTimeSpace encodeNatGe2 natBitEnc (fun x => totientSum x.N),
      TM2IODiscipline M₄.tm ∧
      ∃ C_t C_s : ℝ, ∃ d_s : ℕ, 0 < C_t ∧ 0 < C_s ∧
        ∀ x : NatGe2,
          (M₄.time (encodeNatGe2 x).length : ℝ) ≤
            (2 : ℝ) ^ (C_t * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
          (M₄.space (encodeNatGe2 x).length : ℝ) ≤ C_s * (x.M : ℝ) ^ d_s := by
  obtain ⟨M₀, C_edge, hM₀, hCedge, hBnd⟩ := totientCircuitDesc_bounds hL
  obtain ⟨Cb, db, hBuild⟩ := tmBuildTotientCircuit_poly hL hM₀
  obtain ⟨M_inst0, c_t, A_t, d_t, A_s, d_s, hc_pos, _, hInst0⟩ :=
    contractCircuitFamilyTM2 hBTN
      (α := SummatoryInstance M₀) (eInst := eSummatoryInst) (size := fun a => a.M')
      (fun a => by have := le_trans hM₀ a.hM'; omega)
      20 1 (fun a => by simpa only [pow_one] using (eSummatoryInst_len_bounds hM₀ a).2)
      (totientCircuitDesc (M₀ := M₀)) (tmBuildTotientCircuit hM₀)
      Cb db Cb db (fun a => (hBuild a).1) (fun a => (hBuild a).2)
      (totientCircuitDesc_allWiresUsed hM₀) (totientCircuitDesc_nonempty hM₀)
      (2 * C_edge) 1 (fun a => by simpa only [pow_one] using (hBnd a).2.2.2)
      (fun a => by change 1 ≤ 2 * a.M' + 1; omega)
      ((3 * C_edge : ℕ) : ℝ) (by positivity)
      (fun a => by exact_mod_cast (hBnd a).2.1)
      (fun a => (hBnd a).2.2.1)
      (fun a => by
        change ((2 * a.M' + 1 : ℕ) : ℝ) ≤ ((3 * C_edge : ℕ) : ℝ) * (a.M' : ℝ)
        have hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
        have hnat : 2 * a.M' + 1 ≤ 3 * C_edge * a.M' := by nlinarith
        exact_mod_cast hnat)
  obtain ⟨Ca, da, hAdd1⟩ := (PTM2.addConst 1).poly
  let M_inst1 := TM2Spec.comp M_inst0 (PTM2.addConst 1).spec
  let M_inst : TM2Spec (eSummatoryInst (M₀ := M₀)) natEnc (fun a => totientSum a.N) :=
    M_inst1.weaken (fun a => by
      have h := (totientCircuitDesc_evalWireSum hL hM₀ a).2
      omega)
      M_inst1.timeOf M_inst1.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)
  let d_all := max (max d_t da) (max d_s 2)
  let A_t' := 10 * (A_t + Ca * 4 ^ da + 200)
  let A_s' := 10 * (A_s + Ca * 4 ^ da + 200)
  have hInst : ∀ a : SummatoryInstance M₀,
      (M_inst.timeOf a : ℝ) ≤ (A_t' : ℝ) * (a.M' : ℝ) ^ d_all *
        (2 : ℝ) ^ (c_t * (a.M' : ℝ) / Real.sqrt (Real.log (a.M' : ℝ))) ∧
      M_inst.spaceOf a ≤ A_s' * a.M' ^ d_all := fun a => by
    have hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
    have hM2 : 2 ≤ a.M' := by omega
    have hM1 : 1 ≤ a.M' := by omega
    have h0 := hInst0 a
    have hInL : (eSummatoryInst a).length ≤ 20 * a.M' := (eSummatoryInst_len_bounds hM₀ a).2
    have hMidVal : (totientCircuitDesc a).evalWireSum.val < 2 ^ (2 * a.M' + 1) := by
      have : NeZero (2 ^ (2 * a.M' + 1)) := ⟨Nat.ne_of_gt (Nat.two_pow_pos _)⟩
      exact ZMod.val_lt _
    have hMidL : (natEnc (totientCircuitDesc a).evalWireSum.val).length ≤ 2 * a.M' + 2 :=
      natEnc_length_le_of_le_two_pow (le_of_lt hMidVal)
    have hOutL : (natEnc ((totientCircuitDesc a).evalWireSum.val + 1)).length ≤ 2 * a.M' + 3 := by
      have := BTNEngine.natEnc_length_succ_le (totientCircuitDesc a).evalWireSum.val; omega
    have hAddIn : (natEnc (totientCircuitDesc a).evalWireSum.val).length + 1 ≤ 4 * a.M' := by omega
    have hAddPow : ((natEnc (totientCircuitDesc a).evalWireSum.val).length + 1) ^ da ≤ 4 ^ da * a.M' ^ d_all := by
      calc _ ≤ (4 * a.M') ^ da := Nat.pow_le_pow_left hAddIn da
        _ = 4 ^ da * a.M' ^ da := mul_pow 4 a.M' da
        _ ≤ 4 ^ da * a.M' ^ d_all := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (le_trans (le_max_right _ _) (le_max_left _ _)))
    have hAdd := hAdd1 (totientCircuitDesc a).evalWireSum.val
    have hAddT : (PTM2.addConst 1).spec.timeOf (totientCircuitDesc a).evalWireSum.val ≤ Ca * 4 ^ da * a.M' ^ d_all := by
      rw [Nat.mul_assoc]; exact le_trans hAdd.1 (Nat.mul_le_mul_left Ca hAddPow)
    have hAddS : (PTM2.addConst 1).spec.spaceOf (totientCircuitDesc a).evalWireSum.val ≤ Ca * 4 ^ da * a.M' ^ d_all := by
      rw [Nat.mul_assoc]; exact le_trans hAdd.2 (Nat.mul_le_mul_left Ca hAddPow)
    have hM'_d : a.M' ≤ a.M' ^ d_all := by
      simpa [pow_one] using Nat.pow_le_pow_right hM1 (le_trans (by omega : 1 ≤ 2) (le_trans (le_max_right _ _) (le_max_right _ _)))
    have h1d : 1 ≤ a.M' ^ d_all := one_le_pow₀ hM1
    constructor
    · have hComp : M_inst.timeOf a = 2 * M_inst0.timeOf a + 2 * (PTM2.addConst 1).spec.timeOf _ +
          4 * (eSummatoryInst a).length + 4 * (natEnc (totientCircuitDesc a).evalWireSum.val).length +
          4 * (natEnc ((totientCircuitDesc a).evalWireSum.val + 1)).length + 18 :=
        tm2Spec_comp_timeOf M_inst0 (PTM2.addConst 1).spec a
      have hRest_nat : 2 * (PTM2.addConst 1).spec.timeOf (totientCircuitDesc a).evalWireSum.val +
          4 * (eSummatoryInst a).length + 4 * (natEnc (totientCircuitDesc a).evalWireSum.val).length +
          4 * (natEnc ((totientCircuitDesc a).evalWireSum.val + 1)).length + 18 ≤
          (2 * (Ca * 4 ^ da) + 200) * a.M' ^ d_all := by
        have hring : (2 * (Ca * 4 ^ da) + 200) * a.M' ^ d_all =
            2 * (Ca * 4 ^ da * a.M' ^ d_all) + 200 * a.M' ^ d_all := by ring
        omega
      have hExp_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (c_t * (a.M' : ℝ) / Real.sqrt (Real.log (a.M' : ℝ))) :=
        one_le_two_rpow_subexp hc_pos hM2
      have hM'pow_t : (a.M' : ℝ) ^ d_t ≤ (a.M' : ℝ) ^ d_all :=
        pow_le_pow_right₀ (by exact_mod_cast hM1) (le_trans (le_max_left _ _) (le_max_left _ _))
      have h0r : (M_inst0.timeOf a : ℝ) ≤ (A_t : ℝ) * (a.M' : ℝ) ^ d_all *
          (2 : ℝ) ^ (c_t * (a.M' : ℝ) / Real.sqrt (Real.log (a.M' : ℝ))) :=
        le_trans h0.1 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM'pow_t (by positivity)) (by positivity))
      have hRest_r : (2 * ((PTM2.addConst 1).spec.timeOf (totientCircuitDesc a).evalWireSum.val : ℝ) +
          4 * (eSummatoryInst a).length + 4 * (natEnc (totientCircuitDesc a).evalWireSum.val).length +
          4 * (natEnc ((totientCircuitDesc a).evalWireSum.val + 1)).length + 18) ≤
          ((2 * (Ca * 4 ^ da) + 200 : ℕ) : ℝ) * (a.M' : ℝ) ^ d_all *
            (2 : ℝ) ^ (c_t * (a.M' : ℝ) / Real.sqrt (Real.log (a.M' : ℝ))) := by
        have hcast : (2 * ((PTM2.addConst 1).spec.timeOf (totientCircuitDesc a).evalWireSum.val : ℝ) +
            4 * (eSummatoryInst a).length + 4 * (natEnc (totientCircuitDesc a).evalWireSum.val).length +
            4 * (natEnc ((totientCircuitDesc a).evalWireSum.val + 1)).length + 18) ≤
            ((2 * (Ca * 4 ^ da) + 200 : ℕ) : ℝ) * (a.M' : ℝ) ^ d_all := by exact_mod_cast hRest_nat
        have hnn : (0 : ℝ) ≤ ((2 * (Ca * 4 ^ da) + 200 : ℕ) : ℝ) * (a.M' : ℝ) ^ d_all := by positivity
        nlinarith only [hcast, hExp_ge1, hnn]
      have hEqR : (M_inst.timeOf a : ℝ) = 2 * (M_inst0.timeOf a : ℝ) +
          2 * ((PTM2.addConst 1).spec.timeOf (totientCircuitDesc a).evalWireSum.val : ℝ) +
          4 * (eSummatoryInst a).length + 4 * (natEnc (totientCircuitDesc a).evalWireSum.val).length +
          4 * (natEnc ((totientCircuitDesc a).evalWireSum.val + 1)).length + 18 := by exact_mod_cast hComp
      have hcoeff : 2 * (A_t : ℝ) + ((2 * (Ca * 4 ^ da) + 200 : ℕ) : ℝ) ≤ (A_t' : ℝ) := by
        have hnn : (0 : ℝ) ≤ (Ca : ℝ) * 4 ^ da := by positivity
        dsimp only [A_t']; push_cast; linarith
      have hfac_nn : (0 : ℝ) ≤ (a.M' : ℝ) ^ d_all * (2 : ℝ) ^ (c_t * (a.M' : ℝ) / Real.sqrt (Real.log (a.M' : ℝ))) := by
        positivity
      rw [hEqR]; nlinarith only [h0r, hRest_r, hcoeff, hfac_nn]
    · have hComp := tm2Spec_comp_spaceOf_le M_inst0 (PTM2.addConst 1).spec a
      have h0s : M_inst0.spaceOf a ≤ A_s * a.M' ^ d_all :=
        le_trans h0.2 (Nat.mul_le_mul_left A_s (Nat.pow_le_pow_right hM1 (le_trans (le_max_left _ _) (le_max_right _ _))))
      have hring : A_s' * a.M' ^ d_all = 10 * (A_s * a.M' ^ d_all) + 10 * (Ca * 4 ^ da * a.M' ^ d_all) +
          2000 * a.M' ^ d_all := by dsimp only [A_s']; ring
      change (M_inst0.comp (PTM2.addConst 1).spec).spaceOf a ≤ A_s' * a.M' ^ d_all
      omega
  refine remark1_from_inst_machine hM₀ M_inst hc_pos A_t' d_all A_s' d_all hInst (fun x => ?_)
  have hle : totientSum x.N ≤ 2 ^ (2 * x.M) := by
    unfold totientSum
    have hsum : ∑ n ∈ Finset.Icc 1 x.N, Nat.totient n ≤ ∑ _n ∈ Finset.Icc 1 x.N, x.N :=
      Finset.sum_le_sum fun n hn => le_trans (Nat.totient_le n) (Finset.mem_Icc.mp hn).2
    have h3 : x.N * x.N < 2 ^ x.M * 2 ^ x.M := Nat.mul_lt_mul'' (natGe2_N_lt_two_pow x) (natGe2_N_lt_two_pow x)
    have h4 : 2 ^ x.M * 2 ^ x.M = 2 ^ (2 * x.M) := by rw [← pow_add, two_mul]
    simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul] at hsum
    omega
  have := natEnc_length_le_of_le_two_pow hle; omega

end PrimeDirichletTM2.TM2.MultSummatory
