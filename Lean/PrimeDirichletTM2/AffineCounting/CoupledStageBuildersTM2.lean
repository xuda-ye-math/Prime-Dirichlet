import PrimeDirichletTM2.AffineCounting.CoupledStages
import PrimeDirichletTM2.MultSummatory.DivisorTotientTM2
import PrimeDirichletTM2.SubexpLeastPrime.SigmaBoxCircuitTM2

/-!
# Reusable `PTM2` Stage Builders (`CoupledStageBuildersTM2`)

Pure raw mirrors and constructive `[irreducible]` `PTM2` builders for the three reusable stages
from `CoupledStages` (shared by both Coupled `r`-form and Goldbach BTN circuit builders):
1. `rawAffineFormStage`, `rawAffineFormStage_eq`, `ptmAffineFormStage`
2. `rawCoordBoxStage`, `rawCoordBoxStage_eq`, `ptmCoordBoxStage`
3. `rawCoordInactiveStage`, `rawCoordInactiveStage_eq`, `ptmCoordInactiveStage`
-/

open scoped Classical
open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory
open PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines PrimeDirichletTM2.TM2.BTNEngine
open PrimeDirichletTM2.TM2.SubexpLeastPrime PrimeDirichletTM2.TM2.MultSummatory
open PrimeDirichletTM2.BTNMath PrimeDirichletTM2.BTNMath.CircuitState

namespace PrimeDirichletTM2.TM2.AffineCounting

set_option Elab.async false

/-! ## Section 1: `rawAffineFormStage` & `ptmAffineFormStage` -/

/-- Raw input for `rawAffineFormStage`:
`(((s, wBus), ((Ymax, a), (b, j))), ((nBus, yBus), tbl))`. -/
abbrev AffineFormRawIn :=
  ((RawState × List Bool) × ((ℕ × ℕ) × (ℤ × ℕ))) × ((List ℕ × List ℕ) × FFTTable)

abbrev affineFormRawInEnc : AffineFormRawIn → List Bool :=
  pairBitEnc
    (pairBitEnc (pairBitEnc rawStateEnc boolListBitEnc)
      (pairBitEnc nat2Enc (pairBitEnc intBitEnc natEnc)))
    (pairBitEnc (pairBitEnc BTNEngine.natListBitEnc BTNEngine.natListBitEnc) fftTableEnc)

/-- Pure raw mirror of `affineFormStage`. -/
def rawAffineFormStage (q : AffineFormRawIn) : RawState :=
  let s := q.1.1.1; let wBus := q.1.1.2; let M' := wBus.length
  let Ymax := q.1.2.1.1; let a := q.1.2.1.2; let b := q.1.2.2.1; let j := q.1.2.2.2
  let nBus := q.2.1.1; let yBus := q.2.1.2; let tbl := q.2.2
  let s1 := rawRange s yBus 4 Ymax
  let aBus := rangeFrom s1.1 M'
  let s2 : RawState := (s1.1 + M', s1.2)
  let s3 := rawClampConst s2 aBus a
  let anBus := rangeFrom s3.1 (2 * M')
  let s4 : RawState := (s3.1 + 2 * M', s3.2)
  let s5 := rawMulAny s4 aBus nBus anBus tbl
  let anLo := anBus.take M'; let anHi := anBus.drop M'
  let s6 := rawClampConst s5 anHi 0
  let wWire := rangeFrom s6.1 M'
  let s7 : RawState := (s6.1 + M', s6.2)
  let s8 := rawAffineShift s7 anLo wWire b
  rawExactPower j s8 yBus wWire tbl

lemma rawAffineFormStage_eq (s : CircuitState) (M' Ymax a : ℕ) (b : ℤ) (j N : ℕ)
    (hj1 : 1 ≤ j) (hM2 : 2 ≤ M') (hjM : j ≤ M') (h2MN : 2 * M' ≤ N)
    (nBus yBus : List ℕ) (hnL : nBus.length = M') (hyL : yBus.length = M')
    (hn : ∀ w ∈ nBus, w < s.nWires) (hy : ∀ w ∈ yBus, w < s.nWires) :
    rawAffineFormStage (((stateToRaw s, List.replicate M' false), ((Ymax, a), (b, j))),
        ((nBus, yBus), fftTable N)) =
      stateToRaw (affineFormStage s M' Ymax a b j hj1 hM2 hjM nBus yBus hnL hyL hn hy) := by
  unfold rawAffineFormStage affineFormStage; dsimp only
  rw [List.length_replicate]
  rw [rawRange_eq s yBus hy 4 Ymax]
  set s1 := rangeGadget s yBus hy 4 Ymax
  have hs01 : s.nWires ≤ s1.nWires := (rangeGadget_spec s yBus hy 4 Ymax).1.1
  set aBus := (s1.allocBus M').1; set s2 := (s1.allocBus M').2
  have haL : aBus.length = M' := allocBus_length M' s1
  have ha2 : ∀ w ∈ aBus, w < s2.nWires := fun w hw => (allocBus_bounds M' s1 w hw).2
  have ha_eq : rangeFrom (stateToRaw s1).1 M' = aBus := rfl
  have hs2r : (((stateToRaw s1).1 + M', (stateToRaw s1).2) : RawState) = stateToRaw s2 := rfl
  rw [ha_eq, hs2r, rawClampConst_eq s2 aBus ha2 a]
  set s3 := clampConstGadget s2 aBus ha2 a
  have hs23 : s2.nWires ≤ s3.nWires := (clampConstGadget_spec s2 aBus ha2 a).1.1
  set anBus := (s3.allocBus (2 * M')).1; set s4 := (s3.allocBus (2 * M')).2
  have hanL : anBus.length = 2 * M' := allocBus_length (2 * M') s3
  have han4 : ∀ w ∈ anBus, w < s4.nWires := fun w hw => (allocBus_bounds (2 * M') s3 w hw).2
  have han_eq : rangeFrom (stateToRaw s3).1 (2 * M') = anBus := rfl
  have hs4r : (((stateToRaw s3).1 + 2 * M', (stateToRaw s3).2) : RawState) = stateToRaw s4 := rfl
  have hs04 : s.nWires ≤ s4.nWires := le_trans hs01 (le_trans (Nat.le_add_right _ _) (le_trans hs23 (Nat.le_add_right _ _)))
  have ha4 : ∀ w ∈ aBus, w < s4.nWires := fun w hw => lt_of_lt_of_le (ha2 w hw) (le_trans hs23 (Nat.le_add_right _ _))
  have hn4 : ∀ w ∈ nBus, w < s4.nWires := fun w hw => lt_of_lt_of_le (hn w hw) hs04
  rw [han_eq, hs4r, rawMulAny_eq s4 aBus nBus anBus N (by rw [haL]; omega) (by rw [haL, hnL]) (by rw [haL, hanL]) ha4 hn4 han4]
  set s5 := mulGadget s4 aBus nBus anBus (by rw [haL, hnL]) (by rw [haL, hanL]) ha4 hn4 han4
  have hs45 : s4.nWires ≤ s5.nWires := mulGadget_nWires_le s4 aBus nBus anBus (by rw [haL, hnL]) (by rw [haL, hanL]) ha4 hn4 han4
  have hanHi5 : ∀ w ∈ anBus.drop M', w < s5.nWires := fun w hw => lt_of_lt_of_le (han4 w (List.mem_of_mem_drop hw)) hs45
  rw [rawClampConst_eq s5 (anBus.drop M') hanHi5 0]
  set s6 := clampConstGadget s5 (anBus.drop M') hanHi5 0
  have hs56 : s5.nWires ≤ s6.nWires := (clampConstGadget_spec s5 (anBus.drop M') hanHi5 0).1.1
  set wBus := (s6.allocBus M').1; set s7 := (s6.allocBus M').2
  have hwL : wBus.length = M' := allocBus_length M' s6
  have hw7 : ∀ w ∈ wBus, w < s7.nWires := fun w hw => (allocBus_bounds M' s6 w hw).2
  have hw_eq : rangeFrom (stateToRaw s6).1 M' = wBus := rfl
  have hs7r : (((stateToRaw s6).1 + M', (stateToRaw s6).2) : RawState) = stateToRaw s7 := rfl
  have hanLo7 : ∀ w ∈ anBus.take M', w < s7.nWires :=
    fun w hw => lt_of_lt_of_le (han4 w (List.mem_of_mem_take hw)) (le_trans hs45 (le_trans hs56 (Nat.le_add_right _ _)))
  have hshL : (anBus.take M').length = wBus.length := by rw [List.length_take, hanL, Nat.min_eq_left (by omega), hwL]
  rw [hw_eq, hs7r, rawAffineShift_eq s7 (anBus.take M') wBus hshL hanLo7 hw7 b]
  set s8 := affineShiftGadget s7 (anBus.take M') wBus hshL hanLo7 hw7 b
  have hs78 : s7.nWires ≤ s8.nWires := (affineShiftGadget_spec s7 (anBus.take M') wBus hshL hanLo7 hw7 b).1.1
  exact rawExactPower_eq j hj1 s8 yBus wBus N (by rw [hyL]; exact h2MN) (by rw [hyL]; exact hM2)
    (by rw [hyL]; exact hjM) (by rw [hyL, hwL])
    (fun w hw => lt_of_lt_of_le (hy w hw) (le_trans hs04 (le_trans hs45 (le_trans hs56 (le_trans (Nat.le_add_right _ _) hs78)))))
    (fun w hw => lt_of_lt_of_le (hw7 w hw) hs78)

private noncomputable def ptmTakeNat :
    PTM2 (pairBitEnc BTNEngine.natListBitEnc natEnc) BTNEngine.natListBitEnc (fun p => p.1.take p.2) :=
  ptmNatTake
attribute [irreducible] ptmTakeNat

private noncomputable def ptmDropNat :
    PTM2 (pairBitEnc BTNEngine.natListBitEnc natEnc) BTNEngine.natListBitEnc (fun p => p.1.drop p.2) :=
  ptmNatDrop
attribute [irreducible] ptmDropNat

/-- Constructive `[irreducible]` `PTM2` builder for `rawAffineFormStage`. -/
noncomputable def ptmAffineFormStage : PTM2 affineFormRawInEnc rawStateEnc rawAffineFormStage := by
  let swE := pairBitEnc rawStateEnc boolListBitEnc
  let bjE := pairBitEnc intBitEnc natEnc
  let pE := pairBitEnc nat2Enc bjE
  let lhsE := pairBitEnc swE pE
  let nyE := pairBitEnc BTNEngine.natListBitEnc BTNEngine.natListBitEnc
  let rhsE := pairBitEnc nyE fftTableEnc
  let mLhs := PTM2.fst lhsE rhsE; let mRhs := PTM2.snd lhsE rhsE
  let mSW := mLhs.comp (PTM2.fst swE pE); let mP := mLhs.comp (PTM2.snd swE pE)
  let mS := mSW.comp (PTM2.fst rawStateEnc boolListBitEnc)
  let mWBus := mSW.comp (PTM2.snd rawStateEnc boolListBitEnc)
  let mYA := mP.comp (PTM2.fst nat2Enc bjE); let mBJ := mP.comp (PTM2.snd nat2Enc bjE)
  let mYmax := mYA.comp (PTM2.fst natEnc natEnc); let mA := mYA.comp (PTM2.snd natEnc natEnc)
  let mB := mBJ.comp (PTM2.fst intBitEnc natEnc); let mJ := mBJ.comp (PTM2.snd intBitEnc natEnc)
  let mNY := mRhs.comp (PTM2.fst nyE fftTableEnc); let mTbl := mRhs.comp (PTM2.snd nyE fftTableEnc)
  let mNBus := mNY.comp (PTM2.fst BTNEngine.natListBitEnc BTNEngine.natListBitEnc)
  let mYBus := mNY.comp (PTM2.snd BTNEngine.natListBitEnc BTNEngine.natListBitEnc)
  let mM := mWBus.comp (PTM2.listLength boolBitEnc false)
  let m2M := mM.comp PTM2.natShiftL1
  let mWBus2 := (mWBus.pair mWBus).comp (PTM2.listAppend boolBitEnc false)
  let mS1 := (mS.pair (mYBus.pair ((PTM2.const affineFormRawInEnc natEnc 4).pair mYmax))).comp ptmRange
  let mS1NW := mS1.comp (PTM2.fst natEnc rawGateListEnc); let mS1Gs := mS1.comp (PTM2.snd natEnc rawGateListEnc)
  let mABus := (mS1NW.pair mWBus).comp ptmRangeFromBool
  let mS2 := ((mS1NW.pair mM).comp PTM2.natAdd).pair mS1Gs
  let mS3 := (mS2.pair (mABus.pair mA)).comp ptmClampConst
  let mS3NW := mS3.comp (PTM2.fst natEnc rawGateListEnc); let mS3Gs := mS3.comp (PTM2.snd natEnc rawGateListEnc)
  let mANBus := (mS3NW.pair mWBus2).comp ptmRangeFromBool
  let mS4 := ((mS3NW.pair m2M).comp PTM2.natAdd).pair mS3Gs
  let mS5 := ((mS4.pair (mABus.pair (mNBus.pair mANBus))).pair mTbl).comp ptmMulAny
  let mANLo := (mANBus.pair mM).comp ptmTakeNat
  let mANHi := (mANBus.pair mM).comp ptmDropNat
  let mS6 := (mS5.pair (mANHi.pair (PTM2.const affineFormRawInEnc natEnc 0))).comp ptmClampConst
  let mS6NW := mS6.comp (PTM2.fst natEnc rawGateListEnc); let mS6Gs := mS6.comp (PTM2.snd natEnc rawGateListEnc)
  let mWWire := (mS6NW.pair mWBus).comp ptmRangeFromBool
  let mS7 := ((mS6NW.pair mM).comp PTM2.natAdd).pair mS6Gs
  let mS8 := (mS7.pair ((mANLo.pair mWWire).pair mB)).comp ptmAffineShift
  let mS9 := (((mJ.pair mS8).pair (mYBus.pair mWWire)).pair mTbl).comp ptmExactPower
  exact mS9.weaken (fun q => by
    unfold rawAffineFormStage; dsimp only
    have hlen2 : (q.1.1.2 ++ q.1.1.2).length = 2 * q.1.1.2.length := by rw [List.length_append]; ring
    simp only [rangeFrom, hlen2])
attribute [irreducible] ptmAffineFormStage

/-! ## Section 2: `rawCoordBoxStage` & `ptmCoordBoxStage` -/

/-- Raw input for `rawCoordBoxStage`:
`(((s, wBus), (Ymax, (ℓd, (ℓm, ℓy)))), (((dBus, hBus), ((mBus, yBus), (uBus, vBus))), tbl))`. -/
abbrev CoordBoxRawIn :=
  ((RawState × List Bool) × (ℕ × (ℕ × (ℕ × ℕ)))) ×
    (((List ℕ × List ℕ) × ((List ℕ × List ℕ) × (List ℕ × List ℕ))) × FFTTable)

abbrev coordBoxRawInEnc : CoordBoxRawIn → List Bool :=
  let b2E := pairBitEnc BTNEngine.natListBitEnc BTNEngine.natListBitEnc
  pairBitEnc
    (pairBitEnc (pairBitEnc rawStateEnc boolListBitEnc) (pairBitEnc natEnc (pairBitEnc natEnc nat2Enc)))
    (pairBitEnc (pairBitEnc b2E (pairBitEnc b2E b2E)) fftTableEnc)

/-- Pure raw mirror of `coordBoxStage`. -/
def rawCoordBoxStage (q : CoordBoxRawIn) : RawState :=
  let s := q.1.1.1; let wBus := q.1.1.2; let M' := wBus.length
  let Ymax := q.1.2.1; let ℓd := q.1.2.2.1; let ℓm := q.1.2.2.2.1; let ℓy := q.1.2.2.2.2
  let dBus := q.2.1.1.1; let hBus := q.2.1.1.2
  let mBus := q.2.1.2.1.1; let yBus := q.2.1.2.1.2
  let uBus := q.2.1.2.2.1; let vBus := q.2.1.2.2.2
  let tbl := q.2.2
  let s1 := rawRange s dBus 2 Ymax
  let s2 := rawRange s1 dBus (twoPowCapped ℓd wBus) (twoPowCapped (ℓd + 1) wBus - 1)
  let s3 := rawRange s2 mBus 2 Ymax
  let s4 := rawRange s3 mBus (twoPowCapped ℓm wBus) (twoPowCapped (ℓm + 1) wBus - 1)
  let s5 := rawRange s4 yBus (twoPowCapped ℓy wBus) (twoPowCapped (ℓy + 1) wBus - 1)
  let dmBus := rangeFrom s5.1 (2 * M')
  let s6 : RawState := (s5.1 + 2 * M', s5.2)
  let s7 := rawMulAny s6 dBus mBus dmBus tbl
  let dmLo := dmBus.take M'; let dmHi := dmBus.drop M'
  let s8 := rawEqBus s7 dmLo yBus
  let s9 := rawClampConst s8 dmHi 0
  let fft := tbl.getD M' (0, (0, 0))
  rawBezoutStage (((s9, (Ymax, wBus)), ((dBus, hBus), (uBus, vBus))), fft)

lemma rawCoordBoxStage_eq (s : CircuitState) (M' Ymax ℓd ℓm ℓy N : ℕ)
    (hM16 : 16 ≤ M') (hMN : M' ≤ N) (hld : ℓd < M') (hlm : ℓm < M') (hly : ℓy < M')
    (dBus hBus mBus yBus uBus vBus : List ℕ)
    (hdL : dBus.length = M') (hhL : hBus.length = M') (hmL : mBus.length = M')
    (hyL : yBus.length = M') (huL : uBus.length = M') (hvL : vBus.length = M')
    (hd : ∀ w ∈ dBus, w < s.nWires) (hh : ∀ w ∈ hBus, w < s.nWires)
    (hm : ∀ w ∈ mBus, w < s.nWires) (hy : ∀ w ∈ yBus, w < s.nWires)
    (hu : ∀ w ∈ uBus, w < s.nWires) (hv : ∀ w ∈ vBus, w < s.nWires) :
    rawCoordBoxStage (((stateToRaw s, List.replicate M' false), (Ymax, (ℓd, (ℓm, ℓy)))),
        (((dBus, hBus), ((mBus, yBus), (uBus, vBus))), fftTable N)) =
      stateToRaw (coordBoxStage s M' Ymax ℓd ℓm ℓy dBus hBus mBus yBus uBus vBus
        hdL hhL hmL hyL huL hvL hd hh hm hy hu hv) := by
  have htp : ∀ ℓ, ℓ ≤ M' → twoPowCapped ℓ (List.replicate M' false) = 2 ^ ℓ := fun ℓ hℓ => by
    unfold twoPowCapped; simp [hℓ]
  unfold rawCoordBoxStage coordBoxStage coordBoxRanges coordBoxTail; dsimp only
  rw [List.length_replicate,
      htp ℓd (by omega), htp (ℓd + 1) (by omega),
      htp ℓm (by omega), htp (ℓm + 1) (by omega),
      htp ℓy (by omega), htp (ℓy + 1) (by omega)]
  rw [rawRange_eq s dBus hd 2 Ymax]
  set s1 := rangeGadget s dBus hd 2 Ymax
  have hs01 : s.nWires ≤ s1.nWires := (rangeGadget_spec s dBus hd 2 Ymax).1.1
  have hd1 : ∀ w ∈ dBus, w < s1.nWires := fun w hw => lt_of_lt_of_le (hd w hw) hs01
  rw [rawRange_eq s1 dBus hd1 (2 ^ ℓd) (2 ^ (ℓd + 1) - 1)]
  set s2 := rangeGadget s1 dBus hd1 (2 ^ ℓd) (2 ^ (ℓd + 1) - 1)
  have hs12 : s1.nWires ≤ s2.nWires := (rangeGadget_spec s1 dBus hd1 _ _).1.1
  have hm2 : ∀ w ∈ mBus, w < s2.nWires := fun w hw => lt_of_lt_of_le (hm w hw) (le_trans hs01 hs12)
  rw [rawRange_eq s2 mBus hm2 2 Ymax]
  set s3 := rangeGadget s2 mBus hm2 2 Ymax
  have hs23 : s2.nWires ≤ s3.nWires := (rangeGadget_spec s2 mBus hm2 _ _).1.1
  have hm3 : ∀ w ∈ mBus, w < s3.nWires := fun w hw => lt_of_lt_of_le (hm2 w hw) hs23
  rw [rawRange_eq s3 mBus hm3 (2 ^ ℓm) (2 ^ (ℓm + 1) - 1)]
  set s4 := rangeGadget s3 mBus hm3 (2 ^ ℓm) (2 ^ (ℓm + 1) - 1)
  have hs34 : s3.nWires ≤ s4.nWires := (rangeGadget_spec s3 mBus hm3 _ _).1.1
  have hy4 : ∀ w ∈ yBus, w < s4.nWires := fun w hw => lt_of_lt_of_le (hy w hw) (le_trans hs01 (le_trans hs12 (le_trans hs23 hs34)))
  rw [rawRange_eq s4 yBus hy4 (2 ^ ℓy) (2 ^ (ℓy + 1) - 1)]
  set s5 := rangeGadget s4 yBus hy4 (2 ^ ℓy) (2 ^ (ℓy + 1) - 1)
  have hs05 : s.nWires ≤ s5.nWires := le_trans hs01 (le_trans hs12 (le_trans hs23 (le_trans hs34 (rangeGadget_spec s4 yBus hy4 _ _).1.1)))
  set dmBus := (s5.allocBus (2 * M')).1; set s6 := (s5.allocBus (2 * M')).2
  have hdmL : dmBus.length = 2 * M' := allocBus_length (2 * M') s5
  have hdm6 : ∀ w ∈ dmBus, w < s6.nWires := fun w hw => (allocBus_bounds (2 * M') s5 w hw).2
  have hdm_eq : rangeFrom (stateToRaw s5).1 (2 * M') = dmBus := rfl
  have hs6r : (((stateToRaw s5).1 + 2 * M', (stateToRaw s5).2) : RawState) = stateToRaw s6 := rfl
  have hs06 : s.nWires ≤ s6.nWires := le_trans hs05 (Nat.le_add_right _ _)
  have hd6 : ∀ w ∈ dBus, w < s6.nWires := fun w hw => lt_of_lt_of_le (hd w hw) hs06
  have hm6 : ∀ w ∈ mBus, w < s6.nWires := fun w hw => lt_of_lt_of_le (hm w hw) hs06
  rw [hdm_eq, hs6r, rawMulAny_eq s6 dBus mBus dmBus N (by rw [hdL]; exact hMN) (by rw [hdL, hmL]) (by rw [hdL, hdmL]) hd6 hm6 hdm6]
  set s7 := mulGadget s6 dBus mBus dmBus (by rw [hdL, hmL]) (by rw [hdL, hdmL]) hd6 hm6 hdm6
  have hs67 : s6.nWires ≤ s7.nWires := mulGadget_nWires_le s6 dBus mBus dmBus (by rw [hdL, hmL]) (by rw [hdL, hdmL]) hd6 hm6 hdm6
  have hdmLoL : (dmBus.take M').length = yBus.length := by rw [List.length_take, hdmL, Nat.min_eq_left (by omega), hyL]
  have hlo7 : ∀ w ∈ dmBus.take M', w < s7.nWires := fun w hw => lt_of_lt_of_le (hdm6 w (List.mem_of_mem_take hw)) hs67
  have hy7 : ∀ w ∈ yBus, w < s7.nWires := fun w hw => lt_of_lt_of_le (hy w hw) (le_trans hs06 hs67)
  rw [rawEqBus_eq s7 (dmBus.take M') yBus hdmLoL hlo7 hy7]
  set s8 := eqBusGadget s7 (dmBus.take M') yBus hdmLoL hlo7 hy7
  have hs78 : s7.nWires ≤ s8.nWires := (eqBusGadget_spec s7 (dmBus.take M') yBus hdmLoL hlo7 hy7).1.1
  have hhi8 : ∀ w ∈ dmBus.drop M', w < s8.nWires := fun w hw => lt_of_lt_of_le (hdm6 w (List.mem_of_mem_drop hw)) (le_trans hs67 hs78)
  rw [rawClampConst_eq s8 (dmBus.drop M') hhi8 0]
  set s9 := clampConstGadget s8 (dmBus.drop M') hhi8 0
  have hs09 : s.nWires ≤ s9.nWires := le_trans hs06 (le_trans hs67 (le_trans hs78 (clampConstGadget_spec s8 (dmBus.drop M') hhi8 0).1.1))
  rw [fftTable_getD hM16 hMN]
  exact rawBezoutStage_eq s9 M' Ymax hM16 dBus hBus uBus vBus hdL hhL huL hvL
    (fun w hw => lt_of_lt_of_le (hd w hw) hs09) (fun w hw => lt_of_lt_of_le (hh w hw) hs09)
    (fun w hw => lt_of_lt_of_le (hu w hw) hs09) (fun w hw => lt_of_lt_of_le (hv w hw) hs09)

/-- Constructive `[irreducible]` `PTM2` builder for `rawCoordBoxStage`. -/
noncomputable def ptmCoordBoxStage : PTM2 coordBoxRawInEnc rawStateEnc rawCoordBoxStage := by
  let swE := pairBitEnc rawStateEnc boolListBitEnc
  let ellE := pairBitEnc natEnc (pairBitEnc natEnc nat2Enc)
  let lhsE := pairBitEnc swE ellE
  let b2E := pairBitEnc BTNEngine.natListBitEnc BTNEngine.natListBitEnc
  let b6E := pairBitEnc b2E (pairBitEnc b2E b2E)
  let rhsE := pairBitEnc b6E fftTableEnc
  let mLhs := PTM2.fst lhsE rhsE; let mRhs := PTM2.snd lhsE rhsE
  let mSW := mLhs.comp (PTM2.fst swE ellE); let mEll := mLhs.comp (PTM2.snd swE ellE)
  let mS := mSW.comp (PTM2.fst rawStateEnc boolListBitEnc)
  let mWBus := mSW.comp (PTM2.snd rawStateEnc boolListBitEnc)
  let mYmax := mEll.comp (PTM2.fst natEnc (pairBitEnc natEnc nat2Enc))
  let mL3 := mEll.comp (PTM2.snd natEnc (pairBitEnc natEnc nat2Enc))
  let mLd := mL3.comp (PTM2.fst natEnc nat2Enc)
  let mLmy := mL3.comp (PTM2.snd natEnc nat2Enc)
  let mLm := mLmy.comp (PTM2.fst natEnc natEnc); let mLy := mLmy.comp (PTM2.snd natEnc natEnc)
  let mB6 := mRhs.comp (PTM2.fst b6E fftTableEnc); let mTbl := mRhs.comp (PTM2.snd b6E fftTableEnc)
  let mDH := mB6.comp (PTM2.fst b2E (pairBitEnc b2E b2E))
  let mMYUV := mB6.comp (PTM2.snd b2E (pairBitEnc b2E b2E))
  let mMY := mMYUV.comp (PTM2.fst b2E b2E); let mUV := mMYUV.comp (PTM2.snd b2E b2E)
  let mDBus := mDH.comp (PTM2.fst BTNEngine.natListBitEnc BTNEngine.natListBitEnc)
  let mHBus := mDH.comp (PTM2.snd BTNEngine.natListBitEnc BTNEngine.natListBitEnc)
  let mMBus := mMY.comp (PTM2.fst BTNEngine.natListBitEnc BTNEngine.natListBitEnc)
  let mYBus := mMY.comp (PTM2.snd BTNEngine.natListBitEnc BTNEngine.natListBitEnc)
  let mUBus := mUV.comp (PTM2.fst BTNEngine.natListBitEnc BTNEngine.natListBitEnc)
  let mVBus := mUV.comp (PTM2.snd BTNEngine.natListBitEnc BTNEngine.natListBitEnc)
  let mM := mWBus.comp (PTM2.listLength boolBitEnc false)
  let m2M := mM.comp PTM2.natShiftL1
  let mWBus2 := (mWBus.pair mWBus).comp (PTM2.listAppend boolBitEnc false)
  let mTwo := PTM2.const coordBoxRawInEnc natEnc 2
  let mLoD := (mLd.pair mWBus).comp ptmTwoPowCapped
  let mHiD := (((mLd.comp (PTM2.addConst 1)).pair mWBus).comp ptmTwoPowCapped).comp (PTM2.subConst 1)
  let mLoM := (mLm.pair mWBus).comp ptmTwoPowCapped
  let mHiM := (((mLm.comp (PTM2.addConst 1)).pair mWBus).comp ptmTwoPowCapped).comp (PTM2.subConst 1)
  let mLoY := (mLy.pair mWBus).comp ptmTwoPowCapped
  let mHiY := (((mLy.comp (PTM2.addConst 1)).pair mWBus).comp ptmTwoPowCapped).comp (PTM2.subConst 1)
  let mS1 := (mS.pair (mDBus.pair (mTwo.pair mYmax))).comp ptmRange
  let mS2 := (mS1.pair (mDBus.pair (mLoD.pair mHiD))).comp ptmRange
  let mS3 := (mS2.pair (mMBus.pair (mTwo.pair mYmax))).comp ptmRange
  let mS4 := (mS3.pair (mMBus.pair (mLoM.pair mHiM))).comp ptmRange
  let mS5 := (mS4.pair (mYBus.pair (mLoY.pair mHiY))).comp ptmRange
  let mS5NW := mS5.comp (PTM2.fst natEnc rawGateListEnc); let mS5Gs := mS5.comp (PTM2.snd natEnc rawGateListEnc)
  let mDMBus := (mS5NW.pair mWBus2).comp ptmRangeFromBool
  let mS6 := ((mS5NW.pair m2M).comp PTM2.natAdd).pair mS5Gs
  let mS7 := ((mS6.pair (mDBus.pair (mMBus.pair mDMBus))).pair mTbl).comp ptmMulAny
  let mDMLo := (mDMBus.pair mM).comp ptmTakeNat
  let mDMHi := (mDMBus.pair mM).comp ptmDropNat
  let mS8 := (mS7.pair (mDMLo.pair mYBus)).comp ptmEqBus
  let mS9 := (mS8.pair (mDMHi.pair (PTM2.const coordBoxRawInEnc natEnc 0))).comp ptmClampConst
  let mFft := (mTbl.pair mM).comp (PTM2.listGetD fftTripleEnc (0, (0, 0)))
  let mBezIn := ((mS9.pair (mYmax.pair mWBus)).pair ((mDBus.pair mHBus).pair (mUBus.pair mVBus))).pair mFft
  let mS10 := mBezIn.comp ptmBezoutStage
  exact mS10.weaken (fun q => by
    unfold rawCoordBoxStage; dsimp only
    have hlen2 : (q.1.1.2 ++ q.1.1.2).length = 2 * q.1.1.2.length := by rw [List.length_append]; ring
    simp only [rangeFrom, hlen2])
attribute [irreducible] ptmCoordBoxStage

/-! ## Section 3: `rawCoordInactiveStage` & `ptmCoordInactiveStage` -/

/-- Raw input for `rawCoordInactiveStage`: `(s, ((dBus, hBus), (mBus, (uBus, vBus))))`. -/
abbrev CoordInactiveRawIn :=
  RawState × ((List ℕ × List ℕ) × (List ℕ × (List ℕ × List ℕ)))

abbrev coordInactiveRawInEnc : CoordInactiveRawIn → List Bool :=
  let b2E := pairBitEnc BTNEngine.natListBitEnc BTNEngine.natListBitEnc
  pairBitEnc rawStateEnc (pairBitEnc b2E (pairBitEnc BTNEngine.natListBitEnc b2E))

/-- Pure raw mirror of `coordInactiveStage`. -/
def rawCoordInactiveStage (q : CoordInactiveRawIn) : RawState :=
  let s1 := rawClampConst q.1 q.2.1.1 0
  let s2 := rawClampConst s1 q.2.1.2 0
  let s3 := rawClampConst s2 q.2.2.1 0
  let s4 := rawClampConst s3 q.2.2.2.1 0
  rawClampConst s4 q.2.2.2.2 0

lemma rawCoordInactiveStage_eq (s : CircuitState) (dBus hBus mBus uBus vBus : List ℕ)
    (hd : ∀ w ∈ dBus, w < s.nWires) (hh : ∀ w ∈ hBus, w < s.nWires)
    (hm : ∀ w ∈ mBus, w < s.nWires) (hu : ∀ w ∈ uBus, w < s.nWires)
    (hv : ∀ w ∈ vBus, w < s.nWires) :
    rawCoordInactiveStage (stateToRaw s, ((dBus, hBus), (mBus, (uBus, vBus)))) =
      stateToRaw (coordInactiveStage s dBus hBus mBus uBus vBus hd hh hm hu hv) := by
  unfold rawCoordInactiveStage coordInactiveStage; dsimp only
  rw [rawClampConst_eq s dBus hd 0]
  set s1 := clampConstGadget s dBus hd 0
  have h01 : s.nWires ≤ s1.nWires := (clampConstGadget_spec s dBus hd 0).1.1
  have hh1 : ∀ w ∈ hBus, w < s1.nWires := fun w hw => lt_of_lt_of_le (hh w hw) h01
  rw [rawClampConst_eq s1 hBus hh1 0]
  set s2 := clampConstGadget s1 hBus hh1 0
  have h12 : s1.nWires ≤ s2.nWires := (clampConstGadget_spec s1 hBus hh1 0).1.1
  have hm2 : ∀ w ∈ mBus, w < s2.nWires := fun w hw => lt_of_lt_of_le (hm w hw) (le_trans h01 h12)
  rw [rawClampConst_eq s2 mBus hm2 0]
  set s3 := clampConstGadget s2 mBus hm2 0
  have h23 : s2.nWires ≤ s3.nWires := (clampConstGadget_spec s2 mBus hm2 0).1.1
  have hu3 : ∀ w ∈ uBus, w < s3.nWires := fun w hw => lt_of_lt_of_le (hu w hw) (le_trans h01 (le_trans h12 h23))
  rw [rawClampConst_eq s3 uBus hu3 0]
  set s4 := clampConstGadget s3 uBus hu3 0
  have h34 : s3.nWires ≤ s4.nWires := (clampConstGadget_spec s3 uBus hu3 0).1.1
  exact rawClampConst_eq s4 vBus (fun w hw => lt_of_lt_of_le (hv w hw) (le_trans h01 (le_trans h12 (le_trans h23 h34)))) 0

/-- Constructive `[irreducible]` `PTM2` builder for `rawCoordInactiveStage`. -/
noncomputable def ptmCoordInactiveStage : PTM2 coordInactiveRawInEnc rawStateEnc rawCoordInactiveStage := by
  let b2E := pairBitEnc BTNEngine.natListBitEnc BTNEngine.natListBitEnc
  let b5E := pairBitEnc b2E (pairBitEnc BTNEngine.natListBitEnc b2E)
  let mS := PTM2.fst rawStateEnc b5E; let mB5 := PTM2.snd rawStateEnc b5E
  let mDH := mB5.comp (PTM2.fst b2E (pairBitEnc BTNEngine.natListBitEnc b2E))
  let mMUV := mB5.comp (PTM2.snd b2E (pairBitEnc BTNEngine.natListBitEnc b2E))
  let mD := mDH.comp (PTM2.fst BTNEngine.natListBitEnc BTNEngine.natListBitEnc)
  let mH := mDH.comp (PTM2.snd BTNEngine.natListBitEnc BTNEngine.natListBitEnc)
  let mM := mMUV.comp (PTM2.fst BTNEngine.natListBitEnc b2E)
  let mUV := mMUV.comp (PTM2.snd BTNEngine.natListBitEnc b2E)
  let mU := mUV.comp (PTM2.fst BTNEngine.natListBitEnc BTNEngine.natListBitEnc)
  let mV := mUV.comp (PTM2.snd BTNEngine.natListBitEnc BTNEngine.natListBitEnc)
  let mZ := PTM2.const coordInactiveRawInEnc natEnc 0
  let mS1 := (mS.pair (mD.pair mZ)).comp ptmClampConst
  let mS2 := (mS1.pair (mH.pair mZ)).comp ptmClampConst
  let mS3 := (mS2.pair (mM.pair mZ)).comp ptmClampConst
  let mS4 := (mS3.pair (mU.pair mZ)).comp ptmClampConst
  let mS5 := (mS4.pair (mV.pair mZ)).comp ptmClampConst
  exact mS5.weaken (fun _ => rfl)
attribute [irreducible] ptmCoordInactiveStage

/-! ## Section 4: Reusable `attachFFT_comp_poly` Combinator -/

/-- Reusable polynomial time/space bound for composing `tmBuildFFTTable` with a raw `PTM2` circuit
builder (`M = (id × (mGet ; tmBuildFFTTable)) ; mRaw`) evaluated along an instance map `φ : ι → α`. -/
lemma attachFFT_comp_poly {ι α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {fM : α → ℕ} {fOut : α × FFTTable → β}
    (hL : Model.UnconditionalLinnik5)
    (mGet : PTM2 ea natEnc fM)
    (mRaw : PTM2 (pairBitEnc ea fftTableEnc) eb fOut)
    (φ : ι → α) (size : ι → ℕ) (hSize1 : ∀ i, 1 ≤ size i)
    (C_in : ℕ) (hIn : ∀ i, (ea (φ i)).length ≤ C_in * size i)
    (C_m : ℕ) (hM : ∀ i, fM (φ i) ≤ C_m * size i) :
    ∃ (C d : ℕ), ∀ i : ι,
      let M := TM2Spec.comp
        (TM2Spec.pair (TM2Spec.id ea) (TM2Spec.comp mGet.spec tmBuildFFTTable))
        mRaw.spec
      M.timeOf (φ i) ≤ C * (size i) ^ d ∧ M.spaceOf (φ i) ≤ C * (size i) ^ d := by
  obtain ⟨Cf, df, hFft⟩ := tmBuildFFTTable_poly hL
  obtain ⟨Cg, dg, hGet⟩ := mGet.poly
  obtain ⟨Cr, dr, hRaw⟩ := mRaw.poly
  let B1 := (C_in + 1) ^ dg * Cg + (C_m + 1) ^ df * Cf + C_in + C_m + 10
  let d1 := max (max dg df) 1
  let B2 := 4 * B1 + 10
  let d2 := max (d1 * dr) d1
  let C_all := 200 * (B1 + Cr * B2 ^ dr + B2 + 100)
  refine ⟨C_all, d2, fun idx => ?_⟩
  set a := φ idx; set S := size idx
  have hS1 : 1 ≤ S := hSize1 idx
  have hInL : (ea a).length ≤ C_in * S := hIn idx
  have hFM : fM a ≤ C_m * S := hM idx
  have hS_d1 : S ≤ S ^ d1 := by
    have h := Nat.pow_le_pow_right hS1 (le_max_right (max dg df) 1)
    simpa only [pow_one] using h
  have h1_d1 : 1 ≤ S ^ d1 := one_le_pow₀ hS1
  have hGetTS : mGet.spec.timeOf a ≤ B1 * S ^ d1 ∧ mGet.spec.spaceOf a ≤ B1 * S ^ d1 := by
    have hg := hGet a
    have h1 : (ea a).length + 1 ≤ (C_in + 1) * S := by
      have h' : (C_in + 1) * S = C_in * S + S := by ring
      omega
    have h2 : ((ea a).length + 1) ^ dg ≤ (C_in + 1) ^ dg * S ^ dg := by rw [← mul_pow]; exact Nat.pow_le_pow_left h1 dg
    have h3 : S ^ dg ≤ S ^ d1 := Nat.pow_le_pow_right hS1 (le_trans (le_max_left _ _) (le_max_left _ _))
    have h4 : Cg * ((ea a).length + 1) ^ dg ≤ B1 * S ^ d1 := by
      calc Cg * ((ea a).length + 1) ^ dg
          ≤ Cg * ((C_in + 1) ^ dg * S ^ dg) := Nat.mul_le_mul_left Cg h2
        _ = ((C_in + 1) ^ dg * Cg) * S ^ dg := by ring
        _ ≤ B1 * S ^ d1 := Nat.mul_le_mul (by dsimp only [B1]; omega) h3
    exact ⟨le_trans hg.1 h4, le_trans hg.2 h4⟩
  have hFftTS : tmBuildFFTTable.timeOf (fM a) ≤ B1 * S ^ d1 ∧ tmBuildFFTTable.spaceOf (fM a) ≤ B1 * S ^ d1 := by
    have hf := hFft (fM a)
    have h1 : fM a + 1 ≤ (C_m + 1) * S := by
      have h' : (C_m + 1) * S = C_m * S + S := by ring
      omega
    have h2 : (fM a + 1) ^ df ≤ (C_m + 1) ^ df * S ^ df := by rw [← mul_pow]; exact Nat.pow_le_pow_left h1 df
    have h3 : S ^ df ≤ S ^ d1 := Nat.pow_le_pow_right hS1 (le_trans (le_max_right _ _) (le_max_left _ _))
    have h4 : Cf * (fM a + 1) ^ df ≤ B1 * S ^ d1 := by
      calc Cf * (fM a + 1) ^ df
          ≤ Cf * ((C_m + 1) ^ df * S ^ df) := Nat.mul_le_mul_left Cf h2
        _ = ((C_m + 1) ^ df * Cf) * S ^ df := by ring
        _ ≤ B1 * S ^ d1 := Nat.mul_le_mul (by dsimp only [B1]; omega) h3
    exact ⟨le_trans hf.1 h4, le_trans hf.2 h4⟩
  have hInL_d1 : (ea a).length ≤ B1 * S ^ d1 :=
    le_trans hInL (Nat.mul_le_mul (by dsimp only [B1]; omega) hS_d1)
  have hMidL_d1 : (natEnc (fM a)).length ≤ B1 * S ^ d1 :=
    le_trans (le_trans (natEnc_length_le_self _) hFM) (Nat.mul_le_mul (by dsimp only [B1]; omega) hS_d1)
  have hTblL_d1 : (fftTableEnc (fftTable (fM a))).length ≤ B1 * S ^ d1 :=
    le_trans (tm2Spec_output_length_le_spaceOf tmBuildFFTTable (fM a)) hFftTS.2
  have hComp1 := ArithSubroutines.comp_ts mGet.spec tmBuildFFTTable a hGetTS hFftTS
  have hComp1B : (TM2Spec.comp mGet.spec tmBuildFFTTable).timeOf a ≤ 16 * (B1 * S ^ d1) + 18 ∧
      (TM2Spec.comp mGet.spec tmBuildFFTTable).spaceOf a ≤ 7 * (B1 * S ^ d1) + 1 :=
    ⟨hComp1.1.trans (by omega), hComp1.2.trans (by omega)⟩
  have hPair := ArithSubroutines.pair_ts (TM2Spec.id ea) (TM2Spec.comp mGet.spec tmBuildFFTTable) a
    ⟨le_rfl, le_rfl⟩ hComp1B
  simp only [tm2Spec_id_timeOf, tm2Spec_id_spaceOf] at hPair
  have hPairB : (TM2Spec.pair (TM2Spec.id ea) (TM2Spec.comp mGet.spec tmBuildFFTTable)).timeOf a ≤ 54 * (B1 * S ^ d1) + 70 ∧
      (TM2Spec.pair (TM2Spec.id ea) (TM2Spec.comp mGet.spec tmBuildFFTTable)).spaceOf a ≤ 18 * (B1 * S ^ d1) + 5 :=
    ⟨hPair.1.trans (by omega), hPair.2.trans (by omega)⟩
  have hRawInL : (pairBitEnc ea fftTableEnc (a, fftTable (fM a))).length + 1 ≤ B2 * S ^ d1 := by
    rw [pairBitEnc_length]; dsimp only
    have hr : B2 * S ^ d1 = 4 * (B1 * S ^ d1) + 10 * S ^ d1 := by dsimp only [B2]; ring
    omega
  have hRawTS : mRaw.spec.timeOf (a, fftTable (fM a)) ≤ (Cr * B2 ^ dr) * S ^ d2 ∧
      mRaw.spec.spaceOf (a, fftTable (fM a)) ≤ (Cr * B2 ^ dr) * S ^ d2 := by
    have hr := hRaw (a, fftTable (fM a))
    have hpow : ((pairBitEnc ea fftTableEnc (a, fftTable (fM a))).length + 1) ^ dr ≤ B2 ^ dr * S ^ (d1 * dr) := by
      calc _ ≤ (B2 * S ^ d1) ^ dr := Nat.pow_le_pow_left hRawInL dr
        _ = B2 ^ dr * (S ^ d1) ^ dr := mul_pow _ _ _
        _ = B2 ^ dr * S ^ (d1 * dr) := by rw [← pow_mul]
    have hSd2 : S ^ (d1 * dr) ≤ S ^ d2 := Nat.pow_le_pow_right hS1 (le_max_left _ _)
    have hB : Cr * ((pairBitEnc ea fftTableEnc (a, fftTable (fM a))).length + 1) ^ dr ≤ (Cr * B2 ^ dr) * S ^ d2 := by
      calc _ ≤ Cr * (B2 ^ dr * S ^ (d1 * dr)) := Nat.mul_le_mul_left Cr hpow
        _ = (Cr * B2 ^ dr) * S ^ (d1 * dr) := by ring
        _ ≤ (Cr * B2 ^ dr) * S ^ d2 := Nat.mul_le_mul_left _ hSd2
    exact ⟨le_trans hr.1 hB, le_trans hr.2 hB⟩
  have hOutL : (eb (fOut (a, fftTable (fM a)))).length ≤ (Cr * B2 ^ dr) * S ^ d2 :=
    le_trans (tm2Spec_output_length_le_spaceOf mRaw.spec (a, fftTable (fM a))) hRawTS.2
  have hFin := ArithSubroutines.comp_ts
    (TM2Spec.pair (TM2Spec.id ea) (TM2Spec.comp mGet.spec tmBuildFFTTable)) mRaw.spec a hPairB hRawTS
  have hSd1_d2 : S ^ d1 ≤ S ^ d2 := Nat.pow_le_pow_right hS1 (le_max_right _ _)
  have h1_d2 : 1 ≤ S ^ d2 := one_le_pow₀ hS1
  have hB1_d2 : B1 * S ^ d1 ≤ B1 * S ^ d2 := Nat.mul_le_mul_left B1 hSd1_d2
  have hB2_d2 : B2 * S ^ d1 ≤ B2 * S ^ d2 := Nat.mul_le_mul_left B2 hSd1_d2
  have hRing : C_all * S ^ d2 = 200 * (B1 * S ^ d2) + 200 * ((Cr * B2 ^ dr) * S ^ d2) +
      200 * (B2 * S ^ d2) + 20000 * S ^ d2 := by dsimp only [C_all]; ring
  exact ⟨hFin.1.trans (by omega), hFin.2.trans (by omega)⟩

end PrimeDirichletTM2.TM2.AffineCounting
