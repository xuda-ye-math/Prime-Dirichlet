import PrimeDirichletTM2.AffineCounting.CoupledBoxBijection
import PrimeDirichletTM2.AffineCounting.CoupledStageBuildersTM2
import PrimeDirichletTM2.AffineCounting.SmallRootPeelTM2
import PrimeDirichletTM2.BTNEngine.CircuitEvalTM2
import PrimeDirichletTM2.BTNEngine.QuadWeightsCore
import PrimeDirichletTM2.SubexpLeastPrime.S1CircuitTM2

/-!
# Constructive `FinTM2` Circuit Builders & `Σ_∅` Evaluator for Coupled `r`-Forms (`CoupledBoxCircuitTM2`)

Completes Paper Lemma 12(b) (Coupled `r`-form BTN circuit families for any fixed `r ≥ 1`):
1. Structural-recursion `PTM2` loop builders `ptmAffineFormsLoop` and `ptmCoordBoxLoop`, plus
   `ptmCoupledBoxDesignatedWires`.
2. Empty-subset (`I = ∅`, `Σ_∅`):
   - `[irreducible]` `tmBuildCoupledEmptyCircuit` & `tmBuildCoupledEmptyCircuit_poly`,
   - **`coupledEmptyEvalMachine_exists`**: genuine `FinTM2` with `TM2IODiscipline` on
     `encodeCoupledEvalInput` computing exact `(coupledEmptySet p.val.1 p.val.2).card` in bit time
     `2^(C_t * M / √(log M))` and working space `C_s * M ^ d_s` via `contractCircuitFamilyTM2 hBTN`.
3. Dyadic-box (`I ≠ ∅`, `Σ_I`):
   - `[irreducible]` `tmBuildCoupledBoxCircuit` emitting `(coupledBoxCircuitDesc a, coupledBoxDesignatedWires a)`
     & `tmBuildCoupledBoxCircuit_poly`,
   - **`coupledBoxCircuit_summary`**: unified summary theorem exporting `IsIndicator`, `AllWiresUsed`,
     raw `maxGateArity`, `normalizeFanout.maxDegree`, `edgeCount`, `nWires + gates.length`,
     support cardinality `≤ 2^(3 * r * M')`, designated wire bounds, and poly builder time/space,
     ready to plug straight into `BTNEngine.matrixChain_driver_tm2` in Stage B2.
-/

open scoped Classical
open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory
open PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines PrimeDirichletTM2.TM2.BTNEngine
open PrimeDirichletTM2.TM2.SubexpLeastPrime PrimeDirichletTM2.TM2.MultSummatory
open PrimeDirichletTM2.BTNMath PrimeDirichletTM2.BTNMath.CircuitState

namespace PrimeDirichletTM2.TM2.AffineCounting

set_option Elab.async false

/-! ## Section 1: Affine Spec Decoding Helpers & Recursive Loop Builders -/

private lemma flatMap_drop_take_block' {r w : ℕ} (blk : Fin r → List Bool)
    (hlen : ∀ i, (blk i).length = 2 * w + 1) (i : Fin r) :
    (((List.finRange r).flatMap blk).drop (i.val * (2 * w + 1))).take (2 * w + 1) = blk i := by
  have hsplit : List.finRange r = (List.finRange r).take i.val ++ [i] ++ (List.finRange r).drop (i.val + 1) := by
    have hlt : i.val < (List.finRange r).length := by simp
    have hget : (List.finRange r)[i.val] = i := by simp
    calc List.finRange r
        = (List.finRange r).take i.val ++ (List.finRange r).drop i.val := (List.take_append_drop i.val _).symm
      _ = (List.finRange r).take i.val ++ ((List.finRange r)[i.val] :: (List.finRange r).drop (i.val + 1)) := by
            rw [List.drop_eq_getElem_cons hlt]
      _ = (List.finRange r).take i.val ++ [i] ++ (List.finRange r).drop (i.val + 1) := by
            rw [hget]; simp [List.append_assoc]
  have hpreLen : (((List.finRange r).take i.val).flatMap blk).length = i.val * (2 * w + 1) := by
    rw [List.length_flatMap]
    have hmap : (((List.finRange r).take i.val).map (fun j => (blk j).length)) =
        List.replicate i.val (2 * w + 1) :=
      List.ext_getElem (by simp) fun m _ _ => by simp [hlen]
    rw [hmap, List.sum_replicate, smul_eq_mul]
  rw [hsplit, List.flatMap_append, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
  rw [← hpreLen, List.drop_left, List.take_left' (hlen i)]

private lemma affineSpec_decode_N' {r : ℕ} (hr : 1 ≤ r) (x : AffineSpec r) :
    let w := ((encodeAffineSpec x).length - r) / (2 * r + 1)
    w = x.M + 1 ∧ bitsToNatList ((encodeAffineSpec x).take w) = x.N := by
  have hw : ((encodeAffineSpec x).length - r) / (2 * r + 1) = x.M + 1 := by
    rw [encodeAffineSpec_length, Nat.add_sub_cancel, Nat.mul_div_right _ (by omega : 0 < 2 * r + 1)]
  refine ⟨hw, ?_⟩
  rw [hw]; unfold encodeAffineSpec
  rw [List.take_left' (fixedWidthBits_length (x.M + 1) x.N)]
  have hN : x.N < 2 ^ (x.M + 1) := by
    have := affineSpec_N_le_two_pow hr x
    have hpos : 1 ≤ 2 ^ x.M := one_le_pow₀ (by decide)
    rw [pow_succ]; omega
  exact bitsToNatList_fixedWidthBits hN

private lemma affineSpec_decode_block' {r : ℕ} (x : AffineSpec r) (i : Fin r) :
    affineDecodeBlock i.val (x.M + 1) (encodeAffineSpec x) = (x.a i, x.b i) := by
  set w := x.M + 1
  let blk : Fin r → List Bool := fun k =>
    fixedWidthBits w (x.a k) ++ [decide (x.b k < 0)] ++ fixedWidthBits w (x.b k).natAbs
  have hblen : ∀ k, (blk k).length = 2 * w + 1 := fun k => by
    simp only [blk, List.length_append, List.length_singleton, fixedWidthBits_length]; omega
  have hblock : ((encodeAffineSpec x).drop (w + i.val * (2 * w + 1))).take (2 * w + 1) = blk i := by
    unfold encodeAffineSpec
    rw [← List.drop_drop, List.drop_left' (fixedWidthBits_length w x.N)]
    exact flatMap_drop_take_block' blk hblen i
  have ha_slice : ((encodeAffineSpec x).drop (w + i.val * (2 * w + 1))).take w = fixedWidthBits w (x.a i) := by
    have h1 : (((encodeAffineSpec x).drop (w + i.val * (2 * w + 1))).take (2 * w + 1)).take w =
        ((encodeAffineSpec x).drop (w + i.val * (2 * w + 1))).take w := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    rw [← h1, hblock]; dsimp only [blk]
    rw [List.append_assoc, List.take_left' (fixedWidthBits_length w (x.a i))]
  have hneg_slice : ((encodeAffineSpec x).drop (w + i.val * (2 * w + 1) + w)).headD false = decide (x.b i < 0) := by
    have h1 : (((encodeAffineSpec x).drop (w + i.val * (2 * w + 1))).take (2 * w + 1)).drop w =
        ((encodeAffineSpec x).drop (w + i.val * (2 * w + 1) + w)).take (w + 1) := by
      rw [List.drop_take, List.drop_drop, show w + i.val * (2 * w + 1) + w = w + (w + i.val * (2 * w + 1)) by omega]
      congr 1; omega
    have h2 : (((encodeAffineSpec x).drop (w + i.val * (2 * w + 1))).take (2 * w + 1)).drop w =
        decide (x.b i < 0) :: fixedWidthBits w (x.b i).natAbs := by
      rw [hblock]; dsimp only [blk]
      rw [List.append_assoc, List.drop_left' (fixedWidthBits_length w (x.a i))]; rfl
    have h3 := congrArg (fun l => l.headD false) (h1.symm.trans h2)
    have hhead : (((encodeAffineSpec x).drop (w + i.val * (2 * w + 1) + w)).take (w + 1)).headD false =
        ((encodeAffineSpec x).drop (w + i.val * (2 * w + 1) + w)).headD false := by
      cases ((encodeAffineSpec x).drop (w + i.val * (2 * w + 1) + w)) <;> simp
    rw [hhead] at h3; exact h3
  have hb_slice : ((encodeAffineSpec x).drop (w + i.val * (2 * w + 1) + w + 1)).take w =
      fixedWidthBits w (x.b i).natAbs := by
    have h1 : (((encodeAffineSpec x).drop (w + i.val * (2 * w + 1))).take (2 * w + 1)).drop (w + 1) =
        ((encodeAffineSpec x).drop (w + i.val * (2 * w + 1) + w + 1)).take w := by
      rw [List.drop_take, List.drop_drop, ← Nat.add_assoc, show 2 * w + 1 - (w + 1) = w by omega]
    have h2 : (((encodeAffineSpec x).drop (w + i.val * (2 * w + 1))).take (2 * w + 1)).drop (w + 1) =
        fixedWidthBits w (x.b i).natAbs := by
      rw [hblock]; dsimp only [blk]
      have hlen1 : (fixedWidthBits w (x.a i) ++ [decide (x.b i < 0)]).length = w + 1 := by
        simp [fixedWidthBits_length]
      rw [List.drop_left' hlen1]
    exact h1.symm.trans h2
  have ha_lt : x.a i < 2 ^ w := by
    have hb := x.hbound i
    have hle : x.a i ≤ x.a i * x.N := Nat.le_mul_of_pos_right _ x.hN_pos
    have h2m : (x.a i : ℤ) ≤ (2 ^ x.M : ℤ) := by
      have : (x.a i : ℤ) ≤ (x.a i * x.N : ℤ) := by exact_mod_cast hle
      linarith [abs_nonneg (x.b i)]
    have hna : x.a i ≤ 2 ^ x.M := by exact_mod_cast h2m
    exact lt_of_le_of_lt hna (Nat.pow_lt_pow_right (by decide) (by omega))
  have hb_lt : (x.b i).natAbs < 2 ^ w := by
    have hb := x.hbound i
    have hle : |x.b i| ≤ (2 ^ x.M : ℤ) := by
      have : (0 : ℤ) ≤ (x.a i * x.N : ℤ) := by positivity
      linarith
    have hna : (x.b i).natAbs ≤ 2 ^ x.M := by
      have hcast : ((x.b i).natAbs : ℤ) = |x.b i| := Int.natCast_natAbs _
      have hle' : ((x.b i).natAbs : ℤ) ≤ ((2 ^ x.M : ℕ) : ℤ) := by rw [hcast]; exact_mod_cast hle
      exact_mod_cast hle'
    exact lt_of_le_of_lt hna (Nat.pow_lt_pow_right (by decide) (by omega))
  unfold affineDecodeBlock; dsimp only
  rw [ha_slice, hneg_slice, hb_slice, bitsToNatList_fixedWidthBits ha_lt, bitsToNatList_fixedWidthBits hb_lt]
  refine Prod.ext rfl ?_
  by_cases hneg : x.b i < 0
  · simp only [hneg, decide_true, ↓reduceIte]
    have h1 : ((x.b i).natAbs : ℤ) = -x.b i := Int.ofNat_natAbs_of_nonpos (le_of_lt hneg)
    omega
  · simp only [hneg, decide_false, Bool.false_eq_true, ↓reduceIte]
    have h1 : ((x.b i).natAbs : ℤ) = x.b i := Int.natAbs_of_nonneg (not_lt.mp hneg)
    omega

private noncomputable def ptmAffineDecodeBlock' (k : ℕ) :
    PTM2 (pairBitEnc natEnc boolListBitEnc) (pairBitEnc natEnc intBitEnc)
      (fun p => affineDecodeBlock k p.1 p.2) :=
  let pe := pairBitEnc natEnc boolListBitEnc
  let mW := PTM2.fst natEnc boolListBitEnc
  let mBits := PTM2.snd natEnc boolListBitEnc
  let mBlock := ((PTM2.const pe natEnc 2).pair mW).comp PTM2.natMul |>.comp (PTM2.addConst 1)
  let mOff := (mW.pair (((PTM2.const pe natEnc k).pair mBlock).comp PTM2.natMul)).comp PTM2.natAdd
  let mDrop0 := (mBits.pair mOff).comp ptmBoolListDrop
  let mAk := ((mDrop0.pair mW).comp ptmBoolListTake).comp ptmBitsToNatList
  let mOffW := (mOff.pair mW).comp PTM2.natAdd
  let mNeg := ((mBits.pair mOffW).comp ptmBoolListDrop).comp (PTM2.listHeadD boolBitEnc false)
  let mOffW1 := mOffW.comp (PTM2.addConst 1)
  let mBkAbs := (((mBits.pair mOffW1).comp ptmBoolListDrop).pair mW).comp ptmBoolListTake |>.comp ptmBitsToNatList
  let mBk := mNeg.cond (mBkAbs.comp ptmNegNatToInt) (mBkAbs.comp ptmNatToInt)
  (mAk.pair mBk).weaken (fun _ => rfl)
attribute [irreducible] ptmAffineDecodeBlock'

/-- Context for `rawAffineFormsLoop`:
`((bits, (w, Ymax)), ((js, wBus), tbl))`. -/
private abbrev AffLoopCtx := (List Bool × (ℕ × ℕ)) × ((List ℕ × List Bool) × FFTTable)
private abbrev affLoopCtxEnc : AffLoopCtx → List Bool :=
  pairBitEnc (pairBitEnc boolListBitEnc nat2Enc)
    (pairBitEnc (pairBitEnc BTNEngine.natListBitEnc boolListBitEnc) fftTableEnc)

/-- Pure raw mirror of `affineFormsLoop` parameterized by `(stride, offset)` so `yBus i` is
`busAt M' (1 + stride * i + offset)`. -/
private def rawAffineFormsLoop (stride offset : ℕ) (ctx : AffLoopCtx) (s0 : RawState) : ℕ → RawState
  | 0 => s0
  | k + 1 =>
    let prev := rawAffineFormsLoop stride offset ctx s0 k
    let bits := ctx.1.1; let w := ctx.1.2.1; let Ymax := ctx.1.2.2
    let js := ctx.2.1.1; let wBus := ctx.2.1.2; let M' := wBus.length; let tbl := ctx.2.2
    let ab := affineDecodeBlock k w bits
    let jk := js.getD k 0
    let nBus := rangeFrom 0 M'
    let yBus := rangeFrom ((1 + stride * k + offset) * M') M'
    rawAffineFormStage (((prev, wBus), ((Ymax, ab.1), (ab.2, jk))), ((nBus, yBus), tbl))

private lemma rawAffineFormsLoop_eq (stride offset : ℕ) {r : ℕ} (x : AffineSpec r) (j : Fin r → ℕ)
    (M' N : ℕ) (hj : ∀ i : Fin r, 1 ≤ j i ∧ j i ≤ x.M) (hM'_x : x.M + 1 ≤ M') (h2MN : 2 * M' ≤ N)
    (s0 : CircuitState) (hn0 : ∀ w ∈ busAt M' 0, w < s0.nWires)
    (hy0 : ∀ i : Fin r, ∀ w ∈ busAt M' (1 + stride * i.val + offset), w < s0.nWires) :
    ∀ (k : ℕ) (hk : k ≤ r),
      rawAffineFormsLoop stride offset
        (((encodeAffineSpec x, (x.M + 1, 2 ^ x.M)), ((List.ofFn j, List.replicate M' false), fftTable N)))
        (stateToRaw s0) k =
      stateToRaw (affineFormsLoop x j M' hj hM'_x (busAt M' 0)
        (fun i => busAt M' (1 + stride * i.val + offset))
        (busAt_length M' 0) (fun i => busAt_length M' (1 + stride * i.val + offset))
        s0 hn0 hy0 k hk).val
  | 0, _ => rfl
  | k + 1, hk => by
    unfold rawAffineFormsLoop affineFormsLoop; dsimp only
    rw [rawAffineFormsLoop_eq stride offset x j M' N hj hM'_x h2MN s0 hn0 hy0 k (by omega)]
    rw [List.length_replicate]
    let i0 : Fin r := ⟨k, hk⟩
    have hab : affineDecodeBlock k (x.M + 1) (encodeAffineSpec x) = (x.a i0, x.b i0) :=
      affineSpec_decode_block' x i0
    have hjk : (List.ofFn j).getD k 0 = j i0 := by
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
    have hnb : rangeFrom 0 M' = busAt M' 0 := by simp [busAt, rangeFrom]
    have hyb : rangeFrom ((1 + stride * k + offset) * M') M' = busAt M' (1 + stride * i0.val + offset) := rfl
    rw [hab, hjk, hnb, hyb]
    set prev := affineFormsLoop x j M' hj hM'_x (busAt M' 0) (fun i => busAt M' (1 + stride * i.val + offset))
      (busAt_length M' 0) (fun i => busAt_length M' (1 + stride * i.val + offset)) s0 hn0 hy0 k (by omega)
    exact rawAffineFormStage_eq prev.val M' (2 ^ x.M) (x.a i0) (x.b i0) (j i0) N
      (hj i0).1 (by have := x.hM_ge; omega) (le_trans (hj i0).2 (by omega)) h2MN
      (busAt M' 0) (busAt M' (1 + stride * i0.val + offset)) (busAt_length M' 0) (busAt_length M' _)
      (fun w hw => lt_of_lt_of_le (hn0 w hw) prev.property)
      (fun w hw => lt_of_lt_of_le (hy0 i0 w hw) prev.property)

private noncomputable def ptmAffineFormsLoop (stride offset : ℕ) :
    (k : ℕ) → PTM2 (pairBitEnc affLoopCtxEnc rawStateEnc) rawStateEnc
      (fun p => rawAffineFormsLoop stride offset p.1 p.2 k)
  | 0 => PTM2.snd affLoopCtxEnc rawStateEnc
  | k + 1 =>
    let inE := pairBitEnc affLoopCtxEnc rawStateEnc
    let mPrev := ptmAffineFormsLoop stride offset k
    let mCtx := PTM2.fst affLoopCtxEnc rawStateEnc
    let mC1 := mCtx.comp (PTM2.fst (pairBitEnc boolListBitEnc nat2Enc) (pairBitEnc (pairBitEnc BTNEngine.natListBitEnc boolListBitEnc) fftTableEnc))
    let mC2 := mCtx.comp (PTM2.snd (pairBitEnc boolListBitEnc nat2Enc) (pairBitEnc (pairBitEnc BTNEngine.natListBitEnc boolListBitEnc) fftTableEnc))
    let mBits := mC1.comp (PTM2.fst boolListBitEnc nat2Enc)
    let mWY := mC1.comp (PTM2.snd boolListBitEnc nat2Enc)
    let mW := mWY.comp (PTM2.fst natEnc natEnc); let mYmax := mWY.comp (PTM2.snd natEnc natEnc)
    let mJW := mC2.comp (PTM2.fst (pairBitEnc BTNEngine.natListBitEnc boolListBitEnc) fftTableEnc)
    let mTbl := mC2.comp (PTM2.snd (pairBitEnc BTNEngine.natListBitEnc boolListBitEnc) fftTableEnc)
    let mJs := mJW.comp (PTM2.fst BTNEngine.natListBitEnc boolListBitEnc)
    let mWBus := mJW.comp (PTM2.snd BTNEngine.natListBitEnc boolListBitEnc)
    let mM := mWBus.comp (PTM2.listLength boolBitEnc false)
    let mAB := (mW.pair mBits).comp (ptmAffineDecodeBlock' k)
    let mA := mAB.comp (PTM2.fst natEnc intBitEnc); let mB := mAB.comp (PTM2.snd natEnc intBitEnc)
    let mJk := (mJs.pair (PTM2.const inE natEnc k)).comp (PTM2.listGetD natEnc 0)
    let mNBus := ((PTM2.const inE natEnc 0).pair mWBus).comp ptmRangeFromBool
    let mYOff := ((PTM2.const inE natEnc (1 + stride * k + offset)).pair mM).comp PTM2.natMul
    let mYBus := (mYOff.pair mWBus).comp ptmRangeFromBool
    let mIn := ((mPrev.pair mWBus).pair ((mYmax.pair mA).pair (mB.pair mJk))).pair ((mNBus.pair mYBus).pair mTbl)
    (mIn.comp ptmAffineFormStage).weaken (fun _ => rfl)
attribute [irreducible] ptmAffineFormsLoop

/-- Context for `rawCoordBoxLoop`:
`((Ymax, wBus), ((mask, (ℓds, (ℓms, ℓys))), tbl))`. -/
private abbrev BoxLoopCtx :=
  (ℕ × List Bool) × ((List Bool × (List ℕ × (List ℕ × List ℕ))) × FFTTable)
private abbrev boxLoopCtxEnc : BoxLoopCtx → List Bool :=
  pairBitEnc (pairBitEnc natEnc boolListBitEnc)
    (pairBitEnc (pairBitEnc boolListBitEnc (pairBitEnc BTNEngine.natListBitEnc (pairBitEnc BTNEngine.natListBitEnc BTNEngine.natListBitEnc)))
      fftTableEnc)

/-- Pure raw mirror of `coordBoxLoop`. -/
private def rawCoordBoxLoop (ctx : BoxLoopCtx) (s0 : RawState) : ℕ → RawState
  | 0 => s0
  | k + 1 =>
    let prev := rawCoordBoxLoop ctx s0 k
    let Ymax := ctx.1.1; let wBus := ctx.1.2; let M' := wBus.length
    let mask := ctx.2.1.1; let ℓds := ctx.2.1.2.1; let ℓms := ctx.2.1.2.2.1; let ℓys := ctx.2.1.2.2.2
    let tbl := ctx.2.2
    let dBus := rangeFrom ((1 + 6 * k) * M') M'
    let hBus := rangeFrom ((1 + 6 * k + 1) * M') M'
    let mBus := rangeFrom ((1 + 6 * k + 2) * M') M'
    let yBus := rangeFrom ((1 + 6 * k + 3) * M') M'
    let uBus := rangeFrom ((1 + 6 * k + 4) * M') M'
    let vBus := rangeFrom ((1 + 6 * k + 5) * M') M'
    if mask.getD k false then
      rawCoordBoxStage (((prev, wBus), (Ymax, (ℓds.getD k 0, (ℓms.getD k 0, ℓys.getD k 0)))),
        (((dBus, hBus), ((mBus, yBus), (uBus, vBus))), tbl))
    else
      rawCoordInactiveStage (prev, ((dBus, hBus), (mBus, (uBus, vBus))))

private lemma rawCoordBoxLoop_eq {r : ℕ} (Ymax M' N : ℕ) (hM16 : 16 ≤ M') (hMN : M' ≤ N)
    (mask : Fin r → Bool) (ℓd ℓm ℓy : Fin r → ℕ)
    (hld : ∀ i, ℓd i < M') (hlm : ∀ i, ℓm i < M') (hly : ∀ i, ℓy i < M')
    (s0 : CircuitState) (hs0 : (1 + 6 * r) * M' ≤ s0.nWires) :
    ∀ (k : ℕ) (hk : k ≤ r),
      rawCoordBoxLoop
        ((Ymax, List.replicate M' false), ((List.ofFn mask, (List.ofFn ℓd, (List.ofFn ℓm, List.ofFn ℓy))), fftTable N))
        (stateToRaw s0) k =
      stateToRaw (coordBoxLoop Ymax M' mask ℓd ℓm ℓy s0 hs0 k hk).val
  | 0, _ => rfl
  | k + 1, hk => by
    unfold rawCoordBoxLoop coordBoxLoop; dsimp only
    rw [rawCoordBoxLoop_eq Ymax M' N hM16 hMN mask ℓd ℓm ℓy hld hlm hly s0 hs0 k (by omega)]
    rw [List.length_replicate]
    let i0 : Fin r := ⟨k, hk⟩
    have hm_get : (List.ofFn mask).getD k false = mask i0 := by
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
    have hld_get : (List.ofFn ℓd).getD k 0 = ℓd i0 := by
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
    have hlm_get : (List.ofFn ℓm).getD k 0 = ℓm i0 := by
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
    have hly_get : (List.ofFn ℓy).getD k 0 = ℓy i0 := by
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
    rw [hm_get, hld_get, hlm_get, hly_get]
    set prev := coordBoxLoop Ymax M' mask ℓd ℓm ℓy s0 hs0 k (by omega)
    have hbi : ∀ t < 6, ∀ w ∈ busAt M' (1 + 6 * i0.val + t), w < prev.val.nWires := fun t ht w hw =>
      lt_of_lt_of_le (busAt_bounds (k := 1 + 6 * r) (by dsimp only [i0]; omega) w hw) (le_trans hs0 prev.property)
    by_cases hm : mask ⟨k, hk⟩ = true
    · simp only [i0, hm, ↓reduceIte]
      exact rawCoordBoxStage_eq prev.val M' Ymax (ℓd i0) (ℓm i0) (ℓy i0) N hM16 hMN
        (hld i0) (hlm i0) (hly i0)
        (busAt M' (1 + 6 * k)) (busAt M' (1 + 6 * k + 1)) (busAt M' (1 + 6 * k + 2))
        (busAt M' (1 + 6 * k + 3)) (busAt M' (1 + 6 * k + 4)) (busAt M' (1 + 6 * k + 5))
        (busAt_length M' _) (busAt_length M' _) (busAt_length M' _)
        (busAt_length M' _) (busAt_length M' _) (busAt_length M' _)
        (hbi 0 (by omega)) (hbi 1 (by omega)) (hbi 2 (by omega))
        (hbi 3 (by omega)) (hbi 4 (by omega)) (hbi 5 (by omega))
    · have hmf : mask ⟨k, hk⟩ = false := Bool.eq_false_iff.mpr hm
      simp only [i0, hmf, Bool.false_eq_true, ↓reduceIte]
      exact rawCoordInactiveStage_eq prev.val
        (busAt M' (1 + 6 * k)) (busAt M' (1 + 6 * k + 1)) (busAt M' (1 + 6 * k + 2))
        (busAt M' (1 + 6 * k + 4)) (busAt M' (1 + 6 * k + 5))
        (hbi 0 (by omega)) (hbi 1 (by omega)) (hbi 2 (by omega))
        (hbi 4 (by omega)) (hbi 5 (by omega))

private noncomputable def ptmCoordBoxLoop :
    (k : ℕ) → PTM2 (pairBitEnc boxLoopCtxEnc rawStateEnc) rawStateEnc
      (fun p => rawCoordBoxLoop p.1 p.2 k)
  | 0 => PTM2.snd boxLoopCtxEnc rawStateEnc
  | k + 1 =>
    let inE := pairBitEnc boxLoopCtxEnc rawStateEnc
    let l3E := pairBitEnc BTNEngine.natListBitEnc (pairBitEnc BTNEngine.natListBitEnc BTNEngine.natListBitEnc)
    let mlE := pairBitEnc boolListBitEnc l3E
    let mPrev := ptmCoordBoxLoop k
    let mCtx := PTM2.fst boxLoopCtxEnc rawStateEnc
    let mYW := mCtx.comp (PTM2.fst (pairBitEnc natEnc boolListBitEnc) (pairBitEnc mlE fftTableEnc))
    let mMT := mCtx.comp (PTM2.snd (pairBitEnc natEnc boolListBitEnc) (pairBitEnc mlE fftTableEnc))
    let mYmax := mYW.comp (PTM2.fst natEnc boolListBitEnc)
    let mWBus := mYW.comp (PTM2.snd natEnc boolListBitEnc)
    let mML := mMT.comp (PTM2.fst mlE fftTableEnc); let mTbl := mMT.comp (PTM2.snd mlE fftTableEnc)
    let mMask := mML.comp (PTM2.fst boolListBitEnc l3E); let mL3 := mML.comp (PTM2.snd boolListBitEnc l3E)
    let mLds := mL3.comp (PTM2.fst BTNEngine.natListBitEnc (pairBitEnc BTNEngine.natListBitEnc BTNEngine.natListBitEnc))
    let mLmy := mL3.comp (PTM2.snd BTNEngine.natListBitEnc (pairBitEnc BTNEngine.natListBitEnc BTNEngine.natListBitEnc))
    let mLms := mLmy.comp (PTM2.fst BTNEngine.natListBitEnc BTNEngine.natListBitEnc)
    let mLys := mLmy.comp (PTM2.snd BTNEngine.natListBitEnc BTNEngine.natListBitEnc)
    let mM := mWBus.comp (PTM2.listLength boolBitEnc false)
    let mk := PTM2.const inE natEnc k
    let mAct := (mMask.pair mk).comp (PTM2.listGetD boolBitEnc false)
    let mLd := (mLds.pair mk).comp (PTM2.listGetD natEnc 0)
    let mLm := (mLms.pair mk).comp (PTM2.listGetD natEnc 0)
    let mLy := (mLys.pair mk).comp (PTM2.listGetD natEnc 0)
    let mkBus := fun off : ℕ =>
      (((PTM2.const inE natEnc off).pair mM).comp PTM2.natMul |>.pair mWBus).comp ptmRangeFromBool
    let mDBus := mkBus (1 + 6 * k); let mHBus := mkBus (1 + 6 * k + 1)
    let mMBus := mkBus (1 + 6 * k + 2); let mYBus := mkBus (1 + 6 * k + 3)
    let mUBus := mkBus (1 + 6 * k + 4); let mVBus := mkBus (1 + 6 * k + 5)
    let mBox := (((mPrev.pair mWBus).pair (mYmax.pair (mLd.pair (mLm.pair mLy)))).pair
      (((mDBus.pair mHBus).pair ((mMBus.pair mYBus).pair (mUBus.pair mVBus))).pair mTbl)).comp ptmCoordBoxStage
    let mInact := (mPrev.pair ((mDBus.pair mHBus).pair (mMBus.pair (mUBus.pair mVBus)))).comp ptmCoordInactiveStage
    (mAct.cond mBox mInact).weaken (fun p => by
      dsimp only
      by_cases h : p.1.2.1.1.getD k false = true <;>
        simp only [rawCoordBoxLoop, h, Bool.false_eq_true, ↓reduceIte, rangeFrom])
attribute [irreducible] ptmCoordBoxLoop

/-- Pure recursive builder for `coupledBoxDesignatedWires`. -/
private def rawCoupledBoxDesignatedWires (mask wBus : List Bool) : ℕ → List ℕ
  | 0 => []
  | k + 1 =>
    let M' := wBus.length
    rawCoupledBoxDesignatedWires mask wBus k ++
      if mask.getD k false then
        rangeFrom ((1 + 6 * k) * M') M' ++ rangeFrom ((1 + 6 * k + 1) * M') M' ++
        rangeFrom ((1 + 6 * k + 2) * M') M' ++ rangeFrom ((1 + 6 * k + 3) * M') M'
      else []

private lemma rawCoupledBoxDesignatedWires_eq {r M₀ : ℕ} (a : CoupledBoxInstance r M₀) :
    rawCoupledBoxDesignatedWires (List.ofFn a.mask) (List.replicate a.M' false) r =
      coupledBoxDesignatedWires a := by
  have hgen : ∀ (k : ℕ) (hk : k ≤ r),
      rawCoupledBoxDesignatedWires (List.ofFn a.mask) (List.replicate a.M' false) k =
        (((List.finRange r).take k).filter (fun i => a.mask i)).flatMap fun i =>
          busAt a.M' (1 + 6 * i.val) ++ busAt a.M' (1 + 6 * i.val + 1) ++
          busAt a.M' (1 + 6 * i.val + 2) ++ busAt a.M' (1 + 6 * i.val + 3) := by
    intro k hk; induction k with
    | zero => simp [rawCoupledBoxDesignatedWires]
    | succ k ih =>
      unfold rawCoupledBoxDesignatedWires
      rw [ih (by omega), List.length_replicate]
      have htake : (List.finRange r).take (k + 1) = (List.finRange r).take k ++ [⟨k, hk⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega), Option.toList_some]; simp
      rw [htake, List.filter_append, List.flatMap_append]
      have hget : (List.ofFn a.mask).getD k false = a.mask ⟨k, hk⟩ := by
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
      rw [hget]
      by_cases hm : a.mask ⟨k, hk⟩ = true
      · simp [hm, busAt, rangeFrom]
      · have hmf : a.mask ⟨k, hk⟩ = false := Bool.eq_false_iff.mpr hm
        simp [hmf]
  have h := hgen r le_rfl
  rw [List.take_of_length_le (by simp)] at h
  exact h

private noncomputable def ptmCoupledBoxDesignatedWires :
    (k : ℕ) → PTM2 (pairBitEnc boolListBitEnc boolListBitEnc) BTNEngine.natListBitEnc
      (fun p => rawCoupledBoxDesignatedWires p.1 p.2 k)
  | 0 => PTM2.listNil (pairBitEnc boolListBitEnc boolListBitEnc) natEnc
  | k + 1 =>
    let inE := pairBitEnc boolListBitEnc boolListBitEnc
    let mMask := PTM2.fst boolListBitEnc boolListBitEnc
    let mWBus := PTM2.snd boolListBitEnc boolListBitEnc
    let mM := mWBus.comp (PTM2.listLength boolBitEnc false)
    let mPrev := ptmCoupledBoxDesignatedWires k
    let mAct := (mMask.pair (PTM2.const inE natEnc k)).comp (PTM2.listGetD boolBitEnc false)
    let mkBus := fun off : ℕ =>
      (((PTM2.const inE natEnc off).pair mM).comp PTM2.natMul |>.pair mWBus).comp ptmRangeFromBool
    let mB01 := ((mkBus (1 + 6 * k)).pair (mkBus (1 + 6 * k + 1))).comp (PTM2.listAppend natEnc 0)
    let mB012 := (mB01.pair (mkBus (1 + 6 * k + 2))).comp (PTM2.listAppend natEnc 0)
    let mB0123 := (mB012.pair (mkBus (1 + 6 * k + 3))).comp (PTM2.listAppend natEnc 0)
    let mCur := mAct.cond mB0123 (PTM2.listNil inE natEnc)
    ((mPrev.pair mCur).comp (PTM2.listAppend natEnc 0)).weaken (fun p => by
      dsimp only
      by_cases h : p.1.getD k false = true <;>
        simp only [rawCoupledBoxDesignatedWires, h, Bool.false_eq_true, ↓reduceIte, rangeFrom])
attribute [irreducible] ptmCoupledBoxDesignatedWires

/-! ## Section 2: Coupled Empty-Subset (`I = ∅`) Builder & `coupledEmptyEvalMachine_exists` -/

private abbrev CoupledEmptyRawInst := (List Bool × (List ℕ × ℕ)) × List Bool
private abbrev coupledEmptyRawInstEnc : CoupledEmptyRawInst → List Bool :=
  pairBitEnc (pairBitEnc (fun l : List Bool => l) (pairBitEnc BTNEngine.natListBitEnc natEnc)) boolListBitEnc
private abbrev CoupledEmptyRawIn := CoupledEmptyRawInst × FFTTable
private abbrev coupledEmptyRawInEnc : CoupledEmptyRawIn → List Bool :=
  pairBitEnc coupledEmptyRawInstEnc fftTableEnc

private def coupledEmptyToRawInst {r M₀ : ℕ} (a : CoupledEmptyInstance r M₀) : CoupledEmptyRawInst :=
  ((encodeAffineSpec a.x, (List.ofFn a.j, a.M')), List.replicate a.M' false)

private def rawCoupledEmptyCircuit (r : ℕ) (q : CoupledEmptyRawIn) : RawCircuit :=
  let bits := q.1.1.1; let js := q.1.1.2.1; let M' := q.1.1.2.2; let wBus := q.1.2; let tbl := q.2
  let w := (bits.length - r) / (2 * r + 1)
  let N := bitsToNatList (bits.take w)
  let Ymax := twoPowCapped (w - 1) wBus
  let s0 : RawState := ((1 + r) * wBus.length, [])
  let nBus := rangeFrom 0 wBus.length
  let s1 := rawRange s0 nBus 1 N
  let s2 := rawAffineFormsLoop 1 0 (((bits, (w, Ymax)), ((js, wBus), tbl))) s1 r
  ((2 * M', s2.1), s2.2)

private lemma rawCoupledEmptyCircuit_eq {r M₀ : ℕ} (hr : 1 ≤ r) (a : CoupledEmptyInstance r M₀) :
    rawCoupledEmptyCircuit r (coupledEmptyToRawInst a, fftTable (2 * a.M')) =
      circuitDescToRaw (coupledEmptyCircuitDesc a) := by
  unfold rawCoupledEmptyCircuit coupledEmptyCircuitDesc coupledEmptyCircuitState
  dsimp only [coupledEmptyToRawInst]
  rw [stateToRaw_toCircuitDesc, List.length_replicate]
  rcases affineSpec_decode_N' hr a.x with ⟨hw, hN⟩
  rw [hN, hw]
  have hY : twoPowCapped (a.x.M + 1 - 1) (List.replicate a.M' false) = 2 ^ a.x.M := by
    unfold twoPowCapped; simp [show a.x.M + 1 - 1 = a.x.M by omega, show a.x.M ≤ a.M' by have := a.hM'_x; omega]
  rw [hY]
  set s0 := initBusState (1 + r) a.M'
  have hs0r : (((1 + r) * a.M', []) : RawState) = stateToRaw s0 := rfl
  have hnb : rangeFrom 0 a.M' = busAt a.M' 0 := by simp [busAt, rangeFrom]
  rw [hs0r, hnb, rawRange_eq s0 (busAt a.M' 0) (busAt_bounds (by omega)) 1 a.x.N]
  set s1 := rangeGadget s0 (busAt a.M' 0) (busAt_bounds (by omega)) 1 a.x.N
  have hs01 : s0.nWires ≤ s1.nWires := (rangeGadget_spec s0 (busAt a.M' 0) _ 1 a.x.N).1.1
  have hloop := rawAffineFormsLoop_eq 1 0 a.x a.j a.M' (2 * a.M') a.hj a.hM'_x le_rfl s1
    (fun w hw => lt_of_lt_of_le (busAt_bounds (k := 1 + r) (by omega) w hw) hs01)
    (fun i w hw => lt_of_lt_of_le (busAt_bounds (k := 1 + r) (by omega) w hw) hs01) r le_rfl
  have hfn : (fun i : Fin r => busAt a.M' (1 + 1 * i.val + 0)) = (fun i : Fin r => busAt a.M' (1 + i.val)) := by
    funext i; simp
  simp only [hfn] at hloop
  rw [hloop]

private noncomputable def ptmCoupledEmptyCircuitRaw (r : ℕ) :
    PTM2 coupledEmptyRawInEnc rawCircuitEnc (rawCoupledEmptyCircuit r) := by
  let jmE := pairBitEnc BTNEngine.natListBitEnc natEnc
  let hdrE := pairBitEnc (fun l : List Bool => l) jmE
  let mInst := PTM2.fst coupledEmptyRawInstEnc fftTableEnc
  let mTbl := PTM2.snd coupledEmptyRawInstEnc fftTableEnc
  let mHdr := mInst.comp (PTM2.fst hdrE boolListBitEnc)
  let mWBus := mInst.comp (PTM2.snd hdrE boolListBitEnc)
  let mBits := (mHdr.comp (PTM2.fst (fun l : List Bool => l) jmE)).comp ⟨tmRawBitsToBoolListBit, polyTM2_rawBitsToBoolListBit⟩
  let mJM := mHdr.comp (PTM2.snd (fun l : List Bool => l) jmE)
  let mJs := mJM.comp (PTM2.fst BTNEngine.natListBitEnc natEnc)
  let mM' := mJM.comp (PTM2.snd BTNEngine.natListBitEnc natEnc)
  let mBitsLen := mBits.comp (PTM2.listLength boolBitEnc false)
  let mW := (((mBitsLen.pair (PTM2.const coupledEmptyRawInEnc natEnc r)).comp PTM2.natSub).pair
    (PTM2.const coupledEmptyRawInEnc natEnc (2 * r + 1))).comp PTM2.natDiv
  let mN := ((mBits.pair mW).comp ptmBoolListTake).comp ptmBitsToNatList
  let mYmax := ((mW.comp (PTM2.subConst 1)).pair mWBus).comp ptmTwoPowCapped
  let mM := mWBus.comp (PTM2.listLength boolBitEnc false)
  let mNW0 := ((PTM2.const coupledEmptyRawInEnc natEnc (1 + r)).pair mM).comp PTM2.natMul
  let mS0 := mNW0.pair (PTM2.listNil coupledEmptyRawInEnc rawGateEnc)
  let mNBus := ((PTM2.const coupledEmptyRawInEnc natEnc 0).pair mWBus).comp ptmRangeFromBool
  let mS1 := (mS0.pair (mNBus.pair ((PTM2.const coupledEmptyRawInEnc natEnc 1).pair mN))).comp ptmRange
  let mCtx := (mBits.pair (mW.pair mYmax)).pair ((mJs.pair mWBus).pair mTbl)
  let mS2 := (mCtx.pair mS1).comp (ptmAffineFormsLoop 1 0 r)
  let mP := mM'.comp PTM2.natShiftL1
  exact ((mP.pair (mS2.comp (PTM2.fst natEnc rawGateListEnc))).pair
    (mS2.comp (PTM2.snd natEnc rawGateListEnc))).weaken (fun _ => rfl)
attribute [irreducible] ptmCoupledEmptyCircuitRaw

private noncomputable def ptmCoupledEmptyGet2M : PTM2 coupledEmptyRawInstEnc natEnc (fun p => 2 * p.1.2.2) :=
  let jmE := pairBitEnc BTNEngine.natListBitEnc natEnc
  let hdrE := pairBitEnc (fun l : List Bool => l) jmE
  (((PTM2.fst hdrE boolListBitEnc).comp (PTM2.snd (fun l : List Bool => l) jmE)).comp
    (PTM2.snd BTNEngine.natListBitEnc natEnc)).comp PTM2.natShiftL1
attribute [irreducible] ptmCoupledEmptyGet2M

private noncomputable def tmCoupledEmptyAttachFFT :
    TM2Spec coupledEmptyRawInstEnc coupledEmptyRawInEnc (fun p => (p, fftTable (2 * p.1.2.2))) :=
  TM2Spec.pair (TM2Spec.id coupledEmptyRawInstEnc) (TM2Spec.comp ptmCoupledEmptyGet2M.spec tmBuildFFTTable)
attribute [irreducible] tmCoupledEmptyAttachFFT

private lemma coupledEmptyCircuit_out_eq {r M₀ : ℕ} (hr : 1 ≤ r) (a : CoupledEmptyInstance r M₀) :
    rawCircuitEnc (rawCoupledEmptyCircuit r (coupledEmptyToRawInst a, fftTable (2 * (coupledEmptyToRawInst a).1.2.2))) =
      circuitDescEnc (coupledEmptyCircuitDesc a) := by
  unfold circuitDescEnc; exact congrArg rawCircuitEnc (rawCoupledEmptyCircuit_eq hr a)

/-- Constructive `[irreducible]` `FinTM2` circuit builder for `coupledEmptyCircuitDesc`. -/
noncomputable def tmBuildCoupledEmptyCircuit {r M₀ : ℕ} (hr : 1 ≤ r) :
    TM2Spec (eCoupledEmptyInst (r := r) (M₀ := M₀)) circuitDescEnc (coupledEmptyCircuitDesc (r := r) (M₀ := M₀)) :=
  tmReencOut
    (TM2Spec.comp (tmComap tmCoupledEmptyAttachFFT coupledEmptyToRawInst (fun _ => rfl))
      (ptmCoupledEmptyCircuitRaw r).spec)
    (coupledEmptyCircuitDesc (r := r) (M₀ := M₀))
    (coupledEmptyCircuit_out_eq hr)
attribute [irreducible] tmBuildCoupledEmptyCircuit

lemma tmBuildCoupledEmptyCircuit_poly (hL : Model.UnconditionalLinnik5) {r M₀ : ℕ}
    (hr : 1 ≤ r) (hM₀ : 16 ≤ M₀) :
    ∃ (C_b d_b : ℕ), ∀ a : CoupledEmptyInstance r M₀,
      (tmBuildCoupledEmptyCircuit (r := r) (M₀ := M₀) hr).timeOf a ≤ C_b * (r * a.M') ^ d_b ∧
      (tmBuildCoupledEmptyCircuit (r := r) (M₀ := M₀) hr).spaceOf a ≤ C_b * (r * a.M') ^ d_b := by
  obtain ⟨C, d, hB⟩ := attachFFT_comp_poly hL ptmCoupledEmptyGet2M (ptmCoupledEmptyCircuitRaw r)
    (coupledEmptyToRawInst (r := r) (M₀ := M₀)) (fun a => r * a.M')
    (fun a => le_trans (by have := le_trans hM₀ a.hM'; omega : 1 ≤ a.M') (Nat.le_mul_of_pos_left _ hr))
    100 (fun a => by
      have hb := (eCoupledEmptyInst_len_bounds hM₀ a).2
      have hMle : a.M' ≤ r * a.M' := Nat.le_mul_of_pos_left _ hr
      have h1 : (40 * r + 60) * a.M' = 40 * (r * a.M') + 60 * a.M' := by ring
      exact le_trans hb (by omega))
    2 (fun a => by have : a.M' ≤ r * a.M' := Nat.le_mul_of_pos_left _ hr; dsimp only [coupledEmptyToRawInst]; omega)
  refine ⟨C, d, fun a => ?_⟩
  have h := hB a
  unfold tmBuildCoupledEmptyCircuit
  rw [tmReencOut_timeOf, tmReencOut_spaceOf]
  have hcT : (TM2Spec.comp (tmComap tmCoupledEmptyAttachFFT coupledEmptyToRawInst (fun _ => rfl))
      (ptmCoupledEmptyCircuitRaw r).spec).timeOf a =
      (TM2Spec.comp tmCoupledEmptyAttachFFT (ptmCoupledEmptyCircuitRaw r).spec).timeOf (coupledEmptyToRawInst a) := by
    simp only [tm2Spec_comp_timeOf, tmComap_timeOf]
  have hcS : (TM2Spec.comp (tmComap tmCoupledEmptyAttachFFT coupledEmptyToRawInst (fun _ => rfl))
      (ptmCoupledEmptyCircuitRaw r).spec).spaceOf a =
      (TM2Spec.comp tmCoupledEmptyAttachFFT (ptmCoupledEmptyCircuitRaw r).spec).spaceOf (coupledEmptyToRawInst a) := by
    simp only [TM2Spec.comp, tmComap_spaceOf]; rfl
  rw [hcT, hcS]; unfold tmCoupledEmptyAttachFFT; exact h

/-- Lift `CoupledEvalInput r` to `CoupledEmptyInstance r M₀` with `M' = x.M + 1 + M₀`. -/
def coupledEvalToEmptyInst {r : ℕ} (M₀ : ℕ) (p : CoupledEvalInput r) : CoupledEmptyInstance r M₀ where
  x := p.val.1
  j := p.val.2
  M' := p.val.1.M + 1 + M₀
  hj := p.property
  hM'_x := by omega
  hM' := by omega

private abbrev EvalRawIn := List Bool × List ℕ
private abbrev evalRawInEnc : EvalRawIn → List Bool :=
  pairBitEnc (fun l : List Bool => l) BTNEngine.natListBitEnc

private noncomputable def ptmEvalGetM' (r M₀ : ℕ) :
    PTM2 evalRawInEnc natEnc (fun q => (q.1.length - r) / (2 * r + 1) + M₀) :=
  let mBits := (PTM2.fst (fun l : List Bool => l) BTNEngine.natListBitEnc).comp
    ⟨tmRawBitsToBoolListBit, polyTM2_rawBitsToBoolListBit⟩
  let mLen := mBits.comp (PTM2.listLength boolBitEnc false)
  let mW := (((mLen.pair (PTM2.const evalRawInEnc natEnc r)).comp PTM2.natSub).pair
    (PTM2.const evalRawInEnc natEnc (2 * r + 1))).comp PTM2.natDiv
  (mW.pair (PTM2.const evalRawInEnc natEnc M₀)).comp PTM2.natAdd
attribute [irreducible] ptmEvalGetM'

private noncomputable def ptmEvalPackEmpty :
    PTM2 (pairBitEnc evalRawInEnc boolListBitEnc) coupledEmptyRawInstEnc
      (fun q => ((q.1.1, (q.1.2, q.2.length)), q.2)) :=
  let m1 := PTM2.fst evalRawInEnc boolListBitEnc
  let mZ := PTM2.snd evalRawInEnc boolListBitEnc
  let mRaw := m1.comp (PTM2.fst (fun l : List Bool => l) BTNEngine.natListBitEnc)
  let mJs := m1.comp (PTM2.snd (fun l : List Bool => l) BTNEngine.natListBitEnc)
  let mLen := mZ.comp (PTM2.listLength boolBitEnc false)
  (mRaw.pair (mJs.pair mLen)).pair mZ
attribute [irreducible] ptmEvalPackEmpty

private noncomputable def tmEvalToEmptyRaw (r M₀ : ℕ) :
    TM2Spec evalRawInEnc coupledEmptyRawInstEnc
      (fun q =>
        let z := List.replicate ((q.1.length - r) / (2 * r + 1) + M₀) false
        ((q.1, (q.2, z.length)), z)) :=
  TM2Spec.comp
    (TM2Spec.pair (TM2Spec.id evalRawInEnc) (TM2Spec.comp (ptmEvalGetM' r M₀).spec tmReplicateFalse))
    ptmEvalPackEmpty.spec
attribute [irreducible] tmEvalToEmptyRaw

private noncomputable def tmCoupledEvalToEmptyInst {r : ℕ} (hr : 1 ≤ r) (M₀ : ℕ) :
    TM2Spec (encodeCoupledEvalInput (r := r)) (eCoupledEmptyInst (r := r) (M₀ := M₀))
      (coupledEvalToEmptyInst M₀) :=
  tmReencOut
    (tmComap (tmEvalToEmptyRaw r M₀) (fun p : CoupledEvalInput r => (encodeAffineSpec p.val.1, List.ofFn p.val.2))
      (fun _ => rfl))
    (coupledEvalToEmptyInst M₀)
    (fun p => by
      have hw := (affineSpec_decode_N' hr p.val.1).1
      change coupledEmptyRawInstEnc
        ((encodeAffineSpec p.val.1, (List.ofFn p.val.2,
          (List.replicate (((encodeAffineSpec p.val.1).length - r) / (2 * r + 1) + M₀) false).length)),
         List.replicate (((encodeAffineSpec p.val.1).length - r) / (2 * r + 1) + M₀) false) =
        eCoupledEmptyInst (coupledEvalToEmptyInst M₀ p)
      rw [hw, List.length_replicate]; rfl)
attribute [irreducible] tmCoupledEvalToEmptyInst

private lemma tmCoupledEvalToEmptyInst_poly {r : ℕ} (hr : 1 ≤ r) (M₀ : ℕ) :
    ∃ (C_q d_q : ℕ), ∀ p : CoupledEvalInput r,
      (tmCoupledEvalToEmptyInst hr M₀).timeOf p ≤ C_q * p.val.1.M ^ d_q ∧
      (tmCoupledEvalToEmptyInst hr M₀).spaceOf p ≤ C_q * p.val.1.M ^ d_q := by
  obtain ⟨Cr, dr, hRep⟩ := tmReplicateFalse_poly
  obtain ⟨Cg, dg, hGet⟩ := (ptmEvalGetM' r M₀).poly
  obtain ⟨Cp, dp, hPack⟩ := ptmEvalPackEmpty.poly
  let C_in := 16 * r + 20
  let C_m := M₀ + 2
  let B1 := (C_in + 1) ^ dg * Cg + (C_m + 1) ^ dr * Cr + C_in + C_m + 10
  let d1 := max (max dg dr) 1
  let B2 := 4 * B1 + 10
  let d2 := max (d1 * dp) d1
  let C_all := 200 * (B1 + Cp * B2 ^ dp + B2 + 100)
  refine ⟨C_all, d2, fun p => ?_⟩
  set q : EvalRawIn := (encodeAffineSpec p.val.1, List.ofFn p.val.2)
  set S := p.val.1.M
  have hS3 : 3 ≤ S := p.val.1.hM_ge
  have hS1 : 1 ≤ S := by omega
  have hInL : (evalRawInEnc q).length ≤ C_in * S := by
    have h1 := encodeCoupledEvalInput_length_le p; have hr1 : 1 ≤ r := hr
    change (encodeCoupledEvalInput p).length ≤ (16 * r + 20) * S; nlinarith
  have hw := (affineSpec_decode_N' hr p.val.1).1
  have hFM : (q.1.length - r) / (2 * r + 1) + M₀ ≤ C_m * S := by
    change ((encodeAffineSpec p.val.1).length - r) / (2 * r + 1) + M₀ ≤ (M₀ + 2) * S
    rw [hw]; nlinarith
  have hS_d1 : S ≤ S ^ d1 := by
    have h := Nat.pow_le_pow_right hS1 (le_max_right (max dg dr) 1)
    simpa only [pow_one] using h
  have h1_d1 : 1 ≤ S ^ d1 := one_le_pow₀ hS1
  have hGetTS : (ptmEvalGetM' r M₀).spec.timeOf q ≤ B1 * S ^ d1 ∧ (ptmEvalGetM' r M₀).spec.spaceOf q ≤ B1 * S ^ d1 := by
    have hg := hGet q
    have h1 : (evalRawInEnc q).length + 1 ≤ (C_in + 1) * S := by
      have : (C_in + 1) * S = C_in * S + S := by ring
      omega
    have h4 : Cg * ((evalRawInEnc q).length + 1) ^ dg ≤ B1 * S ^ d1 := by
      calc _ ≤ Cg * ((C_in + 1) ^ dg * S ^ dg) := Nat.mul_le_mul_left Cg (by rw [← mul_pow]; exact Nat.pow_le_pow_left h1 dg)
        _ = ((C_in + 1) ^ dg * Cg) * S ^ dg := by ring
        _ ≤ B1 * S ^ d1 := Nat.mul_le_mul (by dsimp only [B1]; omega) (Nat.pow_le_pow_right hS1 (le_trans (le_max_left _ _) (le_max_left _ _)))
    exact ⟨le_trans hg.1 h4, le_trans hg.2 h4⟩
  set mVal := (q.1.length - r) / (2 * r + 1) + M₀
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
  have hInL_d1 : (evalRawInEnc q).length ≤ B1 * S ^ d1 := le_trans hInL (Nat.mul_le_mul (by dsimp only [B1]; omega) hS_d1)
  have hMidL_d1 : (natEnc mVal).length ≤ B1 * S ^ d1 :=
    le_trans (le_trans (natEnc_length_le_self _) hFM) (Nat.mul_le_mul (by dsimp only [B1]; omega) hS_d1)
  have hRepL_d1 : (boolListBitEnc (List.replicate mVal false)).length ≤ B1 * S ^ d1 :=
    le_trans (tm2Spec_output_length_le_spaceOf tmReplicateFalse mVal) hRepTS.2
  have hComp1 := ArithSubroutines.comp_ts (ptmEvalGetM' r M₀).spec tmReplicateFalse q hGetTS hRepTS
  dsimp only [mVal] at hComp1 hMidL_d1 hRepL_d1
  have hComp1B : (TM2Spec.comp (ptmEvalGetM' r M₀).spec tmReplicateFalse).timeOf q ≤ 16 * (B1 * S ^ d1) + 18 ∧
      (TM2Spec.comp (ptmEvalGetM' r M₀).spec tmReplicateFalse).spaceOf q ≤ 7 * (B1 * S ^ d1) + 1 :=
    ⟨hComp1.1.trans (by omega), hComp1.2.trans (by omega)⟩
  have hPair := ArithSubroutines.pair_ts (TM2Spec.id evalRawInEnc) (TM2Spec.comp (ptmEvalGetM' r M₀).spec tmReplicateFalse) q
    ⟨le_rfl, le_rfl⟩ hComp1B
  simp only [tm2Spec_id_timeOf, tm2Spec_id_spaceOf] at hPair
  have hPairB : (TM2Spec.pair (TM2Spec.id evalRawInEnc) (TM2Spec.comp (ptmEvalGetM' r M₀).spec tmReplicateFalse)).timeOf q ≤ 54 * (B1 * S ^ d1) + 70 ∧
      (TM2Spec.pair (TM2Spec.id evalRawInEnc) (TM2Spec.comp (ptmEvalGetM' r M₀).spec tmReplicateFalse)).spaceOf q ≤ 18 * (B1 * S ^ d1) + 5 :=
    ⟨hPair.1.trans (by omega), hPair.2.trans (by omega)⟩
  have hPackInL : (pairBitEnc evalRawInEnc boolListBitEnc (q, List.replicate mVal false)).length + 1 ≤ B2 * S ^ d1 := by
    rw [pairBitEnc_length]; dsimp only [mVal]
    have hr' : B2 * S ^ d1 = 4 * (B1 * S ^ d1) + 10 * S ^ d1 := by dsimp only [B2]; ring
    omega
  have hPackTS : ptmEvalPackEmpty.spec.timeOf (q, List.replicate mVal false) ≤ (Cp * B2 ^ dp) * S ^ d2 ∧
      ptmEvalPackEmpty.spec.spaceOf (q, List.replicate mVal false) ≤ (Cp * B2 ^ dp) * S ^ d2 := by
    have hp' := hPack (q, List.replicate mVal false)
    have hB : Cp * ((pairBitEnc evalRawInEnc boolListBitEnc (q, List.replicate mVal false)).length + 1) ^ dp ≤ (Cp * B2 ^ dp) * S ^ d2 := by
      calc _ ≤ Cp * ((B2 * S ^ d1) ^ dp) := Nat.mul_le_mul_left Cp (Nat.pow_le_pow_left hPackInL dp)
        _ = (Cp * B2 ^ dp) * S ^ (d1 * dp) := by rw [mul_pow, ← pow_mul]; ring
        _ ≤ (Cp * B2 ^ dp) * S ^ d2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hS1 (le_max_left _ _))
    exact ⟨le_trans hp'.1 hB, le_trans hp'.2 hB⟩
  have hOutL : (coupledEmptyRawInstEnc ((q.1, (q.2, (List.replicate mVal false).length)), List.replicate mVal false)).length ≤ (Cp * B2 ^ dp) * S ^ d2 :=
    le_trans (tm2Spec_output_length_le_spaceOf ptmEvalPackEmpty.spec (q, List.replicate mVal false)) hPackTS.2
  have hFin := ArithSubroutines.comp_ts
    (TM2Spec.pair (TM2Spec.id evalRawInEnc) (TM2Spec.comp (ptmEvalGetM' r M₀).spec tmReplicateFalse)) ptmEvalPackEmpty.spec q hPairB hPackTS
  have hSd1_d2 : S ^ d1 ≤ S ^ d2 := Nat.pow_le_pow_right hS1 (le_max_right _ _)
  have h1_d2 : 1 ≤ S ^ d2 := one_le_pow₀ hS1
  have hB1_d2 : B1 * S ^ d1 ≤ B1 * S ^ d2 := Nat.mul_le_mul_left B1 hSd1_d2
  have hB2_d2 : B2 * S ^ d1 ≤ B2 * S ^ d2 := Nat.mul_le_mul_left B2 hSd1_d2
  have hRing : C_all * S ^ d2 = 200 * (B1 * S ^ d2) + 200 * ((Cp * B2 ^ dp) * S ^ d2) + 200 * (B2 * S ^ d2) + 20000 * S ^ d2 := by dsimp only [C_all]; ring
  unfold tmCoupledEvalToEmptyInst
  rw [tmReencOut_timeOf, tmReencOut_spaceOf, tmComap_timeOf, tmComap_spaceOf]
  unfold tmEvalToEmptyRaw
  dsimp only [mVal] at hFin hPackInL hOutL
  exact ⟨hFin.1.trans (by omega), hFin.2.trans (by omega)⟩

private lemma coupledEmpty_time_space_bound {r M₀ A_t d_t A_s d_s Cq dq M_val S : ℕ}
    {c_t C_t : ℝ} (hr : 1 ≤ r) (hM3 : 3 ≤ M_val) (hS2 : 2 ≤ S) (hM_le_S : M_val ≤ S)
    (hS_lin : S ≤ r * M_val + r * (M₀ + 1)) (hc_pos : 0 < c_t)
    (hAbs : ∀ M S' : ℕ, 2 ≤ M → 2 ≤ S' → S' ≤ r * M + r * (M₀ + 1) →
      ((100 * (A_t + Cq + 100 * (r + 10)) : ℕ) : ℝ) * (S' : ℝ) ^ (max (max d_t dq) (max d_s 2)) *
        (2 : ℝ) ^ (c_t * (S' : ℝ) / Real.sqrt (Real.log (S' : ℝ))) ≤
      (2 : ℝ) ^ (C_t * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))))
    {tInst sInst tQ sQ inL midL outL : ℕ}
    (htInst : (tInst : ℝ) ≤ (A_t : ℝ) * (S : ℝ) ^ d_t * (2 : ℝ) ^ (c_t * (S : ℝ) / Real.sqrt (Real.log (S : ℝ))))
    (hsInst : sInst ≤ A_s * S ^ d_s) (htQ : tQ ≤ Cq * M_val ^ dq) (hsQ : sQ ≤ Cq * M_val ^ dq)
    (hInL : inL ≤ (16 * r + 20) * M_val) (hMidL : midL ≤ 100 * S) (hOutL : outL ≤ M_val + 1) :
    let d_all := max (max d_t dq) (max d_s 2)
    let C_s := 100 * (A_s + Cq + 100 * r + 100) * (r * (M₀ + 3)) ^ (d_all + 1)
    ((2 * (2 * tQ + 2 * tInst + 4 * inL + 4 * midL + 4 * outL + 18) + 4 * inL + 4 * outL + 12 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (C_t * (M_val : ℝ) / Real.sqrt (Real.log (M_val : ℝ))) ∧
    max (sQ + sInst + 2 * inL + midL + 2 * outL + 1) (max inL outL) + 1 + inL + outL ≤ C_s * M_val ^ (d_all + 1) := by
  intro d_all C_s
  have hM1 : 1 ≤ M_val := by omega
  have hS_mul : S ≤ (r * (M₀ + 3)) * M_val := by
    have h1 : r * (M₀ + 1) ≤ r * (M₀ + 2) * M_val :=
      le_trans (Nat.mul_le_mul_left r (by omega)) (Nat.le_mul_of_pos_right _ hM1)
    have h' : (r * (M₀ + 3)) * M_val = r * M_val + r * (M₀ + 2) * M_val := by ring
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
    have hRest_nat : 4 * tQ + 12 * inL + 8 * midL + 12 * outL + 48 ≤ (4 * Cq + 400 * r + 2000) * S ^ d_all := by
      have h1pow : 1 ≤ S ^ d_all := one_le_pow₀ (by omega)
      have hCq : Cq * M_val ^ dq ≤ Cq * S ^ d_all := Nat.mul_le_mul_left Cq hQpow_le
      have hInS' : 12 * inL ≤ (192 * r + 240) * S ^ d_all := by
        have h' : 12 * ((16 * r + 20) * S) = (192 * r + 240) * S := by ring
        exact le_trans (Nat.mul_le_mul_left 12 (le_trans hInL (Nat.mul_le_mul_left _ hM_le_S))) (by rw [h']; exact Nat.mul_le_mul_left _ hS1_le)
      have hring : (4 * Cq + 400 * r + 2000) * S ^ d_all =
          4 * (Cq * S ^ d_all) + (192 * r + 240) * S ^ d_all + 208 * r * S ^ d_all + 1760 * S ^ d_all := by ring
      omega
    have hRest_r : ((4 * tQ + 12 * inL + 8 * midL + 12 * outL + 48 : ℕ) : ℝ) ≤
        ((4 * Cq + 400 * r + 2000 : ℕ) : ℝ) * (S : ℝ) ^ d_all * (2 : ℝ) ^ (c_t * (S : ℝ) / Real.sqrt (Real.log (S : ℝ))) := by
      have hcast : ((4 * tQ + 12 * inL + 8 * midL + 12 * outL + 48 : ℕ) : ℝ) ≤ ((4 * Cq + 400 * r + 2000 : ℕ) : ℝ) * (S : ℝ) ^ d_all := by exact_mod_cast hRest_nat
      have hnn : (0 : ℝ) ≤ ((4 * Cq + 400 * r + 2000 : ℕ) : ℝ) * (S : ℝ) ^ d_all := by positivity
      nlinarith only [hcast, hExp_ge1, hnn]
    have h1 : ((2 * (2 * tQ + 2 * tInst + 4 * inL + 4 * midL + 4 * outL + 18) + 4 * inL + 4 * outL + 12 : ℕ) : ℝ) =
        4 * (tInst : ℝ) + ((4 * tQ + 12 * inL + 8 * midL + 12 * outL + 48 : ℕ) : ℝ) := by push_cast; ring
    have hcoeff : (4 : ℝ) * (A_t : ℝ) + ((4 * Cq + 400 * r + 2000 : ℕ) : ℝ) ≤ ((100 * (A_t + Cq + 100 * (r + 10)) : ℕ) : ℝ) := by push_cast; linarith
    have hfac_nn : (0 : ℝ) ≤ (S : ℝ) ^ d_all * (2 : ℝ) ^ (c_t * (S : ℝ) / Real.sqrt (Real.log (S : ℝ))) := by positivity
    exact le_trans (by nlinarith only [h1, hInst_r, hRest_r, hcoeff, hfac_nn]) (hAbs M_val S (by omega) hS2 hS_lin)
  · set U := (r * (M₀ + 3)) ^ (d_all + 1) * M_val ^ (d_all + 1)
    have hrM1 : 1 ≤ r * (M₀ + 3) := by nlinarith
    have hSpow_s : S ^ d_s ≤ U := by
      have h1 := Nat.pow_le_pow_left hS_mul d_s; rw [mul_pow] at h1
      exact le_trans h1 (Nat.mul_le_mul (Nat.pow_le_pow_right hrM1 (by dsimp only [d_all]; omega)) (Nat.pow_le_pow_right hM1 (by dsimp only [d_all]; omega)))
    have hQpow_s : M_val ^ dq ≤ U := le_trans (Nat.pow_le_pow_right hM1 (by dsimp only [d_all]; omega)) (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hrM1))
    have hM_s : M_val ≤ U := le_trans (by simpa only [pow_one] using Nat.pow_le_pow_right hM1 (show 1 ≤ d_all + 1 by omega)) (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hrM1))
    have hS_s : S ≤ U := le_trans hS_mul (Nat.mul_le_mul (by simpa only [pow_one] using Nat.pow_le_pow_right hrM1 (show 1 ≤ d_all + 1 by omega)) (by simpa only [pow_one] using Nat.pow_le_pow_right hM1 (show 1 ≤ d_all + 1 by omega)))
    have hU1 : 1 ≤ U := le_trans hM1 hM_s
    have hInU : inL ≤ (16 * r + 20) * U := le_trans hInL (Nat.mul_le_mul_left _ hM_s)
    have hCsU : C_s * M_val ^ (d_all + 1) = 100 * (A_s * U) + 100 * (Cq * U) + 10000 * (r * U) + 10000 * U := by dsimp only [C_s, U]; ring
    have hAs : sInst ≤ A_s * U := le_trans hsInst (Nat.mul_le_mul_left A_s hSpow_s)
    have hCq : sQ ≤ Cq * U := le_trans hsQ (Nat.mul_le_mul_left Cq hQpow_s)
    have h16r : (16 * r + 20) * U = 16 * (r * U) + 20 * U := by ring
    rw [hCsU]; omega

/-- **Paper Lemma 12(b), `I = ∅` (`Σ_∅` exact evaluator)**:
Given `Model.BTNOracleTM2` and `Model.UnconditionalLinnik5`, for every fixed `r ≥ 1`, there exists
a genuine `FinTM2` machine with `TM2IODiscipline` on `encodeCoupledEvalInput` computing exact
`(coupledEmptySet p.val.1 p.val.2).card` in bit time `2^(C_t * M / √(log M))` and working space
`C_s * M ^ d_s`. -/
theorem coupledEmptyEvalMachine_exists (hBTN : Model.BTNOracleTM2) (hL : Model.UnconditionalLinnik5)
    {r : ℕ} (hr : 1 ≤ r) :
    ∃ (M : TM2Spec (encodeCoupledEvalInput (r := r)) natEnc (fun p => (coupledEmptySet p.val.1 p.val.2).card))
      (C_t : ℝ) (C_s d_s : ℕ),
      0 < C_t ∧
      Model.TM2IODiscipline M.tm ∧
      ∀ p : CoupledEvalInput r,
        (M.timeOf p : ℝ) ≤ (2 : ℝ) ^ (C_t * (p.val.1.M : ℝ) / Real.sqrt (Real.log (p.val.1.M : ℝ))) ∧
        M.spaceOf p ≤ C_s * p.val.1.M ^ d_s := by
  obtain ⟨M₀, C_edge, hM₀_1024, hCedge, hBnd⟩ := coupledEmptyCircuitDesc_bounds hL hr
  have hM₀ : 16 ≤ M₀ := by omega
  obtain ⟨Cb, db, hBuild⟩ := tmBuildCoupledEmptyCircuit_poly hL hr hM₀
  have hNonempty : ∀ a : CoupledEmptyInstance r M₀,
      0 < (coupledEmptyCircuitDesc a).nWires ∨ 0 < (coupledEmptyCircuitDesc a).gates.length := fun a =>
    Or.inl (lt_of_lt_of_le (by change 0 < (1 + r) * a.M'; have := le_trans hM₀ a.hM'; nlinarith)
      (coupledEmptyCircuitState_extends hL a).1)
  obtain ⟨M_inst, c_t, A_t, d_t, A_s, d_s, hc_pos, _, hInst⟩ :=
    contractCircuitFamilyTM2 hBTN
      (α := CoupledEmptyInstance r M₀) (eInst := eCoupledEmptyInst) (size := fun a => r * a.M')
      (fun a => le_trans (by have := le_trans hM₀ a.hM'; omega : 2 ≤ a.M') (Nat.le_mul_of_pos_left _ hr))
      100 1 (fun a => by
        simp only [pow_one]
        have hb := (eCoupledEmptyInst_len_bounds hM₀ a).2
        have hMle : a.M' ≤ r * a.M' := Nat.le_mul_of_pos_left _ hr
        have h1 : (40 * r + 60) * a.M' = 40 * (r * a.M') + 60 * a.M' := by ring
        exact le_trans hb (by omega))
      (coupledEmptyCircuitDesc (r := r) (M₀ := M₀)) (tmBuildCoupledEmptyCircuit hr)
      Cb db Cb db (fun a => (hBuild a).1) (fun a => (hBuild a).2)
      (coupledEmptyCircuitDesc_allWiresUsed hr hM₀) hNonempty
      (2 * C_edge) 1 (fun a => by simpa only [pow_one] using (hBnd a).2.2.2.2.1)
      (fun a => by change 1 ≤ 2 * a.M'; have := le_trans hM₀ a.hM'; omega)
      ((3 * C_edge : ℕ) : ℝ) (by positivity)
      (fun a => by exact_mod_cast (hBnd a).2.1)
      (fun a => (hBnd a).2.2.2.1)
      (fun a => by
        change ((2 * a.M' : ℕ) : ℝ) ≤ ((3 * C_edge : ℕ) : ℝ) * ((r * a.M' : ℕ) : ℝ)
        have hMle : a.M' ≤ r * a.M' := Nat.le_mul_of_pos_left _ hr
        have hnat : 2 * a.M' ≤ 3 * C_edge * (r * a.M') := by nlinarith
        exact_mod_cast hnat)
  obtain ⟨Cq, dq, hQ⟩ := tmCoupledEvalToEmptyInst_poly hr M₀
  let M_raw := TM2Spec.comp (tmCoupledEvalToEmptyInst hr M₀) M_inst
  have hfg : ∀ p : CoupledEvalInput r,
      (coupledEmptyCircuitDesc (coupledEvalToEmptyInst M₀ p)).evalWireSum.val =
        (coupledEmptySet p.val.1 p.val.2).card := fun p =>
    coupledEmptyCircuitDesc_evalWireSum hL hr hM₀ (coupledEvalToEmptyInst M₀ p)
  let M_comp : TM2Spec (encodeCoupledEvalInput (r := r)) natEnc (fun p => (coupledEmptySet p.val.1 p.val.2).card) :=
    M_raw.weaken hfg M_raw.timeOf M_raw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)
  let M_io := tm2SpecToStrictIO_perInstance M_comp
  let M : TM2Spec (encodeCoupledEvalInput (r := r)) natEnc (fun p => (coupledEmptySet p.val.1 p.val.2).card) :=
    TM2Spec.of_perInstanceOutputs M_io.machine M_io.io M_io.timeOf M_io.spaceOf (fun p => ⟨M_io.runs p⟩)
  let d_all := max (max d_t dq) (max d_s 2)
  let A_time := 100 * (A_t + Cq + 100 * (r + 10))
  obtain ⟨C_t, hCt_pos, hAbs⟩ := subexp_time_absorb A_time d_all c_t hc_pos r (r * (M₀ + 1))
  let C_s := 100 * (A_s + Cq + 100 * r + 100) * (r * (M₀ + 3)) ^ (d_all + 1)
  refine ⟨M, C_t, C_s, d_all + 1, hCt_pos, M_io.io, fun p => ?_⟩
  set a := coupledEvalToEmptyInst M₀ p
  set S := r * a.M'
  have hM3 : 3 ≤ p.val.1.M := p.val.1.hM_ge
  have hS2 : 2 ≤ S := le_trans (by have := le_trans hM₀ a.hM'; omega : 2 ≤ a.M') (Nat.le_mul_of_pos_left _ hr)
  have hM_le_S : p.val.1.M ≤ S := le_trans (by change p.val.1.M ≤ p.val.1.M + 1 + M₀; omega) (Nat.le_mul_of_pos_left _ hr)
  have hS_lin : S ≤ r * p.val.1.M + r * (M₀ + 1) := by
    have h' : r * (p.val.1.M + 1 + M₀) = r * p.val.1.M + r * (M₀ + 1) := by ring
    change r * (p.val.1.M + 1 + M₀) ≤ _; omega
  have hInL : (encodeCoupledEvalInput p).length ≤ (16 * r + 20) * p.val.1.M := by
    have h1 := encodeCoupledEvalInput_length_le p; have hr1 : 1 ≤ r := hr; nlinarith
  have hMidL : (eCoupledEmptyInst a).length ≤ 100 * S := by
    have hb := (eCoupledEmptyInst_len_bounds hM₀ a).2
    have hMle : a.M' ≤ S := Nat.le_mul_of_pos_left _ hr
    have h1 : (40 * r + 60) * a.M' = 40 * S + 60 * a.M' := by dsimp only [S]; ring
    exact le_trans hb (by omega)
  have hOutL : (natEnc (coupledEmptySet p.val.1 p.val.2).card).length ≤ p.val.1.M + 1 := by
    have hcard_le : (coupledEmptySet p.val.1 p.val.2).card ≤ 2 ^ p.val.1.M := by
      have h1 : (coupledEmptySet p.val.1 p.val.2).card ≤ p.val.1.N := by
        calc _ ≤ (Finset.Icc 1 p.val.1.N).card := Finset.card_filter_le _ _
          _ = p.val.1.N := by simp
      exact le_trans h1 (affineSpec_N_le_two_pow hr p.val.1)
    exact natEnc_length_le_of_le_two_pow hcard_le
  have hOutEq : (natEnc (coupledEmptyCircuitDesc a).evalWireSum.val).length =
      (natEnc (coupledEmptySet p.val.1 p.val.2).card).length := by rw [hfg p]
  have hBndTS := coupledEmpty_time_space_bound hr hM3 hS2 hM_le_S hS_lin hc_pos hAbs
    (hInst a).1 (hInst a).2 (hQ p).1 (hQ p).2 hInL hMidL hOutL
  constructor
  · have hTime_eq : M.timeOf p = 2 * M_raw.timeOf p + 4 * (encodeCoupledEvalInput p).length +
        4 * (natEnc (coupledEmptySet p.val.1 p.val.2).card).length + 12 := rfl
    have hComp_eq := tm2Spec_comp_timeOf (tmCoupledEvalToEmptyInst hr M₀) M_inst p
    rw [hOutEq] at hComp_eq
    rw [hTime_eq, hComp_eq]
    exact hBndTS.1
  · change M_io.spaceOf p + (encodeCoupledEvalInput p).length + (natEnc (coupledEmptySet p.val.1 p.val.2).card).length ≤ _
    have hSp_io : M_io.spaceOf p = max (M_raw.spaceOf p)
        (max (encodeCoupledEvalInput p).length (natEnc (coupledEmptySet p.val.1 p.val.2).card).length) + 1 := rfl
    have hComp_le : M_raw.spaceOf p ≤ (tmCoupledEvalToEmptyInst hr M₀).spaceOf p + M_inst.spaceOf a +
        2 * (encodeCoupledEvalInput p).length + (eCoupledEmptyInst a).length +
        2 * (natEnc (coupledEmptySet p.val.1 p.val.2).card).length + 1 := by
      have h := tm2Spec_comp_spaceOf_le (tmCoupledEvalToEmptyInst hr M₀) M_inst p
      change M_raw.spaceOf p ≤ _ at h; rw [hOutEq] at h; exact h
    rw [hSp_io]
    have hmax : max (M_raw.spaceOf p) (max (encodeCoupledEvalInput p).length (natEnc (coupledEmptySet p.val.1 p.val.2).card).length) ≤
        max ((tmCoupledEvalToEmptyInst hr M₀).spaceOf p + M_inst.spaceOf a +
          2 * (encodeCoupledEvalInput p).length + (eCoupledEmptyInst a).length +
          2 * (natEnc (coupledEmptySet p.val.1 p.val.2).card).length + 1)
          (max (encodeCoupledEvalInput p).length (natEnc (coupledEmptySet p.val.1 p.val.2).card).length) :=
      max_le_max_right _ hComp_le
    exact le_trans (by omega) hBndTS.2

/-! ## Section 3: Coupled Dyadic-Box (`I ≠ ∅`) Builder & Unified Summary -/

private abbrev CoupledBoxRawInst :=
  ((List Bool × (List ℕ × ℕ)) × (List Bool × (List ℕ × (List ℕ × List ℕ)))) × List Bool
private abbrev coupledBoxRawInstEnc : CoupledBoxRawInst → List Bool :=
  pairBitEnc
    (pairBitEnc (pairBitEnc (fun l : List Bool => l) (pairBitEnc BTNEngine.natListBitEnc natEnc))
      (pairBitEnc boolListBitEnc (pairBitEnc BTNEngine.natListBitEnc (pairBitEnc BTNEngine.natListBitEnc BTNEngine.natListBitEnc))))
    boolListBitEnc
private abbrev CoupledBoxRawIn := CoupledBoxRawInst × FFTTable
private abbrev coupledBoxRawInEnc : CoupledBoxRawIn → List Bool :=
  pairBitEnc coupledBoxRawInstEnc fftTableEnc

private def coupledBoxToRawInst {r M₀ : ℕ} (a : CoupledBoxInstance r M₀) : CoupledBoxRawInst :=
  (((encodeAffineSpec a.x, (List.ofFn a.j, a.M')),
    (List.ofFn a.mask, (List.ofFn a.ℓd, (List.ofFn a.ℓm, List.ofFn a.ℓy)))),
   List.replicate a.M' false)

private def rawCoupledBoxCircuit (r : ℕ) (q : CoupledBoxRawIn) : RawCircuit × List ℕ :=
  let bits := q.1.1.1.1; let js := q.1.1.1.2.1; let M' := q.1.1.1.2.2
  let mask := q.1.1.2.1; let ℓds := q.1.1.2.2.1; let ℓms := q.1.1.2.2.2.1; let ℓys := q.1.1.2.2.2.2
  let wBus := q.1.2; let tbl := q.2
  let w := (bits.length - r) / (2 * r + 1)
  let N := bitsToNatList (bits.take w)
  let Ymax := twoPowCapped (w - 1) wBus
  let s0 : RawState := ((1 + 6 * r) * wBus.length, [])
  let nBus := rangeFrom 0 wBus.length
  let s1 := rawRange s0 nBus 1 N
  let s2 := rawAffineFormsLoop 6 3 (((bits, (w, Ymax)), ((js, wBus), tbl))) s1 r
  let s3 := rawCoordBoxLoop ((Ymax, wBus), ((mask, (ℓds, (ℓms, ℓys))), tbl)) s2 r
  (((4 * r * M', s3.1), s3.2), rawCoupledBoxDesignatedWires mask wBus r)

private lemma rawCoupledBoxCircuit_eq {r M₀ : ℕ} (hr : 1 ≤ r) (hM₀ : 16 ≤ M₀)
    (a : CoupledBoxInstance r M₀) :
    rawCoupledBoxCircuit r (coupledBoxToRawInst a, fftTable (2 * a.M')) =
      (circuitDescToRaw (coupledBoxCircuitDesc a), coupledBoxDesignatedWires a) := by
  have hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
  unfold rawCoupledBoxCircuit coupledBoxCircuitDesc coupledBoxCircuitState
  dsimp only [coupledBoxToRawInst]
  rw [stateToRaw_toCircuitDesc, List.length_replicate, rawCoupledBoxDesignatedWires_eq a]
  congr 1
  rcases affineSpec_decode_N' hr a.x with ⟨hw, hN⟩
  rw [hN, hw]
  have hY : twoPowCapped (a.x.M + 1 - 1) (List.replicate a.M' false) = 2 ^ a.x.M := by
    unfold twoPowCapped; simp [show a.x.M + 1 - 1 = a.x.M by omega, show a.x.M ≤ a.M' by have := a.hM'_x; omega]
  rw [hY]
  set s0 := initBusState (1 + 6 * r) a.M'
  have hs0r : (((1 + 6 * r) * a.M', []) : RawState) = stateToRaw s0 := rfl
  have hnb : rangeFrom 0 a.M' = busAt a.M' 0 := by simp [busAt, rangeFrom]
  rw [hs0r, hnb, rawRange_eq s0 (busAt a.M' 0) (busAt_bounds (by omega)) 1 a.x.N]
  set s1 := rangeGadget s0 (busAt a.M' 0) (busAt_bounds (by omega)) 1 a.x.N
  have hs01 : s0.nWires ≤ s1.nWires := (rangeGadget_spec s0 (busAt a.M' 0) _ 1 a.x.N).1.1
  rw [rawAffineFormsLoop_eq 6 3 a.x a.j a.M' (2 * a.M') a.hj a.hM'_x le_rfl s1
    (fun w hw => lt_of_lt_of_le (busAt_bounds (k := 1 + 6 * r) (by omega) w hw) hs01)
    (fun i w hw => lt_of_lt_of_le (busAt_bounds (k := 1 + 6 * r) (by omega) w hw) hs01) r le_rfl]
  set p2 := affineFormsLoop a.x a.j a.M' a.hj a.hM'_x (busAt a.M' 0) (fun i => busAt a.M' (1 + 6 * i.val + 3))
    (busAt_length a.M' 0) (fun i => busAt_length a.M' (1 + 6 * i.val + 3)) s1 _ _ r le_rfl
  rw [rawCoordBoxLoop_eq (2 ^ a.x.M) a.M' (2 * a.M') hM16 (by omega) a.mask a.ℓd a.ℓm a.ℓy
    a.hℓd_lt a.hℓm_lt a.hℓy_lt p2.val (le_trans hs01 p2.property) r le_rfl]

private noncomputable def ptmCoupledBoxCircuitRaw (r : ℕ) :
    PTM2 coupledBoxRawInEnc (pairBitEnc rawCircuitEnc BTNEngine.natListBitEnc) (rawCoupledBoxCircuit r) := by
  let jmE := pairBitEnc BTNEngine.natListBitEnc natEnc
  let a1E := pairBitEnc (fun l : List Bool => l) jmE
  let l3E := pairBitEnc BTNEngine.natListBitEnc (pairBitEnc BTNEngine.natListBitEnc BTNEngine.natListBitEnc)
  let a2E := pairBitEnc boolListBitEnc l3E
  let hdrE := pairBitEnc a1E a2E
  let mInst := PTM2.fst coupledBoxRawInstEnc fftTableEnc
  let mTbl := PTM2.snd coupledBoxRawInstEnc fftTableEnc
  let mHdr := mInst.comp (PTM2.fst hdrE boolListBitEnc)
  let mWBus := mInst.comp (PTM2.snd hdrE boolListBitEnc)
  let mA1 := mHdr.comp (PTM2.fst a1E a2E); let mA2 := mHdr.comp (PTM2.snd a1E a2E)
  let mBits := (mA1.comp (PTM2.fst (fun l : List Bool => l) jmE)).comp ⟨tmRawBitsToBoolListBit, polyTM2_rawBitsToBoolListBit⟩
  let mJM := mA1.comp (PTM2.snd (fun l : List Bool => l) jmE)
  let mJs := mJM.comp (PTM2.fst BTNEngine.natListBitEnc natEnc)
  let mM' := mJM.comp (PTM2.snd BTNEngine.natListBitEnc natEnc)
  let mMask := mA2.comp (PTM2.fst boolListBitEnc l3E)
  let mBitsLen := mBits.comp (PTM2.listLength boolBitEnc false)
  let mW := (((mBitsLen.pair (PTM2.const coupledBoxRawInEnc natEnc r)).comp PTM2.natSub).pair
    (PTM2.const coupledBoxRawInEnc natEnc (2 * r + 1))).comp PTM2.natDiv
  let mN := ((mBits.pair mW).comp ptmBoolListTake).comp ptmBitsToNatList
  let mYmax := ((mW.comp (PTM2.subConst 1)).pair mWBus).comp ptmTwoPowCapped
  let mM := mWBus.comp (PTM2.listLength boolBitEnc false)
  let mNW0 := ((PTM2.const coupledBoxRawInEnc natEnc (1 + 6 * r)).pair mM).comp PTM2.natMul
  let mS0 := mNW0.pair (PTM2.listNil coupledBoxRawInEnc rawGateEnc)
  let mNBus := ((PTM2.const coupledBoxRawInEnc natEnc 0).pair mWBus).comp ptmRangeFromBool
  let mS1 := (mS0.pair (mNBus.pair ((PTM2.const coupledBoxRawInEnc natEnc 1).pair mN))).comp ptmRange
  let mAffCtx := (mBits.pair (mW.pair mYmax)).pair ((mJs.pair mWBus).pair mTbl)
  let mS2 := (mAffCtx.pair mS1).comp (ptmAffineFormsLoop 6 3 r)
  let mBoxCtx := (mYmax.pair mWBus).pair (mA2.pair mTbl)
  let mS3 := (mBoxCtx.pair mS2).comp (ptmCoordBoxLoop r)
  let mP := ((PTM2.const coupledBoxRawInEnc natEnc (4 * r)).pair mM').comp PTM2.natMul
  let mCirc := (mP.pair (mS3.comp (PTM2.fst natEnc rawGateListEnc))).pair
    (mS3.comp (PTM2.snd natEnc rawGateListEnc))
  let mDes := (mMask.pair mWBus).comp (ptmCoupledBoxDesignatedWires r)
  exact (mCirc.pair mDes).weaken (fun _ => rfl)
attribute [irreducible] ptmCoupledBoxCircuitRaw

private noncomputable def ptmCoupledBoxGet2M : PTM2 coupledBoxRawInstEnc natEnc (fun p => 2 * p.1.1.2.2) :=
  let jmE := pairBitEnc BTNEngine.natListBitEnc natEnc
  let a1E := pairBitEnc (fun l : List Bool => l) jmE
  let l3E := pairBitEnc BTNEngine.natListBitEnc (pairBitEnc BTNEngine.natListBitEnc BTNEngine.natListBitEnc)
  let a2E := pairBitEnc boolListBitEnc l3E
  let hdrE := pairBitEnc a1E a2E
  ((((PTM2.fst hdrE boolListBitEnc).comp (PTM2.fst a1E a2E)).comp
    (PTM2.snd (fun l : List Bool => l) jmE)).comp
      (PTM2.snd BTNEngine.natListBitEnc natEnc)).comp PTM2.natShiftL1
attribute [irreducible] ptmCoupledBoxGet2M

private noncomputable def tmCoupledBoxAttachFFT :
    TM2Spec coupledBoxRawInstEnc coupledBoxRawInEnc (fun p => (p, fftTable (2 * p.1.1.2.2))) :=
  TM2Spec.pair (TM2Spec.id coupledBoxRawInstEnc) (TM2Spec.comp ptmCoupledBoxGet2M.spec tmBuildFFTTable)
attribute [irreducible] tmCoupledBoxAttachFFT

private lemma eCoupledBoxInst_eq_raw {r M₀ : ℕ} (a : CoupledBoxInstance r M₀) :
    eCoupledBoxInst a = coupledBoxRawInstEnc (coupledBoxToRawInst a) := rfl

private lemma coupledBoxCircuit_out_eq {r M₀ : ℕ} (hr : 1 ≤ r) (hM₀ : 16 ≤ M₀)
    (a : CoupledBoxInstance r M₀) :
    pairBitEnc rawCircuitEnc BTNEngine.natListBitEnc
        (rawCoupledBoxCircuit r (coupledBoxToRawInst a, fftTable (2 * (coupledBoxToRawInst a).1.1.2.2))) =
      pairBitEnc circuitDescEnc BTNEngine.natListBitEnc
        (coupledBoxCircuitDesc a, coupledBoxDesignatedWires a) := by
  have heq := rawCoupledBoxCircuit_eq hr hM₀ a
  have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
  unfold pairBitEnc circuitDescEnc; dsimp only [coupledBoxToRawInst] at h1 h2 ⊢; rw [h1, h2]

/-- Constructive `[irreducible]` `FinTM2` circuit builder for `coupledBoxCircuitDesc`, emitting
`(coupledBoxCircuitDesc a, coupledBoxDesignatedWires a)` ready for `BTNEngine.matrixChain_driver_tm2`. -/
noncomputable def tmBuildCoupledBoxCircuit {r M₀ : ℕ} (hr : 1 ≤ r) (hM₀ : 16 ≤ M₀) :
    TM2Spec (eCoupledBoxInst (r := r) (M₀ := M₀)) (pairBitEnc circuitDescEnc BTNEngine.natListBitEnc)
      (fun a => (coupledBoxCircuitDesc a, coupledBoxDesignatedWires a)) :=
  tmReencOut
    (TM2Spec.comp (tmComap tmCoupledBoxAttachFFT coupledBoxToRawInst eCoupledBoxInst_eq_raw)
      (ptmCoupledBoxCircuitRaw r).spec)
    (fun a => (coupledBoxCircuitDesc a, coupledBoxDesignatedWires a))
    (coupledBoxCircuit_out_eq hr hM₀)
attribute [irreducible] tmBuildCoupledBoxCircuit

lemma tmBuildCoupledBoxCircuit_poly (hL : Model.UnconditionalLinnik5) {r M₀ : ℕ}
    (hr : 1 ≤ r) (hM₀ : 16 ≤ M₀) :
    ∃ (C_b d_b : ℕ), ∀ a : CoupledBoxInstance r M₀,
      (tmBuildCoupledBoxCircuit (r := r) (M₀ := M₀) hr hM₀).timeOf a ≤ C_b * (r * a.M') ^ d_b ∧
      (tmBuildCoupledBoxCircuit (r := r) (M₀ := M₀) hr hM₀).spaceOf a ≤ C_b * (r * a.M') ^ d_b := by
  obtain ⟨C, d, hB⟩ := attachFFT_comp_poly hL ptmCoupledBoxGet2M (ptmCoupledBoxCircuitRaw r)
    (coupledBoxToRawInst (r := r) (M₀ := M₀)) (fun a => r * a.M')
    (fun a => le_trans (by have := le_trans hM₀ a.hM'; omega : 1 ≤ a.M') (Nat.le_mul_of_pos_left _ hr))
    220 (fun a => by
      have hb := (eCoupledBoxInst_len_bounds hM₀ a).2
      have hMle : a.M' ≤ r * a.M' := Nat.le_mul_of_pos_left _ hr
      have h1 : (120 * r + 100) * a.M' = 120 * (r * a.M') + 100 * a.M' := by ring
      exact le_trans hb (by omega))
    2 (fun a => by have : a.M' ≤ r * a.M' := Nat.le_mul_of_pos_left _ hr; dsimp only [coupledBoxToRawInst]; omega)
  refine ⟨C, d, fun a => ?_⟩
  have h := hB a
  unfold tmBuildCoupledBoxCircuit
  rw [tmReencOut_timeOf, tmReencOut_spaceOf]
  have hcT : (TM2Spec.comp (tmComap tmCoupledBoxAttachFFT coupledBoxToRawInst eCoupledBoxInst_eq_raw)
      (ptmCoupledBoxCircuitRaw r).spec).timeOf a =
      (TM2Spec.comp tmCoupledBoxAttachFFT (ptmCoupledBoxCircuitRaw r).spec).timeOf (coupledBoxToRawInst a) := by
    simp only [tm2Spec_comp_timeOf, tmComap_timeOf]; rfl
  have hcS : (TM2Spec.comp (tmComap tmCoupledBoxAttachFFT coupledBoxToRawInst eCoupledBoxInst_eq_raw)
      (ptmCoupledBoxCircuitRaw r).spec).spaceOf a =
      (TM2Spec.comp tmCoupledBoxAttachFFT (ptmCoupledBoxCircuitRaw r).spec).spaceOf (coupledBoxToRawInst a) := by
    simp only [TM2Spec.comp, tmComap_spaceOf]; rfl
  rw [hcT, hcS]; unfold tmCoupledBoxAttachFFT; exact h

/-- Unified Coupled `r`-form dyadic-box base circuit summary theorem (Paper Lemma 12(b), `I ≠ ∅`),
exporting every hypothesis required by `BTNEngine.matrixChain_driver_tm2` in Stage B2. -/
theorem coupledBoxCircuit_summary (hL : Model.UnconditionalLinnik5) {r : ℕ} (hr : 1 ≤ r) :
    ∃ (M₀ C_edge C_b d_b : ℕ) (hM₀ : 16 ≤ M₀), 1024 ≤ M₀ ∧ 1 ≤ C_edge ∧
      ∀ a : CoupledBoxInstance r M₀,
        (coupledBoxCircuitDesc a).IsIndicator ∧
        (coupledBoxCircuitDesc a).AllWiresUsed ∧
        (coupledBoxCircuitDesc a).edgeCount ≤ C_edge * (r * a.M') ∧
        (coupledBoxCircuitDesc a).normalizeFanout.edgeCount ≤ 3 * C_edge * (r * a.M') ∧
        (coupledBoxCircuitDesc a).maxGateArity ≤ ⌈(((r * a.M' : ℕ) : ℝ) ^ (9 / 10 : ℝ))⌉₊ ∧
        (coupledBoxCircuitDesc a).normalizeFanout.toConcreteBTN.maxDegree ≤
          ⌈(((r * a.M' : ℕ) : ℝ) ^ (9 / 10 : ℝ))⌉₊ ∧
        (coupledBoxCircuitDesc a).nWires + (coupledBoxCircuitDesc a).gates.length ≤ 2 * C_edge * (r * a.M') ∧
        (baseSupport (coupledBoxCircuitDesc a)).card = (coupledBoxWitnesses a).card ∧
        (baseSupport (coupledBoxCircuitDesc a)).card ≤
          2 ^ ((2 * ((Finset.univ : Finset (Fin r)).filter (fun i => a.mask i = true)).card + 1) * a.M') ∧
        (baseSupport (coupledBoxCircuitDesc a)).card ≤ 2 ^ (3 * r * a.M') ∧
        (coupledBoxCircuitDesc a).evalWireSum.val = (coupledBoxWitnesses a).card ∧
        (1 ≤ (coupledBoxDesignatedWires a).length ∧
          (coupledBoxDesignatedWires a).length ≤ 4 * r * a.M' ∧
          ∀ w ∈ coupledBoxDesignatedWires a, w < (coupledBoxCircuitDesc a).nWires) ∧
        (tmBuildCoupledBoxCircuit hr hM₀).timeOf a ≤ C_b * (r * a.M') ^ d_b ∧
        (tmBuildCoupledBoxCircuit hr hM₀).spaceOf a ≤ C_b * (r * a.M') ^ d_b := by
  obtain ⟨M₀, C_edge, hM₀_1024, hCe, hBnd⟩ := coupledBoxCircuitDesc_bounds hL hr
  have hM₀ : 16 ≤ M₀ := by omega
  obtain ⟨C_b, d_b, hPoly⟩ := tmBuildCoupledBoxCircuit_poly hL hr hM₀
  refine ⟨M₀, C_edge, C_b, d_b, hM₀, hM₀_1024, hCe, fun a => ?_⟩
  have hb := hBnd a
  have hbij := coupledBox_bijection_and_support_card hL hr hM₀ a
  have hdes := coupledBoxDesignatedWires_bounds (by omega) a
  have hp := hPoly a
  exact ⟨coupledBoxCircuitDesc_isIndicator hL hM₀ a, coupledBoxCircuitDesc_allWiresUsed hr hM₀ a,
    hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1,
    hbij.1, hbij.2.1, hbij.2.2.1, hbij.2.2.2, hdes, hp.1, hp.2⟩

end PrimeDirichletTM2.TM2.AffineCounting

