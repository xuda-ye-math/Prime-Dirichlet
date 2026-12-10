import PrimeDirichletTM2.AffineCounting.CoupledEvalError
import PrimeDirichletTM2.BTNEngine.MatrixChainDriver

/-!
# Per-Node Matrix-Chain + Outer-Scalar `FinTM2` Evaluator (`CoupledTermEvalTM2`)

Instantiates `matrixChain_driver_tm2` once on `CoupledQuadQuery r M₀` (a coupled dyadic box
`box : CoupledBoxInstance r M₀` paired with a valid flat quadrature node index
`idx < coupledQuadTotalCard box.mask box.ℓd (coupledPquad r box.M')`) and combines its exact
integer contraction `(Z₀, Z₁)` with the exact `r`-fold Gaussian integer outer-scalar product
`coupledQuadScalarAux` at precision `P_fac = (840 * r + 30) * r * M'` to produce a single
subexponential-time, polynomial-space `FinTM2` machine computing `coupledTermInt x.box x.idx`.
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory PrimeDirichletTM2.QuadratureMath
open PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines PrimeDirichletTM2.TM2.BTNEngine
open PrimeDirichletTM2.TM2.SubexpLeastPrime PrimeDirichletTM2.TM2.MultSummatory
open PrimeDirichletTM2.BTNMath

namespace PrimeDirichletTM2.TM2.AffineCounting

set_option Elab.async false

/-! ## Section 1: `CoupledQuadQuery`, `weakenM0`, and Length Bounds -/

/-- A coupled dyadic box paired with a valid flat quadrature tuple index. -/
structure CoupledQuadQuery (r M₀ : ℕ) where
  box : CoupledBoxInstance r M₀
  idx : ℕ
  hIdx : idx < coupledQuadTotalCard box.mask box.ℓd (coupledPquad r box.M')

/-- Canonical binary encoding of `CoupledQuadQuery r M₀`. -/
def eCoupledQuadQuery {r M₀ : ℕ} (x : CoupledQuadQuery r M₀) : List Bool :=
  pairBitEnc eCoupledBoxInst natEnc (x.box, x.idx)

/-- Lift a `CoupledBoxInstance r M₂` to `CoupledBoxInstance r M₁` when `M₁ ≤ M₂` (definitionally
preserving every field, `eCoupledBoxInst`, `coupledBoxCircuitDesc`, and `coupledBoxDesignatedWires`). -/
def CoupledBoxInstance.weakenM0 {r M₁ M₂ : ℕ} (h : M₁ ≤ M₂) (a : CoupledBoxInstance r M₂) :
    CoupledBoxInstance r M₁ where
  x := a.x; j := a.j; M' := a.M'; mask := a.mask
  ℓd := a.ℓd; ℓm := a.ℓm; ℓy := a.ℓy
  hj := a.hj; hM'_x := a.hM'_x; hM' := le_trans h a.hM'
  hMaskNonempty := a.hMaskNonempty
  hℓd_lt := a.hℓd_lt; hℓm_lt := a.hℓm_lt; hℓy_lt := a.hℓy_lt
  hℓd := a.hℓd; hℓm := a.hℓm; hℓy := a.hℓy

private lemma coupledBoxCircuitDesc_weakenM0 {r M₁ M₂ : ℕ} (h : M₁ ≤ M₂) (a : CoupledBoxInstance r M₂) :
    coupledBoxCircuitDesc (a.weakenM0 h) = coupledBoxCircuitDesc a := by
  unfold coupledBoxCircuitDesc coupledBoxCircuitState
  dsimp only [CoupledBoxInstance.weakenM0]

private lemma coupledBoxDesignatedWires_weakenM0 {r M₁ M₂ : ℕ} (h : M₁ ≤ M₂) (a : CoupledBoxInstance r M₂) :
    coupledBoxDesignatedWires (a.weakenM0 h) = coupledBoxDesignatedWires a := rfl

lemma eCoupledQuadQuery_len_le {r M₀ : ℕ} (hr : 1 ≤ r) (hM₀ : 1024 ≤ M₀) (hrM₀ : 16 * r ≤ M₀)
    (x : CoupledQuadQuery r M₀) :
    (eCoupledQuadQuery x).length ≤ 450 * (r * x.box.M') := by
  have hM16 : 16 ≤ M₀ := by omega
  have hM' : 1024 ≤ x.box.M' := le_trans hM₀ x.box.hM'
  have hrM' : 16 * r ≤ x.box.M' := le_trans hrM₀ x.box.hM'
  have hBox := (eCoupledBoxInst_len_bounds hM16 x.box).2
  have hMle : x.box.M' ≤ r * x.box.M' := Nat.le_mul_of_pos_left _ hr
  have hBox' : (eCoupledBoxInst x.box).length ≤ 220 * (r * x.box.M') := by
    have h1 : (120 * r + 100) * x.box.M' = 120 * (r * x.box.M') + 100 * x.box.M' := by ring
    omega
  have hIdxLt : x.idx < 2 ^ (3 * r * x.box.M') :=
    lt_of_lt_of_le x.hIdx (coupledQuadTotalCard_le_two_pow hM' hrM' x.box.mask x.box.ℓd x.box.hℓd_lt)
  have hIdxLen : (natEnc x.idx).length ≤ 3 * (r * x.box.M') + 1 := by
    by_cases h0 : x.idx = 0
    · rw [h0, natEnc_length_zero]; nlinarith
    · have hlog := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) h0).mpr hIdxLt
      have h1 := natEnc_length_le_log2_add_one x.idx
      have h2 : 3 * r * x.box.M' = 3 * (r * x.box.M') := by ring
      omega
  unfold eCoupledQuadQuery
  rw [pairBitEnc_length]; dsimp only
  omega

/-! ## Section 2: Structural-Recursion `PTM2` Helpers for Weights, Scalars & `maskCard` -/

/-- Recursive count of `true` entries among indices `0 .. k - 1` of a `List Bool`. -/
def countTrueAux (bs : List Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => countTrueAux bs k + if bs.getD k false then 1 else 0

lemma countTrueAux_eq_maskCard {r : ℕ} (mask : Fin r → Bool) :
    ∀ (k : ℕ) (hk : k ≤ r),
      countTrueAux (List.ofFn mask) k =
        ((Finset.univ : Finset (Fin k)).filter (fun i => mask ⟨i.val, by omega⟩ = true)).card
  | 0, _ => by simp [countTrueAux]
  | k + 1, hk => by
    simp only [countTrueAux]
    rw [countTrueAux_eq_maskCard mask k (by omega)]
    have hm : (List.ofFn mask).getD k false = mask ⟨k, hk⟩ := by
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
    rw [hm]
    simp only [Finset.card_filter, Fin.sum_univ_castSucc]; rfl

lemma countTrueAux_r {r : ℕ} (mask : Fin r → Bool) :
    countTrueAux (List.ofFn mask) r = maskCard mask :=
  countTrueAux_eq_maskCard mask r le_rfl

/-- `PTM2` computing `countTrueAux bs k`. -/
noncomputable def ptmCountTrueAux : (k : ℕ) → PTM2 boolListBitEnc natEnc (fun bs => countTrueAux bs k)
  | 0 => PTM2.const boolListBitEnc natEnc 0
  | k + 1 =>
    let mPrev := ptmCountTrueAux k
    let mBit := ((PTM2.id boolListBitEnc).pair (PTM2.const boolListBitEnc natEnc k)).comp
      (PTM2.listGetD boolBitEnc false)
    let mAdd := mBit.cond (PTM2.const boolListBitEnc natEnc 1) (PTM2.const boolListBitEnc natEnc 0)
    ((mPrev.pair mAdd).comp PTM2.natAdd).weaken (fun _ => rfl)
attribute [irreducible] ptmCountTrueAux

/-- `PTM2` computing exact Gaussian integer multiplication `gMul`. -/
private noncomputable def ptmGMul :
    PTM2 (pairBitEnc intPairEnc intPairEnc) intPairEnc (fun p => gMul p.1 p.2) :=
  let mX := PTM2.fst intPairEnc intPairEnc
  let mY := PTM2.snd intPairEnc intPairEnc
  let mX1 := mX.comp (PTM2.fst intBitEnc intBitEnc)
  let mX2 := mX.comp (PTM2.snd intBitEnc intBitEnc)
  let mY1 := mY.comp (PTM2.fst intBitEnc intBitEnc)
  let mY2 := mY.comp (PTM2.snd intBitEnc intBitEnc)
  let mRe := (((mX1.pair mY1).comp PTM2.intMul).pair ((mX2.pair mY2).comp PTM2.intMul)).comp PTM2.intSub
  let mIm := (((mX1.pair mY2).comp PTM2.intMul).pair ((mX2.pair mY1).comp PTM2.intMul)).comp PTM2.intAdd
  (mRe.pair mIm).weaken (fun _ => rfl)
attribute [irreducible] ptmGMul

/-- `PTM2` computing `coupledQuadCardAux mask ℓds P_quad k` on `((mask, ℓds), P_quad)`. -/
private abbrev QuadCardIn := (List Bool × List ℕ) × ℕ
private abbrev quadCardInEnc : QuadCardIn → List Bool :=
  pairBitEnc (pairBitEnc boolListBitEnc BTNEngine.natListBitEnc) natEnc

noncomputable def ptmCoupledQuadCardAux :
    (k : ℕ) → PTM2 quadCardInEnc natEnc (fun p => coupledQuadCardAux p.1.1 p.1.2 p.2 k)
  | 0 => PTM2.const quadCardInEnc natEnc 1
  | k + 1 =>
    let mPrev := ptmCoupledQuadCardAux k
    let mML := PTM2.fst (pairBitEnc boolListBitEnc BTNEngine.natListBitEnc) natEnc
    let mMask := mML.comp (PTM2.fst boolListBitEnc BTNEngine.natListBitEnc)
    let mLds := mML.comp (PTM2.snd boolListBitEnc BTNEngine.natListBitEnc)
    let mPq := PTM2.snd (pairBitEnc boolListBitEnc BTNEngine.natListBitEnc) natEnc
    let mBit := (mMask.pair (PTM2.const quadCardInEnc natEnc k)).comp (PTM2.listGetD boolBitEnc false)
    let mLd := (mLds.pair (PTM2.const quadCardInEnc natEnc k)).comp (PTM2.listGetD natEnc 0)
    let mCard := (mLd.pair mPq).comp ⟨tmQuadTupleCard, polyTM2_quadTupleCard⟩
    let mC := mBit.cond mCard (PTM2.const quadCardInEnc natEnc 1)
    ((mPrev.pair mC).comp PTM2.natMul).weaken (fun _ => rfl)
attribute [irreducible] ptmCoupledQuadCardAux

/-! ### Padded `coupledQuadWeightsAuxPad` & `coupledQuadScalarAuxPad` -/

private abbrev CoupledLists := List Bool × (List ℕ × (List ℕ × List ℕ))
private abbrev coupledListsEnc : CoupledLists → List Bool :=
  pairBitEnc boolListBitEnc (pairBitEnc BTNEngine.natListBitEnc
    (pairBitEnc BTNEngine.natListBitEnc BTNEngine.natListBitEnc))

/-- Input `((lists, M'), ((P_quad, P₀), qIdx))` for padded coupled weights. -/
private abbrev CQWIn := (CoupledLists × ℕ) × ((ℕ × ℕ) × ℕ)
private abbrev cqwInEnc : CQWIn → List Bool :=
  pairBitEnc (pairBitEnc coupledListsEnc natEnc) (pairBitEnc nat2Enc natEnc)

/-- Padded version of `coupledQuadWeightsAux` sharing a single pad `pad : List Bool`. -/
private def coupledQuadWeightsAuxPad (inp : CQWIn) (pad : List Bool) : ℕ → List IntPair
  | 0 => []
  | k + 1 =>
    let mask := inp.1.1.1; let ℓds := inp.1.1.2.1; let ℓms := inp.1.1.2.2.1; let ℓys := inp.1.1.2.2.2
    let M' := inp.1.2; let Pq := inp.2.1.1; let P₀ := inp.2.1.2; let qIdx := inp.2.2
    let ld := ℓds.getD k 0; let lm := ℓms.getD k 0; let ly := ℓys.getD k 0
    let c := if mask.getD k false then quadTupleCard ld Pq else 1
    let prev := coupledQuadWeightsAuxPad ((inp.1.1, M'), ((Pq, P₀), qIdx / c)) pad k
    if mask.getD k false then
      prev ++ quadWeightsApproxPad (((ld, (lm, ly)), M'), (Pq, (quadTupleRawOfIdx ld Pq (qIdx % c), P₀))) pad
    else prev

private def cqwPadLen (inp : CQWIn) : ℕ :=
  inp.1.2 + inp.2.1.2 + 22 * inp.2.1.1 + 40

private lemma coupledQuadWeightsAuxPad_eq {r M₀ : ℕ} (a : CoupledBoxInstance r M₀)
    {P_quad : ℕ} (hP : 16 ≤ P_quad) (P₀ : ℕ)
    {pad : List Bool} (hpad : a.M' + P₀ + 22 * P_quad + 40 ≤ pad.length) :
    ∀ (k : ℕ) (_hk : k ≤ r) (idx : Fin (coupledQuadCardAux (List.ofFn a.mask) (List.ofFn a.ℓd) P_quad k)),
      coupledQuadWeightsAuxPad
        (((List.ofFn a.mask, (List.ofFn a.ℓd, (List.ofFn a.ℓm, List.ofFn a.ℓy))), a.M'),
          ((P_quad, P₀), idx.val)) pad k =
      coupledQuadWeightsAux (List.ofFn a.mask) (List.ofFn a.ℓd) (List.ofFn a.ℓm) (List.ofFn a.ℓy)
        a.M' P_quad P₀ idx.val k
  | 0, _, _ => rfl
  | k + 1, hk, idx => by
    simp only [coupledQuadWeightsAuxPad, coupledQuadWeightsAux]
    have hm : (List.ofFn a.mask).getD k false = a.mask ⟨k, hk⟩ := by
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
    have hld : (List.ofFn a.ℓd).getD k 0 = a.ℓd ⟨k, hk⟩ := by
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
    have hlm : (List.ofFn a.ℓm).getD k 0 = a.ℓm ⟨k, hk⟩ := by
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
    have hly : (List.ofFn a.ℓy).getD k 0 = a.ℓy ⟨k, hk⟩ := by
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
    rw [hm, hld, hlm, hly]
    set c := if a.mask ⟨k, hk⟩ then quadTupleCard (a.ℓd ⟨k, hk⟩) P_quad else 1
    have hlt_prev : idx.val / c < coupledQuadCardAux (List.ofFn a.mask) (List.ofFn a.ℓd) P_quad k := by
      have h0 := idx.isLt; simp only [coupledQuadCardAux, hm, hld] at h0
      have hcpos : 0 < c := by
        dsimp only [c]; split_ifs
        · exact quadTupleCard_pos_of_ge1 (by omega)
        · exact Nat.one_pos
      exact (Nat.div_lt_iff_lt_mul hcpos).mpr h0
    rw [coupledQuadWeightsAuxPad_eq a hP P₀ hpad k (by omega) ⟨idx.val / c, hlt_prev⟩]
    by_cases hmk : a.mask ⟨k, hk⟩ = true
    · simp only [hmk, ↓reduceIte]
      have hc : c = quadTupleCard (a.ℓd ⟨k, hk⟩) P_quad := by simp [c, hmk]
      have hmod : idx.val % quadTupleCard (a.ℓd ⟨k, hk⟩) P_quad < quadTupleCard (a.ℓd ⟨k, hk⟩) P_quad := by
        have hpos : 0 < quadTupleCard (a.ℓd ⟨k, hk⟩) P_quad := quadTupleCard_pos_of_ge1 (by omega)
        exact Nat.mod_lt _ hpos
      set σ := quadTupleOfIdx (a.ℓd ⟨k, hk⟩) P_quad ⟨idx.val % quadTupleCard (a.ℓd ⟨k, hk⟩) P_quad, hmod⟩
      have hraw : quadTupleRawOfIdx (a.ℓd ⟨k, hk⟩) P_quad (idx.val % quadTupleCard (a.ℓd ⟨k, hk⟩) P_quad) =
          quadTupleToRaw σ :=
        (quadTupleToRaw_ofIdx (a.ℓd ⟨k, hk⟩) P_quad ⟨idx.val % quadTupleCard (a.ℓd ⟨k, hk⟩) P_quad, hmod⟩).symm
      rw [hc, hraw, quadWeightsApproxPad_eq hP σ P₀ (by unfold quadWeightsPadLen; dsimp only; exact hpad)]
    · simp only [hmk, Bool.false_eq_true, ↓reduceIte]

private noncomputable def ptmCoupledQuadWeightsAuxPad :
    (k : ℕ) → PTM2 (pairBitEnc cqwInEnc boolListBitEnc) intPairListEnc
      (fun p => coupledQuadWeightsAuxPad p.1 p.2 k)
  | 0 => PTM2.listNil (pairBitEnc cqwInEnc boolListBitEnc) intPairEnc
  | k + 1 =>
    let inE := pairBitEnc cqwInEnc boolListBitEnc
    let mInp := PTM2.fst cqwInEnc boolListBitEnc
    let mPad := PTM2.snd cqwInEnc boolListBitEnc
    let mLM := mInp.comp (PTM2.fst (pairBitEnc coupledListsEnc natEnc) (pairBitEnc nat2Enc natEnc))
    let mPQ := mInp.comp (PTM2.snd (pairBitEnc coupledListsEnc natEnc) (pairBitEnc nat2Enc natEnc))
    let mLists := mLM.comp (PTM2.fst coupledListsEnc natEnc)
    let mM' := mLM.comp (PTM2.snd coupledListsEnc natEnc)
    let mMask := mLists.comp (PTM2.fst boolListBitEnc (pairBitEnc BTNEngine.natListBitEnc
      (pairBitEnc BTNEngine.natListBitEnc BTNEngine.natListBitEnc)))
    let mL3 := mLists.comp (PTM2.snd boolListBitEnc (pairBitEnc BTNEngine.natListBitEnc
      (pairBitEnc BTNEngine.natListBitEnc BTNEngine.natListBitEnc)))
    let mLds := mL3.comp (PTM2.fst BTNEngine.natListBitEnc (pairBitEnc BTNEngine.natListBitEnc BTNEngine.natListBitEnc))
    let mLmy := mL3.comp (PTM2.snd BTNEngine.natListBitEnc (pairBitEnc BTNEngine.natListBitEnc BTNEngine.natListBitEnc))
    let mLms := mLmy.comp (PTM2.fst BTNEngine.natListBitEnc BTNEngine.natListBitEnc)
    let mLys := mLmy.comp (PTM2.snd BTNEngine.natListBitEnc BTNEngine.natListBitEnc)
    let mPP := mPQ.comp (PTM2.fst nat2Enc natEnc)
    let mPq := mPP.comp (PTM2.fst natEnc natEnc)
    let mP0 := mPP.comp (PTM2.snd natEnc natEnc)
    let mQIdx := mPQ.comp (PTM2.snd nat2Enc natEnc)
    let mK := PTM2.const inE natEnc k
    let mBit := (mMask.pair mK).comp (PTM2.listGetD boolBitEnc false)
    let mLd := (mLds.pair mK).comp (PTM2.listGetD natEnc 0)
    let mLm := (mLms.pair mK).comp (PTM2.listGetD natEnc 0)
    let mLy := (mLys.pair mK).comp (PTM2.listGetD natEnc 0)
    let mC := mBit.cond ((mLd.pair mPq).comp ⟨tmQuadTupleCard, polyTM2_quadTupleCard⟩) (PTM2.const inE natEnc 1)
    let mDiv := (mQIdx.pair mC).comp PTM2.natDiv
    let mMod := (mQIdx.pair mC).comp PTM2.natMod
    let mPrev := (((mLM.pair (mPP.pair mDiv)).pair mPad).comp (ptmCoupledQuadWeightsAuxPad k))
    let mSig := (mLd.pair (mPq.pair mMod)).comp ⟨tmQuadTupleRawOfIdx, polyTM2_quadTupleRawOfIdx⟩
    let mWIn := (((mLd.pair (mLm.pair mLy)).pair mM').pair (mPq.pair (mSig.pair mP0)))
    let mCur := (mWIn.pair mPad).comp ptmQuadWeightsApproxPad
    let mApp := (mPrev.pair mCur).comp (PTM2.listAppend intPairEnc (0, 0))
    (mBit.cond mApp mPrev).weaken (fun _ => rfl)
attribute [irreducible] ptmCoupledQuadWeightsAuxPad

private noncomputable def ptmCQWPadLen : PTM2 cqwInEnc natEnc cqwPadLen :=
  let mM' := (PTM2.fst (pairBitEnc coupledListsEnc natEnc) (pairBitEnc nat2Enc natEnc)).comp
    (PTM2.snd coupledListsEnc natEnc)
  let mPP := (PTM2.snd (pairBitEnc coupledListsEnc natEnc) (pairBitEnc nat2Enc natEnc)).comp
    (PTM2.fst nat2Enc natEnc)
  let mPq := mPP.comp (PTM2.fst natEnc natEnc)
  let mP0 := mPP.comp (PTM2.snd natEnc natEnc)
  let m22 := ((PTM2.const cqwInEnc natEnc 22).pair mPq).comp PTM2.natMul
  ((((mM'.pair mP0).comp PTM2.natAdd).pair m22).comp PTM2.natAdd |>.comp (PTM2.addConst 40)).weaken (fun _ => rfl)
attribute [irreducible] ptmCQWPadLen

private noncomputable def tmCoupledQuadWeights (r : ℕ) :
    TM2Spec cqwInEnc intPairListEnc (fun inp => coupledQuadWeightsAuxPad inp (List.replicate (cqwPadLen inp) false) r) :=
  unpadTM2 ptmCQWPadLen (ptmCoupledQuadWeightsAuxPad r)

private lemma tmCoupledQuadWeights_cost (r : ℕ) :
    ∃ C d : ℕ, ∀ inp : CQWIn,
      (tmCoupledQuadWeights r).timeOf inp ≤ C * ((cqwInEnc inp).length + cqwPadLen inp + 1) ^ d ∧
      (tmCoupledQuadWeights r).spaceOf inp ≤ C * ((cqwInEnc inp).length + cqwPadLen inp + 1) ^ d :=
  unpadTM2_cost ptmCQWPadLen (ptmCoupledQuadWeightsAuxPad r)
attribute [irreducible] tmCoupledQuadWeights

/-- Padded version of `coupledQuadScalarAux` sharing a single pad `pad : List Bool`. -/
private def coupledQuadScalarAuxPad (inp : CQWIn) (pad : List Bool) : ℕ → IntPair
  | 0 => (1, 0)
  | k + 1 =>
    let mask := inp.1.1.1; let ℓds := inp.1.1.2.1; let ℓms := inp.1.1.2.2.1; let ℓys := inp.1.1.2.2.2
    let M' := inp.1.2; let Pq := inp.2.1.1; let Pfac := inp.2.1.2; let qIdx := inp.2.2
    let ld := ℓds.getD k 0; let lm := ℓms.getD k 0; let ly := ℓys.getD k 0
    let c := if mask.getD k false then quadTupleCard ld Pq else 1
    let prev := coupledQuadScalarAuxPad ((inp.1.1, M'), ((Pq, Pfac), qIdx / c)) pad k
    if mask.getD k false then
      gMul prev (quadScalarApproxPad ((ld, (lm, ly)), (Pq, (quadTupleRawOfIdx ld Pq (qIdx % c), Pfac))) pad)
    else prev

private def cqsPadLen (inp : CQWIn) : ℕ :=
  2 * inp.2.1.2 + 14 * inp.2.1.1 + 4 * inp.1.2 + 160

private lemma coupledQuadScalarAuxPad_eq {r M₀ : ℕ} (a : CoupledBoxInstance r M₀)
    {P_quad : ℕ} (hP : 16 ≤ P_quad) (P_fac : ℕ)
    {pad : List Bool} (hpad : 2 * P_fac + 14 * P_quad + 4 * a.M' + 160 ≤ pad.length) :
    ∀ (k : ℕ) (_hk : k ≤ r) (idx : Fin (coupledQuadCardAux (List.ofFn a.mask) (List.ofFn a.ℓd) P_quad k)),
      coupledQuadScalarAuxPad
        (((List.ofFn a.mask, (List.ofFn a.ℓd, (List.ofFn a.ℓm, List.ofFn a.ℓy))), a.M'),
          ((P_quad, P_fac), idx.val)) pad k =
      coupledQuadScalarAux (List.ofFn a.mask) (List.ofFn a.ℓd) (List.ofFn a.ℓm) (List.ofFn a.ℓy)
        P_quad P_fac idx.val k
  | 0, _, _ => rfl
  | k + 1, hk, idx => by
    simp only [coupledQuadScalarAuxPad, coupledQuadScalarAux]
    have hm : (List.ofFn a.mask).getD k false = a.mask ⟨k, hk⟩ := by
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
    have hld : (List.ofFn a.ℓd).getD k 0 = a.ℓd ⟨k, hk⟩ := by
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
    have hlm : (List.ofFn a.ℓm).getD k 0 = a.ℓm ⟨k, hk⟩ := by
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
    have hly : (List.ofFn a.ℓy).getD k 0 = a.ℓy ⟨k, hk⟩ := by
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
    rw [hm, hld, hlm, hly]
    set c := if a.mask ⟨k, hk⟩ then quadTupleCard (a.ℓd ⟨k, hk⟩) P_quad else 1
    have hlt_prev : idx.val / c < coupledQuadCardAux (List.ofFn a.mask) (List.ofFn a.ℓd) P_quad k := by
      have h0 := idx.isLt; simp only [coupledQuadCardAux, hm, hld] at h0
      have hcpos : 0 < c := by
        dsimp only [c]; split_ifs
        · exact quadTupleCard_pos_of_ge1 (by omega)
        · exact Nat.one_pos
      exact (Nat.div_lt_iff_lt_mul hcpos).mpr h0
    rw [coupledQuadScalarAuxPad_eq a hP P_fac hpad k (by omega) ⟨idx.val / c, hlt_prev⟩]
    by_cases hmk : a.mask ⟨k, hk⟩ = true
    · simp only [hmk, ↓reduceIte]
      have hc : c = quadTupleCard (a.ℓd ⟨k, hk⟩) P_quad := by simp [c, hmk]
      have hmod : idx.val % quadTupleCard (a.ℓd ⟨k, hk⟩) P_quad < quadTupleCard (a.ℓd ⟨k, hk⟩) P_quad :=
        Nat.mod_lt _ (quadTupleCard_pos_of_ge1 (by omega))
      set σ := quadTupleOfIdx (a.ℓd ⟨k, hk⟩) P_quad ⟨idx.val % quadTupleCard (a.ℓd ⟨k, hk⟩) P_quad, hmod⟩
      have hraw : quadTupleRawOfIdx (a.ℓd ⟨k, hk⟩) P_quad (idx.val % quadTupleCard (a.ℓd ⟨k, hk⟩) P_quad) =
          quadTupleToRaw σ :=
        (quadTupleToRaw_ofIdx (a.ℓd ⟨k, hk⟩) P_quad ⟨idx.val % quadTupleCard (a.ℓd ⟨k, hk⟩) P_quad, hmod⟩).symm
      have hlmB : (natEnc (a.ℓm ⟨k, hk⟩)).length ≤ a.M' :=
        le_trans (natEnc_length_le_self _) (le_of_lt (a.hℓm_lt ⟨k, hk⟩))
      have hlyB : (natEnc (a.ℓy ⟨k, hk⟩)).length ≤ a.M' :=
        le_trans (natEnc_length_le_self _) (le_of_lt (a.hℓy_lt ⟨k, hk⟩))
      rw [hc, hraw, quadScalarApproxPad_eq hP σ P_fac (by unfold quadScalarPadLen; dsimp only; omega)]
    · simp only [hmk, Bool.false_eq_true, ↓reduceIte]

private noncomputable def ptmCoupledQuadScalarAuxPad :
    (k : ℕ) → PTM2 (pairBitEnc cqwInEnc boolListBitEnc) intPairEnc
      (fun p => coupledQuadScalarAuxPad p.1 p.2 k)
  | 0 => PTM2.const (pairBitEnc cqwInEnc boolListBitEnc) intPairEnc (1, 0)
  | k + 1 =>
    let inE := pairBitEnc cqwInEnc boolListBitEnc
    let mInp := PTM2.fst cqwInEnc boolListBitEnc
    let mPad := PTM2.snd cqwInEnc boolListBitEnc
    let mLM := mInp.comp (PTM2.fst (pairBitEnc coupledListsEnc natEnc) (pairBitEnc nat2Enc natEnc))
    let mPQ := mInp.comp (PTM2.snd (pairBitEnc coupledListsEnc natEnc) (pairBitEnc nat2Enc natEnc))
    let mLists := mLM.comp (PTM2.fst coupledListsEnc natEnc)
    let mMask := mLists.comp (PTM2.fst boolListBitEnc (pairBitEnc BTNEngine.natListBitEnc
      (pairBitEnc BTNEngine.natListBitEnc BTNEngine.natListBitEnc)))
    let mL3 := mLists.comp (PTM2.snd boolListBitEnc (pairBitEnc BTNEngine.natListBitEnc
      (pairBitEnc BTNEngine.natListBitEnc BTNEngine.natListBitEnc)))
    let mLds := mL3.comp (PTM2.fst BTNEngine.natListBitEnc (pairBitEnc BTNEngine.natListBitEnc BTNEngine.natListBitEnc))
    let mLmy := mL3.comp (PTM2.snd BTNEngine.natListBitEnc (pairBitEnc BTNEngine.natListBitEnc BTNEngine.natListBitEnc))
    let mLms := mLmy.comp (PTM2.fst BTNEngine.natListBitEnc BTNEngine.natListBitEnc)
    let mLys := mLmy.comp (PTM2.snd BTNEngine.natListBitEnc BTNEngine.natListBitEnc)
    let mPP := mPQ.comp (PTM2.fst nat2Enc natEnc)
    let mPq := mPP.comp (PTM2.fst natEnc natEnc)
    let mPfac := mPP.comp (PTM2.snd natEnc natEnc)
    let mQIdx := mPQ.comp (PTM2.snd nat2Enc natEnc)
    let mK := PTM2.const inE natEnc k
    let mBit := (mMask.pair mK).comp (PTM2.listGetD boolBitEnc false)
    let mLd := (mLds.pair mK).comp (PTM2.listGetD natEnc 0)
    let mLm := (mLms.pair mK).comp (PTM2.listGetD natEnc 0)
    let mLy := (mLys.pair mK).comp (PTM2.listGetD natEnc 0)
    let mC := mBit.cond ((mLd.pair mPq).comp ⟨tmQuadTupleCard, polyTM2_quadTupleCard⟩) (PTM2.const inE natEnc 1)
    let mDiv := (mQIdx.pair mC).comp PTM2.natDiv
    let mMod := (mQIdx.pair mC).comp PTM2.natMod
    let mPrev := ((mLM.pair (mPP.pair mDiv)).pair mPad).comp (ptmCoupledQuadScalarAuxPad k)
    let mSig := (mLd.pair (mPq.pair mMod)).comp ⟨tmQuadTupleRawOfIdx, polyTM2_quadTupleRawOfIdx⟩
    let mSIn := (mLd.pair (mLm.pair mLy)).pair (mPq.pair (mSig.pair mPfac))
    let mCur := (mSIn.pair mPad).comp ptmQuadScalarApproxPad
    let mMul := (mPrev.pair mCur).comp ptmGMul
    (mBit.cond mMul mPrev).weaken (fun _ => rfl)
attribute [irreducible] ptmCoupledQuadScalarAuxPad

private noncomputable def ptmCQSPadLen : PTM2 cqwInEnc natEnc cqsPadLen :=
  let mM' := (PTM2.fst (pairBitEnc coupledListsEnc natEnc) (pairBitEnc nat2Enc natEnc)).comp
    (PTM2.snd coupledListsEnc natEnc)
  let mPP := (PTM2.snd (pairBitEnc coupledListsEnc natEnc) (pairBitEnc nat2Enc natEnc)).comp
    (PTM2.fst nat2Enc natEnc)
  let mPq := mPP.comp (PTM2.fst natEnc natEnc)
  let mPfac := mPP.comp (PTM2.snd natEnc natEnc)
  let m2Pf := mPfac.comp PTM2.natShiftL1
  let m14Pq := ((PTM2.const cqwInEnc natEnc 14).pair mPq).comp PTM2.natMul
  let m4M := ((PTM2.const cqwInEnc natEnc 4).pair mM').comp PTM2.natMul
  ((((m2Pf.pair m14Pq).comp PTM2.natAdd).pair m4M).comp PTM2.natAdd |>.comp (PTM2.addConst 160)).weaken (fun _ => rfl)
attribute [irreducible] ptmCQSPadLen

private noncomputable def tmCoupledQuadScalar (r : ℕ) :
    TM2Spec cqwInEnc intPairEnc (fun inp => coupledQuadScalarAuxPad inp (List.replicate (cqsPadLen inp) false) r) :=
  unpadTM2 ptmCQSPadLen (ptmCoupledQuadScalarAuxPad r)

private lemma tmCoupledQuadScalar_cost (r : ℕ) :
    ∃ C d : ℕ, ∀ inp : CQWIn,
      (tmCoupledQuadScalar r).timeOf inp ≤ C * ((cqwInEnc inp).length + cqsPadLen inp + 1) ^ d ∧
      (tmCoupledQuadScalar r).spaceOf inp ≤ C * ((cqwInEnc inp).length + cqsPadLen inp + 1) ^ d :=
  unpadTM2_cost ptmCQSPadLen (ptmCoupledQuadScalarAuxPad r)
attribute [irreducible] tmCoupledQuadScalar

/-! ## Section 3: `PTM2` Extractors & Irreducible `TM2Spec` Components on `CoupledQuadQuery` -/

private abbrev cboxJmE := pairBitEnc BTNEngine.natListBitEnc natEnc
private abbrev cboxA1E := pairBitEnc (fun l : List Bool => l) cboxJmE
private abbrev cboxHdrE := pairBitEnc cboxA1E coupledListsEnc

private noncomputable def ptmCQBox (r M₀ : ℕ) :
    PTM2 (eCoupledQuadQuery (r := r) (M₀ := M₀)) (eCoupledBoxInst (r := r) (M₀ := M₀)) (fun x => x.box) :=
  PTM2.pullback (PTM2.fst eCoupledBoxInst natEnc) (fun x : CoupledQuadQuery r M₀ => (x.box, x.idx)) _ (fun _ => rfl)

private noncomputable def ptmCQIdx (r M₀ : ℕ) :
    PTM2 (eCoupledQuadQuery (r := r) (M₀ := M₀)) natEnc (fun x => x.idx) :=
  PTM2.pullback (PTM2.snd eCoupledBoxInst natEnc) (fun x : CoupledQuadQuery r M₀ => (x.box, x.idx)) _ (fun _ => rfl)

private noncomputable def ptmCQHdr (r M₀ : ℕ) :
    PTM2 (eCoupledQuadQuery (r := r) (M₀ := M₀)) cboxHdrE
      (fun x => ((encodeAffineSpec x.box.x, (List.ofFn x.box.j, x.box.M')),
        (List.ofFn x.box.mask, (List.ofFn x.box.ℓd, (List.ofFn x.box.ℓm, List.ofFn x.box.ℓy))))) :=
  (ptmCQBox r M₀).comp
    (PTM2.pullback (PTM2.fst cboxHdrE boolListBitEnc)
      (fun a : CoupledBoxInstance r M₀ =>
        (((encodeAffineSpec a.x, (List.ofFn a.j, a.M')),
          (List.ofFn a.mask, (List.ofFn a.ℓd, (List.ofFn a.ℓm, List.ofFn a.ℓy)))),
         List.replicate a.M' false)) _ (fun _ => rfl))

private noncomputable def ptmCQM' (r M₀ : ℕ) :
    PTM2 (eCoupledQuadQuery (r := r) (M₀ := M₀)) natEnc (fun x => x.box.M') :=
  (((ptmCQHdr r M₀).comp (PTM2.fst cboxA1E coupledListsEnc)).comp
    (PTM2.snd (fun l : List Bool => l) cboxJmE)).comp (PTM2.snd BTNEngine.natListBitEnc natEnc)

private noncomputable def ptmCQLists (r M₀ : ℕ) :
    PTM2 (eCoupledQuadQuery (r := r) (M₀ := M₀)) coupledListsEnc
      (fun x => (List.ofFn x.box.mask, (List.ofFn x.box.ℓd, (List.ofFn x.box.ℓm, List.ofFn x.box.ℓy)))) :=
  (ptmCQHdr r M₀).comp (PTM2.snd cboxA1E coupledListsEnc)

private noncomputable def ptmCQParams (r M₀ : ℕ) :
    PTM2 (eCoupledQuadQuery (r := r) (M₀ := M₀)) nat3Enc
      (fun x => (x.box.M', (20 * r * x.box.M', r * x.box.M'))) :=
  let mM := ptmCQM' r M₀
  let mS := ((PTM2.const (eCoupledQuadQuery (r := r) (M₀ := M₀)) natEnc r).pair mM).comp PTM2.natMul
  let mP1 := ((PTM2.const (eCoupledQuadQuery (r := r) (M₀ := M₀)) natEnc (20 * r)).pair mM).comp PTM2.natMul
  mM.pair (mP1.pair mS)

private noncomputable def ptmCQWIn (r M₀ : ℕ) :
    PTM2 (eCoupledQuadQuery (r := r) (M₀ := M₀)) cqwInEnc
      (fun x => (((List.ofFn x.box.mask, (List.ofFn x.box.ℓd, (List.ofFn x.box.ℓm, List.ofFn x.box.ℓy))), x.box.M'),
        ((coupledPquad r x.box.M', coupledP0 r (maskCard x.box.mask) x.box.M'), x.idx))) :=
  let inE := eCoupledQuadQuery (r := r) (M₀ := M₀)
  let mM := ptmCQM' r M₀
  let mLists := ptmCQLists r M₀
  let mMask := mLists.comp (PTM2.fst boolListBitEnc (pairBitEnc BTNEngine.natListBitEnc
    (pairBitEnc BTNEngine.natListBitEnc BTNEngine.natListBitEnc)))
  let mK := mMask.comp (ptmCountTrueAux r)
  let mPq := ((PTM2.const inE natEnc (10 * r)).pair mM).comp PTM2.natMul
  let m4kM := ((((PTM2.const inE natEnc 4).pair mK).comp PTM2.natMul).pair mM).comp PTM2.natMul
  let m20rM := ((PTM2.const inE natEnc (20 * r)).pair mM).comp PTM2.natMul
  let mP0 := (mM.pair (m4kM.pair m20rM)).comp ⟨tmMcP0 r 3 840, polyTM2_mcP0 r 3 840⟩
  ((mLists.pair mM).pair ((mPq.pair mP0).pair (ptmCQIdx r M₀))).weaken (fun x => by
    simp only [countTrueAux_r, coupledPquad, coupledP0])

private noncomputable def ptmCQSIn (r M₀ : ℕ) :
    PTM2 (eCoupledQuadQuery (r := r) (M₀ := M₀)) cqwInEnc
      (fun x => (((List.ofFn x.box.mask, (List.ofFn x.box.ℓd, (List.ofFn x.box.ℓm, List.ofFn x.box.ℓy))), x.box.M'),
        ((coupledPquad r x.box.M', coupledPfac r x.box.M'), x.idx))) :=
  let inE := eCoupledQuadQuery (r := r) (M₀ := M₀)
  let mM := ptmCQM' r M₀
  let mLists := ptmCQLists r M₀
  let mPq := ((PTM2.const inE natEnc (10 * r)).pair mM).comp PTM2.natMul
  let mPfac := ((PTM2.const inE natEnc ((840 * r + 30) * r)).pair mM).comp PTM2.natMul
  ((mLists.pair mM).pair ((mPq.pair mPfac).pair (ptmCQIdx r M₀))).weaken (fun _ => rfl)

private noncomputable def ptmCombineCoupledTerm :
    PTM2 (pairBitEnc intPairEnc intPairEnc) intBitEnc
      (fun p => p.1.1 * p.2.1 - p.1.2 * p.2.2) :=
  let mS := PTM2.fst intPairEnc intPairEnc
  let mZ := PTM2.snd intPairEnc intPairEnc
  let mS1 := mS.comp (PTM2.fst intBitEnc intBitEnc)
  let mS2 := mS.comp (PTM2.snd intBitEnc intBitEnc)
  let mZ0 := mZ.comp (PTM2.fst intBitEnc intBitEnc)
  let mZ1 := mZ.comp (PTM2.snd intBitEnc intBitEnc)
  (((mS1.pair mZ0).comp PTM2.intMul).pair ((mS2.pair mZ1).comp PTM2.intMul)).comp PTM2.intSub

attribute [irreducible] ptmCQBox ptmCQIdx ptmCQHdr ptmCQM' ptmCQLists
  ptmCQParams ptmCQWIn ptmCQSIn ptmCombineCoupledTerm

/-! ### Value-Polynomial Composition Helper & Irreducible Driver Components -/

private lemma polySize_comp_valuePoly' {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} {size : α → ℕ} {padLen : β → ℕ}
    (hSize : ∀ a, 2 ≤ size a)
    {M₁ : TM2Spec ea eb f} {M₂ : TM2Spec eb ec g}
    {cIn dIn : ℕ} (hIn : ∀ a, (ea a).length ≤ cIn * (size a) ^ dIn)
    (h1 : PolySize size M₁)
    (h2 : ∃ C d, ∀ b, M₂.timeOf b ≤ C * ((eb b).length + padLen b + 1) ^ d ∧
      M₂.spaceOf b ≤ C * ((eb b).length + padLen b + 1) ^ d)
    {cp dp : ℕ} (hPad : ∀ a, padLen (f a) ≤ cp * (size a) ^ dp) :
    PolySize size (TM2Spec.comp M₁ M₂) := by
  rcases h1 with ⟨C₁, d₁, hb1⟩
  rcases h2 with ⟨C₂, d₂, hb2⟩
  set D1 := max d₁ dp
  set D := max (max dIn D1) (D1 * d₂)
  set A1 := C₁ + cp + 1
  set A2 := C₂ * A1 ^ d₂
  set K := 10 * (cIn + C₁ + A2 + 2)
  refine ⟨K, D, fun a => ?_⟩
  have hs1 : 1 ≤ size a := by have := hSize a; omega
  have hS1 : 1 ≤ (size a) ^ D := one_le_pow₀ hs1
  have hInD : (ea a).length ≤ cIn * (size a) ^ D :=
    le_trans (hIn a) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_trans (le_max_left _ _) (le_max_left _ _))))
  have h1t : M₁.timeOf a ≤ C₁ * (size a) ^ D :=
    le_trans (hb1 a).1 (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right hs1 (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))))
  have h1s : M₁.spaceOf a ≤ C₁ * (size a) ^ D :=
    le_trans (hb1 a).2 (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right hs1 (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))))
  have heb_pad : (eb (f a)).length + padLen (f a) + 1 ≤ A1 * (size a) ^ D1 := by
    have ho : (eb (f a)).length ≤ C₁ * (size a) ^ D1 :=
      le_trans (tm2Spec_output_length_le_spaceOf M₁ a)
        (le_trans (hb1 a).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_max_left _ _))))
    have hp : padLen (f a) ≤ cp * (size a) ^ D1 :=
      le_trans (hPad a) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_max_right _ _)))
    have h1D1 : 1 ≤ (size a) ^ D1 := one_le_pow₀ hs1
    have hA1 : A1 * (size a) ^ D1 = C₁ * (size a) ^ D1 + cp * (size a) ^ D1 + (size a) ^ D1 := by
      dsimp only [A1]; ring
    omega
  have hpow2 : ((eb (f a)).length + padLen (f a) + 1) ^ d₂ ≤ A1 ^ d₂ * (size a) ^ D := by
    calc _ ≤ (A1 * (size a) ^ D1) ^ d₂ := Nat.pow_le_pow_left heb_pad d₂
      _ = A1 ^ d₂ * (size a) ^ (D1 * d₂) := by rw [mul_pow, ← pow_mul]
      _ ≤ A1 ^ d₂ * (size a) ^ D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_max_right _ _))
  have h2t : M₂.timeOf (f a) ≤ A2 * (size a) ^ D := by
    simpa only [A2, mul_assoc] using le_trans (hb2 (f a)).1 (Nat.mul_le_mul_left C₂ hpow2)
  have h2s : M₂.spaceOf (f a) ≤ A2 * (size a) ^ D := by
    simpa only [A2, mul_assoc] using le_trans (hb2 (f a)).2 (Nat.mul_le_mul_left C₂ hpow2)
  have hebD : (eb (f a)).length ≤ C₁ * (size a) ^ D :=
    le_trans (tm2Spec_output_length_le_spaceOf M₁ a) h1s
  have hecD : (ec (g (f a))).length ≤ A2 * (size a) ^ D :=
    le_trans (tm2Spec_output_length_le_spaceOf M₂ (f a)) h2s
  have hct := tm2Spec_comp_timeOf M₁ M₂ a
  have hcs := tm2Spec_comp_spaceOf_le M₁ M₂ a
  have hK : K * (size a) ^ D = 10 * (cIn * (size a) ^ D) + 10 * (C₁ * (size a) ^ D) +
      10 * (A2 * (size a) ^ D) + 20 * (size a) ^ D := by dsimp only [K]; ring
  constructor <;> [rw [hct]; skip] <;> omega

private noncomputable def tmCQParams (r M₀ : ℕ) :
    TM2Spec (eCoupledQuadQuery (r := r) (M₀ := M₀)) nat3Enc
      (fun x => (x.box.M', (20 * r * x.box.M', r * x.box.M'))) :=
  (ptmCQParams r M₀).spec

private lemma tmCQParams_poly {r M₀ : ℕ} (hr : 1 ≤ r) (hM₀ : 1024 ≤ M₀) (hrM₀ : 16 * r ≤ M₀) :
    PolySize (fun x : CoupledQuadQuery r M₀ => r * x.box.M') (tmCQParams r M₀) :=
  polySize_of_polyTM2 (cIn := 450) (dIn := 1)
    (fun x => by have := le_trans hM₀ x.box.hM'; nlinarith)
    (ptmCQParams r M₀).poly
    (fun x => by simpa only [pow_one] using eCoupledQuadQuery_len_le hr hM₀ hrM₀ x)
attribute [irreducible] tmCQParams

private noncomputable def tmCQBoxBuild {r M₀ : ℕ} (hr : 1 ≤ r) (hM16 : 16 ≤ M₀) :
    TM2Spec (eCoupledQuadQuery (r := r) (M₀ := M₀)) (pairBitEnc circuitDescEnc BTNEngine.natListBitEnc)
      (fun x => (coupledBoxCircuitDesc x.box, coupledBoxDesignatedWires x.box)) :=
  TM2Spec.comp (ptmCQBox r M₀).spec (tmBuildCoupledBoxCircuit hr hM16)

private lemma tmCQBoxBuild_poly (hL : Model.UnconditionalLinnik5) {r M₀ : ℕ}
    (hr : 1 ≤ r) (hM₀ : 1024 ≤ M₀) (hrM₀ : 16 * r ≤ M₀) :
    PolySize (fun x : CoupledQuadQuery r M₀ => r * x.box.M') (tmCQBoxBuild hr (by omega : 16 ≤ M₀)) := by
  have hM16 : 16 ≤ M₀ := by omega
  obtain ⟨C_b, d_b, hBuild⟩ := tmBuildCoupledBoxCircuit_poly hL hr hM16
  have hSize2 : ∀ x : CoupledQuadQuery r M₀, 2 ≤ r * x.box.M' := fun x => by
    have := le_trans hM₀ x.box.hM'; nlinarith
  have hInLen : ∀ x : CoupledQuadQuery r M₀, (eCoupledQuadQuery x).length ≤ 450 * (r * x.box.M') ^ 1 := fun x => by
    simpa only [pow_one] using eCoupledQuadQuery_len_le hr hM₀ hrM₀ x
  rcases polySize_of_polyTM2 hSize2 (ptmCQBox r M₀).poly hInLen with ⟨C1, d1, hb1⟩
  set D := max 1 (max d1 d_b)
  set K := 10 * (450 + C1 + C_b + 3)
  refine ⟨K, D, fun x => ?_⟩
  set s := r * x.box.M'
  have hs1 : 1 ≤ s := by have := hSize2 x; omega
  have hS1 : 1 ≤ s ^ D := one_le_pow₀ hs1
  have hInD : (eCoupledQuadQuery x).length ≤ 450 * s ^ D :=
    le_trans (hInLen x) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_max_left _ _)))
  have h1t : (ptmCQBox r M₀).spec.timeOf x ≤ C1 * s ^ D :=
    le_trans (hb1 x).1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_trans (le_max_left _ _) (le_max_right _ _))))
  have h1s : (ptmCQBox r M₀).spec.spaceOf x ≤ C1 * s ^ D :=
    le_trans (hb1 x).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_trans (le_max_left _ _) (le_max_right _ _))))
  have h2t : (tmBuildCoupledBoxCircuit hr hM16).timeOf x.box ≤ C_b * s ^ D :=
    le_trans (hBuild x.box).1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_trans (le_max_right _ _) (le_max_right _ _))))
  have h2s : (tmBuildCoupledBoxCircuit hr hM16).spaceOf x.box ≤ C_b * s ^ D :=
    le_trans (hBuild x.box).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hbo : (eCoupledBoxInst x.box).length ≤ C1 * s ^ D :=
    le_trans (tm2Spec_output_length_le_spaceOf (ptmCQBox r M₀).spec x) h1s
  have hco : (pairBitEnc circuitDescEnc BTNEngine.natListBitEnc
      (coupledBoxCircuitDesc x.box, coupledBoxDesignatedWires x.box)).length ≤ C_b * s ^ D :=
    le_trans (tm2Spec_output_length_le_spaceOf (tmBuildCoupledBoxCircuit hr hM16) x.box) h2s
  have hct := tm2Spec_comp_timeOf (ptmCQBox r M₀).spec (tmBuildCoupledBoxCircuit hr hM16) x
  have hcs := tm2Spec_comp_spaceOf_le (ptmCQBox r M₀).spec (tmBuildCoupledBoxCircuit hr hM16) x
  have hK : K * s ^ D = 10 * (450 * s ^ D) + 10 * (C1 * s ^ D) + 10 * (C_b * s ^ D) + 30 * s ^ D := by
    dsimp only [K]; ring
  dsimp only [tmCQBoxBuild]
  change ((ptmCQBox r M₀).spec.comp (tmBuildCoupledBoxCircuit hr hM16)).timeOf x ≤ K * s ^ D ∧
    ((ptmCQBox r M₀).spec.comp (tmBuildCoupledBoxCircuit hr hM16)).spaceOf x ≤ K * s ^ D
  constructor <;> [rw [hct]; skip] <;> omega
attribute [irreducible] tmCQBoxBuild

private noncomputable def tmCQBase {r M₀ : ℕ} (hr : 1 ≤ r) (hM16 : 16 ≤ M₀) :
    TM2Spec (eCoupledQuadQuery (r := r) (M₀ := M₀)) circuitDescEnc (fun x => coupledBoxCircuitDesc x.box) :=
  let raw := TM2Spec.comp (tmCQBoxBuild hr hM16) (TM2Spec.fst circuitDescEnc BTNEngine.natListBitEnc)
  raw

private lemma tmCQBase_poly (hL : Model.UnconditionalLinnik5) {r M₀ : ℕ}
    (hr : 1 ≤ r) (hM₀ : 1024 ≤ M₀) (hrM₀ : 16 * r ≤ M₀) :
    PolySize (fun x : CoupledQuadQuery r M₀ => r * x.box.M') (tmCQBase hr (by omega : 16 ≤ M₀)) :=
  polySize_comp_polyTM2 (cIn := 450) (dIn := 1)
    (fun x => by have := le_trans hM₀ x.box.hM'; nlinarith)
    (fun x => by simpa only [pow_one] using eCoupledQuadQuery_len_le hr hM₀ hrM₀ x)
    (tmCQBoxBuild_poly hL hr hM₀ hrM₀) (PolyTM2.fst _ _)
attribute [irreducible] tmCQBase

private noncomputable def tmCQWires {r M₀ : ℕ} (hr : 1 ≤ r) (hM16 : 16 ≤ M₀) :
    TM2Spec (eCoupledQuadQuery (r := r) (M₀ := M₀)) BTNEngine.natListBitEnc
      (fun x => coupledBoxDesignatedWires x.box) :=
  let raw := TM2Spec.comp (tmCQBoxBuild hr hM16) (TM2Spec.snd circuitDescEnc BTNEngine.natListBitEnc)
  raw

private lemma tmCQWires_poly (hL : Model.UnconditionalLinnik5) {r M₀ : ℕ}
    (hr : 1 ≤ r) (hM₀ : 1024 ≤ M₀) (hrM₀ : 16 * r ≤ M₀) :
    PolySize (fun x : CoupledQuadQuery r M₀ => r * x.box.M') (tmCQWires hr (by omega : 16 ≤ M₀)) :=
  polySize_comp_polyTM2 (cIn := 450) (dIn := 1)
    (fun x => by have := le_trans hM₀ x.box.hM'; nlinarith)
    (fun x => by simpa only [pow_one] using eCoupledQuadQuery_len_le hr hM₀ hrM₀ x)
    (tmCQBoxBuild_poly hL hr hM₀ hrM₀) (PolyTM2.snd _ _)
attribute [irreducible] tmCQWires

private def cqUvsFn {r M₀ : ℕ} (x : CoupledQuadQuery r M₀) : List IntPair :=
  coupledQuadWeightsAux (List.ofFn x.box.mask) (List.ofFn x.box.ℓd) (List.ofFn x.box.ℓm) (List.ofFn x.box.ℓy)
    x.box.M' (coupledPquad r x.box.M') (coupledP0 r (maskCard x.box.mask) x.box.M') x.idx r

private noncomputable def tmCQUvs {r M₀ : ℕ} (hr : 1 ≤ r) (hM₀ : 1024 ≤ M₀) :
    TM2Spec (eCoupledQuadQuery (r := r) (M₀ := M₀)) intPairListEnc cqUvsFn :=
  let mRaw := TM2Spec.comp (ptmCQWIn r M₀).spec (tmCoupledQuadWeights r)
  mRaw.weaken (fun x => by
    have hPq16 : 16 ≤ coupledPquad r x.box.M' := by
      unfold coupledPquad; have := le_trans hM₀ x.box.hM'; nlinarith
    exact coupledQuadWeightsAuxPad_eq x.box hPq16 (coupledP0 r (maskCard x.box.mask) x.box.M')
      (by simp [cqwPadLen]) r le_rfl ⟨x.idx, x.hIdx⟩)
    mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmCQUvs_poly {r M₀ : ℕ} (hr : 1 ≤ r) (hM₀ : 1024 ≤ M₀) (hrM₀ : 16 * r ≤ M₀) :
    PolySize (fun x : CoupledQuadQuery r M₀ => r * x.box.M') (tmCQUvs hr hM₀) := by
  have hSize2 : ∀ x : CoupledQuadQuery r M₀, 2 ≤ r * x.box.M' := fun x => by
    have := le_trans hM₀ x.box.hM'; nlinarith
  have hInLen : ∀ x : CoupledQuadQuery r M₀, (eCoupledQuadQuery x).length ≤ 450 * (r * x.box.M') ^ 1 := fun x => by
    simpa only [pow_one] using eCoupledQuadQuery_len_le hr hM₀ hrM₀ x
  have hInP := polySize_of_polyTM2 hSize2 (ptmCQWIn r M₀).poly hInLen
  have hPad : ∀ x : CoupledQuadQuery r M₀,
      cqwPadLen (((List.ofFn x.box.mask, (List.ofFn x.box.ℓd, (List.ofFn x.box.ℓm, List.ofFn x.box.ℓy))), x.box.M'),
        ((coupledPquad r x.box.M', coupledP0 r (maskCard x.box.mask) x.box.M'), x.idx)) ≤
      (2000 * r + 300) * (r * x.box.M') ^ 1 := fun x => by
    have hM' : 1024 ≤ x.box.M' := le_trans hM₀ x.box.hM'
    have hP0_mono : coupledP0 r (maskCard x.box.mask) x.box.M' ≤ coupledP0 r r x.box.M' :=
      coupledP0_mono (maskCard_le x.box.mask)
    have hP0_le := (mcPRec_le (r := r) (C₁ := 3) (C₂ := 840) (C₃ := 20)
      (M := x.box.M') (K := 4 * r * x.box.M') (P₁ := 20 * r * x.box.M') (s := r * x.box.M')
      hr le_rfl (by nlinarith) le_rfl (by nlinarith)).1
    have hMle : x.box.M' ≤ r * x.box.M' := Nat.le_mul_of_pos_left _ hr
    have hPq : coupledPquad r x.box.M' = 10 * (r * x.box.M') := by unfold coupledPquad; ring
    have hP0_bd : coupledP0 r (maskCard x.box.mask) x.box.M' ≤ (2000 * r + 40) * (r * x.box.M') :=
      le_trans (le_trans hP0_mono hP0_le) (Nat.mul_le_mul_right _ (by omega))
    unfold cqwPadLen; dsimp only; rw [hPq, pow_one]
    have hexp : (2000 * r + 300) * (r * x.box.M') =
        (2000 * r + 40) * (r * x.box.M') + 260 * (r * x.box.M') := by ring
    omega
  exact polySize_comp_valuePoly' hSize2 hInLen hInP (tmCoupledQuadWeights_cost r) hPad
attribute [irreducible] tmCQUvs

private noncomputable def tmCQWeights {r M₀ : ℕ} (hr : 1 ≤ r) (hM₀ : 1024 ≤ M₀) :
    TM2Spec (eCoupledQuadQuery (r := r) (M₀ := M₀)) (pairBitEnc BTNEngine.natListBitEnc intPairListEnc)
      (fun x => (coupledBoxDesignatedWires x.box, cqUvsFn x)) :=
  TM2Spec.pair (tmCQWires hr (by omega : 16 ≤ M₀)) (tmCQUvs hr hM₀)

private lemma tmCQWeights_poly (hL : Model.UnconditionalLinnik5) {r M₀ : ℕ}
    (hr : 1 ≤ r) (hM₀ : 1024 ≤ M₀) (hrM₀ : 16 * r ≤ M₀) :
    PolySize (fun x : CoupledQuadQuery r M₀ => r * x.box.M') (tmCQWeights hr hM₀) :=
  polySize_pair (cIn := 450) (dIn := 1)
    (fun x => by have := le_trans hM₀ x.box.hM'; nlinarith)
    (fun x => by simpa only [pow_one] using eCoupledQuadQuery_len_le hr hM₀ hrM₀ x)
    (tmCQWires_poly hL hr hM₀ hrM₀) (tmCQUvs_poly hr hM₀ hrM₀)
attribute [irreducible] tmCQWeights

private def cqScFn {r M₀ : ℕ} (x : CoupledQuadQuery r M₀) : IntPair :=
  coupledQuadScalarAux (List.ofFn x.box.mask) (List.ofFn x.box.ℓd) (List.ofFn x.box.ℓm) (List.ofFn x.box.ℓy)
    (coupledPquad r x.box.M') (coupledPfac r x.box.M') x.idx r

private noncomputable def tmCQScalar {r M₀ : ℕ} (hr : 1 ≤ r) (hM₀ : 1024 ≤ M₀) :
    TM2Spec (eCoupledQuadQuery (r := r) (M₀ := M₀)) intPairEnc cqScFn :=
  let mRaw := TM2Spec.comp (ptmCQSIn r M₀).spec (tmCoupledQuadScalar r)
  mRaw.weaken (fun x => by
    have hPq16 : 16 ≤ coupledPquad r x.box.M' := by
      unfold coupledPquad; have := le_trans hM₀ x.box.hM'; nlinarith
    exact coupledQuadScalarAuxPad_eq x.box hPq16 (coupledPfac r x.box.M')
      (by simp [cqsPadLen]) r le_rfl ⟨x.idx, x.hIdx⟩)
    mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmCQScalar_poly {r M₀ : ℕ} (hr : 1 ≤ r) (hM₀ : 1024 ≤ M₀) (hrM₀ : 16 * r ≤ M₀) :
    PolySize (fun x : CoupledQuadQuery r M₀ => r * x.box.M') (tmCQScalar hr hM₀) := by
  have hSize2 : ∀ x : CoupledQuadQuery r M₀, 2 ≤ r * x.box.M' := fun x => by
    have := le_trans hM₀ x.box.hM'; nlinarith
  have hInLen : ∀ x : CoupledQuadQuery r M₀, (eCoupledQuadQuery x).length ≤ 450 * (r * x.box.M') ^ 1 := fun x => by
    simpa only [pow_one] using eCoupledQuadQuery_len_le hr hM₀ hrM₀ x
  have hInP := polySize_of_polyTM2 hSize2 (ptmCQSIn r M₀).poly hInLen
  have hPad : ∀ x : CoupledQuadQuery r M₀,
      cqsPadLen (((List.ofFn x.box.mask, (List.ofFn x.box.ℓd, (List.ofFn x.box.ℓm, List.ofFn x.box.ℓy))), x.box.M'),
        ((coupledPquad r x.box.M', coupledPfac r x.box.M'), x.idx)) ≤
      (2000 * r + 400) * (r * x.box.M') ^ 1 := fun x => by
    have hM' : 1024 ≤ x.box.M' := le_trans hM₀ x.box.hM'
    have hMle : x.box.M' ≤ r * x.box.M' := Nat.le_mul_of_pos_left _ hr
    have hPq : coupledPquad r x.box.M' = 10 * (r * x.box.M') := by unfold coupledPquad; ring
    have hPf : coupledPfac r x.box.M' = (840 * r + 30) * (r * x.box.M') := by unfold coupledPfac; ring
    unfold cqsPadLen; dsimp only; rw [hPq, hPf, pow_one]
    have hexp : (2000 * r + 400) * (r * x.box.M') =
        2 * ((840 * r + 30) * (r * x.box.M')) + 320 * r * (r * x.box.M') + 340 * (r * x.box.M') := by ring
    omega
  exact polySize_comp_valuePoly' hSize2 hInLen hInP (tmCoupledQuadScalar_cost r) hPad
attribute [irreducible] tmCQScalar

/-! ## Section 4: Per-Node Matrix-Chain + Scalar Machine (`coupledTermMachine_exists`) -/

private lemma subexp_combine_arith {t_comb t_mc A_t0 A_s A_t d_t0 Ds Dt s : ℕ} {c_t : ℝ}
    (hc_pos : 0 < c_t) (hs : 1024 ≤ s) (hd1 : d_t0 ≤ Dt) (hd2 : Ds ≤ Dt)
    (hAt : 4 * A_t0 + A_s ≤ A_t)
    (hSplit : t_comb ≤ 4 * t_mc + A_s * s ^ Ds)
    (hMC : (t_mc : ℝ) ≤ (A_t0 : ℝ) * (s : ℝ) ^ d_t0 *
      (2 : ℝ) ^ (c_t * (s : ℝ) / Real.sqrt (Real.log (s : ℝ)))) :
    (t_comb : ℝ) ≤ (A_t : ℝ) * (s : ℝ) ^ Dt *
      (2 : ℝ) ^ (c_t * (s : ℝ) / Real.sqrt (Real.log (s : ℝ))) := by
  have hExpGe1 : (1 : ℝ) ≤ (2 : ℝ) ^ (c_t * (s : ℝ) / Real.sqrt (Real.log (s : ℝ))) :=
    one_le_two_rpow_subexp hc_pos (by omega)
  have hs1R : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
  have hDt0 : (s : ℝ) ^ d_t0 ≤ (s : ℝ) ^ Dt := pow_le_pow_right₀ hs1R hd1
  have hDsDt : (s : ℝ) ^ Ds ≤ (s : ℝ) ^ Dt := pow_le_pow_right₀ hs1R hd2
  set E := (s : ℝ) ^ Dt * (2 : ℝ) ^ (c_t * (s : ℝ) / Real.sqrt (Real.log (s : ℝ)))
  have hE_nn : 0 ≤ E := by positivity
  have hMC_r : (t_mc : ℝ) ≤ (A_t0 : ℝ) * E := by
    have h2 := mul_le_mul_of_nonneg_left hDt0 (by positivity : (0 : ℝ) ≤ (A_t0 : ℝ))
    have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (c_t * (s : ℝ) / Real.sqrt (Real.log (s : ℝ))))
    simpa only [E, mul_assoc] using le_trans hMC h3
  have hPoly_r : (A_s : ℝ) * (s : ℝ) ^ Ds ≤ (A_s : ℝ) * E := by
    have h1 : (A_s : ℝ) * (s : ℝ) ^ Ds ≤ (A_s : ℝ) * (s : ℝ) ^ Dt :=
      mul_le_mul_of_nonneg_left hDsDt (by positivity)
    calc (A_s : ℝ) * (s : ℝ) ^ Ds ≤ (A_s : ℝ) * (s : ℝ) ^ Dt * 1 := by simpa only [mul_one] using h1
      _ ≤ (A_s : ℝ) * (s : ℝ) ^ Dt * (2 : ℝ) ^ (c_t * (s : ℝ) / Real.sqrt (Real.log (s : ℝ))) :=
        mul_le_mul_of_nonneg_left hExpGe1 (by positivity)
      _ = (A_s : ℝ) * E := by dsimp only [E]; ring
  have hSplitR : (t_comb : ℝ) ≤ 4 * (t_mc : ℝ) + (A_s : ℝ) * (s : ℝ) ^ Ds := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hSplit
  have hAt_ge : 4 * (A_t0 : ℝ) + (A_s : ℝ) ≤ (A_t : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hAt
  calc (t_comb : ℝ) ≤ 4 * (t_mc : ℝ) + (A_s : ℝ) * (s : ℝ) ^ Ds := hSplitR
    _ ≤ 4 * ((A_t0 : ℝ) * E) + (A_s : ℝ) * E :=
        add_le_add (mul_le_mul_of_nonneg_left hMC_r (by norm_num)) hPoly_r
    _ = (4 * (A_t0 : ℝ) + (A_s : ℝ)) * E := by ring
    _ ≤ (A_t : ℝ) * E := mul_le_mul_of_nonneg_right hAt_ge hE_nn
    _ = (A_t : ℝ) * (s : ℝ) ^ Dt * (2 : ℝ) ^ (c_t * (s : ℝ) / Real.sqrt (Real.log (s : ℝ))) := by
        dsimp only [E]; ring

private lemma combine_coupled_scalar_mc_bounds {r M₀ : ℕ} (hr : 1 ≤ r) (hM₀ : 1024 ≤ M₀) (hrM₀ : 16 * r ≤ M₀)
    {mcFn : CoupledQuadQuery r M₀ → IntPair}
    (M_mc : TM2Spec (eCoupledQuadQuery (r := r) (M₀ := M₀)) intPairEnc mcFn)
    {c_t : ℝ} {A_t0 d_t0 A_s0 d_s0 : ℕ} (hc_pos : 0 < c_t)
    (hMC : ∀ x : CoupledQuadQuery r M₀,
      (M_mc.timeOf x : ℝ) ≤ (A_t0 : ℝ) * ((r * x.box.M' : ℕ) : ℝ) ^ d_t0 *
        (2 : ℝ) ^ (c_t * ((r * x.box.M' : ℕ) : ℝ) / Real.sqrt (Real.log ((r * x.box.M' : ℕ) : ℝ))) ∧
      M_mc.spaceOf x ≤ A_s0 * (r * x.box.M') ^ d_s0) :
    ∃ (M_comb : TM2Spec (eCoupledQuadQuery (r := r) (M₀ := M₀)) intBitEnc
        (fun x => (cqScFn x).1 * (mcFn x).1 - (cqScFn x).2 * (mcFn x).2))
      (A_t d_t A_s d_s : ℕ),
      1 ≤ A_t ∧ 1 ≤ A_s ∧
      ∀ x : CoupledQuadQuery r M₀,
        (M_comb.timeOf x : ℝ) ≤ (A_t : ℝ) * ((r * x.box.M' : ℕ) : ℝ) ^ d_t *
          (2 : ℝ) ^ (c_t * ((r * x.box.M' : ℕ) : ℝ) / Real.sqrt (Real.log ((r * x.box.M' : ℕ) : ℝ))) ∧
        M_comb.spaceOf x ≤ A_s * (r * x.box.M') ^ d_s := by
  let M_sc := tmCQScalar hr hM₀
  let M_pair := TM2Spec.pair M_sc M_mc
  let M_comb := TM2Spec.comp M_pair ptmCombineCoupledTerm.spec
  rcases tmCQScalar_poly hr hM₀ hrM₀ with ⟨Csc, dsc, hScB⟩
  rcases ptmCombineCoupledTerm.poly with ⟨Cc, dc, hCcB⟩
  set Ds0 := max 1 (max dsc d_s0)
  set Bs := 4 * (Csc + A_s0) + 10
  set Ds := max Ds0 (Ds0 * dc)
  set A_s := 20 * (450 + Csc + A_s0 + Cc * Bs ^ dc + 10)
  set Dt := max d_t0 Ds
  set A_t := 20 * (A_t0 + A_s + 10)
  refine ⟨M_comb, A_t, Dt, A_s, Ds, by dsimp only [A_t]; omega, by dsimp only [A_s]; omega, fun x => ?_⟩
  set s := r * x.box.M'
  have hs1024 : 1024 ≤ s := le_trans (le_trans hM₀ x.box.hM') (Nat.le_mul_of_pos_left _ hr)
  have hs1 : 1 ≤ s := by omega
  have h1Ds : 1 ≤ s ^ Ds := one_le_pow₀ hs1
  have h1Ds0 : 1 ≤ s ^ Ds0 := one_le_pow₀ hs1
  have hInLen : (eCoupledQuadQuery x).length ≤ 450 * s := eCoupledQuadQuery_len_le hr hM₀ hrM₀ x
  have hSc_t : M_sc.timeOf x ≤ Csc * s ^ Ds0 :=
    le_trans (hScB x).1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_trans (le_max_left _ _) (le_max_right _ _))))
  have hSc_s : M_sc.spaceOf x ≤ Csc * s ^ Ds0 :=
    le_trans (hScB x).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_trans (le_max_left _ _) (le_max_right _ _))))
  have hMC_s : M_mc.spaceOf x ≤ A_s0 * s ^ Ds0 :=
    le_trans (hMC x).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hSc_o : (intPairEnc (cqScFn x)).length ≤ Csc * s ^ Ds0 :=
    le_trans (tm2Spec_output_length_le_spaceOf M_sc x) hSc_s
  have hMC_o : (intPairEnc (mcFn x)).length ≤ A_s0 * s ^ Ds0 :=
    le_trans (tm2Spec_output_length_le_spaceOf M_mc x) hMC_s
  have hPairLen : (pairBitEnc intPairEnc intPairEnc (cqScFn x, mcFn x)).length + 1 ≤ Bs * s ^ Ds0 := by
    rw [pairBitEnc_length]; dsimp only
    have hBs : Bs * s ^ Ds0 = 4 * (Csc * s ^ Ds0) + 4 * (A_s0 * s ^ Ds0) + 10 * s ^ Ds0 := by dsimp only [Bs]; ring
    omega
  have hPowC : ((pairBitEnc intPairEnc intPairEnc (cqScFn x, mcFn x)).length + 1) ^ dc ≤ Bs ^ dc * s ^ Ds := by
    calc _ ≤ (Bs * s ^ Ds0) ^ dc := Nat.pow_le_pow_left hPairLen dc
      _ = Bs ^ dc * s ^ (Ds0 * dc) := by rw [mul_pow, ← pow_mul]
      _ ≤ Bs ^ dc * s ^ Ds := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_max_right _ _))
  have hCc_t : ptmCombineCoupledTerm.spec.timeOf (cqScFn x, mcFn x) ≤ Cc * Bs ^ dc * s ^ Ds := by
    simpa only [mul_assoc] using le_trans (hCcB (cqScFn x, mcFn x)).1 (Nat.mul_le_mul_left Cc hPowC)
  have hCc_s : ptmCombineCoupledTerm.spec.spaceOf (cqScFn x, mcFn x) ≤ Cc * Bs ^ dc * s ^ Ds := by
    simpa only [mul_assoc] using le_trans (hCcB (cqScFn x, mcFn x)).2 (Nat.mul_le_mul_left Cc hPowC)
  have hCc_o : (intBitEnc ((cqScFn x).1 * (mcFn x).1 - (cqScFn x).2 * (mcFn x).2)).length ≤ Cc * Bs ^ dc * s ^ Ds :=
    le_trans (tm2Spec_output_length_le_spaceOf ptmCombineCoupledTerm.spec (cqScFn x, mcFn x)) hCc_s
  have hInDs : (eCoupledQuadQuery x).length ≤ 450 * s ^ Ds :=
    le_trans hInLen (Nat.mul_le_mul_left _ (by simpa only [pow_one] using Nat.pow_le_pow_right hs1 (le_trans (le_max_left 1 _) (le_max_left _ _))))
  have hDs0_Ds : s ^ Ds0 ≤ s ^ Ds := Nat.pow_le_pow_right hs1 (le_max_left _ _)
  have hSc_s' : M_sc.spaceOf x ≤ Csc * s ^ Ds := le_trans hSc_s (Nat.mul_le_mul_left _ hDs0_Ds)
  have hSc_t' : M_sc.timeOf x ≤ Csc * s ^ Ds := le_trans hSc_t (Nat.mul_le_mul_left _ hDs0_Ds)
  have hMC_s' : M_mc.spaceOf x ≤ A_s0 * s ^ Ds := le_trans hMC_s (Nat.mul_le_mul_left _ hDs0_Ds)
  have hSc_o' : (intPairEnc (cqScFn x)).length ≤ Csc * s ^ Ds := le_trans hSc_o (Nat.mul_le_mul_left _ hDs0_Ds)
  have hMC_o' : (intPairEnc (mcFn x)).length ≤ A_s0 * s ^ Ds := le_trans hMC_o (Nat.mul_le_mul_left _ hDs0_Ds)
  have hPair_o : (pairBitEnc intPairEnc intPairEnc (cqScFn x, mcFn x)).length ≤ 2 * (Csc * s ^ Ds) + A_s0 * s ^ Ds + 2 := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hPair_s := tm2Spec_pair_spaceOf_le M_sc M_mc x
  have hComb_s := tm2Spec_comp_spaceOf_le M_pair ptmCombineCoupledTerm.spec x
  have hAs_exp : A_s * s ^ Ds = 20 * (450 * s ^ Ds) + 20 * (Csc * s ^ Ds) +
      20 * (A_s0 * s ^ Ds) + 20 * (Cc * Bs ^ dc * s ^ Ds) + 200 * s ^ Ds := by
    dsimp only [A_s]; ring
  have hSp : M_comb.spaceOf x ≤ A_s * s ^ Ds := by
    dsimp only [M_comb, M_pair] at hComb_s hPair_s ⊢; omega
  have hPair_t := tm2Spec_pair_timeOf M_sc M_mc x
  have hComb_t := tm2Spec_comp_timeOf M_pair ptmCombineCoupledTerm.spec x
  have hTmSplit : M_comb.timeOf x ≤ 4 * M_mc.timeOf x + A_s * s ^ Ds := by
    dsimp only [M_comb, M_pair] at hComb_t hPair_t ⊢; rw [hComb_t, hPair_t]; omega
  have hTmR : (M_comb.timeOf x : ℝ) ≤ (A_t : ℝ) * (s : ℝ) ^ Dt *
      (2 : ℝ) ^ (c_t * (s : ℝ) / Real.sqrt (Real.log (s : ℝ))) :=
    subexp_combine_arith hc_pos hs1024 (le_max_left _ _) (le_max_right _ _)
      (by dsimp only [A_t]; omega) hTmSplit (hMC x).1
  exact ⟨hTmR, hSp⟩

/-- **Per-Node Coupled Term Machine**: Under `BTNOracleTM2` and `UnconditionalLinnik5`, for every
fixed `r ≥ 1`, there exist `M₀ ≥ max 1024 (16 * r)` and a `FinTM2` machine computing
`coupledTermInt x.box x.idx` on every `x : CoupledQuadQuery r M₀` in subexponential time
`A_t * (r * M')^d_t * 2^(c_t * (r * M') / √(log (r * M')))` and polynomial space
`A_s * (r * M')^d_s`. -/
theorem coupledTermMachine_exists (r : ℕ) (hr : 1 ≤ r)
    (hBTN : Model.BTNOracleTM2) (hL : Model.UnconditionalLinnik5) :
    ∃ (M₀ : ℕ), 1024 ≤ M₀ ∧ 16 * r ≤ M₀ ∧
      ∃ (M_term : TM2Spec (eCoupledQuadQuery (r := r) (M₀ := M₀)) intBitEnc (fun x => coupledTermInt x.box x.idx))
        (c_t : ℝ) (A_t d_t A_s d_s : ℕ),
        0 < c_t ∧ 1 ≤ A_t ∧ 1 ≤ A_s ∧
        ∀ x : CoupledQuadQuery r M₀,
          (M_term.timeOf x : ℝ) ≤ (A_t : ℝ) * ((r * x.box.M' : ℕ) : ℝ) ^ d_t *
            (2 : ℝ) ^ (c_t * ((r * x.box.M' : ℕ) : ℝ) / Real.sqrt (Real.log ((r * x.box.M' : ℕ) : ℝ))) ∧
          M_term.spaceOf x ≤ A_s * (r * x.box.M') ^ d_s := by
  obtain ⟨M₀_box, C_edge, _, _, _, hM₀_box_1024, _, hSum⟩ := coupledBoxCircuit_summary hL hr
  set M₀ := max M₀_box (16 * r)
  have hM₀_1024 : 1024 ≤ M₀ := le_trans hM₀_box_1024 (le_max_left _ _)
  have hrM₀ : 16 * r ≤ M₀ := le_max_right _ _
  have hM₀_16 : 16 ≤ M₀ := by omega
  have hM₀_ge : M₀_box ≤ M₀ := le_max_left _ _
  let wTrue : (x : CoupledQuadQuery r M₀) → Fin (coupledBoxDesignatedWires x.box).length → ℂ := fun x t =>
    coupledTrueWeight x.box (coupledPquad r x.box.M')
      (coupledQuadEquiv x.box.mask x.box.ℓd (coupledPquad r x.box.M') ⟨x.idx, x.hIdx⟩) t
  obtain ⟨M_mc, c_t, A_t0, d_t0, A_s0, d_s0, hc_pos, _, _, hMC⟩ :=
    matrixChain_driver_tm2 hBTN (r := r) (C₁ := 3) (C₂ := 840) (C₃ := 20)
      hr (by decide) (by decide) (by decide)
      (fun x : CoupledQuadQuery r M₀ => r * x.box.M')
      (fun x => x.box.M')
      (fun x => 20 * r * x.box.M')
      (fun x => le_trans (le_trans hM₀_1024 x.box.hM') (Nat.le_mul_of_pos_left _ hr))
      (fun x => by have := le_trans hM₀_1024 x.box.hM'; omega)
      (fun x => le_rfl)
      (fun x => by
        have h1 : 1024 ≤ r * x.box.M' := le_trans (le_trans hM₀_1024 x.box.hM') (Nat.le_mul_of_pos_left _ hr)
        have h2 : 20 * r * x.box.M' = 20 * (r * x.box.M') := by ring
        omega)
      450 1 (fun x => by simpa only [pow_one] using eCoupledQuadQuery_len_le hr hM₀_1024 hrM₀ x)
      (tmCQParams r M₀) (tmCQParams_poly hr hM₀_1024 hrM₀)
      (fun x => coupledBoxCircuitDesc x.box) (tmCQBase hr hM₀_16) (tmCQBase_poly hL hr hM₀_1024 hrM₀)
      (fun x => by rw [← coupledBoxCircuitDesc_weakenM0 hM₀_ge x.box]; exact (hSum (x.box.weakenM0 hM₀_ge)).1)
      (fun x => by rw [← coupledBoxCircuitDesc_weakenM0 hM₀_ge x.box]; exact (hSum (x.box.weakenM0 hM₀_ge)).2.1)
      (fun x => by rw [← coupledBoxCircuitDesc_weakenM0 hM₀_ge x.box]; exact (hSum (x.box.weakenM0 hM₀_ge)).2.2.2.2.2.2.2.2.2.1)
      C_edge (fun x => by rw [← coupledBoxCircuitDesc_weakenM0 hM₀_ge x.box]; exact (hSum (x.box.weakenM0 hM₀_ge)).2.2.1)
      (fun x => by rw [← coupledBoxCircuitDesc_weakenM0 hM₀_ge x.box]; exact (hSum (x.box.weakenM0 hM₀_ge)).2.2.2.2.1)
      (2 * C_edge) 1 (fun x => by
        rw [← coupledBoxCircuitDesc_weakenM0 hM₀_ge x.box, pow_one]
        exact (hSum (x.box.weakenM0 hM₀_ge)).2.2.2.2.2.2.1)
      (fun x => coupledBoxDesignatedWires x.box) cqUvsFn (tmCQWeights hr hM₀_1024) (tmCQWeights_poly hL hr hM₀_1024 hrM₀)
      (fun x => (coupledQuadWeightsAux_length x.box (coupledPquad r x.box.M')
        (coupledP0 r (maskCard x.box.mask) x.box.M') ⟨x.idx, x.hIdx⟩).symm)
      (fun x => by
        have hd := (hSum (x.box.weakenM0 hM₀_ge)).2.2.2.2.2.2.2.2.2.2.2.1
        rw [coupledBoxDesignatedWires_weakenM0] at hd
        exact ⟨hd.1, le_trans hd.2.1 (Nat.mul_le_mul_right x.box.M' (by omega : 4 * r ≤ 8 * r))⟩)
      (fun x => by
        have hd := (hSum (x.box.weakenM0 hM₀_ge)).2.2.2.2.2.2.2.2.2.2.2.1.2.2
        rw [coupledBoxDesignatedWires_weakenM0, coupledBoxCircuitDesc_weakenM0] at hd
        exact hd)
      wTrue
      (fun x => coupledBox_quadTrueWeight_prod_norm_le hr hM₀_16 x.box
        (coupledQuadEquiv x.box.mask x.box.ℓd (coupledPquad r x.box.M') ⟨x.idx, x.hIdx⟩))
      (fun x t => by
        have hlen : (coupledBoxDesignatedWires x.box).length = 4 * maskCard x.box.mask * x.box.M' :=
          coupledBoxDesignatedWires_length_eq x.box
        have hPq16 : 16 ≤ coupledPquad r x.box.M' := by
          unfold coupledPquad; have := le_trans hM₀_1024 x.box.hM'; nlinarith
        have hr0 := coupledQuadWeightsAux_hRound x.box hPq16 (coupledP0 r (maskCard x.box.mask) x.box.M')
          ⟨x.idx, x.hIdx⟩ t
        simpa only [cqUvsFn, wTrue, hlen, coupledP0] using hr0)
  obtain ⟨M_comb, A_t, d_t, A_s, d_s, hAt, hAs, hComb⟩ :=
    combine_coupled_scalar_mc_bounds hr hM₀_1024 hrM₀ M_mc hc_pos hMC
  have hCombEq : ∀ x : CoupledQuadQuery r M₀,
      (cqScFn x).1 * matrixChainZ0 (coupledBoxCircuitDesc x.box)
          (mcP0 r 3 840 x.box.M' (coupledBoxDesignatedWires x.box).length (20 * r * x.box.M'))
          (coupledBoxDesignatedWires x.box) (cqUvsFn x) -
      (cqScFn x).2 * matrixChainZ1 (coupledBoxCircuitDesc x.box)
          (mcP0 r 3 840 x.box.M' (coupledBoxDesignatedWires x.box).length (20 * r * x.box.M'))
          (coupledBoxDesignatedWires x.box) (cqUvsFn x) =
      coupledTermInt x.box x.idx := by
    intro x
    have hlen : (coupledBoxDesignatedWires x.box).length = 4 * maskCard x.box.mask * x.box.M' :=
      coupledBoxDesignatedWires_length_eq x.box
    simp only [coupledTermInt, cqScFn, cqUvsFn, hlen, coupledP0]
  exact ⟨M₀, hM₀_1024, hrM₀,
    M_comb.weaken hCombEq M_comb.timeOf M_comb.spaceOf (fun _ => le_rfl) (fun _ => le_rfl),
    c_t, A_t, d_t, A_s, d_s, hc_pos, hAt, hAs, hComb⟩

end PrimeDirichletTM2.TM2.AffineCounting
