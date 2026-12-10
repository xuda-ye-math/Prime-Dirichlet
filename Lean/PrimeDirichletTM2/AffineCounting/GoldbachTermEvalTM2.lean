import PrimeDirichletTM2.AffineCounting.GoldbachEvalError
import PrimeDirichletTM2.AffineCounting.GoldbachBoxCircuitTM2
import PrimeDirichletTM2.BTNEngine.MatrixChainDriver

/-!
# Goldbach `r = 2` Per-Node Matrix-Chain + Scalar `FinTM2` Evaluator (`GoldbachTermEvalTM2`)

Instantiates `matrixChain_driver_tm2` once on `GoldbachQuadQuery M₀` (covering all three non-empty
subsets `(true, false)`, `(false, true)`, `(true, true)` uniformly at `r = 2, C₁ = 3, C₂ = 672,
C₃ = 20, size x = 2 * x.box.M', P₁ = 40 * x.box.M'`) and combines its exact integer contraction
`(Z₀, Z₁)` with `tmGBQScalar` on the common denominator `2^(gbShiftE x.box.M')` to export
`gbTermMachine_exists`.
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory PrimeDirichletTM2.QuadratureMath
open PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines PrimeDirichletTM2.TM2.BTNEngine
open PrimeDirichletTM2.TM2.ArithSubroutines
open PrimeDirichletTM2.BTNMath

namespace PrimeDirichletTM2.TM2.AffineCounting

set_option Elab.async false

/-! ## Section 1: `GoldbachQuadQuery` and Input-Length Bound -/

/-- A Goldbach dyadic box paired with a valid flat quadrature node index `idx < gbQuadCard box`. -/
structure GoldbachQuadQuery (M₀ : ℕ) where
  box : GoldbachBoxInstance M₀
  idx : ℕ
  hIdx : idx < gbQuadCard box

/-- Canonical binary encoding of `GoldbachQuadQuery`. -/
def eGoldbachQuadQuery {M₀ : ℕ} (x : GoldbachQuadQuery M₀) : List Bool :=
  pairBitEnc eGoldbachBoxInst natEnc (x.box, x.idx)

lemma eGoldbachQuadQuery_len_le {M₀ : ℕ} (hM₀ : 1024 ≤ M₀) (x : GoldbachQuadQuery M₀) :
    (eGoldbachQuadQuery x).length ≤ 150 * (2 * x.box.M') := by
  have hM16 : 16 ≤ M₀ := by omega
  have hM' : 1024 ≤ x.box.M' := le_trans hM₀ x.box.hM'
  have hBox := (eGoldbachBoxInst_len_bounds hM16 x.box).2
  have hIdxLt : x.idx < 2 ^ (22 * x.box.M') :=
    lt_of_lt_of_le x.hIdx (gbQuadCard_le_two_pow hM₀ x.box)
  have hIdxLen : (natEnc x.idx).length ≤ 22 * x.box.M' + 1 := natEnc_length_le_of_le_two_pow (le_of_lt hIdxLt)
  unfold eGoldbachQuadQuery
  rw [pairBitEnc_length]; dsimp only
  omega

/-! ## Section 2: Irreducible `PTM2` Extractors & Input Builders on `GoldbachQuadQuery` -/

private abbrev gbNNenc := pairBitEnc nat2Enc nat2Enc
private abbrev gbA1enc := pairBitEnc gbNNenc natEnc
private abbrev gbB2enc := pairBitEnc boolBitEnc boolBitEnc
private abbrev gbL6enc := pairBitEnc nat3Enc nat3Enc
private abbrev gbA2enc := pairBitEnc gbB2enc gbL6enc
private abbrev gbHdrEnc := pairBitEnc gbA1enc gbA2enc

private noncomputable def ptmGBQBox (M₀ : ℕ) :
    PTM2 (eGoldbachQuadQuery (M₀ := M₀)) (eGoldbachBoxInst (M₀ := M₀)) (fun x => x.box) :=
  PTM2.pullback (PTM2.fst eGoldbachBoxInst natEnc) (fun x : GoldbachQuadQuery M₀ => (x.box, x.idx)) _ (fun _ => rfl)

private noncomputable def ptmGBQIdx (M₀ : ℕ) :
    PTM2 (eGoldbachQuadQuery (M₀ := M₀)) natEnc (fun x => x.idx) :=
  PTM2.pullback (PTM2.snd eGoldbachBoxInst natEnc) (fun x : GoldbachQuadQuery M₀ => (x.box, x.idx)) _ (fun _ => rfl)

private noncomputable def ptmGBQHdr (M₀ : ℕ) :
    PTM2 (eGoldbachQuadQuery (M₀ := M₀)) gbHdrEnc
      (fun x =>
        ((((x.box.x.N, x.box.x.N₀), (x.box.j₁, x.box.j₂)), x.box.M'),
         ((x.box.mask₁, x.box.mask₂),
          ((x.box.ℓd₁, (x.box.ℓm₁, x.box.ℓy₁)), (x.box.ℓd₂, (x.box.ℓm₂, x.box.ℓy₂)))))) :=
  (ptmGBQBox M₀).comp
    (PTM2.pullback (PTM2.fst gbHdrEnc boolListBitEnc)
      (fun a : GoldbachBoxInstance M₀ =>
        (((((a.x.N, a.x.N₀), (a.j₁, a.j₂)), a.M'),
          ((a.mask₁, a.mask₂), ((a.ℓd₁, (a.ℓm₁, a.ℓy₁)), (a.ℓd₂, (a.ℓm₂, a.ℓy₂))))),
         List.replicate a.M' false))
      _ (fun _ => rfl))

private noncomputable def ptmGBQM' (M₀ : ℕ) :
    PTM2 (eGoldbachQuadQuery (M₀ := M₀)) natEnc (fun x => x.box.M') :=
  ((ptmGBQHdr M₀).comp (PTM2.fst gbA1enc gbA2enc)).comp (PTM2.snd gbNNenc natEnc)

private noncomputable def ptmGBQMask1 (M₀ : ℕ) :
    PTM2 (eGoldbachQuadQuery (M₀ := M₀)) boolBitEnc (fun x => x.box.mask₁) :=
  (((ptmGBQHdr M₀).comp (PTM2.snd gbA1enc gbA2enc)).comp (PTM2.fst gbB2enc gbL6enc)).comp
    (PTM2.fst boolBitEnc boolBitEnc)

private noncomputable def ptmGBQMask2 (M₀ : ℕ) :
    PTM2 (eGoldbachQuadQuery (M₀ := M₀)) boolBitEnc (fun x => x.box.mask₂) :=
  (((ptmGBQHdr M₀).comp (PTM2.snd gbA1enc gbA2enc)).comp (PTM2.fst gbB2enc gbL6enc)).comp
    (PTM2.snd boolBitEnc boolBitEnc)

private noncomputable def ptmGBQL1 (M₀ : ℕ) :
    PTM2 (eGoldbachQuadQuery (M₀ := M₀)) nat3Enc (fun x => (x.box.ℓd₁, (x.box.ℓm₁, x.box.ℓy₁))) :=
  (((ptmGBQHdr M₀).comp (PTM2.snd gbA1enc gbA2enc)).comp (PTM2.snd gbB2enc gbL6enc)).comp
    (PTM2.fst nat3Enc nat3Enc)

private noncomputable def ptmGBQL2 (M₀ : ℕ) :
    PTM2 (eGoldbachQuadQuery (M₀ := M₀)) nat3Enc (fun x => (x.box.ℓd₂, (x.box.ℓm₂, x.box.ℓy₂))) :=
  (((ptmGBQHdr M₀).comp (PTM2.snd gbA1enc gbA2enc)).comp (PTM2.snd gbB2enc gbL6enc)).comp
    (PTM2.snd nat3Enc nat3Enc)

private noncomputable def ptmGBQParams (M₀ : ℕ) :
    PTM2 (eGoldbachQuadQuery (M₀ := M₀)) nat3Enc (fun x => (x.box.M', (40 * x.box.M', 2 * x.box.M'))) :=
  let mM := ptmGBQM' M₀
  let m40 := ((PTM2.const (eGoldbachQuadQuery (M₀ := M₀)) natEnc 40).pair mM).comp PTM2.natMul
  let m2 := ((PTM2.const (eGoldbachQuadQuery (M₀ := M₀)) natEnc 2).pair mM).comp PTM2.natMul
  mM.pair (m40.pair m2)

private noncomputable def ptmGBQStride2 (M₀ : ℕ) :
    PTM2 (eGoldbachQuadQuery (M₀ := M₀)) natEnc (fun x => gbQuadStride₂ x.box) :=
  let mM := ptmGBQM' M₀
  let m16M := ((PTM2.const (eGoldbachQuadQuery (M₀ := M₀)) natEnc 16).pair mM).comp PTM2.natMul
  let mLd2 := (ptmGBQL2 M₀).comp (PTM2.fst natEnc nat2Enc)
  let mCard := (mLd2.pair m16M).comp ⟨tmQuadTupleCard, polyTM2_quadTupleCard⟩
  ((ptmGBQMask2 M₀).cond mCard (PTM2.const (eGoldbachQuadQuery (M₀ := M₀)) natEnc 1)).weaken (fun _ => rfl)

private noncomputable def ptmGBQIdx1 (M₀ : ℕ) :
    PTM2 (eGoldbachQuadQuery (M₀ := M₀)) natEnc (fun x => gbQuadIdx₁ x.box x.idx) :=
  ((ptmGBQIdx M₀).pair (ptmGBQStride2 M₀)).comp PTM2.natDiv |>.weaken (fun _ => rfl)

private noncomputable def ptmGBQIdx2 (M₀ : ℕ) :
    PTM2 (eGoldbachQuadQuery (M₀ := M₀)) natEnc (fun x => gbQuadIdx₂ x.box x.idx) :=
  ((ptmGBQIdx M₀).pair (ptmGBQStride2 M₀)).comp PTM2.natMod |>.weaken (fun _ => rfl)

private noncomputable def ptmGBQP0 (M₀ : ℕ) (hM₀ : 16 ≤ M₀) :
    PTM2 (eGoldbachQuadQuery (M₀ := M₀)) natEnc
      (fun x => gbP0 x.box.M' (goldbachBoxDesignatedWires x.box).length) :=
  let mM := ptmGBQM' M₀
  let m1 := PTM2.const (eGoldbachQuadQuery (M₀ := M₀)) natEnc 1
  let m0 := PTM2.const (eGoldbachQuadQuery (M₀ := M₀)) natEnc 0
  let mA1 := (ptmGBQMask1 M₀).cond m1 m0
  let mA2 := (ptmGBQMask2 M₀).cond m1 m0
  let mAct := (mA1.pair mA2).comp PTM2.natAdd
  let mK := ((((PTM2.const (eGoldbachQuadQuery (M₀ := M₀)) natEnc 4).pair mAct).comp PTM2.natMul).pair mM).comp PTM2.natMul
  let m40M := ((PTM2.const (eGoldbachQuadQuery (M₀ := M₀)) natEnc 40).pair mM).comp PTM2.natMul
  ((mM.pair (mK.pair m40M)).comp ⟨tmMcP0 2 3 672, polyTM2_mcP0 2 3 672⟩).weaken (fun x => by
    have hlen := (goldbachBoxDesignatedWires_bounds (by omega) x.box).1
    unfold gbP0; rw [hlen]; rfl)

private noncomputable def ptmGBQPscal1 (M₀ : ℕ) :
    PTM2 (eGoldbachQuadQuery (M₀ := M₀)) natEnc (fun x => gbPscal1 x.box.M') :=
  let mM := ptmGBQM' M₀
  let m4M := ((PTM2.const (eGoldbachQuadQuery (M₀ := M₀)) natEnc 4).pair mM).comp PTM2.natMul
  let m8M := ((PTM2.const (eGoldbachQuadQuery (M₀ := M₀)) natEnc 8).pair mM).comp PTM2.natMul
  let m40M := ((PTM2.const (eGoldbachQuadQuery (M₀ := M₀)) natEnc 40).pair mM).comp PTM2.natMul
  let m5480M := ((PTM2.const (eGoldbachQuadQuery (M₀ := M₀)) natEnc 5480).pair mM).comp PTM2.natMul
  let mP0_4 := (mM.pair (m4M.pair m40M)).comp ⟨tmMcP0 2 3 672, polyTM2_mcP0 2 3 672⟩
  let mP0_8 := (mM.pair (m8M.pair m40M)).comp ⟨tmMcP0 2 3 672, polyTM2_mcP0 2 3 672⟩
  let mShiftE := (((m8M.pair mP0_8).comp PTM2.natMul).pair m5480M).comp PTM2.natAdd
  let mTerm4 := (m4M.pair mP0_4).comp PTM2.natMul
  ((mShiftE.pair mTerm4).comp PTM2.natSub).weaken (fun _ => rfl)

private noncomputable def ptmGBQWeightsIn1 (M₀ : ℕ) (hM₀ : 16 ≤ M₀) :
    PTM2 (eGoldbachQuadQuery (M₀ := M₀)) quadWeightsInEnc
      (fun x => (((x.box.ℓd₁, (x.box.ℓm₁, x.box.ℓy₁)), x.box.M'),
        (16 * x.box.M', (quadTupleRawOfIdx x.box.ℓd₁ (16 * x.box.M') (gbQuadIdx₁ x.box x.idx),
          gbP0 x.box.M' (goldbachBoxDesignatedWires x.box).length)))) :=
  let mM := ptmGBQM' M₀
  let mL1 := ptmGBQL1 M₀
  let mLd1 := mL1.comp (PTM2.fst natEnc nat2Enc)
  let m16M := ((PTM2.const (eGoldbachQuadQuery (M₀ := M₀)) natEnc 16).pair mM).comp PTM2.natMul
  let mSig := (mLd1.pair (m16M.pair (ptmGBQIdx1 M₀))).comp ⟨tmQuadTupleRawOfIdx, polyTM2_quadTupleRawOfIdx⟩
  ((mL1.pair mM).pair (m16M.pair (mSig.pair (ptmGBQP0 M₀ hM₀)))).weaken (fun _ => rfl)

private noncomputable def ptmGBQWeightsIn2 (M₀ : ℕ) (hM₀ : 16 ≤ M₀) :
    PTM2 (eGoldbachQuadQuery (M₀ := M₀)) quadWeightsInEnc
      (fun x => (((x.box.ℓd₂, (x.box.ℓm₂, x.box.ℓy₂)), x.box.M'),
        (16 * x.box.M', (quadTupleRawOfIdx x.box.ℓd₂ (16 * x.box.M') (gbQuadIdx₂ x.box x.idx),
          gbP0 x.box.M' (goldbachBoxDesignatedWires x.box).length)))) :=
  let mM := ptmGBQM' M₀
  let mL2 := ptmGBQL2 M₀
  let mLd2 := mL2.comp (PTM2.fst natEnc nat2Enc)
  let m16M := ((PTM2.const (eGoldbachQuadQuery (M₀ := M₀)) natEnc 16).pair mM).comp PTM2.natMul
  let mSig := (mLd2.pair (m16M.pair (ptmGBQIdx2 M₀))).comp ⟨tmQuadTupleRawOfIdx, polyTM2_quadTupleRawOfIdx⟩
  ((mL2.pair mM).pair (m16M.pair (mSig.pair (ptmGBQP0 M₀ hM₀)))).weaken (fun _ => rfl)

private noncomputable def ptmGBQScalarIn1 (M₀ : ℕ) :
    PTM2 (eGoldbachQuadQuery (M₀ := M₀)) quadScalarInEnc
      (fun x => ((x.box.ℓd₁, (x.box.ℓm₁, x.box.ℓy₁)),
        (16 * x.box.M', (quadTupleRawOfIdx x.box.ℓd₁ (16 * x.box.M') (gbQuadIdx₁ x.box x.idx),
          if x.box.mask₂ then 2740 * x.box.M' else gbPscal1 x.box.M')))) :=
  let mM := ptmGBQM' M₀
  let mL1 := ptmGBQL1 M₀
  let mLd1 := mL1.comp (PTM2.fst natEnc nat2Enc)
  let m16M := ((PTM2.const (eGoldbachQuadQuery (M₀ := M₀)) natEnc 16).pair mM).comp PTM2.natMul
  let m2740M := ((PTM2.const (eGoldbachQuadQuery (M₀ := M₀)) natEnc 2740).pair mM).comp PTM2.natMul
  let mP2 := (ptmGBQMask2 M₀).cond m2740M (ptmGBQPscal1 M₀)
  let mSig := (mLd1.pair (m16M.pair (ptmGBQIdx1 M₀))).comp ⟨tmQuadTupleRawOfIdx, polyTM2_quadTupleRawOfIdx⟩
  (mL1.pair (m16M.pair (mSig.pair mP2))).weaken (fun _ => rfl)

private noncomputable def ptmGBQScalarIn2 (M₀ : ℕ) :
    PTM2 (eGoldbachQuadQuery (M₀ := M₀)) quadScalarInEnc
      (fun x => ((x.box.ℓd₂, (x.box.ℓm₂, x.box.ℓy₂)),
        (16 * x.box.M', (quadTupleRawOfIdx x.box.ℓd₂ (16 * x.box.M') (gbQuadIdx₂ x.box x.idx),
          if x.box.mask₁ then 2740 * x.box.M' else gbPscal1 x.box.M')))) :=
  let mM := ptmGBQM' M₀
  let mL2 := ptmGBQL2 M₀
  let mLd2 := mL2.comp (PTM2.fst natEnc nat2Enc)
  let m16M := ((PTM2.const (eGoldbachQuadQuery (M₀ := M₀)) natEnc 16).pair mM).comp PTM2.natMul
  let m2740M := ((PTM2.const (eGoldbachQuadQuery (M₀ := M₀)) natEnc 2740).pair mM).comp PTM2.natMul
  let mP2 := (ptmGBQMask1 M₀).cond m2740M (ptmGBQPscal1 M₀)
  let mSig := (mLd2.pair (m16M.pair (ptmGBQIdx2 M₀))).comp ⟨tmQuadTupleRawOfIdx, polyTM2_quadTupleRawOfIdx⟩
  (mL2.pair (m16M.pair (mSig.pair mP2))).weaken (fun _ => rfl)

private noncomputable def ptmGBGaussMul :
    PTM2 (pairBitEnc intPairEnc intPairEnc) intPairEnc (fun p => gbGaussMul p.1 p.2) :=
  let mA := PTM2.fst intPairEnc intPairEnc
  let mB := PTM2.snd intPairEnc intPairEnc
  let mA1 := mA.comp (PTM2.fst intBitEnc intBitEnc)
  let mA2 := mA.comp (PTM2.snd intBitEnc intBitEnc)
  let mB1 := mB.comp (PTM2.fst intBitEnc intBitEnc)
  let mB2 := mB.comp (PTM2.snd intBitEnc intBitEnc)
  let mRe := (((mA1.pair mB1).comp PTM2.intMul).pair ((mA2.pair mB2).comp PTM2.intMul)).comp PTM2.intSub
  let mIm := (((mA1.pair mB2).comp PTM2.intMul).pair ((mA2.pair mB1).comp PTM2.intMul)).comp PTM2.intAdd
  (mRe.pair mIm).weaken (fun _ => rfl)

private noncomputable def ptmGBCombineScalar :
    PTM2 (pairBitEnc gbB2enc (pairBitEnc intPairEnc intPairEnc)) intPairEnc
      (fun p => if p.1.1 then (if p.1.2 then gbGaussMul p.2.1 p.2.2 else p.2.1) else p.2.2) :=
  let mMasks := PTM2.fst gbB2enc (pairBitEnc intPairEnc intPairEnc)
  let mM1 := mMasks.comp (PTM2.fst boolBitEnc boolBitEnc)
  let mM2 := mMasks.comp (PTM2.snd boolBitEnc boolBitEnc)
  let mSc := PTM2.snd gbB2enc (pairBitEnc intPairEnc intPairEnc)
  let mS1 := mSc.comp (PTM2.fst intPairEnc intPairEnc)
  let mS2 := mSc.comp (PTM2.snd intPairEnc intPairEnc)
  let mProd := mSc.comp ptmGBGaussMul
  mM1.cond (mM2.cond mProd mS1) mS2

private noncomputable def ptmGBCombineTerm :
    PTM2 (pairBitEnc intPairEnc intPairEnc) intBitEnc
      (fun p => p.2.1 * p.1.1 - p.2.2 * p.1.2) :=
  let mS := PTM2.fst intPairEnc intPairEnc
  let mZ := PTM2.snd intPairEnc intPairEnc
  let mS1 := mS.comp (PTM2.fst intBitEnc intBitEnc)
  let mS2 := mS.comp (PTM2.snd intBitEnc intBitEnc)
  let mZ0 := mZ.comp (PTM2.fst intBitEnc intBitEnc)
  let mZ1 := mZ.comp (PTM2.snd intBitEnc intBitEnc)
  (((mZ0.pair mS1).comp PTM2.intMul).pair ((mZ1.pair mS2).comp PTM2.intMul)).comp PTM2.intSub

attribute [irreducible] ptmGBQBox ptmGBQIdx ptmGBQHdr ptmGBQM' ptmGBQMask1 ptmGBQMask2
  ptmGBQL1 ptmGBQL2 ptmGBQParams ptmGBQStride2 ptmGBQIdx1 ptmGBQIdx2 ptmGBQP0 ptmGBQPscal1
  ptmGBQWeightsIn1 ptmGBQWeightsIn2 ptmGBQScalarIn1 ptmGBQScalarIn2
  ptmGBGaussMul ptmGBCombineScalar ptmGBCombineTerm

/-! ## Section 3: Helper `PolySize` Combinators (`valuePoly`, `cond`) -/

private lemma polySize_comp_valuePoly {α β γ : Type}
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

private lemma polySize_cond {α β : Type}
    {ea : α → List Bool} {eb : β → List Bool} {p : α → Bool} {f g : α → β} {size : α → ℕ}
    (hSize : ∀ a, 2 ≤ size a)
    {cIn dIn : ℕ} (hIn : ∀ a, (ea a).length ≤ cIn * (size a) ^ dIn)
    {Mt : TM2Spec ea boolBitEnc p} {M₁ : TM2Spec ea eb f} {M₂ : TM2Spec ea eb g}
    (ht : PolySize size Mt) (h1 : PolySize size M₁) (h2 : PolySize size M₂) :
    PolySize size (TM2Spec.cond Mt M₁ M₂) := by
  rcases ht with ⟨Ct, dt, hbt⟩
  rcases h1 with ⟨C1, d1, hb1⟩
  rcases h2 with ⟨C2, d2, hb2⟩
  set D := max (max dIn dt) (max d1 d2)
  set K := 10 * (cIn + Ct + C1 + C2 + 3)
  refine ⟨K, D, fun a => ?_⟩
  have hs1 : 1 ≤ size a := by have := hSize a; omega
  have hS1 : 1 ≤ (size a) ^ D := one_le_pow₀ hs1
  have hInD : (ea a).length ≤ cIn * (size a) ^ D :=
    le_trans (hIn a) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_trans (le_max_left _ _) (le_max_left _ _))))
  have hTt : Mt.timeOf a ≤ Ct * (size a) ^ D :=
    le_trans (hbt a).1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_trans (le_max_right _ _) (le_max_left _ _))))
  have hTs : Mt.spaceOf a ≤ Ct * (size a) ^ D :=
    le_trans (hbt a).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_trans (le_max_right _ _) (le_max_left _ _))))
  have h1t : M₁.timeOf a ≤ C1 * (size a) ^ D :=
    le_trans (hb1 a).1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_trans (le_max_left _ _) (le_max_right _ _))))
  have h1s : M₁.spaceOf a ≤ C1 * (size a) ^ D :=
    le_trans (hb1 a).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_trans (le_max_left _ _) (le_max_right _ _))))
  have h2t : M₂.timeOf a ≤ C2 * (size a) ^ D :=
    le_trans (hb2 a).1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_trans (le_max_right _ _) (le_max_right _ _))))
  have h2s : M₂.spaceOf a ≤ C2 * (size a) ^ D :=
    le_trans (hb2 a).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_trans (le_max_right _ _) (le_max_right _ _))))
  have h1o : (eb (f a)).length ≤ C1 * (size a) ^ D := le_trans (tm2Spec_output_length_le_spaceOf M₁ a) h1s
  have h2o : (eb (g a)).length ≤ C2 * (size a) ^ D := le_trans (tm2Spec_output_length_le_spaceOf M₂ a) h2s
  have hOut : (eb (if p a then f a else g a)).length ≤ (C1 + C2) * (size a) ^ D := by
    rw [Nat.add_mul]; split_ifs <;> omega
  have hBnd := cond_ts Mt M₁ M₂ a ⟨hTt, hTs⟩
    (tB := (C1 + C2) * (size a) ^ D) (sB := (C1 + C2) * (size a) ^ D)
    ⟨by rw [Nat.add_mul]; split_ifs <;> omega, by rw [Nat.add_mul]; split_ifs <;> omega⟩
  have hK : K * (size a) ^ D = 10 * (cIn * (size a) ^ D) + 10 * (Ct * (size a) ^ D) +
      10 * (C1 * (size a) ^ D) + 10 * (C2 * (size a) ^ D) + 30 * (size a) ^ D := by dsimp only [K]; ring
  rw [Nat.add_mul] at hBnd hOut
  exact ⟨le_trans hBnd.1 (by omega), le_trans hBnd.2 (by omega)⟩

/-! ## Section 4: Irreducible `TM2Spec` Components for `matrixChain_driver_tm2` -/

private noncomputable def tmGBQParams (M₀ : ℕ) :
    TM2Spec (eGoldbachQuadQuery (M₀ := M₀)) nat3Enc (fun x => (x.box.M', (40 * x.box.M', 2 * x.box.M'))) :=
  (ptmGBQParams M₀).spec

private lemma tmGBQParams_poly {M₀ : ℕ} (hM₀ : 1024 ≤ M₀) :
    PolySize (fun x : GoldbachQuadQuery M₀ => 2 * x.box.M') (tmGBQParams M₀) :=
  polySize_of_polyTM2 (cIn := 150) (dIn := 1)
    (fun x => by have := le_trans hM₀ x.box.hM'; omega) (ptmGBQParams M₀).poly
    (fun x => by simpa only [pow_one] using eGoldbachQuadQuery_len_le hM₀ x)

attribute [irreducible] tmGBQParams

private noncomputable def tmGBQBoxBuild {M₀ : ℕ} (hM16 : 16 ≤ M₀) :
    TM2Spec (eGoldbachQuadQuery (M₀ := M₀)) (pairBitEnc circuitDescEnc BTNEngine.natListBitEnc)
      (fun x => (goldbachBoxCircuitDesc x.box, goldbachBoxDesignatedWires x.box)) :=
  TM2Spec.comp (ptmGBQBox M₀).spec (tmBuildGoldbachBoxCircuit hM16)

private lemma tmGBQBoxBuild_poly (hL : Model.UnconditionalLinnik5) {M₀ : ℕ} (hM₀ : 1024 ≤ M₀) :
    PolySize (fun x : GoldbachQuadQuery M₀ => 2 * x.box.M') (tmGBQBoxBuild (by omega : 16 ≤ M₀)) := by
  have hM16 : 16 ≤ M₀ := by omega
  obtain ⟨C_b, d_b, hBuild⟩ := tmBuildGoldbachBoxCircuit_poly hL hM16
  have hSize2 : ∀ x : GoldbachQuadQuery M₀, 2 ≤ 2 * x.box.M' := fun x => by have := le_trans hM₀ x.box.hM'; omega
  have hInLen : ∀ x : GoldbachQuadQuery M₀, (eGoldbachQuadQuery x).length ≤ 150 * (2 * x.box.M') ^ 1 := fun x => by
    simpa only [pow_one] using eGoldbachQuadQuery_len_le hM₀ x
  rcases polySize_of_polyTM2 hSize2 (ptmGBQBox M₀).poly hInLen with ⟨C1, d1, hb1⟩
  set D := max 1 (max d1 d_b)
  set K := 10 * (150 + C1 + C_b + 3)
  refine ⟨K, D, fun x => ?_⟩
  set s := 2 * x.box.M'
  have hs1 : 1 ≤ s := by have := hSize2 x; omega
  have hS1 : 1 ≤ s ^ D := one_le_pow₀ hs1
  have hInD : (eGoldbachQuadQuery x).length ≤ 150 * s ^ D :=
    le_trans (hInLen x) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_max_left _ _)))
  have h1t : (ptmGBQBox M₀).spec.timeOf x ≤ C1 * s ^ D :=
    le_trans (hb1 x).1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_trans (le_max_left _ _) (le_max_right _ _))))
  have h1s : (ptmGBQBox M₀).spec.spaceOf x ≤ C1 * s ^ D :=
    le_trans (hb1 x).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_trans (le_max_left _ _) (le_max_right _ _))))
  have h2t : (tmBuildGoldbachBoxCircuit hM16).timeOf x.box ≤ C_b * s ^ D :=
    le_trans (hBuild x.box).1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_trans (le_max_right _ _) (le_max_right _ _))))
  have h2s : (tmBuildGoldbachBoxCircuit hM16).spaceOf x.box ≤ C_b * s ^ D :=
    le_trans (hBuild x.box).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hbo : (eGoldbachBoxInst x.box).length ≤ C1 * s ^ D :=
    le_trans (tm2Spec_output_length_le_spaceOf (ptmGBQBox M₀).spec x) h1s
  have hco : (pairBitEnc circuitDescEnc BTNEngine.natListBitEnc (goldbachBoxCircuitDesc x.box, goldbachBoxDesignatedWires x.box)).length ≤
      C_b * s ^ D :=
    le_trans (tm2Spec_output_length_le_spaceOf (tmBuildGoldbachBoxCircuit hM16) x.box) h2s
  have hct := tm2Spec_comp_timeOf (ptmGBQBox M₀).spec (tmBuildGoldbachBoxCircuit hM16) x
  have hcs := tm2Spec_comp_spaceOf_le (ptmGBQBox M₀).spec (tmBuildGoldbachBoxCircuit hM16) x
  have hK : K * s ^ D = 10 * (150 * s ^ D) + 10 * (C1 * s ^ D) +
      10 * (C_b * s ^ D) + 30 * s ^ D := by dsimp only [K]; ring
  dsimp only [tmGBQBoxBuild]
  change _ ≤ K * s ^ D ∧ _ ≤ K * s ^ D
  constructor <;> [rw [hct]; skip] <;> omega

attribute [irreducible] tmGBQBoxBuild

private noncomputable def tmGBQBase {M₀ : ℕ} (hM16 : 16 ≤ M₀) :
    TM2Spec (eGoldbachQuadQuery (M₀ := M₀)) circuitDescEnc (fun x => goldbachBoxCircuitDesc x.box) :=
  let raw := TM2Spec.comp (tmGBQBoxBuild hM16) (TM2Spec.fst circuitDescEnc BTNEngine.natListBitEnc)
  raw

private lemma tmGBQBase_poly (hL : Model.UnconditionalLinnik5) {M₀ : ℕ} (hM₀ : 1024 ≤ M₀) :
    PolySize (fun x : GoldbachQuadQuery M₀ => 2 * x.box.M') (tmGBQBase (by omega : 16 ≤ M₀)) :=
  polySize_comp_polyTM2 (cIn := 150) (dIn := 1)
    (fun x => by have := le_trans hM₀ x.box.hM'; omega)
    (fun x => by simpa only [pow_one] using eGoldbachQuadQuery_len_le hM₀ x)
    (tmGBQBoxBuild_poly hL hM₀) (PolyTM2.fst _ _)

attribute [irreducible] tmGBQBase

private noncomputable def tmGBQWires {M₀ : ℕ} (hM16 : 16 ≤ M₀) :
    TM2Spec (eGoldbachQuadQuery (M₀ := M₀)) BTNEngine.natListBitEnc (fun x => goldbachBoxDesignatedWires x.box) :=
  let raw := TM2Spec.comp (tmGBQBoxBuild hM16) (TM2Spec.snd circuitDescEnc BTNEngine.natListBitEnc)
  raw

private lemma tmGBQWires_poly (hL : Model.UnconditionalLinnik5) {M₀ : ℕ} (hM₀ : 1024 ≤ M₀) :
    PolySize (fun x : GoldbachQuadQuery M₀ => 2 * x.box.M') (tmGBQWires (by omega : 16 ≤ M₀)) :=
  polySize_comp_polyTM2 (cIn := 150) (dIn := 1)
    (fun x => by have := le_trans hM₀ x.box.hM'; omega)
    (fun x => by simpa only [pow_one] using eGoldbachQuadQuery_len_le hM₀ x)
    (tmGBQBoxBuild_poly hL hM₀) (PolyTM2.snd _ _)

attribute [irreducible] tmGBQWires

private noncomputable def tmGBQUvs1 {M₀ : ℕ} (hM₀ : 1024 ≤ M₀) :
    TM2Spec (eGoldbachQuadQuery (M₀ := M₀)) intPairListEnc
      (fun x => if x.box.mask₁ then
        quadWeightsApprox x.box.ℓd₁ x.box.ℓm₁ x.box.ℓy₁ x.box.M' (16 * x.box.M')
          (quadTupleRawOfIdx x.box.ℓd₁ (16 * x.box.M') (gbQuadIdx₁ x.box x.idx))
          (gbP0 x.box.M' (goldbachBoxDesignatedWires x.box).length)
      else []) :=
  let mRaw := TM2Spec.cond (ptmGBQMask1 M₀).spec
    (TM2Spec.comp (ptmGBQWeightsIn1 M₀ (by omega)).spec tmQuadWeightsApprox)
    (tmListNil (eGoldbachQuadQuery (M₀ := M₀)) intPairEnc)
  mRaw.weaken (fun x => by
    by_cases hm1 : x.box.mask₁ = true
    · simp only [hm1, ↓reduceIte]
      set σ₁ := quadTupleEquivIdx x.box.ℓd₁ (16 * x.box.M') ⟨gbQuadIdx₁ x.box x.idx, gbQuadIdx₁_lt (by omega) x.hIdx hm1⟩
      have hraw₁ : quadTupleRawOfIdx x.box.ℓd₁ (16 * x.box.M') (gbQuadIdx₁ x.box x.idx) = quadTupleToRaw σ₁ :=
        (quadTupleToRaw_ofIdx x.box.ℓd₁ (16 * x.box.M') ⟨gbQuadIdx₁ x.box x.idx, gbQuadIdx₁_lt (by omega) x.hIdx hm1⟩).symm
      rw [hraw₁]
      exact tmQuadWeightsApprox_fn_eq (by have := le_trans hM₀ x.box.hM'; omega) σ₁ _
    · have hm1f : x.box.mask₁ = false := Bool.eq_false_iff.mpr hm1
      simp only [hm1f, Bool.false_eq_true, ↓reduceIte])
    mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmGBQUvs1_poly {M₀ : ℕ} (hM₀ : 1024 ≤ M₀) :
    PolySize (fun x : GoldbachQuadQuery M₀ => 2 * x.box.M') (tmGBQUvs1 hM₀) := by
  have hSize2 : ∀ x : GoldbachQuadQuery M₀, 2 ≤ 2 * x.box.M' := fun x => by have := le_trans hM₀ x.box.hM'; omega
  have hInLen : ∀ x : GoldbachQuadQuery M₀, (eGoldbachQuadQuery x).length ≤ 150 * (2 * x.box.M') ^ 1 := fun x => by
    simpa only [pow_one] using eGoldbachQuadQuery_len_le hM₀ x
  have hInP := polySize_of_polyTM2 hSize2 (ptmGBQWeightsIn1 M₀ (by omega)).poly hInLen
  have hPad : ∀ x : GoldbachQuadQuery M₀,
      quadWeightsPadLen (((x.box.ℓd₁, (x.box.ℓm₁, x.box.ℓy₁)), x.box.M'),
        (16 * x.box.M', (quadTupleRawOfIdx x.box.ℓd₁ (16 * x.box.M') (gbQuadIdx₁ x.box x.idx),
          gbP0 x.box.M' (goldbachBoxDesignatedWires x.box).length))) ≤
        4000 * (2 * x.box.M') ^ 1 := fun x => by
    have hM : 1024 ≤ x.box.M' := le_trans hM₀ x.box.hM'
    have hP0 := gbP0_le hM (goldbachBoxDesignatedWires_bounds (by omega) x.box).2.2.1
    unfold quadWeightsPadLen; dsimp only; rw [pow_one]; omega
  have hW := polySize_comp_valuePoly hSize2 hInLen hInP tmQuadWeightsApprox_cost hPad
  exact polySize_cond hSize2 hInLen (polySize_of_polyTM2 hSize2 (ptmGBQMask1 M₀).poly hInLen)
    hW (polySize_of_polyTM2 hSize2 (polyTM2_listNil _ intPairEnc) hInLen)

attribute [irreducible] tmGBQUvs1

private noncomputable def tmGBQUvs2 {M₀ : ℕ} (hM₀ : 1024 ≤ M₀) :
    TM2Spec (eGoldbachQuadQuery (M₀ := M₀)) intPairListEnc
      (fun x => if x.box.mask₂ then
        quadWeightsApprox x.box.ℓd₂ x.box.ℓm₂ x.box.ℓy₂ x.box.M' (16 * x.box.M')
          (quadTupleRawOfIdx x.box.ℓd₂ (16 * x.box.M') (gbQuadIdx₂ x.box x.idx))
          (gbP0 x.box.M' (goldbachBoxDesignatedWires x.box).length)
      else []) :=
  let mRaw := TM2Spec.cond (ptmGBQMask2 M₀).spec
    (TM2Spec.comp (ptmGBQWeightsIn2 M₀ (by omega)).spec tmQuadWeightsApprox)
    (tmListNil (eGoldbachQuadQuery (M₀ := M₀)) intPairEnc)
  mRaw.weaken (fun x => by
    by_cases hm2 : x.box.mask₂ = true
    · simp only [hm2, ↓reduceIte]
      set σ₂ := quadTupleEquivIdx x.box.ℓd₂ (16 * x.box.M') ⟨gbQuadIdx₂ x.box x.idx, gbQuadIdx₂_lt (by omega) x.idx hm2⟩
      have hraw₂ : quadTupleRawOfIdx x.box.ℓd₂ (16 * x.box.M') (gbQuadIdx₂ x.box x.idx) = quadTupleToRaw σ₂ :=
        (quadTupleToRaw_ofIdx x.box.ℓd₂ (16 * x.box.M') ⟨gbQuadIdx₂ x.box x.idx, gbQuadIdx₂_lt (by omega) x.idx hm2⟩).symm
      rw [hraw₂]
      exact tmQuadWeightsApprox_fn_eq (by have := le_trans hM₀ x.box.hM'; omega) σ₂ _
    · have hm2f : x.box.mask₂ = false := Bool.eq_false_iff.mpr hm2
      simp only [hm2f, Bool.false_eq_true, ↓reduceIte])
    mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmGBQUvs2_poly {M₀ : ℕ} (hM₀ : 1024 ≤ M₀) :
    PolySize (fun x : GoldbachQuadQuery M₀ => 2 * x.box.M') (tmGBQUvs2 hM₀) := by
  have hSize2 : ∀ x : GoldbachQuadQuery M₀, 2 ≤ 2 * x.box.M' := fun x => by have := le_trans hM₀ x.box.hM'; omega
  have hInLen : ∀ x : GoldbachQuadQuery M₀, (eGoldbachQuadQuery x).length ≤ 150 * (2 * x.box.M') ^ 1 := fun x => by
    simpa only [pow_one] using eGoldbachQuadQuery_len_le hM₀ x
  have hInP := polySize_of_polyTM2 hSize2 (ptmGBQWeightsIn2 M₀ (by omega)).poly hInLen
  have hPad : ∀ x : GoldbachQuadQuery M₀,
      quadWeightsPadLen (((x.box.ℓd₂, (x.box.ℓm₂, x.box.ℓy₂)), x.box.M'),
        (16 * x.box.M', (quadTupleRawOfIdx x.box.ℓd₂ (16 * x.box.M') (gbQuadIdx₂ x.box x.idx),
          gbP0 x.box.M' (goldbachBoxDesignatedWires x.box).length))) ≤
        4000 * (2 * x.box.M') ^ 1 := fun x => by
    have hM : 1024 ≤ x.box.M' := le_trans hM₀ x.box.hM'
    have hP0 := gbP0_le hM (goldbachBoxDesignatedWires_bounds (by omega) x.box).2.2.1
    unfold quadWeightsPadLen; dsimp only; rw [pow_one]; omega
  have hW := polySize_comp_valuePoly hSize2 hInLen hInP tmQuadWeightsApprox_cost hPad
  exact polySize_cond hSize2 hInLen (polySize_of_polyTM2 hSize2 (ptmGBQMask2 M₀).poly hInLen)
    hW (polySize_of_polyTM2 hSize2 (polyTM2_listNil _ intPairEnc) hInLen)

attribute [irreducible] tmGBQUvs2

private noncomputable def tmGBQUvs {M₀ : ℕ} (hM₀ : 1024 ≤ M₀) :
    TM2Spec (eGoldbachQuadQuery (M₀ := M₀)) intPairListEnc (fun x => gbUvsFn x.box x.idx) :=
  let mRaw := TM2Spec.comp (TM2Spec.pair (tmGBQUvs1 hM₀) (tmGBQUvs2 hM₀))
    (PTM2.listAppend intPairEnc (0, 0)).spec
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmGBQUvs_poly {M₀ : ℕ} (hM₀ : 1024 ≤ M₀) :
    PolySize (fun x : GoldbachQuadQuery M₀ => 2 * x.box.M') (tmGBQUvs hM₀) :=
  polySize_comp_polyTM2 (cIn := 150) (dIn := 1)
    (fun x => by have := le_trans hM₀ x.box.hM'; omega)
    (fun x => by simpa only [pow_one] using eGoldbachQuadQuery_len_le hM₀ x)
    (polySize_pair (cIn := 150) (dIn := 1)
      (fun x => by have := le_trans hM₀ x.box.hM'; omega)
      (fun x => by simpa only [pow_one] using eGoldbachQuadQuery_len_le hM₀ x)
      (tmGBQUvs1_poly hM₀) (tmGBQUvs2_poly hM₀))
    (PTM2.listAppend intPairEnc (0, 0)).poly

attribute [irreducible] tmGBQUvs

private noncomputable def tmGBQWeights {M₀ : ℕ} (hM₀ : 1024 ≤ M₀) :
    TM2Spec (eGoldbachQuadQuery (M₀ := M₀)) (pairBitEnc BTNEngine.natListBitEnc intPairListEnc)
      (fun x => (goldbachBoxDesignatedWires x.box, gbUvsFn x.box x.idx)) :=
  TM2Spec.pair (tmGBQWires (by omega : 16 ≤ M₀)) (tmGBQUvs hM₀)

private lemma tmGBQWeights_poly (hL : Model.UnconditionalLinnik5) {M₀ : ℕ} (hM₀ : 1024 ≤ M₀) :
    PolySize (fun x : GoldbachQuadQuery M₀ => 2 * x.box.M') (tmGBQWeights hM₀) :=
  polySize_pair (cIn := 150) (dIn := 1)
    (fun x => by have := le_trans hM₀ x.box.hM'; omega)
    (fun x => by simpa only [pow_one] using eGoldbachQuadQuery_len_le hM₀ x)
    (tmGBQWires_poly hL hM₀) (tmGBQUvs_poly hM₀)

attribute [irreducible] tmGBQWeights

private noncomputable def tmGBQSc1 {M₀ : ℕ} (hM₀ : 1024 ≤ M₀) :
    TM2Spec (eGoldbachQuadQuery (M₀ := M₀)) intPairEnc
      (fun x => if x.box.mask₁ then
        quadScalarApprox x.box.ℓd₁ x.box.ℓm₁ x.box.ℓy₁ (16 * x.box.M')
          (quadTupleRawOfIdx x.box.ℓd₁ (16 * x.box.M') (gbQuadIdx₁ x.box x.idx))
          (if x.box.mask₂ then 2740 * x.box.M' else gbPscal1 x.box.M')
      else (0, 0)) :=
  let mRaw := TM2Spec.cond (ptmGBQMask1 M₀).spec
    (TM2Spec.comp (ptmGBQScalarIn1 M₀).spec tmQuadScalarApprox)
    (TM2Spec.const (eGoldbachQuadQuery (M₀ := M₀)) intPairEnc (0, 0))
  mRaw.weaken (fun x => by
    by_cases hm1 : x.box.mask₁ = true
    · simp only [hm1, ↓reduceIte]
      set σ₁ := quadTupleEquivIdx x.box.ℓd₁ (16 * x.box.M') ⟨gbQuadIdx₁ x.box x.idx, gbQuadIdx₁_lt (by omega) x.hIdx hm1⟩
      have hraw₁ : quadTupleRawOfIdx x.box.ℓd₁ (16 * x.box.M') (gbQuadIdx₁ x.box x.idx) = quadTupleToRaw σ₁ :=
        (quadTupleToRaw_ofIdx x.box.ℓd₁ (16 * x.box.M') ⟨gbQuadIdx₁ x.box x.idx, gbQuadIdx₁_lt (by omega) x.hIdx hm1⟩).symm
      rw [hraw₁]
      exact tmQuadScalarApprox_fn_eq (by have := le_trans hM₀ x.box.hM'; omega) σ₁ _
    · have hm1f : x.box.mask₁ = false := Bool.eq_false_iff.mpr hm1
      simp only [hm1f, Bool.false_eq_true, ↓reduceIte])
    mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmGBQSc1_poly {M₀ : ℕ} (hM₀ : 1024 ≤ M₀) :
    PolySize (fun x : GoldbachQuadQuery M₀ => 2 * x.box.M') (tmGBQSc1 hM₀) := by
  have hSize2 : ∀ x : GoldbachQuadQuery M₀, 2 ≤ 2 * x.box.M' := fun x => by have := le_trans hM₀ x.box.hM'; omega
  have hInLen : ∀ x : GoldbachQuadQuery M₀, (eGoldbachQuadQuery x).length ≤ 150 * (2 * x.box.M') ^ 1 := fun x => by
    simpa only [pow_one] using eGoldbachQuadQuery_len_le hM₀ x
  have hInP := polySize_of_polyTM2 hSize2 (ptmGBQScalarIn1 M₀).poly hInLen
  have hPad : ∀ x : GoldbachQuadQuery M₀,
      quadScalarPadLen ((x.box.ℓd₁, (x.box.ℓm₁, x.box.ℓy₁)),
        (16 * x.box.M', (quadTupleRawOfIdx x.box.ℓd₁ (16 * x.box.M') (gbQuadIdx₁ x.box x.idx),
          if x.box.mask₂ then 2740 * x.box.M' else gbPscal1 x.box.M'))) ≤
        30000 * (2 * x.box.M') ^ 2 := fun x => by
    have hM : 1024 ≤ x.box.M' := le_trans hM₀ x.box.hM'
    have hlm : (natEnc x.box.ℓm₁).length ≤ x.box.M' := le_trans (natEnc_length_le_self _) (le_of_lt x.box.hℓm₁_lt)
    have hly : (natEnc x.box.ℓy₁).length ≤ x.box.M' := le_trans (natEnc_length_le_self _) (le_of_lt x.box.hℓy₁_lt)
    have hSh := gbShiftE_le hM
    have hP2 : (if x.box.mask₂ then 2740 * x.box.M' else gbPscal1 x.box.M') ≤ 50000 * x.box.M' ^ 2 := by
      split_ifs
      · nlinarith
      · unfold gbPscal1; omega
    have hring : 30000 * (2 * x.box.M') ^ 2 = 120000 * x.box.M' ^ 2 := by ring
    unfold quadScalarPadLen; dsimp only; rw [hring]; nlinarith
  have hSc := polySize_comp_valuePoly hSize2 hInLen hInP tmQuadScalarApprox_cost hPad
  exact polySize_cond hSize2 hInLen (polySize_of_polyTM2 hSize2 (ptmGBQMask1 M₀).poly hInLen)
    hSc (polySize_of_polyTM2 hSize2 (PolyTM2.const _ intPairEnc (0, 0)) hInLen)

attribute [irreducible] tmGBQSc1

private noncomputable def tmGBQSc2 {M₀ : ℕ} (hM₀ : 1024 ≤ M₀) :
    TM2Spec (eGoldbachQuadQuery (M₀ := M₀)) intPairEnc
      (fun x => if x.box.mask₂ then
        quadScalarApprox x.box.ℓd₂ x.box.ℓm₂ x.box.ℓy₂ (16 * x.box.M')
          (quadTupleRawOfIdx x.box.ℓd₂ (16 * x.box.M') (gbQuadIdx₂ x.box x.idx))
          (if x.box.mask₁ then 2740 * x.box.M' else gbPscal1 x.box.M')
      else (0, 0)) :=
  let mRaw := TM2Spec.cond (ptmGBQMask2 M₀).spec
    (TM2Spec.comp (ptmGBQScalarIn2 M₀).spec tmQuadScalarApprox)
    (TM2Spec.const (eGoldbachQuadQuery (M₀ := M₀)) intPairEnc (0, 0))
  mRaw.weaken (fun x => by
    by_cases hm2 : x.box.mask₂ = true
    · simp only [hm2, ↓reduceIte]
      set σ₂ := quadTupleEquivIdx x.box.ℓd₂ (16 * x.box.M') ⟨gbQuadIdx₂ x.box x.idx, gbQuadIdx₂_lt (by omega) x.idx hm2⟩
      have hraw₂ : quadTupleRawOfIdx x.box.ℓd₂ (16 * x.box.M') (gbQuadIdx₂ x.box x.idx) = quadTupleToRaw σ₂ :=
        (quadTupleToRaw_ofIdx x.box.ℓd₂ (16 * x.box.M') ⟨gbQuadIdx₂ x.box x.idx, gbQuadIdx₂_lt (by omega) x.idx hm2⟩).symm
      rw [hraw₂]
      exact tmQuadScalarApprox_fn_eq (by have := le_trans hM₀ x.box.hM'; omega) σ₂ _
    · have hm2f : x.box.mask₂ = false := Bool.eq_false_iff.mpr hm2
      simp only [hm2f, Bool.false_eq_true, ↓reduceIte])
    mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmGBQSc2_poly {M₀ : ℕ} (hM₀ : 1024 ≤ M₀) :
    PolySize (fun x : GoldbachQuadQuery M₀ => 2 * x.box.M') (tmGBQSc2 hM₀) := by
  have hSize2 : ∀ x : GoldbachQuadQuery M₀, 2 ≤ 2 * x.box.M' := fun x => by have := le_trans hM₀ x.box.hM'; omega
  have hInLen : ∀ x : GoldbachQuadQuery M₀, (eGoldbachQuadQuery x).length ≤ 150 * (2 * x.box.M') ^ 1 := fun x => by
    simpa only [pow_one] using eGoldbachQuadQuery_len_le hM₀ x
  have hInP := polySize_of_polyTM2 hSize2 (ptmGBQScalarIn2 M₀).poly hInLen
  have hPad : ∀ x : GoldbachQuadQuery M₀,
      quadScalarPadLen ((x.box.ℓd₂, (x.box.ℓm₂, x.box.ℓy₂)),
        (16 * x.box.M', (quadTupleRawOfIdx x.box.ℓd₂ (16 * x.box.M') (gbQuadIdx₂ x.box x.idx),
          if x.box.mask₁ then 2740 * x.box.M' else gbPscal1 x.box.M'))) ≤
        30000 * (2 * x.box.M') ^ 2 := fun x => by
    have hM : 1024 ≤ x.box.M' := le_trans hM₀ x.box.hM'
    have hlm : (natEnc x.box.ℓm₂).length ≤ x.box.M' := le_trans (natEnc_length_le_self _) (le_of_lt x.box.hℓm₂_lt)
    have hly : (natEnc x.box.ℓy₂).length ≤ x.box.M' := le_trans (natEnc_length_le_self _) (le_of_lt x.box.hℓy₂_lt)
    have hSh := gbShiftE_le hM
    have hP2 : (if x.box.mask₁ then 2740 * x.box.M' else gbPscal1 x.box.M') ≤ 50000 * x.box.M' ^ 2 := by
      split_ifs
      · nlinarith
      · unfold gbPscal1; omega
    have hring : 30000 * (2 * x.box.M') ^ 2 = 120000 * x.box.M' ^ 2 := by ring
    unfold quadScalarPadLen; dsimp only; rw [hring]; nlinarith
  have hSc := polySize_comp_valuePoly hSize2 hInLen hInP tmQuadScalarApprox_cost hPad
  exact polySize_cond hSize2 hInLen (polySize_of_polyTM2 hSize2 (ptmGBQMask2 M₀).poly hInLen)
    hSc (polySize_of_polyTM2 hSize2 (PolyTM2.const _ intPairEnc (0, 0)) hInLen)

attribute [irreducible] tmGBQSc2

private noncomputable def tmGBQScalar {M₀ : ℕ} (hM₀ : 1024 ≤ M₀) :
    TM2Spec (eGoldbachQuadQuery (M₀ := M₀)) intPairEnc (fun x => gbScalarFn x.box x.idx) :=
  let mMasks := TM2Spec.pair (ptmGBQMask1 M₀).spec (ptmGBQMask2 M₀).spec
  let mRaw := TM2Spec.comp (TM2Spec.pair mMasks (TM2Spec.pair (tmGBQSc1 hM₀) (tmGBQSc2 hM₀)))
    ptmGBCombineScalar.spec
  mRaw.weaken (fun x => by
    dsimp only [gbScalarFn]
    by_cases hm1 : x.box.mask₁ = true
    · by_cases hm2 : x.box.mask₂ = true
      · simp [hm1, hm2]
      · have hm2f : x.box.mask₂ = false := Bool.eq_false_iff.mpr hm2
        simp [hm1, hm2f]
    · have hm2 : x.box.mask₂ = true := by rcases x.box.hMaskNonempty with h | h; exact absurd h hm1; exact h
      have hm1f : x.box.mask₁ = false := Bool.eq_false_iff.mpr hm1
      simp [hm1f, hm2])
    mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmGBQScalar_poly {M₀ : ℕ} (hM₀ : 1024 ≤ M₀) :
    PolySize (fun x : GoldbachQuadQuery M₀ => 2 * x.box.M') (tmGBQScalar hM₀) := by
  have hSize2 : ∀ x : GoldbachQuadQuery M₀, 2 ≤ 2 * x.box.M' := fun x => by have := le_trans hM₀ x.box.hM'; omega
  have hInLen : ∀ x : GoldbachQuadQuery M₀, (eGoldbachQuadQuery x).length ≤ 150 * (2 * x.box.M') ^ 1 := fun x => by
    simpa only [pow_one] using eGoldbachQuadQuery_len_le hM₀ x
  exact polySize_comp_polyTM2 hSize2 hInLen
    (polySize_pair hSize2 hInLen
      (polySize_pair hSize2 hInLen
        (polySize_of_polyTM2 hSize2 (ptmGBQMask1 M₀).poly hInLen)
        (polySize_of_polyTM2 hSize2 (ptmGBQMask2 M₀).poly hInLen))
      (polySize_pair hSize2 hInLen (tmGBQSc1_poly hM₀) (tmGBQSc2_poly hM₀)))
    ptmGBCombineScalar.poly

attribute [irreducible] tmGBQScalar

/-! ## Section 5: Per-Node Matrix-Chain + Scalar Machine (`gbTermMachine_exists`) -/

private lemma combine_gb_scalar_mc_bounds {M₀ : ℕ} (hM₀ : 1024 ≤ M₀)
    {mcFn : GoldbachQuadQuery M₀ → IntPair}
    (M_mc : TM2Spec (eGoldbachQuadQuery (M₀ := M₀)) intPairEnc mcFn)
    {c_t : ℝ} {A_t0 d_t0 A_s0 d_s0 : ℕ} (hc_pos : 0 < c_t)
    (hMC : ∀ x : GoldbachQuadQuery M₀,
      (M_mc.timeOf x : ℝ) ≤ (A_t0 : ℝ) * ((2 * x.box.M' : ℕ) : ℝ) ^ d_t0 *
        (2 : ℝ) ^ (c_t * ((2 * x.box.M' : ℕ) : ℝ) / Real.sqrt (Real.log ((2 * x.box.M' : ℕ) : ℝ))) ∧
      M_mc.spaceOf x ≤ A_s0 * (2 * x.box.M') ^ d_s0) :
    ∃ (M_comb : TM2Spec (eGoldbachQuadQuery (M₀ := M₀)) intBitEnc
        (fun x => (mcFn x).1 * (gbScalarFn x.box x.idx).1 - (mcFn x).2 * (gbScalarFn x.box x.idx).2))
      (A_t d_t A_s d_s : ℕ),
      1 ≤ A_t ∧ 1 ≤ A_s ∧
      ∀ x : GoldbachQuadQuery M₀,
        (M_comb.timeOf x : ℝ) ≤ (A_t : ℝ) * ((2 * x.box.M' : ℕ) : ℝ) ^ d_t *
          (2 : ℝ) ^ (c_t * ((2 * x.box.M' : ℕ) : ℝ) / Real.sqrt (Real.log ((2 * x.box.M' : ℕ) : ℝ))) ∧
        M_comb.spaceOf x ≤ A_s * (2 * x.box.M') ^ d_s := by
  let M_sc := tmGBQScalar hM₀
  let M_pair := TM2Spec.pair M_sc M_mc
  let M_comb := TM2Spec.comp M_pair ptmGBCombineTerm.spec
  rcases tmGBQScalar_poly hM₀ with ⟨Csc, dsc, hScB⟩
  rcases ptmGBCombineTerm.poly with ⟨Cc, dc, hCcB⟩
  set Ds0 := max 1 (max dsc d_s0)
  set Bs := 4 * (Csc + A_s0) + 10
  set Ds := max Ds0 (Ds0 * dc)
  set A_s := 20 * (150 + Csc + A_s0 + Cc * Bs ^ dc + 10)
  set Dt := max d_t0 Ds
  set A_t := 20 * (A_t0 + A_s + 10)
  refine ⟨M_comb, A_t, Dt, A_s, Ds, by dsimp only [A_t]; omega, by dsimp only [A_s]; omega, fun x => ?_⟩
  set s := 2 * x.box.M'
  have hs1024 : 1024 ≤ s := by have := le_trans hM₀ x.box.hM'; omega
  have hs1 : 1 ≤ s := by omega
  have h1Ds : 1 ≤ s ^ Ds := one_le_pow₀ hs1
  have h1Ds0 : 1 ≤ s ^ Ds0 := one_le_pow₀ hs1
  have hInLen : (eGoldbachQuadQuery x).length ≤ 150 * s := eGoldbachQuadQuery_len_le hM₀ x
  have hSc_t : M_sc.timeOf x ≤ Csc * s ^ Ds0 :=
    le_trans (hScB x).1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_trans (le_max_left _ _) (le_max_right _ _))))
  have hSc_s : M_sc.spaceOf x ≤ Csc * s ^ Ds0 :=
    le_trans (hScB x).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_trans (le_max_left _ _) (le_max_right _ _))))
  have hMC_s : M_mc.spaceOf x ≤ A_s0 * s ^ Ds0 :=
    le_trans (hMC x).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hSc_o : (intPairEnc (gbScalarFn x.box x.idx)).length ≤ Csc * s ^ Ds0 :=
    le_trans (tm2Spec_output_length_le_spaceOf M_sc x) hSc_s
  have hMC_o : (intPairEnc (mcFn x)).length ≤ A_s0 * s ^ Ds0 :=
    le_trans (tm2Spec_output_length_le_spaceOf M_mc x) hMC_s
  have hPairLen : (pairBitEnc intPairEnc intPairEnc (gbScalarFn x.box x.idx, mcFn x)).length + 1 ≤ Bs * s ^ Ds0 := by
    rw [pairBitEnc_length]; dsimp only
    have hBs : Bs * s ^ Ds0 = 4 * (Csc * s ^ Ds0) + 4 * (A_s0 * s ^ Ds0) + 10 * s ^ Ds0 := by dsimp only [Bs]; ring
    omega
  have hPowC : ((pairBitEnc intPairEnc intPairEnc (gbScalarFn x.box x.idx, mcFn x)).length + 1) ^ dc ≤ Bs ^ dc * s ^ Ds := by
    calc _ ≤ (Bs * s ^ Ds0) ^ dc := Nat.pow_le_pow_left hPairLen dc
      _ = Bs ^ dc * s ^ (Ds0 * dc) := by rw [mul_pow, ← pow_mul]
      _ ≤ Bs ^ dc * s ^ Ds := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_max_right _ _))
  have hCc_t : ptmGBCombineTerm.spec.timeOf (gbScalarFn x.box x.idx, mcFn x) ≤ Cc * Bs ^ dc * s ^ Ds := by
    simpa only [mul_assoc] using le_trans (hCcB (gbScalarFn x.box x.idx, mcFn x)).1 (Nat.mul_le_mul_left Cc hPowC)
  have hCc_s : ptmGBCombineTerm.spec.spaceOf (gbScalarFn x.box x.idx, mcFn x) ≤ Cc * Bs ^ dc * s ^ Ds := by
    simpa only [mul_assoc] using le_trans (hCcB (gbScalarFn x.box x.idx, mcFn x)).2 (Nat.mul_le_mul_left Cc hPowC)
  have hCc_o : (intBitEnc ((mcFn x).1 * (gbScalarFn x.box x.idx).1 - (mcFn x).2 * (gbScalarFn x.box x.idx).2)).length ≤
      Cc * Bs ^ dc * s ^ Ds :=
    le_trans (tm2Spec_output_length_le_spaceOf ptmGBCombineTerm.spec (gbScalarFn x.box x.idx, mcFn x)) hCc_s
  have hInDs : (eGoldbachQuadQuery x).length ≤ 150 * s ^ Ds :=
    le_trans hInLen (Nat.mul_le_mul_left _ (by simpa only [pow_one] using Nat.pow_le_pow_right hs1 (le_trans (le_max_left 1 _) (le_max_left _ _))))
  have hDs0_Ds : s ^ Ds0 ≤ s ^ Ds := Nat.pow_le_pow_right hs1 (le_max_left _ _)
  have hSc_s' : M_sc.spaceOf x ≤ Csc * s ^ Ds := le_trans hSc_s (Nat.mul_le_mul_left _ hDs0_Ds)
  have hSc_t' : M_sc.timeOf x ≤ Csc * s ^ Ds := le_trans hSc_t (Nat.mul_le_mul_left _ hDs0_Ds)
  have hMC_s' : M_mc.spaceOf x ≤ A_s0 * s ^ Ds := le_trans hMC_s (Nat.mul_le_mul_left _ hDs0_Ds)
  have hSc_o' : (intPairEnc (gbScalarFn x.box x.idx)).length ≤ Csc * s ^ Ds := le_trans hSc_o (Nat.mul_le_mul_left _ hDs0_Ds)
  have hMC_o' : (intPairEnc (mcFn x)).length ≤ A_s0 * s ^ Ds := le_trans hMC_o (Nat.mul_le_mul_left _ hDs0_Ds)
  have hPair_o : (pairBitEnc intPairEnc intPairEnc (gbScalarFn x.box x.idx, mcFn x)).length ≤ 2 * (Csc * s ^ Ds) + A_s0 * s ^ Ds + 2 := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hPair_s := tm2Spec_pair_spaceOf_le M_sc M_mc x
  have hComb_s := tm2Spec_comp_spaceOf_le M_pair ptmGBCombineTerm.spec x
  have hAs_exp : A_s * s ^ Ds = 20 * (150 * s ^ Ds) + 20 * (Csc * s ^ Ds) +
      20 * (A_s0 * s ^ Ds) + 20 * (Cc * Bs ^ dc * s ^ Ds) + 200 * s ^ Ds := by dsimp only [A_s]; ring
  have hSp : M_comb.spaceOf x ≤ A_s * s ^ Ds := by
    dsimp only [M_comb, M_pair] at hComb_s hPair_s ⊢; omega
  have hPair_t := tm2Spec_pair_timeOf M_sc M_mc x
  have hComb_t := tm2Spec_comp_timeOf M_pair ptmGBCombineTerm.spec x
  have hTmSplit : M_comb.timeOf x ≤ 4 * M_mc.timeOf x + A_s * s ^ Ds := by
    dsimp only [M_comb, M_pair] at hComb_t hPair_t ⊢; rw [hComb_t, hPair_t]; omega
  have hTmR : (M_comb.timeOf x : ℝ) ≤ (A_t : ℝ) * (s : ℝ) ^ Dt *
      (2 : ℝ) ^ (c_t * (s : ℝ) / Real.sqrt (Real.log (s : ℝ))) := by
    have hExpGe1 : (1 : ℝ) ≤ (2 : ℝ) ^ (c_t * (s : ℝ) / Real.sqrt (Real.log (s : ℝ))) :=
      one_le_two_rpow_subexp hc_pos (by omega)
    have hsr1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
    have hDt0 : (s : ℝ) ^ d_t0 ≤ (s : ℝ) ^ Dt := pow_le_pow_right₀ hsr1 (le_max_left _ _)
    have hDsDt : (s : ℝ) ^ Ds ≤ (s : ℝ) ^ Dt := pow_le_pow_right₀ hsr1 (le_max_right _ _)
    have hMC_r : (M_mc.timeOf x : ℝ) ≤ (A_t0 : ℝ) * (s : ℝ) ^ Dt *
        (2 : ℝ) ^ (c_t * (s : ℝ) / Real.sqrt (Real.log (s : ℝ))) :=
      le_trans (hMC x).1 (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hDt0 (by positivity)) (by positivity))
    have hPoly_r : (A_s : ℝ) * (s : ℝ) ^ Ds ≤ (A_s : ℝ) * (s : ℝ) ^ Dt *
        (2 : ℝ) ^ (c_t * (s : ℝ) / Real.sqrt (Real.log (s : ℝ))) := by
      have h1 := mul_le_mul_of_nonneg_left hDsDt (by positivity : (0 : ℝ) ≤ (A_s : ℝ))
      have hnn : (0 : ℝ) ≤ (A_s : ℝ) * (s : ℝ) ^ Dt := by positivity
      nlinarith only [h1, hExpGe1, hnn]
    have hSplitR : (M_comb.timeOf x : ℝ) ≤ 4 * (M_mc.timeOf x : ℝ) + (A_s : ℝ) * (s : ℝ) ^ Ds := by
      exact_mod_cast hTmSplit
    have hAt_ge : 4 * (A_t0 : ℝ) + (A_s : ℝ) ≤ (A_t : ℝ) := by dsimp only [A_t]; push_cast; linarith
    have hfac_nn : (0 : ℝ) ≤ (s : ℝ) ^ Dt * (2 : ℝ) ^ (c_t * (s : ℝ) / Real.sqrt (Real.log (s : ℝ))) := by positivity
    nlinarith only [hSplitR, hMC_r, hPoly_r, hAt_ge, hfac_nn]
  exact ⟨hTmR, hSp⟩

/-- **Goldbach `r = 2` Per-Node Term Machine**:
Under `BTNOracleTM2` and `UnconditionalLinnik5`, there exist `M₀ ≥ 1024` and a `FinTM2` machine
computing `gbTermInt x.box x.idx` on every `x : GoldbachQuadQuery M₀` in subexponential time
`A_t * (2 * M')^d_t * 2^(c_t * (2 * M') / √(log (2 * M')))` and polynomial space `A_s * (2 * M')^d_s`. -/
theorem gbTermMachine_exists (hBTN : Model.BTNOracleTM2) (hL : Model.UnconditionalLinnik5) :
    ∃ (M₀ : ℕ), 1024 ≤ M₀ ∧
      ∃ (M_term : TM2Spec (eGoldbachQuadQuery (M₀ := M₀)) intBitEnc (fun x => gbTermInt x.box x.idx))
        (c_t : ℝ) (A_t d_t A_s d_s : ℕ),
        0 < c_t ∧ 1 ≤ A_t ∧ 1 ≤ A_s ∧
        ∀ x : GoldbachQuadQuery M₀,
          (M_term.timeOf x : ℝ) ≤ (A_t : ℝ) * ((2 * x.box.M' : ℕ) : ℝ) ^ d_t *
            (2 : ℝ) ^ (c_t * ((2 * x.box.M' : ℕ) : ℝ) / Real.sqrt (Real.log ((2 * x.box.M' : ℕ) : ℝ))) ∧
          M_term.spaceOf x ≤ A_s * (2 * x.box.M') ^ d_s := by
  obtain ⟨M₀, C_edge, _, _, hM₀_16, hM₀_1024, hCe, hSum⟩ := goldbachBoxCircuit_summary hL
  obtain ⟨M_mc, c_t, A_t0, d_t0, A_s0, d_s0, hc_pos, _, _, hMC⟩ :=
    matrixChain_driver_tm2 hBTN (r := 2) (C₁ := 3) (C₂ := 672) (C₃ := 20)
      (by decide) (by decide) (by decide) (by decide)
      (fun x : GoldbachQuadQuery M₀ => 2 * x.box.M') (fun x => x.box.M') (fun x => 40 * x.box.M')
      (fun x => by have := le_trans hM₀_1024 x.box.hM'; omega)
      (fun x => by have := le_trans hM₀_1024 x.box.hM'; omega)
      (fun _ => le_rfl) (fun x => by have := le_trans hM₀_1024 x.box.hM'; omega)
      150 1 (fun x => by simpa only [pow_one] using eGoldbachQuadQuery_len_le hM₀_1024 x)
      (tmGBQParams M₀) (tmGBQParams_poly hM₀_1024)
      (fun x => goldbachBoxCircuitDesc x.box) (tmGBQBase hM₀_16) (tmGBQBase_poly hL hM₀_1024)
      (fun x => (hSum x.box).1)
      (fun x => (hSum x.box).2.1)
      (fun x => by simpa [show 3 * 2 * x.box.M' = 6 * x.box.M' by ring] using (hSum x.box).2.2.2.2.2.2.2.2.2.2.1)
      C_edge (fun x => (hSum x.box).2.2.1)
      (fun x => (hSum x.box).2.2.2.2.1)
      (2 * C_edge) 1 (fun x => by simpa only [pow_one] using (hSum x.box).2.2.2.2.2.2.1)
      (fun x => goldbachBoxDesignatedWires x.box) (fun x => gbUvsFn x.box x.idx)
      (tmGBQWeights hM₀_1024) (tmGBQWeights_poly hL hM₀_1024)
      (fun x => (gbUvsFn_length x.box x.idx).symm)
      (fun x => ⟨(hSum x.box).2.2.2.2.2.2.2.2.2.2.2.2.1.1,
        le_trans (hSum x.box).2.2.2.2.2.2.2.2.2.2.2.2.1.2.1 (by omega)⟩)
      (fun x => (hSum x.box).2.2.2.2.2.2.2.2.2.2.2.2.1.2.2)
      (fun x t => gbTrueWeight hM₀_16 x.box x.idx x.hIdx t)
      (fun x => goldbachBox_trueWeight_prod_norm_le hM₀_16 x.box x.idx x.hIdx)
      (fun x t => gbUvsFn_hRound hM₀_16 x.box x.idx x.hIdx t)
  obtain ⟨M_comb, A_t, d_t, A_s, d_s, hAt, hAs, hComb⟩ :=
    combine_gb_scalar_mc_bounds hM₀_1024 M_mc hc_pos hMC
  exact ⟨M₀, hM₀_1024,
    M_comb.weaken (fun _ => rfl) M_comb.timeOf M_comb.spaceOf (fun _ => le_rfl) (fun _ => le_rfl),
    c_t, A_t, d_t, A_s, d_s, hc_pos, hAt, hAs, hComb⟩

end PrimeDirichletTM2.TM2.AffineCounting
