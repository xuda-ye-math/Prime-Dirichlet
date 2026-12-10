import PrimeDirichletTM2.SubexpLeastPrime.SigmaBoxBridge
import PrimeDirichletTM2.BTNEngine.MatrixChainDriver

/-!
# Per-Node Matrix-Chain + Quadrature-Scalar `FinTM2` Evaluator (`PiJTermEvalTM2`)

Instantiates `matrixChain_driver_tm2` once on `SigmaQuadQuery M₀` (a dyadic box `box : SigmaBoxInstance M₀`
paired with a valid quadrature flat index `idx < quadTupleCard box.ℓ_d (10 * box.M')`) and combines
its exact integer contraction `(Z₀, Z₁)` with `tmQuadScalarApprox` at precision `865 * M'` to produce
a single subexponential-time, polynomial-space `FinTM2` machine computing
`sigmaTermInt x.box x.idx = sc.1 * Z₀ - sc.2 * Z₁`.
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory PrimeDirichletTM2.QuadratureMath
open PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines PrimeDirichletTM2.TM2.BTNEngine
open PrimeDirichletTM2.BTNMath

namespace PrimeDirichletTM2.TM2.SubexpLeastPrime

set_option Elab.async false

/-! ## Section 1: `SigmaQuadQuery` and `eSigmaQuadQuery` Length Bounds -/

/-- A dyadic `Σ`-box paired with a valid flat quadrature node index `idx < quadTupleCard`. -/
structure SigmaQuadQuery (M₀ : ℕ) where
  box : SigmaBoxInstance M₀
  idx : ℕ
  hIdx : idx < quadTupleCard box.ℓ_d (10 * box.M')

/-- Canonical binary encoding of `SigmaQuadQuery`. -/
def eSigmaQuadQuery {M₀ : ℕ} (x : SigmaQuadQuery M₀) : List Bool :=
  pairBitEnc eSigmaBoxInst natEnc (x.box, x.idx)

/-- Lift a `SigmaBoxInstance M₂` to `SigmaBoxInstance M₁` when `M₁ ≤ M₂` (preserving every field
and `sigmaBoxCircuitDesc`). -/
def SigmaBoxInstance.weakenM0 {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) (a : SigmaBoxInstance M₂) :
    SigmaBoxInstance M₁ where
  j := a.j; U := a.U; N := a.N; k := a.k; M' := a.M'
  ℓ_d := a.ℓ_d; ℓ_m := a.ℓ_m; ℓ_n := a.ℓ_n
  hj1 := a.hj1; hj30 := a.hj30; hN1 := a.hN1
  hU_lt := a.hU_lt; hN_lt := a.hN_lt; hk_lt := a.hk_lt
  hℓd_lo := a.hℓd_lo; hℓd_hi := a.hℓd_hi
  hℓm_lo := a.hℓm_lo; hℓm_hi := a.hℓm_hi
  hℓn_lo := a.hℓn_lo; hℓn_hi := a.hℓn_hi
  hM' := le_trans h a.hM'

private lemma sigmaBoxCircuitDesc_weakenM0 {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) (a : SigmaBoxInstance M₂) :
    sigmaBoxCircuitDesc (a.weakenM0 h) = sigmaBoxCircuitDesc a := by
  unfold sigmaBoxCircuitDesc sigmaBoxCircuitState sigmaBoxStage2 sigmaBoxStage1
  dsimp only [SigmaBoxInstance.weakenM0]

lemma quadTupleCard_le_poly {M₀ : ℕ} (hM₀ : 16 ≤ M₀) (a : SigmaBoxInstance M₀) :
    quadTupleCard a.ℓ_d (10 * a.M') ≤ 2 * 10 ^ 16 * a.M' ^ 10 := by
  have hM16 : 16 ≤ a.M' := le_trans hM₀ a.hM'
  have hcard : quadTupleCard a.ℓ_d (10 * a.M') = Fintype.card (QuadTuple a.ℓ_d (10 * a.M')) := by
    rw [← Fintype.card_fin (quadTupleCard a.ℓ_d (10 * a.M'))]
    exact Fintype.card_congr (quadTupleEquivIdx a.ℓ_d (10 * a.M'))
  rw [hcard]
  have h1 := rotatedQuadrature_card_le (M := a.M') a.hℓd_hi (by omega) (P₁ := 10 * a.M')
  calc Fintype.card (QuadTuple a.ℓ_d (10 * a.M'))
      ≤ 1769472 * a.M' * (10 * a.M') ^ 9 := h1
    _ = 1769472 * 10 ^ 9 * a.M' ^ 10 := by ring
    _ ≤ 2 * 10 ^ 16 * a.M' ^ 10 := Nat.mul_le_mul_right _ (by decide)

lemma quadTupleCard_le_two_pow {M₀ : ℕ} (hM₀ : 1024 ≤ M₀) (a : SigmaBoxInstance M₀) :
    quadTupleCard a.ℓ_d (10 * a.M') ≤ 2 ^ (11 * a.M') := by
  have hM' : 1024 ≤ a.M' := le_trans hM₀ a.hM'
  have hcard : quadTupleCard a.ℓ_d (10 * a.M') = Fintype.card (QuadTuple a.ℓ_d (10 * a.M')) := by
    rw [← Fintype.card_fin (quadTupleCard a.ℓ_d (10 * a.M'))]
    exact Fintype.card_congr (quadTupleEquivIdx a.ℓ_d (10 * a.M'))
  rw [hcard]
  have h1 := rotatedQuadrature_card_le (M := a.M') a.hℓd_hi (by omega) (P₁ := 10 * a.M')
  have hMlt : a.M' < 2 ^ a.M' := Nat.lt_two_pow_self
  calc Fintype.card (QuadTuple a.ℓ_d (10 * a.M'))
      ≤ 1769472 * a.M' * (10 * a.M') ^ 9 := h1
    _ ≤ 2 ^ 21 * 2 ^ a.M' * (16 * 2 ^ a.M') ^ 9 :=
        Nat.mul_le_mul (Nat.mul_le_mul (by decide) (le_of_lt hMlt))
          (Nat.pow_le_pow_left (Nat.mul_le_mul (by decide) (le_of_lt hMlt)) 9)
    _ = 2 ^ (21 + 36) * 2 ^ (10 * a.M') := by
        rw [Nat.mul_pow, show (16 : ℕ) = 2 ^ 4 by decide, ← pow_mul, ← pow_mul]; ring_nf
    _ ≤ 2 ^ a.M' * 2 ^ (10 * a.M') :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ = 2 ^ (11 * a.M') := by rw [← pow_add]; congr 1; omega

lemma eSigmaQuadQuery_len_le {M₀ : ℕ} (hM₀ : 1024 ≤ M₀) (x : SigmaQuadQuery M₀) :
    (eSigmaQuadQuery x).length ≤ 300 * x.box.M' := by
  have hM16 : 16 ≤ M₀ := by omega
  have hM' : 1024 ≤ x.box.M' := le_trans hM₀ x.box.hM'
  have hBox := (eSigmaBoxInst_len_bounds hM16 x.box).2
  have hIdxLt : x.idx < 2 ^ (11 * x.box.M') :=
    lt_of_lt_of_le x.hIdx (quadTupleCard_le_two_pow hM₀ x.box)
  have hIdxLen : (natEnc x.idx).length ≤ 11 * x.box.M' + 1 := by
    by_cases h0 : x.idx = 0
    · rw [h0, natEnc_length_zero]; omega
    · have hlog := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) h0).mpr hIdxLt
      have h1 := natEnc_length_le_log2_add_one x.idx; omega
  unfold eSigmaQuadQuery
  rw [pairBitEnc_length]; dsimp only
  omega

/-! ## Section 2: `PTM2` Extractors & Input Builders on `SigmaQuadQuery` -/

private abbrev boxHeadEnc :=
  pairBitEnc (pairBitEnc nat2Enc (pairBitEnc natEnc nat2Enc)) (pairBitEnc natEnc nat2Enc)

private noncomputable def ptmSQBox (M₀ : ℕ) :
    PTM2 (eSigmaQuadQuery (M₀ := M₀)) (eSigmaBoxInst (M₀ := M₀)) (fun x => x.box) :=
  PTM2.pullback (PTM2.fst eSigmaBoxInst natEnc) (fun x : SigmaQuadQuery M₀ => (x.box, x.idx)) _ (fun _ => rfl)

private noncomputable def ptmSQIdx (M₀ : ℕ) :
    PTM2 (eSigmaQuadQuery (M₀ := M₀)) natEnc (fun x => x.idx) :=
  PTM2.pullback (PTM2.snd eSigmaBoxInst natEnc) (fun x : SigmaQuadQuery M₀ => (x.box, x.idx)) _ (fun _ => rfl)

private noncomputable def ptmSQMeta (M₀ : ℕ) :
    PTM2 (eSigmaQuadQuery (M₀ := M₀)) boxHeadEnc
      (fun x => (((x.box.j, x.box.U), (x.box.N, (x.box.k, x.box.M'))),
        (x.box.ℓ_d, (x.box.ℓ_m, x.box.ℓ_n)))) :=
  (ptmSQBox M₀).comp
    (PTM2.pullback (PTM2.fst boxHeadEnc boolListBitEnc)
      (fun a : SigmaBoxInstance M₀ =>
        ((((a.j, a.U), (a.N, (a.k, a.M'))), (a.ℓ_d, (a.ℓ_m, a.ℓ_n))), List.replicate a.M' false))
      _ (fun _ => rfl))

private noncomputable def ptmSQM' (M₀ : ℕ) :
    PTM2 (eSigmaQuadQuery (M₀ := M₀)) natEnc (fun x => x.box.M') :=
  ((((ptmSQMeta M₀).comp (PTM2.fst (pairBitEnc nat2Enc (pairBitEnc natEnc nat2Enc)) nat3Enc)).comp
    (PTM2.snd nat2Enc (pairBitEnc natEnc nat2Enc))).comp (PTM2.snd natEnc nat2Enc)).comp
    (PTM2.snd natEnc natEnc)

private noncomputable def ptmSQLs (M₀ : ℕ) :
    PTM2 (eSigmaQuadQuery (M₀ := M₀)) nat3Enc (fun x => (x.box.ℓ_d, (x.box.ℓ_m, x.box.ℓ_n))) :=
  (ptmSQMeta M₀).comp (PTM2.snd (pairBitEnc nat2Enc (pairBitEnc natEnc nat2Enc)) nat3Enc)

private noncomputable def ptmSQParams (M₀ : ℕ) :
    PTM2 (eSigmaQuadQuery (M₀ := M₀)) nat3Enc (fun x => (x.box.M', (20 * x.box.M', x.box.M'))) :=
  let mM := ptmSQM' M₀
  let m20 := ((PTM2.const (eSigmaQuadQuery (M₀ := M₀)) natEnc 20).pair mM).comp PTM2.natMul
  mM.pair (m20.pair mM)

private noncomputable def ptmSQWeightsIn (M₀ : ℕ) :
    PTM2 (eSigmaQuadQuery (M₀ := M₀)) quadWeightsInEnc
      (fun x => (((x.box.ℓ_d, (x.box.ℓ_m, x.box.ℓ_n)), x.box.M'),
        (10 * x.box.M', (quadTupleRawOfIdx x.box.ℓ_d (10 * x.box.M') x.idx, piJ_P0 x.box.M')))) :=
  let mM := ptmSQM' M₀
  let mLs := ptmSQLs M₀
  let mLd := mLs.comp (PTM2.fst natEnc nat2Enc)
  let mPq := ((PTM2.const (eSigmaQuadQuery (M₀ := M₀)) natEnc 10).pair mM).comp PTM2.natMul
  let m4M := ((PTM2.const (eSigmaQuadQuery (M₀ := M₀)) natEnc 4).pair mM).comp PTM2.natMul
  let m20M := ((PTM2.const (eSigmaQuadQuery (M₀ := M₀)) natEnc 20).pair mM).comp PTM2.natMul
  let mP0 := (mM.pair (m4M.pair m20M)).comp ⟨tmMcP0 1 3 840, polyTM2_mcP0 1 3 840⟩
  let mSig := (mLd.pair (mPq.pair (ptmSQIdx M₀))).comp ⟨tmQuadTupleRawOfIdx, polyTM2_quadTupleRawOfIdx⟩
  ((mLs.pair mM).pair (mPq.pair (mSig.pair mP0))).weaken (fun _ => rfl)

private noncomputable def ptmSQScalarIn (M₀ : ℕ) :
    PTM2 (eSigmaQuadQuery (M₀ := M₀)) quadScalarInEnc
      (fun x => ((x.box.ℓ_d, (x.box.ℓ_m, x.box.ℓ_n)),
        (10 * x.box.M', (quadTupleRawOfIdx x.box.ℓ_d (10 * x.box.M') x.idx, 865 * x.box.M')))) :=
  let mM := ptmSQM' M₀
  let mLs := ptmSQLs M₀
  let mLd := mLs.comp (PTM2.fst natEnc nat2Enc)
  let mPq := ((PTM2.const (eSigmaQuadQuery (M₀ := M₀)) natEnc 10).pair mM).comp PTM2.natMul
  let mPscal := ((PTM2.const (eSigmaQuadQuery (M₀ := M₀)) natEnc 865).pair mM).comp PTM2.natMul
  let mSig := (mLd.pair (mPq.pair (ptmSQIdx M₀))).comp ⟨tmQuadTupleRawOfIdx, polyTM2_quadTupleRawOfIdx⟩
  (mLs.pair (mPq.pair (mSig.pair mPscal))).weaken (fun _ => rfl)

private noncomputable def ptmCombineTerm :
    PTM2 (pairBitEnc intPairEnc intPairEnc) intBitEnc
      (fun p => p.1.1 * p.2.1 - p.1.2 * p.2.2) :=
  let mS := PTM2.fst intPairEnc intPairEnc
  let mZ := PTM2.snd intPairEnc intPairEnc
  let mS1 := mS.comp (PTM2.fst intBitEnc intBitEnc)
  let mS2 := mS.comp (PTM2.snd intBitEnc intBitEnc)
  let mZ0 := mZ.comp (PTM2.fst intBitEnc intBitEnc)
  let mZ1 := mZ.comp (PTM2.snd intBitEnc intBitEnc)
  (((mS1.pair mZ0).comp PTM2.intMul).pair ((mS2.pair mZ1).comp PTM2.intMul)).comp PTM2.intSub

attribute [irreducible] ptmSQBox ptmSQIdx ptmSQMeta ptmSQM' ptmSQLs
  ptmSQParams ptmSQWeightsIn ptmSQScalarIn ptmCombineTerm

/-! ## Section 3: Helper `PolySize` Lemma for Value-Polynomial Composition -/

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

/-! ## Section 4: Irreducible `TM2Spec` Components for `matrixChain_driver_tm2` -/

private noncomputable def tmSQParams (M₀ : ℕ) :
    TM2Spec (eSigmaQuadQuery (M₀ := M₀)) nat3Enc (fun x => (x.box.M', (20 * x.box.M', x.box.M'))) :=
  (ptmSQParams M₀).spec

private lemma tmSQParams_poly {M₀ : ℕ} (hM₀ : 1024 ≤ M₀) :
    PolySize (fun x : SigmaQuadQuery M₀ => x.box.M') (tmSQParams M₀) :=
  polySize_of_polyTM2 (cIn := 300) (dIn := 1)
    (fun x => by have := le_trans hM₀ x.box.hM'; omega) (ptmSQParams M₀).poly
    (fun x => by simpa only [pow_one] using eSigmaQuadQuery_len_le hM₀ x)

attribute [irreducible] tmSQParams

private noncomputable def tmSQBoxBuild {M₀ : ℕ} (hM16 : 16 ≤ M₀) :
    TM2Spec (eSigmaQuadQuery (M₀ := M₀)) (pairBitEnc circuitDescEnc natListBitEnc)
      (fun x => (sigmaBoxCircuitDesc x.box, sigmaBoxDesignatedWires x.box)) :=
  TM2Spec.comp (ptmSQBox M₀).spec (tmBuildSigmaBoxCircuit hM16)

private lemma tmSQBoxBuild_poly (hL : Model.UnconditionalLinnik5) {M₀ : ℕ} (hM₀ : 1024 ≤ M₀) :
    PolySize (fun x : SigmaQuadQuery M₀ => x.box.M') (tmSQBoxBuild (by omega : 16 ≤ M₀)) := by
  have hM16 : 16 ≤ M₀ := by omega
  obtain ⟨C_b, d_b, hBuild⟩ := tmBuildSigmaBoxCircuit_poly hL hM16
  have hSize2 : ∀ x : SigmaQuadQuery M₀, 2 ≤ x.box.M' := fun x => by have := le_trans hM₀ x.box.hM'; omega
  have hInLen : ∀ x : SigmaQuadQuery M₀, (eSigmaQuadQuery x).length ≤ 300 * x.box.M' ^ 1 := fun x => by
    simpa only [pow_one] using eSigmaQuadQuery_len_le hM₀ x
  rcases polySize_of_polyTM2 hSize2 (ptmSQBox M₀).poly hInLen with ⟨C1, d1, hb1⟩
  set D := max 1 (max d1 d_b)
  set K := 10 * (300 + C1 + C_b + 3)
  refine ⟨K, D, fun x => ?_⟩
  have hs1 : 1 ≤ x.box.M' := by have := hSize2 x; omega
  have hS1 : 1 ≤ x.box.M' ^ D := one_le_pow₀ hs1
  have hInD : (eSigmaQuadQuery x).length ≤ 300 * x.box.M' ^ D :=
    le_trans (hInLen x) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_max_left _ _)))
  have h1t : (ptmSQBox M₀).spec.timeOf x ≤ C1 * x.box.M' ^ D :=
    le_trans (hb1 x).1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_trans (le_max_left _ _) (le_max_right _ _))))
  have h1s : (ptmSQBox M₀).spec.spaceOf x ≤ C1 * x.box.M' ^ D :=
    le_trans (hb1 x).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_trans (le_max_left _ _) (le_max_right _ _))))
  have h2t : (tmBuildSigmaBoxCircuit hM16).timeOf x.box ≤ C_b * x.box.M' ^ D :=
    le_trans (hBuild x.box).1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_trans (le_max_right _ _) (le_max_right _ _))))
  have h2s : (tmBuildSigmaBoxCircuit hM16).spaceOf x.box ≤ C_b * x.box.M' ^ D :=
    le_trans (hBuild x.box).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hbo : (eSigmaBoxInst x.box).length ≤ C1 * x.box.M' ^ D :=
    le_trans (tm2Spec_output_length_le_spaceOf (ptmSQBox M₀).spec x) h1s
  have hco : (pairBitEnc circuitDescEnc natListBitEnc (sigmaBoxCircuitDesc x.box, sigmaBoxDesignatedWires x.box)).length ≤
      C_b * x.box.M' ^ D :=
    le_trans (tm2Spec_output_length_le_spaceOf (tmBuildSigmaBoxCircuit hM16) x.box) h2s
  have hct := tm2Spec_comp_timeOf (ptmSQBox M₀).spec (tmBuildSigmaBoxCircuit hM16) x
  have hcs := tm2Spec_comp_spaceOf_le (ptmSQBox M₀).spec (tmBuildSigmaBoxCircuit hM16) x
  have hK : K * x.box.M' ^ D = 10 * (300 * x.box.M' ^ D) + 10 * (C1 * x.box.M' ^ D) +
      10 * (C_b * x.box.M' ^ D) + 30 * x.box.M' ^ D := by dsimp only [K]; ring
  dsimp only [tmSQBoxBuild]
  constructor <;> [rw [hct]; skip] <;> omega

attribute [irreducible] tmSQBoxBuild

private noncomputable def tmSQBase {M₀ : ℕ} (hM16 : 16 ≤ M₀) :
    TM2Spec (eSigmaQuadQuery (M₀ := M₀)) circuitDescEnc (fun x => sigmaBoxCircuitDesc x.box) :=
  let raw := TM2Spec.comp (tmSQBoxBuild hM16) (TM2Spec.fst circuitDescEnc natListBitEnc)
  raw

private lemma tmSQBase_poly (hL : Model.UnconditionalLinnik5) {M₀ : ℕ} (hM₀ : 1024 ≤ M₀) :
    PolySize (fun x : SigmaQuadQuery M₀ => x.box.M') (tmSQBase (by omega : 16 ≤ M₀)) :=
  polySize_comp_polyTM2 (cIn := 300) (dIn := 1)
    (fun x => by have := le_trans hM₀ x.box.hM'; omega)
    (fun x => by simpa only [pow_one] using eSigmaQuadQuery_len_le hM₀ x)
    (tmSQBoxBuild_poly hL hM₀) (PolyTM2.fst _ _)

attribute [irreducible] tmSQBase

private def sqUvsFn {M₀ : ℕ} (x : SigmaQuadQuery M₀) : List IntPair :=
  quadWeightsApprox x.box.ℓ_d x.box.ℓ_m x.box.ℓ_n x.box.M' (10 * x.box.M')
    (quadTupleRawOfIdx x.box.ℓ_d (10 * x.box.M') x.idx) (piJ_P0 x.box.M')

private noncomputable def tmSQWires {M₀ : ℕ} (hM16 : 16 ≤ M₀) :
    TM2Spec (eSigmaQuadQuery (M₀ := M₀)) natListBitEnc (fun x => sigmaBoxDesignatedWires x.box) :=
  let raw := TM2Spec.comp (tmSQBoxBuild hM16) (TM2Spec.snd circuitDescEnc natListBitEnc)
  raw

private lemma tmSQWires_poly (hL : Model.UnconditionalLinnik5) {M₀ : ℕ} (hM₀ : 1024 ≤ M₀) :
    PolySize (fun x : SigmaQuadQuery M₀ => x.box.M') (tmSQWires (by omega : 16 ≤ M₀)) :=
  polySize_comp_polyTM2 (cIn := 300) (dIn := 1)
    (fun x => by have := le_trans hM₀ x.box.hM'; omega)
    (fun x => by simpa only [pow_one] using eSigmaQuadQuery_len_le hM₀ x)
    (tmSQBoxBuild_poly hL hM₀) (PolyTM2.snd _ _)

attribute [irreducible] tmSQWires

private noncomputable def tmSQUvs {M₀ : ℕ} (hM₀ : 1024 ≤ M₀) :
    TM2Spec (eSigmaQuadQuery (M₀ := M₀)) intPairListEnc sqUvsFn :=
  let mUvsRaw := TM2Spec.comp (ptmSQWeightsIn M₀).spec tmQuadWeightsApprox
  mUvsRaw.weaken (fun x => by
    set σ := quadTupleEquivIdx x.box.ℓ_d (10 * x.box.M') ⟨x.idx, x.hIdx⟩
    have hraw : quadTupleRawOfIdx x.box.ℓ_d (10 * x.box.M') x.idx = quadTupleToRaw σ :=
      (quadTupleToRaw_ofIdx x.box.ℓ_d (10 * x.box.M') ⟨x.idx, x.hIdx⟩).symm
    dsimp only [sqUvsFn]; rw [hraw]
    exact tmQuadWeightsApprox_fn_eq (by have := le_trans hM₀ x.box.hM'; omega) σ (piJ_P0 x.box.M'))
    mUvsRaw.timeOf mUvsRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmSQUvs_poly {M₀ : ℕ} (hM₀ : 1024 ≤ M₀) :
    PolySize (fun x : SigmaQuadQuery M₀ => x.box.M') (tmSQUvs hM₀) := by
  have hSize2 : ∀ x : SigmaQuadQuery M₀, 2 ≤ x.box.M' := fun x => by have := le_trans hM₀ x.box.hM'; omega
  have hInLen : ∀ x : SigmaQuadQuery M₀, (eSigmaQuadQuery x).length ≤ 300 * x.box.M' ^ 1 := fun x => by
    simpa only [pow_one] using eSigmaQuadQuery_len_le hM₀ x
  have hInP := polySize_of_polyTM2 hSize2 (ptmSQWeightsIn M₀).poly hInLen
  have hPad : ∀ x : SigmaQuadQuery M₀,
      quadWeightsPadLen (((x.box.ℓ_d, (x.box.ℓ_m, x.box.ℓ_n)), x.box.M'),
        (10 * x.box.M', (quadTupleRawOfIdx x.box.ℓ_d (10 * x.box.M') x.idx, piJ_P0 x.box.M'))) ≤
        3000 * x.box.M' ^ 1 := fun x => by
    have hM : 1024 ≤ x.box.M' := le_trans hM₀ x.box.hM'
    have hP0 := (mcPRec_le (r := 1) (C₁ := 3) (C₂ := 840) (C₃ := 20)
      (M := x.box.M') (K := 4 * x.box.M') (P₁ := 20 * x.box.M') (s := x.box.M')
      le_rfl (by omega) (by omega) (by omega) (by omega)).1
    unfold quadWeightsPadLen piJ_P0; dsimp only; rw [pow_one]; omega
  exact polySize_comp_valuePoly hSize2 hInLen hInP tmQuadWeightsApprox_cost hPad

attribute [irreducible] tmSQUvs

private noncomputable def tmSQWeights {M₀ : ℕ} (hM₀ : 1024 ≤ M₀) :
    TM2Spec (eSigmaQuadQuery (M₀ := M₀)) (pairBitEnc natListBitEnc intPairListEnc)
      (fun x => (sigmaBoxDesignatedWires x.box, sqUvsFn x)) :=
  TM2Spec.pair (tmSQWires (by omega : 16 ≤ M₀)) (tmSQUvs hM₀)

private lemma tmSQWeights_poly (hL : Model.UnconditionalLinnik5) {M₀ : ℕ} (hM₀ : 1024 ≤ M₀) :
    PolySize (fun x : SigmaQuadQuery M₀ => x.box.M') (tmSQWeights hM₀) :=
  polySize_pair (cIn := 300) (dIn := 1)
    (fun x => by have := le_trans hM₀ x.box.hM'; omega)
    (fun x => by simpa only [pow_one] using eSigmaQuadQuery_len_le hM₀ x)
    (tmSQWires_poly hL hM₀) (tmSQUvs_poly hM₀)

attribute [irreducible] tmSQWeights

private def sqScFn {M₀ : ℕ} (x : SigmaQuadQuery M₀) : IntPair :=
  quadScalarApprox x.box.ℓ_d x.box.ℓ_m x.box.ℓ_n (10 * x.box.M')
    (quadTupleRawOfIdx x.box.ℓ_d (10 * x.box.M') x.idx) (865 * x.box.M')

private noncomputable def tmSQScalar {M₀ : ℕ} (hM₀ : 1024 ≤ M₀) :
    TM2Spec (eSigmaQuadQuery (M₀ := M₀)) intPairEnc sqScFn :=
  let mScRaw := TM2Spec.comp (ptmSQScalarIn M₀).spec tmQuadScalarApprox
  mScRaw.weaken (fun x => by
    set σ := quadTupleEquivIdx x.box.ℓ_d (10 * x.box.M') ⟨x.idx, x.hIdx⟩
    have hraw : quadTupleRawOfIdx x.box.ℓ_d (10 * x.box.M') x.idx = quadTupleToRaw σ :=
      (quadTupleToRaw_ofIdx x.box.ℓ_d (10 * x.box.M') ⟨x.idx, x.hIdx⟩).symm
    dsimp only [sqScFn]; rw [hraw]
    exact tmQuadScalarApprox_fn_eq (by have := le_trans hM₀ x.box.hM'; omega) σ (865 * x.box.M'))
    mScRaw.timeOf mScRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmSQScalar_poly {M₀ : ℕ} (hM₀ : 1024 ≤ M₀) :
    PolySize (fun x : SigmaQuadQuery M₀ => x.box.M') (tmSQScalar hM₀) := by
  have hSize2 : ∀ x : SigmaQuadQuery M₀, 2 ≤ x.box.M' := fun x => by have := le_trans hM₀ x.box.hM'; omega
  have hInLen : ∀ x : SigmaQuadQuery M₀, (eSigmaQuadQuery x).length ≤ 300 * x.box.M' ^ 1 := fun x => by
    simpa only [pow_one] using eSigmaQuadQuery_len_le hM₀ x
  have hInP := polySize_of_polyTM2 hSize2 (ptmSQScalarIn M₀).poly hInLen
  have hPad : ∀ x : SigmaQuadQuery M₀,
      quadScalarPadLen ((x.box.ℓ_d, (x.box.ℓ_m, x.box.ℓ_n)),
        (10 * x.box.M', (quadTupleRawOfIdx x.box.ℓ_d (10 * x.box.M') x.idx, 865 * x.box.M'))) ≤
        2000 * x.box.M' ^ 1 := fun x => by
    have hM : 1024 ≤ x.box.M' := le_trans hM₀ x.box.hM'
    have hlm : (natEnc x.box.ℓ_m).length ≤ x.box.M' :=
      le_trans (natEnc_length_le_self x.box.ℓ_m) (le_of_lt x.box.hℓm_hi)
    have hln : (natEnc x.box.ℓ_n).length ≤ x.box.M' :=
      le_trans (natEnc_length_le_self x.box.ℓ_n) (le_of_lt x.box.hℓn_hi)
    unfold quadScalarPadLen; dsimp only; rw [pow_one]; omega
  exact polySize_comp_valuePoly hSize2 hInLen hInP tmQuadScalarApprox_cost hPad

attribute [irreducible] tmSQScalar

/-! ## Section 5: Per-Node Matrix-Chain + Scalar Machine (`sigmaTermMachine_exists`) -/

private lemma combine_scalar_mc_bounds {M₀ : ℕ} (hM₀ : 1024 ≤ M₀)
    {mcFn : SigmaQuadQuery M₀ → IntPair}
    (M_mc : TM2Spec (eSigmaQuadQuery (M₀ := M₀)) intPairEnc mcFn)
    {c_t : ℝ} {A_t0 d_t0 A_s0 d_s0 : ℕ} (hc_pos : 0 < c_t)
    (hMC : ∀ x : SigmaQuadQuery M₀,
      (M_mc.timeOf x : ℝ) ≤ (A_t0 : ℝ) * (x.box.M' : ℝ) ^ d_t0 *
        (2 : ℝ) ^ (c_t * (x.box.M' : ℝ) / Real.sqrt (Real.log (x.box.M' : ℝ))) ∧
      M_mc.spaceOf x ≤ A_s0 * x.box.M' ^ d_s0) :
    ∃ (M_comb : TM2Spec (eSigmaQuadQuery (M₀ := M₀)) intBitEnc
        (fun x => (sqScFn x).1 * (mcFn x).1 - (sqScFn x).2 * (mcFn x).2))
      (A_t d_t A_s d_s : ℕ),
      1 ≤ A_t ∧ 1 ≤ A_s ∧
      ∀ x : SigmaQuadQuery M₀,
        (M_comb.timeOf x : ℝ) ≤ (A_t : ℝ) * (x.box.M' : ℝ) ^ d_t *
          (2 : ℝ) ^ (c_t * (x.box.M' : ℝ) / Real.sqrt (Real.log (x.box.M' : ℝ))) ∧
        M_comb.spaceOf x ≤ A_s * x.box.M' ^ d_s := by
  let M_sc := tmSQScalar hM₀
  let M_pair := TM2Spec.pair M_sc M_mc
  let M_comb := TM2Spec.comp M_pair ptmCombineTerm.spec
  rcases tmSQScalar_poly hM₀ with ⟨Csc, dsc, hScB⟩
  rcases ptmCombineTerm.poly with ⟨Cc, dc, hCcB⟩
  set Ds0 := max 1 (max dsc d_s0)
  set Bs := 4 * (Csc + A_s0) + 10
  set Ds := max Ds0 (Ds0 * dc)
  set A_s := 20 * (300 + Csc + A_s0 + Cc * Bs ^ dc + 10)
  set Dt := max d_t0 Ds
  set A_t := 20 * (A_t0 + A_s + 10)
  refine ⟨M_comb, A_t, Dt, A_s, Ds, by dsimp only [A_t]; omega, by dsimp only [A_s]; omega, fun x => ?_⟩
  have hM1024 : 1024 ≤ x.box.M' := le_trans hM₀ x.box.hM'
  have hM1 : 1 ≤ x.box.M' := by omega
  have h1Ds : 1 ≤ x.box.M' ^ Ds := one_le_pow₀ hM1
  have h1Dt : 1 ≤ x.box.M' ^ Dt := one_le_pow₀ hM1
  have h1Ds0 : 1 ≤ x.box.M' ^ Ds0 := one_le_pow₀ hM1
  have hInLen : (eSigmaQuadQuery x).length ≤ 300 * x.box.M' := eSigmaQuadQuery_len_le hM₀ x
  have hSc_t : M_sc.timeOf x ≤ Csc * x.box.M' ^ Ds0 :=
    le_trans (hScB x).1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (le_trans (le_max_left _ _) (le_max_right _ _))))
  have hSc_s : M_sc.spaceOf x ≤ Csc * x.box.M' ^ Ds0 :=
    le_trans (hScB x).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (le_trans (le_max_left _ _) (le_max_right _ _))))
  have hMC_s : M_mc.spaceOf x ≤ A_s0 * x.box.M' ^ Ds0 :=
    le_trans (hMC x).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hSc_o : (intPairEnc (sqScFn x)).length ≤ Csc * x.box.M' ^ Ds0 :=
    le_trans (tm2Spec_output_length_le_spaceOf M_sc x) hSc_s
  have hMC_o : (intPairEnc (mcFn x)).length ≤ A_s0 * x.box.M' ^ Ds0 :=
    le_trans (tm2Spec_output_length_le_spaceOf M_mc x) hMC_s
  have hPairLen : (pairBitEnc intPairEnc intPairEnc (sqScFn x, mcFn x)).length + 1 ≤ Bs * x.box.M' ^ Ds0 := by
    rw [pairBitEnc_length]; dsimp only
    have hBs : Bs * x.box.M' ^ Ds0 = 4 * (Csc * x.box.M' ^ Ds0) + 4 * (A_s0 * x.box.M' ^ Ds0) + 10 * x.box.M' ^ Ds0 := by
      dsimp only [Bs]; ring
    omega
  have hPowC : ((pairBitEnc intPairEnc intPairEnc (sqScFn x, mcFn x)).length + 1) ^ dc ≤ Bs ^ dc * x.box.M' ^ Ds := by
    calc _ ≤ (Bs * x.box.M' ^ Ds0) ^ dc := Nat.pow_le_pow_left hPairLen dc
      _ = Bs ^ dc * x.box.M' ^ (Ds0 * dc) := by rw [mul_pow, ← pow_mul]
      _ ≤ Bs ^ dc * x.box.M' ^ Ds := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (le_max_right _ _))
  have hCc_t : ptmCombineTerm.spec.timeOf (sqScFn x, mcFn x) ≤ Cc * Bs ^ dc * x.box.M' ^ Ds := by
    simpa only [mul_assoc] using le_trans (hCcB (sqScFn x, mcFn x)).1 (Nat.mul_le_mul_left Cc hPowC)
  have hCc_s : ptmCombineTerm.spec.spaceOf (sqScFn x, mcFn x) ≤ Cc * Bs ^ dc * x.box.M' ^ Ds := by
    simpa only [mul_assoc] using le_trans (hCcB (sqScFn x, mcFn x)).2 (Nat.mul_le_mul_left Cc hPowC)
  have hCc_o : (intBitEnc ((sqScFn x).1 * (mcFn x).1 - (sqScFn x).2 * (mcFn x).2)).length ≤ Cc * Bs ^ dc * x.box.M' ^ Ds :=
    le_trans (tm2Spec_output_length_le_spaceOf ptmCombineTerm.spec (sqScFn x, mcFn x)) hCc_s
  have hInDs : (eSigmaQuadQuery x).length ≤ 300 * x.box.M' ^ Ds :=
    le_trans hInLen (Nat.mul_le_mul_left _ (by simpa only [pow_one] using Nat.pow_le_pow_right hM1 (le_trans (le_max_left 1 _) (le_max_left _ _))))
  have hDs0_Ds : x.box.M' ^ Ds0 ≤ x.box.M' ^ Ds := Nat.pow_le_pow_right hM1 (le_max_left _ _)
  have hSc_s' : M_sc.spaceOf x ≤ Csc * x.box.M' ^ Ds := le_trans hSc_s (Nat.mul_le_mul_left _ hDs0_Ds)
  have hSc_t' : M_sc.timeOf x ≤ Csc * x.box.M' ^ Ds := le_trans hSc_t (Nat.mul_le_mul_left _ hDs0_Ds)
  have hMC_s' : M_mc.spaceOf x ≤ A_s0 * x.box.M' ^ Ds := le_trans hMC_s (Nat.mul_le_mul_left _ hDs0_Ds)
  have hSc_o' : (intPairEnc (sqScFn x)).length ≤ Csc * x.box.M' ^ Ds := le_trans hSc_o (Nat.mul_le_mul_left _ hDs0_Ds)
  have hMC_o' : (intPairEnc (mcFn x)).length ≤ A_s0 * x.box.M' ^ Ds := le_trans hMC_o (Nat.mul_le_mul_left _ hDs0_Ds)
  have hPair_o : (pairBitEnc intPairEnc intPairEnc (sqScFn x, mcFn x)).length ≤ 2 * (Csc * x.box.M' ^ Ds) + A_s0 * x.box.M' ^ Ds + 2 := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hPair_s := tm2Spec_pair_spaceOf_le M_sc M_mc x
  have hComb_s := tm2Spec_comp_spaceOf_le M_pair ptmCombineTerm.spec x
  have hAs_exp : A_s * x.box.M' ^ Ds = 20 * (300 * x.box.M' ^ Ds) + 20 * (Csc * x.box.M' ^ Ds) +
      20 * (A_s0 * x.box.M' ^ Ds) + 20 * (Cc * Bs ^ dc * x.box.M' ^ Ds) + 200 * x.box.M' ^ Ds := by
    dsimp only [A_s]; ring
  have hSp : M_comb.spaceOf x ≤ A_s * x.box.M' ^ Ds := by
    dsimp only [M_comb, M_pair] at hComb_s hPair_s ⊢; omega
  have hPair_t := tm2Spec_pair_timeOf M_sc M_mc x
  have hComb_t := tm2Spec_comp_timeOf M_pair ptmCombineTerm.spec x
  have hTmSplit : M_comb.timeOf x ≤ 4 * M_mc.timeOf x + A_s * x.box.M' ^ Ds := by
    dsimp only [M_comb, M_pair] at hComb_t hPair_t ⊢; rw [hComb_t, hPair_t]; omega
  have hTmR : (M_comb.timeOf x : ℝ) ≤ (A_t : ℝ) * (x.box.M' : ℝ) ^ Dt *
      (2 : ℝ) ^ (c_t * (x.box.M' : ℝ) / Real.sqrt (Real.log (x.box.M' : ℝ))) := by
    have hExpGe1 : (1 : ℝ) ≤ (2 : ℝ) ^ (c_t * (x.box.M' : ℝ) / Real.sqrt (Real.log (x.box.M' : ℝ))) :=
      one_le_two_rpow_subexp hc_pos (by omega)
    have hMr1 : (1 : ℝ) ≤ (x.box.M' : ℝ) := by exact_mod_cast hM1
    have hDt0 : (x.box.M' : ℝ) ^ d_t0 ≤ (x.box.M' : ℝ) ^ Dt := pow_le_pow_right₀ hMr1 (le_max_left _ _)
    have hDsDt : (x.box.M' : ℝ) ^ Ds ≤ (x.box.M' : ℝ) ^ Dt := pow_le_pow_right₀ hMr1 (le_max_right _ _)
    have hMC_r : (M_mc.timeOf x : ℝ) ≤ (A_t0 : ℝ) * (x.box.M' : ℝ) ^ Dt *
        (2 : ℝ) ^ (c_t * (x.box.M' : ℝ) / Real.sqrt (Real.log (x.box.M' : ℝ))) := by
      have h1 := (hMC x).1
      have h2 := mul_le_mul_of_nonneg_left hDt0 (by positivity : (0 : ℝ) ≤ (A_t0 : ℝ))
      have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (c_t * (x.box.M' : ℝ) / Real.sqrt (Real.log (x.box.M' : ℝ))))
      exact le_trans h1 h3
    have hPoly_r : (A_s : ℝ) * (x.box.M' : ℝ) ^ Ds ≤ (A_s : ℝ) * (x.box.M' : ℝ) ^ Dt *
        (2 : ℝ) ^ (c_t * (x.box.M' : ℝ) / Real.sqrt (Real.log (x.box.M' : ℝ))) := by
      have h1 := mul_le_mul_of_nonneg_left hDsDt (by positivity : (0 : ℝ) ≤ (A_s : ℝ))
      have hnn : (0 : ℝ) ≤ (A_s : ℝ) * (x.box.M' : ℝ) ^ Dt := by positivity
      nlinarith only [h1, hExpGe1, hnn]
    have hSplitR : (M_comb.timeOf x : ℝ) ≤ 4 * (M_mc.timeOf x : ℝ) + (A_s : ℝ) * (x.box.M' : ℝ) ^ Ds := by
      exact_mod_cast hTmSplit
    have hAt_ge : 4 * (A_t0 : ℝ) + (A_s : ℝ) ≤ (A_t : ℝ) := by dsimp only [A_t]; push_cast; linarith
    have hfac_nn : (0 : ℝ) ≤ (x.box.M' : ℝ) ^ Dt * (2 : ℝ) ^ (c_t * (x.box.M' : ℝ) / Real.sqrt (Real.log (x.box.M' : ℝ))) := by
      positivity
    nlinarith only [hSplitR, hMC_r, hPoly_r, hAt_ge, hfac_nn]
  exact ⟨hTmR, hSp⟩

/-- **Per-Node Term Machine**: Under `BTNOracleTM2` and `UnconditionalLinnik5`, there exist
`M₀ ≥ 1024` and a `FinTM2` machine computing `sigmaTermInt x.box x.idx` on every
`x : SigmaQuadQuery M₀` in subexponential time `A_t * (M')^d_t * 2^(c_t * M' / √(log M'))`
and polynomial space `A_s * (M')^d_s`. -/
theorem sigmaTermMachine_exists (hBTN : Model.BTNOracleTM2) (hL : Model.UnconditionalLinnik5) :
    ∃ (M₀ : ℕ), 1024 ≤ M₀ ∧
      ∃ (M_term : TM2Spec (eSigmaQuadQuery (M₀ := M₀)) intBitEnc (fun x => sigmaTermInt x.box x.idx))
        (c_t : ℝ) (A_t d_t A_s d_s : ℕ),
        0 < c_t ∧ 1 ≤ A_t ∧ 1 ≤ A_s ∧
        ∀ x : SigmaQuadQuery M₀,
          (M_term.timeOf x : ℝ) ≤ (A_t : ℝ) * (x.box.M' : ℝ) ^ d_t *
            (2 : ℝ) ^ (c_t * (x.box.M' : ℝ) / Real.sqrt (Real.log (x.box.M' : ℝ))) ∧
          M_term.spaceOf x ≤ A_s * x.box.M' ^ d_s := by
  obtain ⟨M₀_box, C_edge, hM₀_box, hCe, hBnd⟩ := sigmaBoxCircuitDesc_bounds hL
  set M₀ := max M₀_box 1024
  have hM₀_1024 : 1024 ≤ M₀ := le_max_right _ _
  have hM₀_16 : 16 ≤ M₀ := by omega
  have hM₀_ge : M₀_box ≤ M₀ := le_max_left _ _
  let wTrue : (x : SigmaQuadQuery M₀) → Fin (sigmaBoxDesignatedWires x.box).length → ℂ := fun x t =>
    quadTrueWeight x.box.ℓ_d x.box.ℓ_m x.box.ℓ_n x.box.M' (10 * x.box.M')
      (quadTupleEquivIdx x.box.ℓ_d (10 * x.box.M') ⟨x.idx, x.hIdx⟩)
      ⟨t.val, by simpa [sigmaBoxDesignatedWires] using t.isLt⟩
  obtain ⟨M_mc, c_t, A_t0, d_t0, A_s0, d_s0, hc_pos, _, _, hMC⟩ :=
    matrixChain_driver_tm2 hBTN (r := 1) (C₁ := 3) (C₂ := 840) (C₃ := 20)
      le_rfl (by decide) (by decide) (by decide)
      (fun x : SigmaQuadQuery M₀ => x.box.M') (fun x => x.box.M') (fun x => 20 * x.box.M')
      (fun x => le_trans hM₀_1024 x.box.hM') (fun x => by have := le_trans hM₀_1024 x.box.hM'; omega)
      (fun x => by simp) (fun x => by have := le_trans hM₀_1024 x.box.hM'; omega)
      300 1 (fun x => by simpa only [pow_one] using eSigmaQuadQuery_len_le hM₀_1024 x)
      (tmSQParams M₀) (tmSQParams_poly hM₀_1024)
      (fun x => sigmaBoxCircuitDesc x.box) (tmSQBase hM₀_16) (tmSQBase_poly hL hM₀_1024)
      (fun x => sigmaBoxCircuitDesc_isIndicator hL x.box)
      (fun x => sigmaBoxCircuitDesc_allWiresUsed hM₀_16 x.box)
      (fun x => by simpa using sigmaBox_baseSupport_card_le hL hM₀_16 x.box)
      C_edge (fun x => by
        rw [← sigmaBoxCircuitDesc_weakenM0 hM₀_ge x.box]; exact (hBnd (x.box.weakenM0 hM₀_ge)).1)
      (fun x => sigmaBoxCircuitDesc_maxGateArity_le x.box (by
        rw [← sigmaBoxCircuitDesc_weakenM0 hM₀_ge x.box]; exact (hBnd (x.box.weakenM0 hM₀_ge)).2.2.1))
      (2 * C_edge) 1 (fun x => by
        simpa only [pow_one] using sigmaBoxCircuitDesc_verts_le hM₀_16 x.box (by
          rw [← sigmaBoxCircuitDesc_weakenM0 hM₀_ge x.box]; exact (hBnd (x.box.weakenM0 hM₀_ge)).1))
      (fun x => sigmaBoxDesignatedWires x.box) sqUvsFn (tmSQWeights hM₀_1024) (tmSQWeights_poly hL hM₀_1024)
      (fun x => by simp [sigmaBoxDesignatedWires, sqUvsFn, quadWeightsApprox_length])
      (fun x => by simp [sigmaBoxDesignatedWires]; have := le_trans hM₀_1024 x.box.hM'; omega)
      (fun x => sigmaBoxDesignatedWires_bounds hL x.box)
      wTrue
      (fun x => by
        have hlen : (sigmaBoxDesignatedWires x.box).length = 4 * x.box.M' := List.length_range
        refine le_trans (le_of_eq ?_)
          (sigmaBox_quadTrueWeight_prod_norm_le hM₀_16 x.box
            (quadTupleEquivIdx x.box.ℓ_d (10 * x.box.M') ⟨x.idx, x.hIdx⟩))
        refine Finset.prod_bij (fun (t : Fin (sigmaBoxDesignatedWires x.box).length) _ =>
            (⟨t.val, hlen ▸ t.isLt⟩ : Fin (4 * x.box.M')))
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
          (fun t _ => ⟨⟨t.val, hlen.symm ▸ t.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl))
      (fun x t => by
        have hlen : (sigmaBoxDesignatedWires x.box).length = 4 * x.box.M' := List.length_range
        set σ := quadTupleEquivIdx x.box.ℓ_d (10 * x.box.M') ⟨x.idx, x.hIdx⟩
        have hraw : quadTupleRawOfIdx x.box.ℓ_d (10 * x.box.M') x.idx = quadTupleToRaw σ :=
          (quadTupleToRaw_ofIdx x.box.ℓ_d (10 * x.box.M') ⟨x.idx, x.hIdx⟩).symm
        have hr := quadWeightsApprox_hRound (ℓ_d := x.box.ℓ_d) (ℓ_m := x.box.ℓ_m) (ℓ_y := x.box.ℓ_n)
          (M := x.box.M') (by have := le_trans hM₀_1024 x.box.hM'; omega)
          σ (piJ_P0 x.box.M') ⟨t.val, hlen ▸ t.isLt⟩
        simpa only [sqUvsFn, hraw, wTrue, hlen, piJ_P0] using hr)
  obtain ⟨M_comb, A_t, d_t, A_s, d_s, hAt, hAs, hComb⟩ :=
    combine_scalar_mc_bounds hM₀_1024 M_mc hc_pos hMC
  have hCombEq : ∀ x : SigmaQuadQuery M₀,
      (sqScFn x).1 * matrixChainZ0 (sigmaBoxCircuitDesc x.box)
          (mcP0 1 3 840 x.box.M' (sigmaBoxDesignatedWires x.box).length (20 * x.box.M'))
          (sigmaBoxDesignatedWires x.box) (sqUvsFn x) -
      (sqScFn x).2 * matrixChainZ1 (sigmaBoxCircuitDesc x.box)
          (mcP0 1 3 840 x.box.M' (sigmaBoxDesignatedWires x.box).length (20 * x.box.M'))
          (sigmaBoxDesignatedWires x.box) (sqUvsFn x) =
      sigmaTermInt x.box x.idx := by
    intro x
    have hlen : (sigmaBoxDesignatedWires x.box).length = 4 * x.box.M' := List.length_range
    simp only [sigmaTermInt, sqScFn, sqUvsFn, hlen, piJ_P0]
  exact ⟨M₀, hM₀_1024,
    M_comb.weaken hCombEq M_comb.timeOf M_comb.spaceOf (fun _ => le_rfl) (fun _ => le_rfl),
    c_t, A_t, d_t, A_s, d_s, hc_pos, hAt, hAs, hComb⟩

end PrimeDirichletTM2.TM2.SubexpLeastPrime
