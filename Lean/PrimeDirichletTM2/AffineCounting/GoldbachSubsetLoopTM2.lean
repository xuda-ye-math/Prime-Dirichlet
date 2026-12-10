import PrimeDirichletTM2.AffineCounting.GoldbachTermEvalTM2
import PrimeDirichletTM2.SubexpLeastPrime.PiJSigmaEvalTM2

/-!
# Goldbach `r = 2` Inner Quadrature Loop & 3-Subset Outer Loop (`GoldbachSubsetLoopTM2`)

Reuses `SubexpLeastPrime.subexp_sumLoop_tm2` to iterate `gbTermMachine_exists` across:
1. Inner loop (`gbBoxAccMachine_exists`): sums `gbTermInt a idx` over `idx < gbQuadCard a`
   to compute `gbBoxAccInt a` on every `a : GoldbachBoxInstance M₀`.
2. Outer loop (`gbSubsetAccMachine_of_box`): sums `gbBoxAccInt` over all dyadic boxes
   `bIdx < gbBoxCount mask₁ mask₂ (gbM' M₀ p)` for any fixed non-empty mask `(mask₁, mask₂)`.
3. Fixed 3-subset assembly (`gbTotalAccMachine_exists`): evaluates the three non-empty masks
   `(true, false)`, `(false, true)`, `(true, true)` on the common denominator `2^(gbShiftE M')`,
   adds their integer accumulators via `PTM2.intAdd`, and absorbs `2 * gbM' M₀ p` into `p.val.1.M`
   via `subexp_time_absorb`.
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory PrimeDirichletTM2.QuadratureMath
open PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines PrimeDirichletTM2.TM2.BTNEngine
open PrimeDirichletTM2.TM2.ArithSubroutines PrimeDirichletTM2.TM2.SubexpLeastPrime

namespace PrimeDirichletTM2.TM2.AffineCounting

set_option Elab.async false

/-! ## Section 1: Inner Loop — `gbBoxAccInt` Machine (`gbBoxAccMachine_exists`) -/

private abbrev gbNNenc' := pairBitEnc nat2Enc nat2Enc
private abbrev gbA1enc' := pairBitEnc gbNNenc' natEnc
private abbrev gbB2enc' := pairBitEnc boolBitEnc boolBitEnc
private abbrev gbL6enc' := pairBitEnc nat3Enc nat3Enc
private abbrev gbA2enc' := pairBitEnc gbB2enc' gbL6enc'
private abbrev gbHdrEnc' := pairBitEnc gbA1enc' gbA2enc'

private noncomputable def ptmGBBoxQuadCard (M₀ : ℕ) :
    PTM2 (eGoldbachBoxInst (M₀ := M₀)) natEnc (fun a => gbQuadCard a) :=
  let mHdr : PTM2 (eGoldbachBoxInst (M₀ := M₀)) gbHdrEnc'
      (fun a =>
        ((((a.x.N, a.x.N₀), (a.j₁, a.j₂)), a.M'),
         ((a.mask₁, a.mask₂), ((a.ℓd₁, (a.ℓm₁, a.ℓy₁)), (a.ℓd₂, (a.ℓm₂, a.ℓy₂)))))) :=
    PTM2.pullback (PTM2.fst gbHdrEnc' boolListBitEnc)
      (fun a : GoldbachBoxInstance M₀ =>
        (((((a.x.N, a.x.N₀), (a.j₁, a.j₂)), a.M'),
          ((a.mask₁, a.mask₂), ((a.ℓd₁, (a.ℓm₁, a.ℓy₁)), (a.ℓd₂, (a.ℓm₂, a.ℓy₂))))),
         List.replicate a.M' false))
      _ (fun _ => rfl)
  let mM' := (mHdr.comp (PTM2.fst gbA1enc' gbA2enc')).comp (PTM2.snd gbNNenc' natEnc)
  let mA2 := mHdr.comp (PTM2.snd gbA1enc' gbA2enc')
  let mMasks := mA2.comp (PTM2.fst gbB2enc' gbL6enc')
  let mM1 := mMasks.comp (PTM2.fst boolBitEnc boolBitEnc)
  let mM2 := mMasks.comp (PTM2.snd boolBitEnc boolBitEnc)
  let mLs := mA2.comp (PTM2.snd gbB2enc' gbL6enc')
  let mLd1 := (mLs.comp (PTM2.fst nat3Enc nat3Enc)).comp (PTM2.fst natEnc nat2Enc)
  let mLd2 := (mLs.comp (PTM2.snd nat3Enc nat3Enc)).comp (PTM2.fst natEnc nat2Enc)
  let m16M := ((PTM2.const (eGoldbachBoxInst (M₀ := M₀)) natEnc 16).pair mM').comp PTM2.natMul
  let mOne := PTM2.const (eGoldbachBoxInst (M₀ := M₀)) natEnc 1
  let mC1 := mM1.cond ((mLd1.pair m16M).comp ⟨tmQuadTupleCard, polyTM2_quadTupleCard⟩) mOne
  let mC2 := mM2.cond ((mLd2.pair m16M).comp ⟨tmQuadTupleCard, polyTM2_quadTupleCard⟩) mOne
  ((mC1.pair mC2).comp PTM2.natMul).weaken (fun _ => rfl)

attribute [irreducible] ptmGBBoxQuadCard

/-- Inner-loop machine computing `gbBoxAccInt a` for every dyadic box `a : GoldbachBoxInstance M₀`. -/
theorem gbBoxAccMachine_exists (hBTN : Model.BTNOracleTM2) (hL : Model.UnconditionalLinnik5) :
    ∃ (M₀ : ℕ), 1024 ≤ M₀ ∧
      ∃ (M_box : TM2Spec (eGoldbachBoxInst (M₀ := M₀)) intBitEnc gbBoxAccInt)
        (c_t : ℝ) (A_t d_t A_s d_s : ℕ),
        0 < c_t ∧ 1 ≤ A_t ∧ 1 ≤ A_s ∧
        ∀ a : GoldbachBoxInstance M₀,
          (M_box.timeOf a : ℝ) ≤ (A_t : ℝ) * ((2 * a.M' : ℕ) : ℝ) ^ d_t *
            (2 : ℝ) ^ (c_t * ((2 * a.M' : ℕ) : ℝ) / Real.sqrt (Real.log ((2 * a.M' : ℕ) : ℝ))) ∧
          M_box.spaceOf a ≤ A_s * (2 * a.M') ^ d_s := by
  obtain ⟨M₀, hM₀, M_term, c_t, A_t0, d_t0, A_s0, d_s0, hc, hAt0, hAs0, hTerm⟩ :=
    gbTermMachine_exists hBTN hL
  have hM16 : 16 ≤ M₀ := by omega
  let N : GoldbachBoxInstance M₀ → ℕ := gbQuadCard
  let toGQ : SumQuery (GoldbachBoxInstance M₀) N → GoldbachQuadQuery M₀ := fun p => ⟨p.val.1, p.val.2, p.property⟩
  let M_term' : TM2Spec (sumQueryEnc eGoldbachBoxInst N) intBitEnc (fun p => gbTermInt p.val.1 p.val.2) :=
    { tm := M_term.tm, inputAlphabet := M_term.inputAlphabet, outputAlphabet := M_term.outputAlphabet,
      timeOf := fun p => M_term.timeOf (toGQ p), spaceOf := fun p => M_term.spaceOf (toGQ p),
      runs := fun p => M_term.runs (toGQ p) }
  have hSize : ∀ a : GoldbachBoxInstance M₀, 2 ≤ 2 * a.M' := fun a => by have := le_trans hM₀ a.hM'; omega
  have hIn : ∀ a : GoldbachBoxInstance M₀, (eGoldbachBoxInst a).length ≤ 60 * (2 * a.M') ^ 1 := fun a => by
    have h := (eGoldbachBoxInst_len_bounds hM16 a).2; rw [pow_one]; omega
  have hN_le : ∀ a : GoldbachBoxInstance M₀, N a ≤ 4 * 10 ^ 36 * (2 * a.M') ^ 20 := fun a =>
    le_trans (gbQuadCard_le_poly hM16 a)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : a.M' ≤ 2 * a.M') 20))
  have hMN : PolySize (fun a : GoldbachBoxInstance M₀ => 2 * a.M') (ptmGBBoxQuadCard M₀).spec :=
    polySize_of_polyTM2 hSize (ptmGBBoxQuadCard M₀).poly hIn
  obtain ⟨M_sum, A_t', d_t', A_s', d_s', hAt', hAs', hSum⟩ :=
    subexp_sumLoop_tm2 (fun a : GoldbachBoxInstance M₀ => 2 * a.M') hSize hIn N
      (fun a => gbQuadCard_pos hM16 a) hN_le
      (ptmGBBoxQuadCard M₀).spec hMN (fun p => gbTermInt p.val.1 p.val.2) M_term'
      hc hAt0 hAs0 (fun p => hTerm (toGQ p))
  have heq : ∀ a : GoldbachBoxInstance M₀,
      (∑ i : Fin (N a), gbTermInt a i.val) = gbBoxAccInt a := fun a =>
    Fin.sum_univ_eq_sum_range (fun i => gbTermInt a i) (gbQuadCard a)
  exact ⟨M₀, hM₀, M_sum.weaken heq M_sum.timeOf M_sum.spaceOf (fun _ => le_rfl) (fun _ => le_rfl),
    c_t, A_t', d_t', A_s', d_s', hc, hAt', hAs', hSum⟩

/-! ## Section 2: `PTM2` Box-Index Builders & Single-Subset Outer Loop -/

/-- `PTM2` computing `p.val.1.M = bitLen p.val.1.N` from `encodeGoldbachEvalInput p`. -/
noncomputable def ptmGBM : PTM2 encodeGoldbachEvalInput natEnc (fun p => p.val.1.M) :=
  let mNN := PTM2.pullback (PTM2.fst nat2Enc nat2Enc)
    (fun p : GoldbachEvalInput => ((p.val.1.N, p.val.1.N₀), p.val.2)) _ (fun _ => rfl)
  let mN := mNN.comp (PTM2.fst natEnc natEnc)
  (mN.comp PTM2.natBitLen).weaken (fun p =>
    natEnc_length_eq_bitLen (n := p.val.1.N) (by have := p.val.1.hN; omega))

/-- `PTM2` computing `gbM' M₀ p = p.val.1.M + 1 + M₀` from `encodeGoldbachEvalInput p`. -/
noncomputable def ptmGBM' (M₀ : ℕ) : PTM2 encodeGoldbachEvalInput natEnc (gbM' M₀) :=
  (ptmGBM.comp (PTM2.addConst (1 + M₀))).weaken (fun p => by unfold gbM'; omega)

private noncomputable def ptmGBBoxCount (M₀ : ℕ) (mask₁ mask₂ : Bool) :
    PTM2 encodeGoldbachEvalInput natEnc (fun p => gbBoxCount mask₁ mask₂ (gbM' M₀ p)) :=
  let mM := ptmGBM' M₀
  let m1 := mM.comp (PTM2.subConst 1)
  let m2 := mM.comp (PTM2.subConst 2)
  let mSingle := (m1.pair ((m1.pair m2).comp PTM2.natMul)).comp PTM2.natMul
  let mOne := PTM2.const encodeGoldbachEvalInput natEnc 1
  let mC1 := (PTM2.const encodeGoldbachEvalInput boolBitEnc mask₁).cond mSingle mOne
  let mC2 := (PTM2.const encodeGoldbachEvalInput boolBitEnc mask₂).cond mSingle mOne
  ((mC1.pair mC2).comp PTM2.natMul).weaken (fun p => by
    unfold gbBoxCount gbBoxSingleCount; cases mask₁ <;> cases mask₂ <;> rfl)

private noncomputable def ptmGBBoxOfFlatIdxRaw (M₀ : ℕ) (mask₁ mask₂ : Bool) :
    PTM2 (pairBitEnc encodeGoldbachEvalInput natEnc) (pairBitEnc gbHdrEnc' boolListBitEnc)
      (fun q =>
        let p := q.1; let bIdx := q.2
        let M' := gbM' M₀ p
        let c₂ := if mask₂ then gbBoxSingleCount M' else 1
        let t₁ := if mask₁ then gbBoxTriplesOfIdx M' (bIdx / c₂) else (0, (0, 0))
        let t₂ := if mask₂ then gbBoxTriplesOfIdx M' (bIdx % c₂) else (0, (0, 0))
        (((((p.val.1.N, p.val.1.N₀), p.val.2), M'), ((mask₁, mask₂), (t₁, t₂))),
         List.replicate M' false)) :=
  let pe := pairBitEnc encodeGoldbachEvalInput natEnc
  let mP := PTM2.fst encodeGoldbachEvalInput natEnc
  let mIdx := PTM2.snd encodeGoldbachEvalInput natEnc
  let mNN := mP.comp (PTM2.pullback (PTM2.id gbNNenc')
    (fun p : GoldbachEvalInput => ((p.val.1.N, p.val.1.N₀), p.val.2)) _ (fun _ => rfl))
  let mN := (mNN.comp (PTM2.fst nat2Enc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let mM' := mP.comp (ptmGBM' M₀)
  let mS2 := mM'.comp (PTM2.subConst 2)
  let mM1 := mM'.comp (PTM2.subConst 1)
  let mS1 := (mM1.pair mS2).comp PTM2.natMul
  let mSingle := (mM1.pair mS1).comp PTM2.natMul
  let mC2 := (PTM2.const pe boolBitEnc mask₂).cond mSingle (PTM2.const pe natEnc 1)
  let mQ1 := (mIdx.pair mC2).comp PTM2.natDiv
  let mQ2 := (mIdx.pair mC2).comp PTM2.natMod
  let mkTri := fun {f : _ → ℕ} (mI : PTM2 pe natEnc f) =>
    let mLd := ((mI.pair mS1).comp PTM2.natDiv).comp (PTM2.addConst 1)
    let mRem := (mI.pair mS1).comp PTM2.natMod
    let mLm := ((mRem.pair mS2).comp PTM2.natDiv).comp (PTM2.addConst 1)
    let mLy := ((mRem.pair mS2).comp PTM2.natMod).comp (PTM2.addConst 2)
    mLd.pair (mLm.pair mLy)
  let mZero3 := PTM2.const pe nat3Enc (0, (0, 0))
  let mT1 := (PTM2.const pe boolBitEnc mask₁).cond (mkTri mQ1) mZero3
  let mT2 := (PTM2.const pe boolBitEnc mask₂).cond (mkTri mQ2) mZero3
  let mMasks := PTM2.const pe gbB2enc' (mask₁, mask₂)
  let mHdr := (mNN.pair mM').pair (mMasks.pair (mT1.pair mT2))
  let mZ1 := mN.comp ptmZerosOfNat
  let mZ2 := PTM2.const pe boolListBitEnc (List.replicate (1 + M₀) false)
  let mPad := (mZ1.pair mZ2).comp (PTM2.listAppend boolBitEnc false)
  (mHdr.pair mPad).weaken (fun q => by
    have hML : (natEnc q.1.val.1.N).length = q.1.val.1.M :=
      natEnc_length_eq_bitLen (by have := q.1.val.1.hN; omega)
    have hPad : List.replicate (natEnc q.1.val.1.N).length false ++ List.replicate (1 + M₀) false =
        List.replicate (gbM' M₀ q.1) false := by
      rw [hML, ← List.replicate_add]; unfold gbM'; congr 1; omega
    cases mask₁ <;> cases mask₂ <;> simp only [id_eq, hPad, gbBoxSingleCount, gbBoxTriplesOfIdx, ↓reduceIte, Bool.false_eq_true])

attribute [irreducible] ptmGBM ptmGBM' ptmGBBoxCount ptmGBBoxOfFlatIdxRaw

private lemma gbSubsetAccMachine_of_box {M₀ : ℕ} (hM₀ : 1024 ≤ M₀)
    (M_box : TM2Spec (eGoldbachBoxInst (M₀ := M₀)) intBitEnc gbBoxAccInt)
    {c_t : ℝ} {A_tb d_tb A_sb d_sb : ℕ} (hc : 0 < c_t)
    (hBox : ∀ a : GoldbachBoxInstance M₀,
      (M_box.timeOf a : ℝ) ≤ (A_tb : ℝ) * ((2 * a.M' : ℕ) : ℝ) ^ d_tb *
        (2 : ℝ) ^ (c_t * ((2 * a.M' : ℕ) : ℝ) / Real.sqrt (Real.log ((2 * a.M' : ℕ) : ℝ))) ∧
      M_box.spaceOf a ≤ A_sb * (2 * a.M') ^ d_sb)
    (mask₁ mask₂ : Bool) (hMask : mask₁ = true ∨ mask₂ = true) :
    ∃ (M_sub : TM2Spec encodeGoldbachEvalInput intBitEnc (gbSubsetAccInt M₀ (by omega) mask₁ mask₂ hMask))
      (A_t' d_t' A_s' d_s' : ℕ),
      1 ≤ A_t' ∧ 1 ≤ A_s' ∧
      ∀ p : GoldbachEvalInput,
        (M_sub.timeOf p : ℝ) ≤ (A_t' : ℝ) * ((2 * gbM' M₀ p : ℕ) : ℝ) ^ d_t' *
          (2 : ℝ) ^ (c_t * ((2 * gbM' M₀ p : ℕ) : ℝ) / Real.sqrt (Real.log ((2 * gbM' M₀ p : ℕ) : ℝ))) ∧
        M_sub.spaceOf p ≤ A_s' * (2 * gbM' M₀ p) ^ d_s' := by
  have hM16 : 16 ≤ M₀ := by omega
  let size : GoldbachEvalInput → ℕ := fun p => 2 * gbM' M₀ p
  have hSize1024 : ∀ p : GoldbachEvalInput, 1024 ≤ size p := fun p => by unfold size gbM'; omega
  have hSize2 : ∀ p : GoldbachEvalInput, 2 ≤ size p := fun p => by have := hSize1024 p; omega
  have hIn : ∀ p : GoldbachEvalInput, (encodeGoldbachEvalInput p).length ≤ 10 * (size p) ^ 1 := fun p => by
    have h1 := encodeGoldbachEvalInput_length_le p
    have h2 : p.val.1.M + 1024 ≤ gbM' M₀ p := by unfold gbM'; omega
    dsimp only [size]; rw [pow_one]; omega
  let N : GoldbachEvalInput → ℕ := fun p => gbBoxCount mask₁ mask₂ (gbM' M₀ p)
  have hN_pos : ∀ p : GoldbachEvalInput, 1 ≤ N p := fun p => gbBoxCount_pos (by unfold gbM'; omega) mask₁ mask₂
  have hN_le : ∀ p : GoldbachEvalInput, N p ≤ 1 * (size p) ^ 6 := fun p => by
    rw [one_mul]; exact le_trans (gbBoxCount_le (by unfold gbM'; omega) mask₁ mask₂)
      (Nat.pow_le_pow_left (by dsimp only [size]; omega) 6)
  have hMN : PolySize size (ptmGBBoxCount M₀ mask₁ mask₂).spec :=
    polySize_of_polyTM2 hSize2 (ptmGBBoxCount M₀ mask₁ mask₂).poly hIn
  let mkBox : SumQuery GoldbachEvalInput N → GoldbachBoxInstance M₀ := fun q =>
    gbBoxOfFlatIdx M₀ hM16 mask₁ mask₂ hMask q.val.1 ⟨q.val.2, q.property⟩
  let mMkBox : TM2Spec (sumQueryEnc encodeGoldbachEvalInput N) (eGoldbachBoxInst (M₀ := M₀)) mkBox :=
    { tm := (ptmGBBoxOfFlatIdxRaw M₀ mask₁ mask₂).spec.tm
      inputAlphabet := (ptmGBBoxOfFlatIdxRaw M₀ mask₁ mask₂).spec.inputAlphabet
      outputAlphabet := (ptmGBBoxOfFlatIdxRaw M₀ mask₁ mask₂).spec.outputAlphabet
      timeOf := fun q => (ptmGBBoxOfFlatIdxRaw M₀ mask₁ mask₂).spec.timeOf q.val
      spaceOf := fun q => (ptmGBBoxOfFlatIdxRaw M₀ mask₁ mask₂).spec.spaceOf q.val
      runs := fun q => (ptmGBBoxOfFlatIdxRaw M₀ mask₁ mask₂).spec.runs q.val }
  let M_outerTerm : TM2Spec (sumQueryEnc encodeGoldbachEvalInput N) intBitEnc (fun q => gbBoxAccInt (mkBox q)) :=
    TM2Spec.comp mMkBox M_box
  rcases (ptmGBBoxOfFlatIdxRaw M₀ mask₁ mask₂).poly with ⟨Cmk, dmk, hMkB⟩
  set D_os := max 1 (max dmk d_sb)
  set A_os := 20 * (Cmk * 40 ^ dmk + A_sb + 150)
  set D_ot := max D_os d_tb
  set A_ot := 20 * (A_tb + A_os + 10)
  have hOuterTerm : ∀ q : SumQuery GoldbachEvalInput N,
      (M_outerTerm.timeOf q : ℝ) ≤ (A_ot : ℝ) * (size q.val.1 : ℝ) ^ D_ot *
        (2 : ℝ) ^ (c_t * (size q.val.1 : ℝ) / Real.sqrt (Real.log (size q.val.1 : ℝ))) ∧
      M_outerTerm.spaceOf q ≤ A_os * (size q.val.1) ^ D_os := fun q => by
    have hs1024 := hSize1024 q.val.1
    have hs1 : 1 ≤ size q.val.1 := by omega
    have hM'_eq : 2 * (mkBox q).M' = size q.val.1 := rfl
    have hQIn : (sumQueryEnc encodeGoldbachEvalInput N q).length + 1 ≤ 40 * size q.val.1 := by
      have h1 := hIn q.val.1; rw [pow_one] at h1
      have h2 : (natEnc q.val.2).length ≤ 6 * gbM' M₀ q.val.1 + 1 :=
        natEnc_length_le_of_le_two_pow (le_of_lt (lt_of_lt_of_le q.property
          (gbBoxCount_le_two_pow (by unfold gbM'; omega) mask₁ mask₂)))
      have h1' : (encodeGoldbachEvalInput q.val.1).length ≤ 20 * gbM' M₀ q.val.1 := by
        dsimp only [size] at h1; omega
      have hM'ge : 1024 ≤ gbM' M₀ q.val.1 := by unfold gbM'; omega
      simp only [sumQueryEnc, pairBitEnc_length]; dsimp only [size]; omega
    have hMkPow : ((sumQueryEnc encodeGoldbachEvalInput N q).length + 1) ^ dmk ≤ 40 ^ dmk * (size q.val.1) ^ D_os := by
      calc _ ≤ (40 * size q.val.1) ^ dmk := Nat.pow_le_pow_left hQIn dmk
        _ = 40 ^ dmk * (size q.val.1) ^ dmk := mul_pow 40 _ dmk
        _ ≤ 40 ^ dmk * (size q.val.1) ^ D_os := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (by omega))
    have hMk_t : mMkBox.timeOf q ≤ Cmk * 40 ^ dmk * (size q.val.1) ^ D_os := by
      simpa only [mul_assoc] using le_trans (hMkB q.val).1 (Nat.mul_le_mul_left Cmk hMkPow)
    have hMk_s : mMkBox.spaceOf q ≤ Cmk * 40 ^ dmk * (size q.val.1) ^ D_os := by
      simpa only [mul_assoc] using le_trans (hMkB q.val).2 (Nat.mul_le_mul_left Cmk hMkPow)
    have hBox_q := hBox (mkBox q)
    rw [hM'_eq] at hBox_q
    have hBox_s : M_box.spaceOf (mkBox q) ≤ A_sb * (size q.val.1) ^ D_os :=
      le_trans hBox_q.2 (Nat.mul_le_mul_left A_sb (Nat.pow_le_pow_right hs1 (by omega)))
    have hBox_o : (intBitEnc (gbBoxAccInt (mkBox q))).length ≤ A_sb * (size q.val.1) ^ D_os :=
      le_trans (tm2Spec_output_length_le_spaceOf M_box (mkBox q)) hBox_s
    have hMid_l : (eGoldbachBoxInst (mkBox q)).length ≤ 60 * (size q.val.1) ^ D_os := by
      have h1 := (eGoldbachBoxInst_len_bounds hM16 (mkBox q)).2
      have h1' : (eGoldbachBoxInst (mkBox q)).length ≤ 60 * size q.val.1 := by omega
      exact le_trans h1' (Nat.mul_le_mul_left 60 (by simpa only [pow_one] using Nat.pow_le_pow_right hs1 (le_max_left 1 _)))
    have hIn_Ds : (sumQueryEnc encodeGoldbachEvalInput N q).length ≤ 40 * (size q.val.1) ^ D_os :=
      le_trans (by omega : (sumQueryEnc encodeGoldbachEvalInput N q).length ≤ 40 * size q.val.1)
        (Nat.mul_le_mul_left 40 (by simpa only [pow_one] using Nat.pow_le_pow_right hs1 (le_max_left 1 _)))
    have h1Dos : 1 ≤ (size q.val.1) ^ D_os := one_le_pow₀ hs1
    have hAos_exp : A_os * (size q.val.1) ^ D_os = 20 * (Cmk * 40 ^ dmk * (size q.val.1) ^ D_os) +
        20 * (A_sb * (size q.val.1) ^ D_os) + 3000 * (size q.val.1) ^ D_os := by dsimp only [A_os]; ring
    have hSp : M_outerTerm.spaceOf q ≤ A_os * (size q.val.1) ^ D_os := by
      have h := tm2Spec_comp_spaceOf_le mMkBox M_box q; dsimp only [M_outerTerm]; omega
    have hTmNat : M_outerTerm.timeOf q ≤ 2 * M_box.timeOf (mkBox q) + A_os * (size q.val.1) ^ D_os := by
      dsimp only [M_outerTerm]; rw [tm2Spec_comp_timeOf]; omega
    have hTmR : (M_outerTerm.timeOf q : ℝ) ≤ (A_ot : ℝ) * (size q.val.1 : ℝ) ^ D_ot *
        (2 : ℝ) ^ (c_t * (size q.val.1 : ℝ) / Real.sqrt (Real.log (size q.val.1 : ℝ))) := by
      have hExpGe1 := one_le_two_rpow_subexp hc (hSize2 q.val.1)
      have hSr1 : (1 : ℝ) ≤ (size q.val.1 : ℝ) := by exact_mod_cast hs1
      have h1 : (M_outerTerm.timeOf q : ℝ) ≤ 2 * (M_box.timeOf (mkBox q) : ℝ) + (A_os : ℝ) * (size q.val.1 : ℝ) ^ D_os := by
        exact_mod_cast hTmNat
      have hB1 : (M_box.timeOf (mkBox q) : ℝ) ≤ (A_tb : ℝ) * (size q.val.1 : ℝ) ^ D_ot *
          (2 : ℝ) ^ (c_t * (size q.val.1 : ℝ) / Real.sqrt (Real.log (size q.val.1 : ℝ))) :=
        le_trans hBox_q.1 (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hSr1 (le_max_right D_os d_tb)) (by positivity)) (by positivity))
      have hB2 : (A_os : ℝ) * (size q.val.1 : ℝ) ^ D_os ≤ (A_os : ℝ) * (size q.val.1 : ℝ) ^ D_ot *
          (2 : ℝ) ^ (c_t * (size q.val.1 : ℝ) / Real.sqrt (Real.log (size q.val.1 : ℝ))) := by
        have hle := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hSr1 (le_max_left D_os d_tb)) (by positivity : (0 : ℝ) ≤ (A_os : ℝ))
        have hnn : (0 : ℝ) ≤ (A_os : ℝ) * (size q.val.1 : ℝ) ^ D_ot := by positivity
        nlinarith only [hle, hExpGe1, hnn]
      have hAot_ge : 2 * (A_tb : ℝ) + (A_os : ℝ) ≤ (A_ot : ℝ) := by dsimp only [A_ot]; push_cast; linarith
      have hfac_nn : (0 : ℝ) ≤ (size q.val.1 : ℝ) ^ D_ot * (2 : ℝ) ^ (c_t * (size q.val.1 : ℝ) / Real.sqrt (Real.log (size q.val.1 : ℝ))) := by positivity
      nlinarith only [h1, hB1, hB2, hAot_ge, hfac_nn]
    exact ⟨hTmR, hSp⟩
  exact subexp_sumLoop_tm2 size hSize2 hIn N hN_pos hN_le (ptmGBBoxCount M₀ mask₁ mask₂).spec hMN
    (fun q => gbBoxAccInt (mkBox q)) M_outerTerm hc
    (by dsimp only [A_ot]; omega) (by dsimp only [A_os]; omega) hOuterTerm

/-! ## Section 3: Fixed 3-Subset Assembly (`gbTotalAccMachine_exists`) -/

private lemma add_two_subexp_int {M₀ : ℕ} (hM₀ : 1024 ≤ M₀)
    {f g : GoldbachEvalInput → ℤ}
    (Mf : TM2Spec encodeGoldbachEvalInput intBitEnc f)
    (Mg : TM2Spec encodeGoldbachEvalInput intBitEnc g)
    {c_t : ℝ} {Af df Asf dsf Ag dg Asg dsg : ℕ} (hc : 0 < c_t)
    (hf : ∀ p : GoldbachEvalInput,
      (Mf.timeOf p : ℝ) ≤ (Af : ℝ) * ((2 * gbM' M₀ p : ℕ) : ℝ) ^ df *
        (2 : ℝ) ^ (c_t * ((2 * gbM' M₀ p : ℕ) : ℝ) / Real.sqrt (Real.log ((2 * gbM' M₀ p : ℕ) : ℝ))) ∧
      Mf.spaceOf p ≤ Asf * (2 * gbM' M₀ p) ^ dsf)
    (hg : ∀ p : GoldbachEvalInput,
      (Mg.timeOf p : ℝ) ≤ (Ag : ℝ) * ((2 * gbM' M₀ p : ℕ) : ℝ) ^ dg *
        (2 : ℝ) ^ (c_t * ((2 * gbM' M₀ p : ℕ) : ℝ) / Real.sqrt (Real.log ((2 * gbM' M₀ p : ℕ) : ℝ))) ∧
      Mg.spaceOf p ≤ Asg * (2 * gbM' M₀ p) ^ dsg) :
    ∃ (M_add : TM2Spec encodeGoldbachEvalInput intBitEnc (fun p => f p + g p))
      (At dt As ds : ℕ),
      ∀ p : GoldbachEvalInput,
        (M_add.timeOf p : ℝ) ≤ (At : ℝ) * ((2 * gbM' M₀ p : ℕ) : ℝ) ^ dt *
          (2 : ℝ) ^ (c_t * ((2 * gbM' M₀ p : ℕ) : ℝ) / Real.sqrt (Real.log ((2 * gbM' M₀ p : ℕ) : ℝ))) ∧
        M_add.spaceOf p ≤ As * (2 * gbM' M₀ p) ^ ds := by
  let M_pair := TM2Spec.pair Mf Mg
  let M_add := TM2Spec.comp M_pair PTM2.intAdd.spec
  rcases PTM2.intAdd.poly with ⟨Ca, da, hAddB⟩
  set Ds0 := max 1 (max dsf dsg)
  set Bs := 4 * (Asf + Asg) + 10
  set Ds := max Ds0 (Ds0 * da)
  set As := 20 * (10 + Asf + Asg + Ca * Bs ^ da + 10)
  set Dt := max Ds (max df dg)
  set At := 20 * (Af + Ag + As + 10)
  refine ⟨M_add, At, Dt, As, Ds, fun p => ?_⟩
  set s := 2 * gbM' M₀ p
  have hs1024 : 1024 ≤ s := by dsimp only [s]; unfold gbM'; omega
  have hs1 : 1 ≤ s := by omega
  have h1Ds : 1 ≤ s ^ Ds := one_le_pow₀ hs1
  have h1Ds0 : 1 ≤ s ^ Ds0 := one_le_pow₀ hs1
  have hInL : (encodeGoldbachEvalInput p).length ≤ 10 * s := by
    have h1 := encodeGoldbachEvalInput_length_le p
    have h2 : p.val.1.M ≤ gbM' M₀ p := by unfold gbM'; omega
    dsimp only [s]; omega
  have hfs0 : Mf.spaceOf p ≤ Asf * s ^ Ds0 :=
    le_trans (hf p).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_trans (le_max_left _ _) (le_max_right _ _))))
  have hgs0 : Mg.spaceOf p ≤ Asg * s ^ Ds0 :=
    le_trans (hg p).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hfo0 : (intBitEnc (f p)).length ≤ Asf * s ^ Ds0 := le_trans (tm2Spec_output_length_le_spaceOf Mf p) hfs0
  have hgo0 : (intBitEnc (g p)).length ≤ Asg * s ^ Ds0 := le_trans (tm2Spec_output_length_le_spaceOf Mg p) hgs0
  have hPLen : (pairBitEnc intBitEnc intBitEnc (f p, g p)).length + 1 ≤ Bs * s ^ Ds0 := by
    rw [pairBitEnc_length]; dsimp only
    have hBs : Bs * s ^ Ds0 = 4 * (Asf * s ^ Ds0) + 4 * (Asg * s ^ Ds0) + 10 * s ^ Ds0 := by dsimp only [Bs]; ring
    omega
  have hPowA : ((pairBitEnc intBitEnc intBitEnc (f p, g p)).length + 1) ^ da ≤ Bs ^ da * s ^ Ds := by
    calc _ ≤ (Bs * s ^ Ds0) ^ da := Nat.pow_le_pow_left hPLen da
      _ = Bs ^ da * s ^ (Ds0 * da) := by rw [mul_pow, ← pow_mul]
      _ ≤ Bs ^ da * s ^ Ds := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_max_right _ _))
  have hAt_a : PTM2.intAdd.spec.timeOf (f p, g p) ≤ Ca * Bs ^ da * s ^ Ds := by
    simpa only [mul_assoc] using le_trans (hAddB (f p, g p)).1 (Nat.mul_le_mul_left Ca hPowA)
  have hAs_a : PTM2.intAdd.spec.spaceOf (f p, g p) ≤ Ca * Bs ^ da * s ^ Ds := by
    simpa only [mul_assoc] using le_trans (hAddB (f p, g p)).2 (Nat.mul_le_mul_left Ca hPowA)
  have hAo : (intBitEnc (f p + g p)).length ≤ Ca * Bs ^ da * s ^ Ds :=
    le_trans (tm2Spec_output_length_le_spaceOf PTM2.intAdd.spec (f p, g p)) hAs_a
  have hDs0_Ds : s ^ Ds0 ≤ s ^ Ds := Nat.pow_le_pow_right hs1 (le_max_left _ _)
  have hInDs : (encodeGoldbachEvalInput p).length ≤ 10 * s ^ Ds :=
    le_trans hInL (Nat.mul_le_mul_left _ (by simpa only [pow_one] using Nat.pow_le_pow_right hs1 (le_trans (le_max_left 1 _) (le_max_left _ _))))
  have hfs : Mf.spaceOf p ≤ Asf * s ^ Ds := le_trans hfs0 (Nat.mul_le_mul_left _ hDs0_Ds)
  have hgs : Mg.spaceOf p ≤ Asg * s ^ Ds := le_trans hgs0 (Nat.mul_le_mul_left _ hDs0_Ds)
  have hfo : (intBitEnc (f p)).length ≤ Asf * s ^ Ds := le_trans hfo0 (Nat.mul_le_mul_left _ hDs0_Ds)
  have hgo : (intBitEnc (g p)).length ≤ Asg * s ^ Ds := le_trans hgo0 (Nat.mul_le_mul_left _ hDs0_Ds)
  have hPo : (pairBitEnc intBitEnc intBitEnc (f p, g p)).length ≤ 2 * (Asf * s ^ Ds) + Asg * s ^ Ds + 2 := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hPair_s := tm2Spec_pair_spaceOf_le Mf Mg p
  have hAdd_s := tm2Spec_comp_spaceOf_le M_pair PTM2.intAdd.spec p
  have hAs_exp : As * s ^ Ds = 20 * (10 * s ^ Ds) + 20 * (Asf * s ^ Ds) + 20 * (Asg * s ^ Ds) +
      20 * (Ca * Bs ^ da * s ^ Ds) + 200 * s ^ Ds := by dsimp only [As]; ring
  have hSp : M_add.spaceOf p ≤ As * s ^ Ds := by
    dsimp only [M_add, M_pair] at hAdd_s hPair_s ⊢; omega
  have hPair_t := tm2Spec_pair_timeOf Mf Mg p
  have hAdd_t := tm2Spec_comp_timeOf M_pair PTM2.intAdd.spec p
  have hTmSplit : M_add.timeOf p ≤ 4 * Mf.timeOf p + 4 * Mg.timeOf p + As * s ^ Ds := by
    dsimp only [M_add, M_pair] at hAdd_t hPair_t ⊢; rw [hAdd_t, hPair_t]; omega
  have hTmR : (M_add.timeOf p : ℝ) ≤ (At : ℝ) * (s : ℝ) ^ Dt *
      (2 : ℝ) ^ (c_t * (s : ℝ) / Real.sqrt (Real.log (s : ℝ))) := by
    have hExpGe1 := one_le_two_rpow_subexp hc (by omega : 2 ≤ s)
    have hsr1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
    have hf_r : (Mf.timeOf p : ℝ) ≤ (Af : ℝ) * (s : ℝ) ^ Dt *
        (2 : ℝ) ^ (c_t * (s : ℝ) / Real.sqrt (Real.log (s : ℝ))) :=
      le_trans (hf p).1 (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hsr1 (le_trans (le_max_left _ _) (le_max_right _ _))) (by positivity)) (by positivity))
    have hg_r : (Mg.timeOf p : ℝ) ≤ (Ag : ℝ) * (s : ℝ) ^ Dt *
        (2 : ℝ) ^ (c_t * (s : ℝ) / Real.sqrt (Real.log (s : ℝ))) :=
      le_trans (hg p).1 (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hsr1 (le_trans (le_max_right _ _) (le_max_right _ _))) (by positivity)) (by positivity))
    have hPoly_r : (As : ℝ) * (s : ℝ) ^ Ds ≤ (As : ℝ) * (s : ℝ) ^ Dt *
        (2 : ℝ) ^ (c_t * (s : ℝ) / Real.sqrt (Real.log (s : ℝ))) := by
      have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hsr1 (le_max_left Ds (max df dg))) (by positivity : (0 : ℝ) ≤ (As : ℝ))
      have hnn : (0 : ℝ) ≤ (As : ℝ) * (s : ℝ) ^ Dt := by positivity
      nlinarith only [h1, hExpGe1, hnn]
    have hSplitR : (M_add.timeOf p : ℝ) ≤ 4 * (Mf.timeOf p : ℝ) + 4 * (Mg.timeOf p : ℝ) + (As : ℝ) * (s : ℝ) ^ Ds := by
      exact_mod_cast hTmSplit
    have hAt_ge : 4 * (Af : ℝ) + 4 * (Ag : ℝ) + (As : ℝ) ≤ (At : ℝ) := by dsimp only [At]; push_cast; linarith
    have hfac_nn : (0 : ℝ) ≤ (s : ℝ) ^ Dt * (2 : ℝ) ^ (c_t * (s : ℝ) / Real.sqrt (Real.log (s : ℝ))) := by positivity
    nlinarith only [hSplitR, hf_r, hg_r, hPoly_r, hAt_ge, hfac_nn]
  exact ⟨hTmR, hSp⟩

/-- **Goldbach `r = 2` Total Non-Empty Subset Accumulator Machine**:
Computes `gbTotalAccInt M₀ _ p` (the sum over the 3 non-empty subsets `(true, false)`, `(false, true)`,
`(true, true)` on the common denominator `2^(gbShiftE (gbM' M₀ p))`) in subexponential time
`2^(C_t * x.M / √(log x.M))` and polynomial space `C_s * x.M ^ d_s`. -/
theorem gbTotalAccMachine_exists (hBTN : Model.BTNOracleTM2) (hL : Model.UnconditionalLinnik5) :
    ∃ (M₀ : ℕ) (hM₀ : 1024 ≤ M₀)
      (M_tot : TM2Spec encodeGoldbachEvalInput intBitEnc (gbTotalAccInt M₀ (by omega)))
      (C_t : ℝ) (C_s d_s : ℕ),
      0 < C_t ∧
      ∀ p : GoldbachEvalInput,
        (M_tot.timeOf p : ℝ) ≤ (2 : ℝ) ^ (C_t * (p.val.1.M : ℝ) / Real.sqrt (Real.log (p.val.1.M : ℝ))) ∧
        M_tot.spaceOf p ≤ C_s * p.val.1.M ^ d_s := by
  obtain ⟨M₀, hM₀, M_box, c_t, A_tb, d_tb, A_sb, d_sb, hc, _, _, hBox⟩ :=
    gbBoxAccMachine_exists hBTN hL
  obtain ⟨M10, At10, dt10, As10, ds10, _, _, h10⟩ :=
    gbSubsetAccMachine_of_box hM₀ M_box hc hBox true false (Or.inl rfl)
  obtain ⟨M01, At01, dt01, As01, ds01, _, _, h01⟩ :=
    gbSubsetAccMachine_of_box hM₀ M_box hc hBox false true (Or.inr rfl)
  obtain ⟨M11, At11, dt11, As11, ds11, _, _, h11⟩ :=
    gbSubsetAccMachine_of_box hM₀ M_box hc hBox true true (Or.inl rfl)
  obtain ⟨M1001, At12, dt12, As12, ds12, h12⟩ := add_two_subexp_int hM₀ M10 M01 hc h10 h01
  obtain ⟨M_tot_raw, At, dt, As, ds, hTot⟩ := add_two_subexp_int hM₀ M1001 M11 hc h12 h11
  let M_tot : TM2Spec encodeGoldbachEvalInput intBitEnc (gbTotalAccInt M₀ (by omega)) :=
    M_tot_raw.weaken (fun _ => rfl) M_tot_raw.timeOf M_tot_raw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)
  obtain ⟨C_t, hCt_pos, hAbs⟩ := subexp_time_absorb At dt c_t hc 2 (2 * (M₀ + 1))
  refine ⟨M₀, hM₀, M_tot, C_t, As * (2 * M₀ + 4) ^ ds, ds, hCt_pos, fun p => ?_⟩
  have hM3 : 3 ≤ p.val.1.M := goldbachPrefixInput_M_ge_3 p.val.1
  have hS2 : 2 ≤ 2 * gbM' M₀ p := by unfold gbM'; omega
  have hSle : 2 * gbM' M₀ p ≤ 2 * p.val.1.M + 2 * (M₀ + 1) := by unfold gbM'; omega
  have hSmul : 2 * gbM' M₀ p ≤ (2 * M₀ + 4) * p.val.1.M := by nlinarith only [hSle, hM3]
  have hT := hTot p
  refine ⟨le_trans hT.1 (hAbs p.val.1.M (2 * gbM' M₀ p) (by omega) hS2 hSle), ?_⟩
  calc M_tot.spaceOf p ≤ As * (2 * gbM' M₀ p) ^ ds := hT.2
    _ ≤ As * ((2 * M₀ + 4) * p.val.1.M) ^ ds := Nat.mul_le_mul_left As (Nat.pow_le_pow_left hSmul ds)
    _ = As * (2 * M₀ + 4) ^ ds * p.val.1.M ^ ds := by rw [mul_pow, mul_assoc]

end PrimeDirichletTM2.TM2.AffineCounting
