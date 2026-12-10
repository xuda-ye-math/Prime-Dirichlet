import PrimeDirichletTM2.BTNEngine.GateEvalPrimitives

/-!
# Master Universal Gate Evaluator on `FinTM2` (`tmEvalGateRaw`)

Part 2 of the universal `FinTM2` gate evaluator (`BTNEngine`):
- `tmEvalRawMatrixBlockStep` (tag 10, Lemma 6 CRT `2 × 2` matrix-block product mod `q`,
  unconditionally polynomial in input bit-length for all `q : ℕ`),
- `evalRawGate` and `evalRawGate_eq` (exact equality with `(evalGate P kind y).val` for every
  `GateKind` constructor `0..11`),
- `tmEvalGateRaw` (`attribute [irreducible]`) with `polyTM2_evalGateRaw`.
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines
open PrimeDirichletTM2.BTNMath

namespace PrimeDirichletTM2.TM2.BTNEngine

/-! ## Section 1: `matrixBlockStep` Evaluator (Tag 10) -/

private abbrev Mat2 := (ℕ × ℕ) × (ℕ × ℕ)
private abbrev mat2Enc : Mat2 → List Bool := pairBitEnc nat2Enc nat2Enc
private abbrev mat2ListEnc : List Mat2 → List Bool := listBitEnc mat2Enc
private def dummyMat2 : Mat2 := ((0, 0), (0, 0))

private def mat2MulModPair (q : ℕ) (A B : Mat2) : Mat2 :=
  (((A.1.1 * B.1.1 + A.1.2 * B.2.1) % q, (A.1.1 * B.1.2 + A.1.2 * B.2.2) % q),
   ((A.2.1 * B.1.1 + A.2.2 * B.2.1) % q, (A.2.1 * B.1.2 + A.2.2 * B.2.2) % q))

private def maxMatBits (A : Mat2) : ℕ :=
  max (max (natEnc A.1.1).length (natEnc A.1.2).length)
      (max (natEnc A.2.1).length (natEnc A.2.2).length)

private lemma maxMatBits_mul_le (q : ℕ) (A B : Mat2) :
    maxMatBits (mat2MulModPair q A B) ≤ maxMatBits A + maxMatBits B + 1 := by
  have entry : ∀ a1 a2 b1 b2,
      (natEnc ((a1 * b1 + a2 * b2) % q)).length ≤
        max (natEnc a1).length (natEnc a2).length + max (natEnc b1).length (natEnc b2).length + 1 := by
    intro a1 a2 b1 b2
    have hm := natEnc_length_mod_le (a1 * b1 + a2 * b2) q
    have ha := natEnc_length_add_le (a1 * b1) (a2 * b2)
    have h1 := natEnc_length_mul_le a1 b1
    have h2 := natEnc_length_mul_le a2 b2
    have hle1 : (natEnc a1).length ≤ max (natEnc a1).length (natEnc a2).length := le_max_left _ _
    have hle2 : (natEnc a2).length ≤ max (natEnc a1).length (natEnc a2).length := le_max_right _ _
    have hle3 : (natEnc b1).length ≤ max (natEnc b1).length (natEnc b2).length := le_max_left _ _
    have hle4 : (natEnc b2).length ≤ max (natEnc b1).length (natEnc b2).length := le_max_right _ _
    have hmax : max (natEnc (a1 * b1)).length (natEnc (a2 * b2)).length ≤
        max (natEnc a1).length (natEnc a2).length + max (natEnc b1).length (natEnc b2).length :=
      max_le (by omega) (by omega)
    omega
  unfold maxMatBits mat2MulModPair
  have hA1 : max (natEnc A.1.1).length (natEnc A.1.2).length ≤ maxMatBits A := le_max_left _ _
  have hA2 : max (natEnc A.2.1).length (natEnc A.2.2).length ≤ maxMatBits A := le_max_right _ _
  have hB1 : max (natEnc B.1.1).length (natEnc B.2.1).length ≤ maxMatBits B :=
    max_le (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hB2 : max (natEnc B.1.2).length (natEnc B.2.2).length ≤ maxMatBits B :=
    max_le (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) (le_max_right _ _))
  have e1 := entry A.1.1 A.1.2 B.1.1 B.2.1
  have e2 := entry A.1.1 A.1.2 B.1.2 B.2.2
  have e3 := entry A.2.1 A.2.2 B.1.1 B.2.1
  have e4 := entry A.2.1 A.2.2 B.1.2 B.2.2
  dsimp only
  exact max_le (max_le (by omega) (by omega)) (max_le (by omega) (by omega))

private lemma mat2Enc_len_ge_maxMatBits (A : Mat2) :
    maxMatBits A + 8 ≤ (mat2Enc A).length := by
  have hlen : (mat2Enc A).length =
      4 * (natEnc A.1.1).length + 2 * (natEnc A.1.2).length +
      2 * (natEnc A.2.1).length + (natEnc A.2.2).length + 8 := by
    simp only [mat2Enc, nat2Enc, pairBitEnc_length]; omega
  rw [hlen]; unfold maxMatBits
  have : max (max (natEnc A.1.1).length (natEnc A.1.2).length)
      (max (natEnc A.2.1).length (natEnc A.2.2).length) ≤
      4 * (natEnc A.1.1).length + 2 * (natEnc A.1.2).length +
      2 * (natEnc A.2.1).length + (natEnc A.2.2).length :=
    max_le (max_le (by omega) (by omega)) (max_le (by omega) (by omega))
  omega

private lemma mat2Enc_len_le_maxMatBits (A : Mat2) :
    (mat2Enc A).length ≤ 9 * maxMatBits A + 10 := by
  have h1 : (natEnc A.1.1).length ≤ maxMatBits A := le_trans (le_max_left _ _) (le_max_left _ _)
  have h2 : (natEnc A.1.2).length ≤ maxMatBits A := le_trans (le_max_right _ _) (le_max_left _ _)
  have h3 : (natEnc A.2.1).length ≤ maxMatBits A := le_trans (le_max_left _ _) (le_max_right _ _)
  have h4 : (natEnc A.2.2).length ≤ maxMatBits A := le_trans (le_max_right _ _) (le_max_right _ _)
  simp only [mat2Enc, nat2Enc, pairBitEnc_length]; omega

private def extractMatsRev (q : ℕ) : List ℕ → List Bool → List Mat2 → List Mat2
  | _, [], acc => acc
  | [], _ :: _, acc => acc
  | _ :: u00 :: u01 :: u10 :: u11 :: v00 :: v01 :: v10 :: v11 :: rest, b :: bs, acc =>
    let A : Mat2 := if !b then ((u00 % q, u01 % q), (u10 % q, u11 % q))
                    else ((v00 % q, v01 % q), (v10 % q, v11 % q))
    extractMatsRev q rest bs (A :: acc)
  | _ :: _, _ :: _, acc => acc

private def foldMat2 (q : ℕ) (acc : Mat2) : List Mat2 → Mat2
  | [] => acc
  | A :: rest => foldMat2 q (mat2MulModPair q acc A) rest

private lemma foldMat2_append (q : ℕ) (acc : Mat2) (l1 l2 : List Mat2) :
    foldMat2 q acc (l1 ++ l2) = foldMat2 q (foldMat2 q acc l1) l2 := by
  induction l1 generalizing acc with
  | nil => rfl
  | cons A rest ih => exact ih (mat2MulModPair q acc A)

private lemma extractMatsRev_steps (q : ℕ) (steps : List MatrixChainStepSpec) (bits : List Bool) :
    let m := foldMat2 q ((1 % q, 0), (0, 1 % q)) (extractMatsRev q (steps.flatMap matrixStepToNats) bits [])
    let r := matrixBlockProdMod q steps bits
    m = ((r.1, r.2.1), (r.2.2.1, r.2.2.2)) := by
  have hgen : ∀ (steps : List MatrixChainStepSpec) (bits : List Bool) (acc : List Mat2),
      extractMatsRev q (steps.flatMap matrixStepToNats) bits acc =
        extractMatsRev q (steps.flatMap matrixStepToNats) bits [] ++ acc := by
    intro steps; induction steps with
    | nil => intro bits acc; cases bits <;> simp [extractMatsRev]
    | cons st rest ih =>
      intro bits acc; cases bits with
      | nil => simp [extractMatsRev]
      | cons b bs =>
        simp only [List.flatMap_cons, matrixStepToNats, List.cons_append, List.nil_append, extractMatsRev]
        rw [ih bs _, ih bs [_], List.append_assoc, List.singleton_append]
  induction steps generalizing bits with
  | nil => cases bits <;> simp [extractMatsRev, foldMat2, matrixBlockProdMod]
  | cons st rest ih =>
    cases bits with
    | nil => simp [extractMatsRev, foldMat2, matrixBlockProdMod]
    | cons b bs =>
      dsimp only
      simp only [List.flatMap_cons, matrixStepToNats, List.cons_append, List.nil_append, extractMatsRev]
      rw [hgen rest bs [_], foldMat2_append]
      have hih := ih bs; dsimp only at hih; rw [hih]
      simp only [foldMat2, matrixBlockProdMod, mat2MulModPair, mat2MulMod]
      cases b <;> rfl

private abbrev extSt := ℕ × ((List ℕ × List Bool) × List Mat2)
private abbrev extStEnc : extSt → List Bool :=
  pairBitEnc natEnc (pairBitEnc (pairBitEnc natListBitEnc boolListBitEnc) mat2ListEnc)

private noncomputable def ptmExtractMatsStep :
    PTM2 extStEnc (sumBitEnc extStEnc mat2ListEnc)
      (fun s =>
        let q := s.1; let flat := s.2.1.1; let bs := s.2.1.2; let acc := s.2.2
        if bs.isEmpty || decide (flat.length < 9) then .inr acc
        else
          let t1 := flat.tail; let u00 := t1.headD 0
          let t2 := t1.tail; let u01 := t2.headD 0
          let t3 := t2.tail; let u10 := t3.headD 0
          let t4 := t3.tail; let u11 := t4.headD 0
          let t5 := t4.tail; let v00 := t5.headD 0
          let t6 := t5.tail; let v01 := t6.headD 0
          let t7 := t6.tail; let v10 := t7.headD 0
          let t8 := t7.tail; let v11 := t8.headD 0
          let rest := t8.tail
          let b := bs.headD false
          let A : Mat2 := if !b then ((u00 % q, u01 % q), (u10 % q, u11 % q))
                          else ((v00 % q, v01 % q), (v10 % q, v11 % q))
          .inl (q, ((rest, bs.tail), A :: acc))) :=
  let pe21 := pairBitEnc natListBitEnc boolListBitEnc; let pe2 := pairBitEnc pe21 mat2ListEnc
  let mQ := PTM2.fst natEnc pe2; let m2 := PTM2.snd natEnc pe2
  let m21 := m2.comp (PTM2.fst pe21 mat2ListEnc); let mAcc := m2.comp (PTM2.snd pe21 mat2ListEnc)
  let mF := m21.comp (PTM2.fst natListBitEnc boolListBitEnc); let mBs := m21.comp (PTM2.snd natListBitEnc boolListBitEnc)
  let mDone := ((mBs.comp (PTM2.listIsNil boolBitEnc)).pair
    (((mF.comp (PTM2.listLength natEnc 0)).pair (PTM2.const _ natEnc 9)).comp PTM2.natLt)).comp PTM2.boolOr
  let t1 := mF.comp (PTM2.listTail natEnc 0); let u00 := t1.comp (PTM2.listHeadD natEnc 0)
  let t2 := t1.comp (PTM2.listTail natEnc 0); let u01 := t2.comp (PTM2.listHeadD natEnc 0)
  let t3 := t2.comp (PTM2.listTail natEnc 0); let u10 := t3.comp (PTM2.listHeadD natEnc 0)
  let t4 := t3.comp (PTM2.listTail natEnc 0); let u11 := t4.comp (PTM2.listHeadD natEnc 0)
  let t5 := t4.comp (PTM2.listTail natEnc 0); let v00 := t5.comp (PTM2.listHeadD natEnc 0)
  let t6 := t5.comp (PTM2.listTail natEnc 0); let v01 := t6.comp (PTM2.listHeadD natEnc 0)
  let t7 := t6.comp (PTM2.listTail natEnc 0); let v10 := t7.comp (PTM2.listHeadD natEnc 0)
  let t8 := t7.comp (PTM2.listTail natEnc 0); let v11 := t8.comp (PTM2.listHeadD natEnc 0)
  let mRest := t8.comp (PTM2.listTail natEnc 0)
  let mU := (((u00.pair mQ).comp PTM2.natMod).pair ((u01.pair mQ).comp PTM2.natMod)).pair
    (((u10.pair mQ).comp PTM2.natMod).pair ((u11.pair mQ).comp PTM2.natMod))
  let mV := (((v00.pair mQ).comp PTM2.natMod).pair ((v01.pair mQ).comp PTM2.natMod)).pair
    (((v10.pair mQ).comp PTM2.natMod).pair ((v11.pair mQ).comp PTM2.natMod))
  let mA := ((mBs.comp (PTM2.listHeadD boolBitEnc false)).comp PTM2.boolNot).cond mU mV
  (mDone.cond (mAcc.comp (PTM2.inr extStEnc mat2ListEnc))
    ((mQ.pair ((mRest.pair (mBs.comp (PTM2.listTail boolBitEnc false))).pair
      ((mA.pair mAcc).comp (PTM2.listCons mat2Enc)))).comp (PTM2.inl extStEnc mat2ListEnc))).weaken (fun _ => rfl)

private noncomputable def tmExtractMatsStep := ptmExtractMatsStep.spec
private lemma polyTM2_extractMatsStep : PolyTM2 tmExtractMatsStep := ptmExtractMatsStep.poly
attribute [irreducible] tmExtractMatsStep

private noncomputable def ptmExtractMatsRev :
    PTM2 (pairBitEnc natEnc (pairBitEnc natListBitEnc boolListBitEnc)) mat2ListEnc
      (fun p => extractMatsRev p.1 p.2.1 p.2.2 []) := by
  let lp := PTM2.loop (fun s : extSt => extractMatsRev s.1 s.2.1.1 s.2.1.2 s.2.2)
    ⟨tmExtractMatsStep, polyTM2_extractMatsStep⟩
    (fun s0 q => q.1 = s0.1 ∧
      extractMatsRev q.1 q.2.1.1 q.2.1.2 q.2.2 = extractMatsRev s0.1 s0.2.1.1 s0.2.1.2 s0.2.2 ∧
      (boolListBitEnc q.2.1.2).length ≤ (boolListBitEnc s0.2.1.2).length ∧
      (natListBitEnc q.2.1.1).length ≤ (natListBitEnc s0.2.1.1).length ∧
      (mat2ListEnc q.2.2).length + 4 * (natListBitEnc q.2.1.1).length ≤
        (mat2ListEnc s0.2.2).length + 4 * (natListBitEnc s0.2.1.1).length)
    (fun _ q => q.2.1.2.length) (fun _ => ⟨rfl, rfl, le_rfl, le_rfl, le_rfl⟩)
    (fun s0 q ⟨h1, hinv, hbl, hfl, hml⟩ => by
      cases hbs : q.2.1.2 with
      | nil => simp; simpa [hbs, extractMatsRev] using hinv
      | cons b bs =>
        cases hflat : q.2.1.1 with
        | nil => simp; simpa [hflat, hbs, extractMatsRev] using hinv
        | cons x0 l1 => cases l1 with
        | nil => simp; simpa [hflat, hbs, extractMatsRev] using hinv
        | cons u00 l2 => cases l2 with
        | nil => simp; simpa [hflat, hbs, extractMatsRev] using hinv
        | cons u01 l3 => cases l3 with
        | nil => simp; simpa [hflat, hbs, extractMatsRev] using hinv
        | cons u10 l4 => cases l4 with
        | nil => simp; simpa [hflat, hbs, extractMatsRev] using hinv
        | cons u11 l5 => cases l5 with
        | nil => simp; simpa [hflat, hbs, extractMatsRev] using hinv
        | cons v00 l6 => cases l6 with
        | nil => simp; simpa [hflat, hbs, extractMatsRev] using hinv
        | cons v01 l7 => cases l7 with
        | nil => simp; simpa [hflat, hbs, extractMatsRev] using hinv
        | cons v10 l8 => cases l8 with
        | nil => simp; simpa [hflat, hbs, extractMatsRev] using hinv
        | cons v11 rest =>
          have h9 : ¬ (x0 :: u00 :: u01 :: u10 :: u11 :: v00 :: v01 :: v10 :: v11 :: rest).length < 9 := by
            simp
          simp only [List.isEmpty_cons, h9, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
            List.tail_cons, List.headD_cons]
          simp only [natListBitEnc, boolListBitEnc, mat2ListEnc, hflat, hbs, listBitEnc_cons_len] at hbl hfl hml
          refine ⟨⟨h1, by simpa [hflat, hbs, extractMatsRev] using hinv, by simp only [boolListBitEnc]; omega,
            by simp only [natListBitEnc]; omega, ?_⟩, by simp⟩
          simp only [mat2ListEnc, natListBitEnc, listBitEnc_cons_len]
          have := natEnc_length_mod_le u00 q.1; have := natEnc_length_mod_le u01 q.1
          have := natEnc_length_mod_le u10 q.1; have := natEnc_length_mod_le u11 q.1
          have := natEnc_length_mod_le v00 q.1; have := natEnc_length_mod_le v01 q.1
          have := natEnc_length_mod_le v10 q.1; have := natEnc_length_mod_le v11 q.1
          cases b
          · simp only [Bool.not_false, ↓reduceIte]
            have hm : (mat2Enc ((u00 % q.1, u01 % q.1), (u10 % q.1, u11 % q.1))).length =
                4 * (natEnc (u00 % q.1)).length + 2 * (natEnc (u01 % q.1)).length +
                2 * (natEnc (u10 % q.1)).length + (natEnc (u11 % q.1)).length + 8 := by
              simp only [mat2Enc, nat2Enc, pairBitEnc_length]; omega
            omega
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hm : (mat2Enc ((v00 % q.1, v01 % q.1), (v10 % q.1, v11 % q.1))).length =
                4 * (natEnc (v00 % q.1)).length + 2 * (natEnc (v01 % q.1)).length +
                2 * (natEnc (v10 % q.1)).length + (natEnc (v11 % q.1)).length + 8 := by
              simp only [mat2Enc, nat2Enc, pairBitEnc_length]; omega
            omega)
    ⟨1, 1, fun s0 => by
      have := listBitEnc_length_ge_two_mul boolBitEnc s0.2.1.2
      simp only [extStEnc, boolListBitEnc, pairBitEnc_length, one_mul, pow_one]; omega⟩
    ⟨20, 1, fun s0 q ⟨h1, _, hbl, hfl, hml⟩ => by
      simp only [extStEnc, pairBitEnc_length, h1, pow_one]; omega⟩
  exact ((PTM2.fst natEnc (pairBitEnc natListBitEnc boolListBitEnc)).pair
    ((PTM2.snd natEnc (pairBitEnc natListBitEnc boolListBitEnc)).pair
      (PTM2.listNil _ mat2Enc))).comp lp

private noncomputable def tmExtractMatsRev := ptmExtractMatsRev.spec
private lemma polyTM2_extractMatsRev : PolyTM2 tmExtractMatsRev := ptmExtractMatsRev.poly
attribute [irreducible] tmExtractMatsRev

private noncomputable def ptmMat2MulMod :
    PTM2 (pairBitEnc natEnc (pairBitEnc mat2Enc mat2Enc)) mat2Enc (fun x => mat2MulModPair x.1 x.2.1 x.2.2) :=
  let peIn := pairBitEnc natEnc (pairBitEnc mat2Enc mat2Enc)
  let mQ := PTM2.fst natEnc (pairBitEnc mat2Enc mat2Enc)
  let mAB := PTM2.snd natEnc (pairBitEnc mat2Enc mat2Enc)
  let mA := mAB.comp (PTM2.fst mat2Enc mat2Enc); let mB := mAB.comp (PTM2.snd mat2Enc mat2Enc)
  let a00 := (mA.comp (PTM2.fst nat2Enc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let a01 := (mA.comp (PTM2.fst nat2Enc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let a10 := (mA.comp (PTM2.snd nat2Enc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let a11 := (mA.comp (PTM2.snd nat2Enc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let b00 := (mB.comp (PTM2.fst nat2Enc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let b01 := (mB.comp (PTM2.fst nat2Enc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let b10 := (mB.comp (PTM2.snd nat2Enc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let b11 := (mB.comp (PTM2.snd nat2Enc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let cell {f1 f2 g1 g2 : _ → ℕ}
      (x1 : PTM2 peIn natEnc f1) (x2 : PTM2 peIn natEnc f2)
      (y1 : PTM2 peIn natEnc g1) (y2 : PTM2 peIn natEnc g2) :
      PTM2 peIn natEnc (fun x => (f1 x * g1 x + f2 x * g2 x) % x.1) :=
    (((((x1.pair y1).comp PTM2.natMul).pair ((x2.pair y2).comp PTM2.natMul)).comp PTM2.natAdd).pair mQ).comp PTM2.natMod
  ((cell a00 a01 b00 b10).pair (cell a00 a01 b01 b11)).pair
    ((cell a10 a11 b00 b10).pair (cell a10 a11 b01 b11))

private noncomputable def tmMat2MulMod := ptmMat2MulMod.spec
private lemma polyTM2_mat2MulMod : PolyTM2 tmMat2MulMod := ptmMat2MulMod.poly
attribute [irreducible] tmMat2MulMod

private abbrev foldSt := ℕ × (List Mat2 × Mat2)
private abbrev foldStEnc : foldSt → List Bool := pairBitEnc natEnc (pairBitEnc mat2ListEnc mat2Enc)

private noncomputable def ptmFoldMat2 :
    PTM2 foldStEnc mat2Enc (fun s => foldMat2 s.1 s.2.2 s.2.1) := by
  let pe2 := pairBitEnc mat2ListEnc mat2Enc
  let mQ := PTM2.fst natEnc pe2; let m2 := PTM2.snd natEnc pe2
  let mMs := m2.comp (PTM2.fst mat2ListEnc mat2Enc); let mAcc := m2.comp (PTM2.snd mat2ListEnc mat2Enc)
  let mMul : PTM2 _ _ _ := ⟨tmMat2MulMod, polyTM2_mat2MulMod⟩
  let mStep := (mMs.comp (PTM2.listIsNil mat2Enc)).cond (mAcc.comp (PTM2.inr foldStEnc mat2Enc))
    ((mQ.pair ((mMs.comp (PTM2.listTail mat2Enc dummyMat2)).pair
      ((mQ.pair (mAcc.pair (mMs.comp (PTM2.listHeadD mat2Enc dummyMat2)))).comp mMul))).comp
      (PTM2.inl foldStEnc mat2Enc))
  exact PTM2.loop (fun s : foldSt => foldMat2 s.1 s.2.2 s.2.1) mStep
    (fun s0 q => q.1 = s0.1 ∧ foldMat2 q.1 q.2.2 q.2.1 = foldMat2 s0.1 s0.2.2 s0.2.1 ∧
      (mat2ListEnc q.2.1).length ≤ (mat2ListEnc s0.2.1).length ∧
      maxMatBits q.2.2 + (mat2ListEnc q.2.1).length ≤ maxMatBits s0.2.2 + (mat2ListEnc s0.2.1).length)
    (fun _ q => q.2.1.length) (fun _ => ⟨rfl, rfl, le_rfl, le_rfl⟩)
    (fun s0 q ⟨h1, hinv, hml, hbits⟩ => by
      cases hms : q.2.1 with
      | nil => simp; simpa [hms, foldMat2] using hinv
      | cons A ms =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]
        simp only [mat2ListEnc, hms, listBitEnc_cons_len] at hml hbits
        have hmul := maxMatBits_mul_le q.1 q.2.2 A
        have hge := mat2Enc_len_ge_maxMatBits A
        exact ⟨⟨h1, by simpa [hms, foldMat2] using hinv, by simp only [mat2ListEnc]; omega,
          by simp only [mat2ListEnc]; omega⟩, by simp⟩)
    ⟨1, 1, fun s0 => by
      have := listBitEnc_length_ge_two_mul mat2Enc s0.2.1
      simp only [foldStEnc, mat2ListEnc, pairBitEnc_length, one_mul, pow_one]; omega⟩
    ⟨25, 1, fun s0 q ⟨h1, _, hml, hbits⟩ => by
      have hge0 := mat2Enc_len_ge_maxMatBits s0.2.2
      have hle := mat2Enc_len_le_maxMatBits q.2.2
      have hqE : (foldStEnc q).length =
          2 * (natEnc q.1).length + 2 + (2 * (mat2ListEnc q.2.1).length + 2 + (mat2Enc q.2.2).length) := by
        rw [foldStEnc, pairBitEnc_length, pairBitEnc_length]
      have hsE : (foldStEnc s0).length =
          2 * (natEnc s0.1).length + 2 + (2 * (mat2ListEnc s0.2.1).length + 2 + (mat2Enc s0.2.2).length) := by
        rw [foldStEnc, pairBitEnc_length, pairBitEnc_length]
      rw [hqE, hsE, h1, pow_one]; omega⟩

private noncomputable def tmFoldMat2 := ptmFoldMat2.spec
private lemma polyTM2_foldMat2 : PolyTM2 tmFoldMat2 := ptmFoldMat2.poly
attribute [irreducible] tmFoldMat2

private def evalRawMatrixBlockStep (params : List ℕ) (y : List Bool) : ℕ :=
  let q := params.headD 0
  let flat := params.tail
  let k := flat.length / 9
  if y.length = k + 2 then
    let bits := y.take k
    let tailY := y.drop k
    let sIn := tailY.headD false
    let sOut := tailY.tail.headD false
    let mats := extractMatsRev q flat bits []
    let prod := foldMat2 q ((1 % q, 0), (0, 1 % q)) mats
    if sOut then (if sIn then prod.2.2 else prod.2.1) else (if sIn then prod.1.2 else prod.1.1)
  else 0

private noncomputable def ptmEvalRawMatrixBlockStep :
    PTM2 (pairBitEnc natListBitEnc boolListBitEnc) natEnc (fun x => evalRawMatrixBlockStep x.1 x.2) :=
  let mPar := PTM2.fst natListBitEnc boolListBitEnc; let mY := PTM2.snd natListBitEnc boolListBitEnc
  let mQ := mPar.comp (PTM2.listHeadD natEnc 0)
  let mFlat := mPar.comp (PTM2.listTail natEnc 0)
  let mK := ((mFlat.comp (PTM2.listLength natEnc 0)).pair (PTM2.const _ natEnc 9)).comp PTM2.natDiv
  let mLenOk := ((mY.comp (PTM2.listLength boolBitEnc false)).pair (mK.comp (PTM2.addConst 2))).comp PTM2.natEq
  let mBits := (mY.pair mK).comp ⟨tmBoolListTake, polyTM2_boolListTake⟩
  let mTailY := (mY.pair mK).comp ⟨tmBoolListDrop, polyTM2_boolListDrop⟩
  let mSIn := mTailY.comp (PTM2.listHeadD boolBitEnc false)
  let mSOut := (mTailY.comp (PTM2.listTail boolBitEnc false)).comp (PTM2.listHeadD boolBitEnc false)
  let mMats := (mQ.pair (mFlat.pair mBits)).comp ⟨tmExtractMatsRev, polyTM2_extractMatsRev⟩
  let mOneMod := ((PTM2.const _ natEnc 1).pair mQ).comp PTM2.natMod
  let mZero := PTM2.const (pairBitEnc natListBitEnc boolListBitEnc) natEnc 0
  let mId := (mOneMod.pair mZero).pair (mZero.pair mOneMod)
  let mProd := (mQ.pair (mMats.pair mId)).comp ⟨tmFoldMat2, polyTM2_foldMat2⟩
  let m00 := (mProd.comp (PTM2.fst nat2Enc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let m01 := (mProd.comp (PTM2.fst nat2Enc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let m10 := (mProd.comp (PTM2.snd nat2Enc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let m11 := (mProd.comp (PTM2.snd nat2Enc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  (mLenOk.cond (mSOut.cond (mSIn.cond m11 m10) (mSIn.cond m01 m00)) mZero).weaken (fun x => by
    dsimp only [evalRawMatrixBlockStep]
    by_cases hL : x.2.length = x.1.tail.length / 9 + 2 <;> simp [hL])

private noncomputable def tmEvalRawMatrixBlockStep := ptmEvalRawMatrixBlockStep.spec
private lemma polyTM2_evalRawMatrixBlockStep : PolyTM2 tmEvalRawMatrixBlockStep := ptmEvalRawMatrixBlockStep.poly
attribute [irreducible] tmEvalRawMatrixBlockStep

/-! ## Section 2: Master Raw Gate Evaluator (`tmEvalGateRaw`) & Exact `evalGate` Bridge -/

/-- Pure raw gate evaluator mirroring `(evalGate P kind y).val` on `gateKindToRaw kind`. -/
def evalRawGate (P : ℕ) (gk : ℕ × List ℕ) (y : List Bool) : ℕ :=
  let tag := gk.1; let params := gk.2
  let raw : ℕ :=
    if tag = 0 then
      if y.length = 1 then if y.headD false = decide (params.headD 0 ≠ 0) then 1 else 0 else 0
    else if tag = 1 then 0
    else if tag = 2 then
      if y.length = 2 then if y.headD false = y.tail.headD false then 1 else 0 else 0
    else if tag = 3 then
      if y.length = 3 then
        if y.headD false = y.tail.headD false ∧ y.tail.headD false = y.tail.tail.headD false then 1 else 0
      else 0
    else if tag = 4 then
      if y.length = 5 then
        let x := y.headD false; let t1 := y.tail; let y' := t1.headD false
        let t2 := t1.tail; let cin := t2.headD false
        let t3 := t2.tail; let z := t3.headD false; let cout := t3.tail.headD false
        if x.toNat + y'.toNat + cin.toNat = z.toNat + 2 * cout.toNat then 1 else 0
      else 0
    else if tag = 5 then
      if y.length = 6 then
        let strict := decide (params.headD 0 ≠ 0)
        let x := y.headD false; let t1 := y.tail; let y' := t1.headD false
        let t2 := t1.tail; let ein := t2.headD false
        let t3 := t2.tail; let lin := t3.headD false
        let t4 := t3.tail; let eout := t4.headD false; let lout := t4.tail.headD false
        let eNext := ein && (x == y')
        let lNext := if ein then (if strict then (!x && y') else (!x || y')) else lin
        if eout = eNext ∧ lout = lNext then 1 else 0
      else 0
    else if tag = 6 then evalRawLinearModEq params y
    else if tag = 7 then evalRawMulModEq params y
    else if tag = 8 then evalRawDftModEq params y
    else if tag = 9 then
      if y.length = 3 then
        let sIn := y.headD false; let bit := y.tail.headD false; let sOut := y.tail.tail.headD false
        let idx := (if bit then 4 else 0) + (if sIn then 2 else 0) + (if sOut then 1 else 0)
        params.getD idx 0
      else 0
    else if tag = 10 then evalRawMatrixBlockStep params y
    else if tag = 11 then
      if y.length = 1 then if y.headD false then params.tail.headD 0 else params.headD 0 else 0
    else 0
  raw % 2 ^ P

lemma zmod_natCast_val_two_pow (P n : ℕ) : ((n : ZMod (2 ^ P)).val) = n % 2 ^ P := by
  have : NeZero (2 ^ P) := ⟨Nat.ne_of_gt (Nat.two_pow_pos P)⟩
  exact ZMod.val_natCast (n := 2 ^ P) n

/-- Exact agreement between `evalRawGate` and `(evalGate P kind y).val` for every `GateKind`. -/
theorem evalRawGate_eq (P : ℕ) (kind : GateKind) (y : List Bool) :
    evalRawGate P (gateKindToRaw kind) y = (evalGate P kind y).val := by
  have h01 : ∀ (c : Prop) [Decidable c],
      (if c then 1 else 0) % 2 ^ P = ((if c then (1 : ZMod (2 ^ P)) else 0).val) := by
    intro c _; by_cases h : c
    · simp only [h, ↓reduceIte]; simpa using (zmod_natCast_val_two_pow P 1).symm
    · simp [h]
  cases kind with
  | constBit val =>
    unfold evalRawGate gateKindToRaw gateKindTag gateKindParams evalGate
    cases y with
    | nil => simp
    | cons b bs => cases bs with
      | nil =>
        have _hv : decide (val.toNat ≠ 0) = val := by cases val <;> rfl
        simp [h01]
      | cons _ _ => simp
  | constZero => simp [evalRawGate, gateKindToRaw, gateKindTag, evalGate]
  | eq2 =>
    unfold evalRawGate gateKindToRaw gateKindTag gateKindParams evalGate
    cases y with
    | nil => simp
    | cons b0 bs => cases bs with
      | nil => simp
      | cons b1 bs2 => cases bs2 with
        | nil => simp [h01]
        | cons _ _ => simp
  | eq3 =>
    unfold evalRawGate gateKindToRaw gateKindTag gateKindParams evalGate
    cases y with
    | nil => simp
    | cons b0 l1 => cases l1 with
    | nil => simp
    | cons b1 l2 => cases l2 with
    | nil => simp
    | cons b2 l3 => cases l3 with
      | nil => simp [h01]
      | cons _ _ => simp
  | fullAdder =>
    unfold evalRawGate gateKindToRaw gateKindTag gateKindParams evalGate
    cases y with
    | nil => simp
    | cons x l1 => cases l1 with
    | nil => simp
    | cons y' l2 => cases l2 with
    | nil => simp
    | cons cin l3 => cases l3 with
    | nil => simp
    | cons z l4 => cases l4 with
    | nil => simp
    | cons cout l5 => cases l5 with
      | nil => simp [h01]
      | cons _ _ => simp
  | orderStep strict =>
    unfold evalRawGate gateKindToRaw gateKindTag gateKindParams evalGate
    cases y with
    | nil => simp
    | cons x l1 => cases l1 with
    | nil => simp
    | cons y' l2 => cases l2 with
    | nil => simp
    | cons ein l3 => cases l3 with
    | nil => simp
    | cons lin l4 => cases l4 with
    | nil => simp
    | cons eout l5 => cases l5 with
    | nil => simp
    | cons lout l6 => cases l6 with
      | nil =>
        have _hs : decide (strict.toNat ≠ 0) = strict := by cases strict <;> rfl
        simp [h01]
      | cons _ _ => simp
  | linearModEq p coeffs rhs =>
    simp only [evalRawGate, gateKindToRaw, gateKindTag, gateKindParams, evalGate, evalRawLinearModEq,
      List.headD_cons, List.tail_cons, ↓reduceIte, Nat.reduceEqDiff]
    exact h01 _
  | mulModEq p b =>
    unfold evalRawGate gateKindToRaw gateKindTag gateKindParams evalGate evalRawMulModEq
    simp only [Nat.reduceEqDiff, ↓reduceIte, List.headD_cons, List.tail_cons]
    by_cases hL : y.length = 3 * b
    · simp only [hL, ↓reduceIte]; exact h01 _
    · simp [hL]
  | dftModEq p R wIn wOut ω scale =>
    simp only [evalRawGate, gateKindToRaw, gateKindTag, gateKindParams, evalGate,
      Nat.reduceEqDiff, ↓reduceIte, evalRawDftModEq_eq]
    exact h01 _
  | matrixChainStep u00 u01 u10 u11 v00 v01 v10 v11 =>
    unfold evalRawGate gateKindToRaw gateKindTag gateKindParams evalGate
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    cases y with
    | nil => simp
    | cons sIn l1 => cases l1 with
    | nil => simp
    | cons bit l2 => cases l2 with
    | nil => simp
    | cons sOut l3 => cases l3 with
      | nil =>
        cases sIn <;> cases bit <;> cases sOut <;> simp
      | cons _ _ => simp
  | matrixBlockStep q steps =>
    unfold evalRawGate gateKindToRaw gateKindTag gateKindParams evalGate evalRawMatrixBlockStep
    simp only [Nat.reduceEqDiff, ↓reduceIte, List.headD_cons, List.tail_cons]
    have hfl : (steps.flatMap matrixStepToNats).length = 9 * steps.length := by
      induction steps with
      | nil => simp
      | cons s rest ih => simp [matrixStepToNats, ih]; omega
    have hk : (steps.flatMap matrixStepToNats).length / 9 = steps.length := by rw [hfl]; omega
    simp only [hk]
    by_cases hL : y.length = steps.length + 2
    · simp only [hL, ↓reduceIte]
      have hdl : (y.drop steps.length).length = 2 := by rw [List.length_drop, hL]; omega
      cases hd : y.drop steps.length with
      | nil => rw [hd] at hdl; simp at hdl
      | cons sIn l1 => cases l1 with
      | nil => rw [hd] at hdl; simp at hdl
      | cons sOut l2 => cases l2 with
        | nil =>
          simp only [List.headD_cons, List.tail_cons, matrixBlockEntryMod]
          have hprod := extractMatsRev_steps q steps (y.take steps.length)
          dsimp only at hprod; rw [hprod]
          cases sOut <;> cases sIn <;> simp
        | cons _ _ => rw [hd] at hdl; simp at hdl
    · simp [hL]
  | chainBoundary val0 val1 =>
    unfold evalRawGate gateKindToRaw gateKindTag gateKindParams evalGate
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    cases y with
    | nil => simp
    | cons s l1 => cases l1 with
      | nil => cases s <;> simp
      | cons _ _ => simp

abbrev rawGateEvalIn := (ℕ × List ℕ) × List Bool
abbrev rawGateEvalInEnc : rawGateEvalIn → List Bool :=
  pairBitEnc (pairBitEnc natEnc natListBitEnc) boolListBitEnc

private noncomputable def ptmEvalRawSmallTags :
    PTM2 rawGateEvalInEnc natEnc (fun x =>
      let tag := x.1.1; let params := x.1.2; let y := x.2
      if tag = 0 then
        if y.length = 1 then if y.headD false = decide (params.headD 0 ≠ 0) then 1 else 0 else 0
      else if tag = 1 then 0
      else if tag = 2 then
        if y.length = 2 then if y.headD false = y.tail.headD false then 1 else 0 else 0
      else if tag = 3 then
        if y.length = 3 then
          if y.headD false = y.tail.headD false ∧ y.tail.headD false = y.tail.tail.headD false then 1 else 0
        else 0
      else if tag = 4 then
        if y.length = 5 then
          let x0 := y.headD false; let t1 := y.tail; let y' := t1.headD false
          let t2 := t1.tail; let cin := t2.headD false
          let t3 := t2.tail; let z := t3.headD false; let cout := t3.tail.headD false
          if x0.toNat + y'.toNat + cin.toNat = z.toNat + 2 * cout.toNat then 1 else 0
        else 0
      else if tag = 5 then
        if y.length = 6 then
          let strict := decide (params.headD 0 ≠ 0)
          let x0 := y.headD false; let t1 := y.tail; let y' := t1.headD false
          let t2 := t1.tail; let ein := t2.headD false
          let t3 := t2.tail; let lin := t3.headD false
          let t4 := t3.tail; let eout := t4.headD false; let lout := t4.tail.headD false
          let eNext := ein && (x0 == y')
          let lNext := if ein then (if strict then (!x0 && y') else (!x0 || y')) else lin
          if eout = eNext ∧ lout = lNext then 1 else 0
        else 0
      else 0) :=
  let mGK := PTM2.fst (pairBitEnc natEnc natListBitEnc) boolListBitEnc
  let mTag := mGK.comp (PTM2.fst natEnc natListBitEnc)
  let mPar := mGK.comp (PTM2.snd natEnc natListBitEnc)
  let mY := PTM2.snd (pairBitEnc natEnc natListBitEnc) boolListBitEnc
  let mLen := mY.comp (PTM2.listLength boolBitEnc false)
  let b0 := mY.comp (PTM2.listHeadD boolBitEnc false)
  let y1 := mY.comp (PTM2.listTail boolBitEnc false); let b1 := y1.comp (PTM2.listHeadD boolBitEnc false)
  let y2 := y1.comp (PTM2.listTail boolBitEnc false); let b2 := y2.comp (PTM2.listHeadD boolBitEnc false)
  let y3 := y2.comp (PTM2.listTail boolBitEnc false); let b3 := y3.comp (PTM2.listHeadD boolBitEnc false)
  let y4 := y3.comp (PTM2.listTail boolBitEnc false); let b4 := y4.comp (PTM2.listHeadD boolBitEnc false)
  let y5 := y4.comp (PTM2.listTail boolBitEnc false); let b5 := y5.comp (PTM2.listHeadD boolBitEnc false)
  let c0 := PTM2.const rawGateEvalInEnc natEnc 0; let c1 := PTM2.const rawGateEvalInEnc natEnc 1
  let eqTag (k : ℕ) := (mTag.pair (PTM2.const rawGateEvalInEnc natEnc k)).comp PTM2.natEq
  let eqLen (k : ℕ) := (mLen.pair (PTM2.const rawGateEvalInEnc natEnc k)).comp PTM2.natEq
  let mParNz := ((mPar.comp (PTM2.listHeadD natEnc 0)).comp PTM2.isZero).comp PTM2.boolNot
  let t0 := (eqLen 1).cond (((b0.pair mParNz).comp PTM2.boolEq).cond c1 c0) c0
  let t2 := (eqLen 2).cond (((b0.pair b1).comp PTM2.boolEq).cond c1 c0) c0
  let t3 := (eqLen 3).cond ((((b0.pair b1).comp PTM2.boolEq).pair ((b1.pair b2).comp PTM2.boolEq) |>.comp PTM2.boolAnd).cond c1 c0) c0
  let lhs4 := (((b0.comp PTM2.boolToNat).pair (b1.comp PTM2.boolToNat)).comp PTM2.natAdd).pair (b2.comp PTM2.boolToNat) |>.comp PTM2.natAdd
  let rhs4 := (b3.comp PTM2.boolToNat).pair ((b4.comp PTM2.boolToNat).comp PTM2.natShiftL1) |>.comp PTM2.natAdd
  let t4 := (eqLen 5).cond (((lhs4.pair rhs4).comp PTM2.natEq).cond c1 c0) c0
  let eNext := (b2.pair ((b0.pair b1).comp PTM2.boolEq)).comp PTM2.boolAnd
  let lStrict := ((b0.comp PTM2.boolNot).pair b1).comp PTM2.boolAnd
  let lNonstrict := ((b0.comp PTM2.boolNot).pair b1).comp PTM2.boolOr
  let lNext := b2.cond (mParNz.cond lStrict lNonstrict) b3
  let ok5 := (((b4.pair eNext).comp PTM2.boolEq).pair ((b5.pair lNext).comp PTM2.boolEq)).comp PTM2.boolAnd
  let t5 := (eqLen 6).cond (ok5.cond c1 c0) c0
  ((eqTag 0).cond t0 ((eqTag 1).cond c0 ((eqTag 2).cond t2 ((eqTag 3).cond t3
    ((eqTag 4).cond t4 ((eqTag 5).cond t5 c0)))))).weaken (fun x => by
      dsimp only
      by_cases h0 : x.1.1 = 0
      · simp only [h0, decide_true, ↓reduceIte]
        by_cases hl : x.2.length = 1 <;> simp [hl]
      · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : x.1.1 = 1
        · simp [h1]
        · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : x.1.1 = 2
          · simp only [h2, decide_true, ↓reduceIte]; by_cases hl : x.2.length = 2 <;> simp [hl]
          · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
            by_cases h3 : x.1.1 = 3
            · simp only [h3, decide_true, ↓reduceIte]; by_cases hl : x.2.length = 3 <;> simp [hl]
            · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte]
              by_cases h4 : x.1.1 = 4
              · simp only [h4, decide_true, ↓reduceIte]; by_cases hl : x.2.length = 5 <;> simp [hl]
              · simp only [h4, decide_false, Bool.false_eq_true, ↓reduceIte]
                by_cases h5 : x.1.1 = 5
                · simp only [h5, decide_true, ↓reduceIte]
                  by_cases hl : x.2.length = 6 <;> simp [hl]
                · simp [h5])

private noncomputable def tmEvalRawSmallTags := ptmEvalRawSmallTags.spec
private lemma polyTM2_evalRawSmallTags : PolyTM2 tmEvalRawSmallTags := ptmEvalRawSmallTags.poly
attribute [irreducible] tmEvalRawSmallTags

private noncomputable def ptmEvalRawGateUnmod :
    PTM2 rawGateEvalInEnc natEnc (fun x =>
      let tag := x.1.1; let params := x.1.2; let y := x.2
      if tag = 0 then
        if y.length = 1 then if y.headD false = decide (params.headD 0 ≠ 0) then 1 else 0 else 0
      else if tag = 1 then 0
      else if tag = 2 then
        if y.length = 2 then if y.headD false = y.tail.headD false then 1 else 0 else 0
      else if tag = 3 then
        if y.length = 3 then
          if y.headD false = y.tail.headD false ∧ y.tail.headD false = y.tail.tail.headD false then 1 else 0
        else 0
      else if tag = 4 then
        if y.length = 5 then
          let x0 := y.headD false; let t1 := y.tail; let y' := t1.headD false
          let t2 := t1.tail; let cin := t2.headD false
          let t3 := t2.tail; let z := t3.headD false; let cout := t3.tail.headD false
          if x0.toNat + y'.toNat + cin.toNat = z.toNat + 2 * cout.toNat then 1 else 0
        else 0
      else if tag = 5 then
        if y.length = 6 then
          let strict := decide (params.headD 0 ≠ 0)
          let x0 := y.headD false; let t1 := y.tail; let y' := t1.headD false
          let t2 := t1.tail; let ein := t2.headD false
          let t3 := t2.tail; let lin := t3.headD false
          let t4 := t3.tail; let eout := t4.headD false; let lout := t4.tail.headD false
          let eNext := ein && (x0 == y')
          let lNext := if ein then (if strict then (!x0 && y') else (!x0 || y')) else lin
          if eout = eNext ∧ lout = lNext then 1 else 0
        else 0
      else if tag = 6 then evalRawLinearModEq params y
      else if tag = 7 then evalRawMulModEq params y
      else if tag = 8 then evalRawDftModEq params y
      else if tag = 9 then
        if y.length = 3 then
          let sIn := y.headD false; let bit := y.tail.headD false; let sOut := y.tail.tail.headD false
          let idx := (if bit then 4 else 0) + (if sIn then 2 else 0) + (if sOut then 1 else 0)
          params.getD idx 0
        else 0
      else if tag = 10 then evalRawMatrixBlockStep params y
      else if tag = 11 then
        if y.length = 1 then if y.headD false then params.tail.headD 0 else params.headD 0 else 0
      else 0) :=
  let mGK := PTM2.fst (pairBitEnc natEnc natListBitEnc) boolListBitEnc
  let mTag := mGK.comp (PTM2.fst natEnc natListBitEnc)
  let mPar := mGK.comp (PTM2.snd natEnc natListBitEnc)
  let mY := PTM2.snd (pairBitEnc natEnc natListBitEnc) boolListBitEnc
  let mPY := mPar.pair mY
  let c0 := PTM2.const rawGateEvalInEnc natEnc 0
  let eqTag (k : ℕ) := (mTag.pair (PTM2.const rawGateEvalInEnc natEnc k)).comp PTM2.natEq
  let mLen := mY.comp (PTM2.listLength boolBitEnc false)
  let b0 := mY.comp (PTM2.listHeadD boolBitEnc false)
  let y1 := mY.comp (PTM2.listTail boolBitEnc false); let b1 := y1.comp (PTM2.listHeadD boolBitEnc false)
  let b2 := (y1.comp (PTM2.listTail boolBitEnc false)).comp (PTM2.listHeadD boolBitEnc false)
  let mIdx9 := ((b1.cond (PTM2.const _ natEnc 4) c0).pair (b0.cond (PTM2.const _ natEnc 2) c0) |>.comp PTM2.natAdd).pair
    (b2.cond (PTM2.const _ natEnc 1) c0) |>.comp PTM2.natAdd
  let t9 := ((mLen.pair (PTM2.const _ natEnc 3)).comp PTM2.natEq).cond
    ((mPar.pair mIdx9).comp (PTM2.listGetD natEnc 0)) c0
  let t11 := ((mLen.pair (PTM2.const _ natEnc 1)).comp PTM2.natEq).cond
    (b0.cond ((mPar.comp (PTM2.listTail natEnc 0)).comp (PTM2.listHeadD natEnc 0))
      (mPar.comp (PTM2.listHeadD natEnc 0))) c0
  (((mTag.pair (PTM2.const _ natEnc 5)).comp PTM2.natLe).cond ⟨tmEvalRawSmallTags, polyTM2_evalRawSmallTags⟩
    ((eqTag 6).cond (mPY.comp ⟨tmEvalRawLinearModEq, polyTM2_evalRawLinearModEq⟩)
    ((eqTag 7).cond (mPY.comp ⟨tmEvalRawMulModEq, polyTM2_evalRawMulModEq⟩)
    ((eqTag 8).cond (mPY.comp ⟨tmEvalRawDftModEq, polyTM2_evalRawDftModEq⟩)
    ((eqTag 9).cond t9
    ((eqTag 10).cond (mPY.comp ⟨tmEvalRawMatrixBlockStep, polyTM2_evalRawMatrixBlockStep⟩)
    ((eqTag 11).cond t11 c0))))))).weaken (fun x => by
      dsimp only
      by_cases hle : x.1.1 ≤ 5
      · simp only [hle, decide_true, ↓reduceIte]
        by_cases h0 : x.1.1 = 0; · simp [h0]
        simp only [h0, ↓reduceIte]
        by_cases h1 : x.1.1 = 1; · simp [h1]
        simp only [h1, ↓reduceIte]
        by_cases h2 : x.1.1 = 2; · simp [h2]
        simp only [h2, ↓reduceIte]
        by_cases h3 : x.1.1 = 3; · simp [h3]
        simp only [h3, ↓reduceIte]
        by_cases h4 : x.1.1 = 4; · simp [h4]
        simp only [h4, ↓reduceIte]
        have h5 : x.1.1 = 5 := by omega
        simp [h5]
      · have h0 : x.1.1 ≠ 0 := by omega
        have h1 : x.1.1 ≠ 1 := by omega
        have h2 : x.1.1 ≠ 2 := by omega
        have h3 : x.1.1 ≠ 3 := by omega
        have h4 : x.1.1 ≠ 4 := by omega
        have h5 : x.1.1 ≠ 5 := by omega
        simp only [hle, h0, h1, h2, h3, h4, h5, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases h6 : x.1.1 = 6; · simp [h6]
        simp only [h6, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases h7 : x.1.1 = 7; · simp [h7]
        simp only [h7, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases h8 : x.1.1 = 8; · simp [h8]
        simp only [h8, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases h9 : x.1.1 = 9
        · simp only [h9, decide_true, ↓reduceIte]
          by_cases hl : x.2.length = 3
          · simp only [hl, decide_true, ↓reduceIte]
          · simp [hl]
        simp only [h9, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases h10 : x.1.1 = 10; · simp [h10]
        simp only [h10, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases h11 : x.1.1 = 11
        · simp only [h11, decide_true, ↓reduceIte]
          by_cases hl : x.2.length = 1 <;> simp [hl]
        · simp [h11])

private noncomputable def tmEvalRawGateUnmod := ptmEvalRawGateUnmod.spec
private lemma polyTM2_evalRawGateUnmod : PolyTM2 tmEvalRawGateUnmod := ptmEvalRawGateUnmod.poly
attribute [irreducible] tmEvalRawGateUnmod

private noncomputable def ptmEvalGateRaw :
    PTM2 (pairBitEnc natEnc rawGateEvalInEnc) natEnc (fun x => evalRawGate x.1 x.2.1 x.2.2) :=
  (((PTM2.snd natEnc rawGateEvalInEnc).comp ⟨tmEvalRawGateUnmod, polyTM2_evalRawGateUnmod⟩).pair
    (PTM2.fst natEnc rawGateEvalInEnc)).comp ⟨tmModTwoPow, polyTM2_modTwoPow⟩

/-- Compiled polynomial-time universal gate evaluator on `FinTM2` covering all 12 `GateKind`s. -/
noncomputable def tmEvalGateRaw :
    TM2Spec (pairBitEnc natEnc rawGateEvalInEnc) natEnc (fun x => evalRawGate x.1 x.2.1 x.2.2) :=
  ptmEvalGateRaw.spec

theorem polyTM2_evalGateRaw : PolyTM2 tmEvalGateRaw := ptmEvalGateRaw.poly

attribute [irreducible] tmEvalGateRaw

end PrimeDirichletTM2.TM2.BTNEngine
