import PrimeDirichletTM2.SubexpLeastPrime.GadgetBuildersFftLoops2TM2

/-!
# Complete FFT Multiplication Gadget `PTM2` Builder (`GadgetBuildersFftTM2`)

Composes the six NTT loop `PTM2`s with the carry-propagation `PTM2` (`ptmCarryLoop`) and
`FFTParams` calculator into `ptmFftMul` (`attribute [irreducible]`), matching `mulGadget` on the
nose for every bus width `W ≥ 16` via `rawFftMul_eq`.
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines
open PrimeDirichletTM2.TM2.BTNEngine PrimeDirichletTM2.BTNMath PrimeDirichletTM2.BTNMath.CircuitState

namespace PrimeDirichletTM2.TM2.SubexpLeastPrime

set_option Elab.async false

/-! ## Section 1: `ptmFftForward` and `ptmFftMulInv` -/

abbrev fftFwdIn := ((ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) × (RawState × (List ℕ × (List ℕ × ℕ)))
abbrev fftFwdInEnc : fftFwdIn → List Bool :=
  pairBitEnc (pairBitEnc (pairBitEnc natEnc nat2Enc) (pairBitEnc natEnc nat2Enc))
    (pairBitEnc rawStateEnc (pairBitEnc natListBitEnc (pairBitEnc natListBitEnc natEnc)))

/-- Pure function computed by `ptmFftForward`. -/
def fftFwdFn (q : fftFwdIn) : ℕ × RawState :=
  let p := q.1.1.1; let R₁ := q.1.1.2.1; let R₂ := q.1.1.2.2
  let b := q.1.2.1; let w := q.1.2.2.1; let ρVal := q.1.2.2.2
  let s := q.2.1; let inFull := q.2.2.1; let ref := q.2.2.2
  let base1 := s.1
  let ω₁ := natPowMod ρVal R₂ p
  let s1 := if R₂ ≤ fftCap ref.1 ref.2 then
    countedIter (fun k (ctx : dftL1Ctx) (st : RawState) =>
      (st.1 + min (ctx.1.1.2.1 * ctx.1.2.2.1) (fftCap ctx.2.2.1 ctx.2.2.2),
        st.2 ++ [((8, [ctx.1.1.1, ctx.1.1.2.1, ctx.1.2.1, ctx.1.2.2.1, ctx.1.2.2.2, 1]),
          dftL1XFlat ctx.1.1.2.1 ctx.1.1.2.2 ctx.1.2.1 k ctx.2.1 ctx.2.2 ++
          rangeFromCap st.1 (ctx.1.1.2.1 * ctx.1.2.2.1) ctx.2.2.1 ctx.2.2.2)]))
      (((p, (R₁, R₂)), (b, (w, ω₁))), (inFull, ref)) s R₂
    else s
  let base2 := s1.1
  let s2 := if R₁ * R₂ ≤ fftCap ref.1 ref.2 then
    countedIter (fun k (ctx : twL2Ctx) (st : RawState) =>
      let k₁ := k / ctx.1.1.2.2; let j₂ := k % ctx.1.1.2.2
      (st.1 + min ctx.1.2.1 (fftCap ctx.2.1 ctx.2.2),
        st.2 ++ [((8, [ctx.1.1.1, 1, ctx.1.2.1, ctx.1.2.1, 1,
          min (natPowMod ctx.1.2.2.1 (k₁ * j₂) ctx.1.1.1) ctx.1.1.1]),
          rangeFromCap (ctx.1.2.2.2 + (j₂ * ctx.1.1.2.1 + k₁) * ctx.1.2.1) ctx.1.2.1 ctx.2.1 ctx.2.2 ++
          rangeFromCap st.1 ctx.1.2.1 ctx.2.1 ctx.2.2)]))
      (((p, (R₁, R₂)), (w, (ρVal, base1))), ref) s1 (R₁ * R₂)
    else s1
  let base3 := s2.1
  let ω₂ := natPowMod ρVal R₁ p
  let s3 := if R₁ ≤ fftCap ref.1 ref.2 then
    countedIter (fun k (ctx : dftContigCtx) (st : RawState) =>
      (st.1 + min (ctx.1.1.2.1 * ctx.1.1.2.2) (fftCap ctx.2.1 ctx.2.2),
        st.2 ++ [((8, [ctx.1.1.1, ctx.1.1.2.1, ctx.1.1.2.2, ctx.1.1.2.2, ctx.1.2.1, ctx.1.2.2.1]),
          rangeFromCap (ctx.1.2.2.2 + k * (ctx.1.1.2.1 * ctx.1.1.2.2)) (ctx.1.1.2.1 * ctx.1.1.2.2) ctx.2.1 ctx.2.2 ++
          rangeFromCap st.1 (ctx.1.1.2.1 * ctx.1.1.2.2) ctx.2.1 ctx.2.2)]))
      (((p, (R₂, w)), (ω₂, (1, base2))), ref) s2 R₁
    else s2
  (base3, s3)

lemma fftFwdFn_eq_rawFftForward (p R₁ R₂ b w ρVal : ℕ) (s : RawState) (inFull : List ℕ) (ref : List ℕ × ℕ)
    (hp : 1 ≤ p) (hR1 : R₁ ≤ fftCap ref.1 ref.2) (hR2 : R₂ ≤ fftCap ref.1 ref.2)
    (hD : R₁ * R₂ ≤ fftCap ref.1 ref.2) (hw : w ≤ fftCap ref.1 ref.2)
    (hR1w : R₁ * w ≤ fftCap ref.1 ref.2) (hR2w : R₂ * w ≤ fftCap ref.1 ref.2) :
    fftFwdFn (((p, (R₁, R₂)), (b, (w, ρVal))), (s, (inFull, ref))) =
      rawFftForward p R₁ R₂ b w ρVal s inFull := by
  unfold fftFwdFn rawFftForward; dsimp only
  rw [ptmDftL1Loop_eq p R₁ R₂ b w (natPowMod ρVal R₂ p) inFull ref s R₂ hR2 hR1 hR1w]
  rw [ptmTwiddleL2Loop_eq p R₁ R₂ w ρVal s.1 ref _ (R₁ * R₂) hp hD hw]
  rw [ptmDftContigLoop_eq p R₂ w (natPowMod ρVal R₁ p) 1 _ ref _ R₁ hR1 hR2w]

noncomputable def ptmFftForward : PTM2 fftFwdInEnc (pairBitEnc natEnc rawStateEnc) fftFwdFn := by
  let refE := pairBitEnc natListBitEnc natEnc
  let pE := pairBitEnc (pairBitEnc natEnc nat2Enc) (pairBitEnc natEnc nat2Enc)
  let rE := pairBitEnc rawStateEnc (pairBitEnc natListBitEnc refE)
  let mL := PTM2.fst pE rE; let mR := PTM2.snd pE rE
  let mA := mL.comp (PTM2.fst (pairBitEnc natEnc nat2Enc) (pairBitEnc natEnc nat2Enc))
  let mB := mL.comp (PTM2.snd (pairBitEnc natEnc nat2Enc) (pairBitEnc natEnc nat2Enc))
  let mP := mA.comp (PTM2.fst natEnc nat2Enc)
  let mR1 := (mA.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let mR2 := (mA.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let mBit := mB.comp (PTM2.fst natEnc nat2Enc)
  let mW := (mB.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let mRho := (mB.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let mS := mR.comp (PTM2.fst rawStateEnc (pairBitEnc natListBitEnc refE))
  let mInRef := mR.comp (PTM2.snd rawStateEnc (pairBitEnc natListBitEnc refE))
  let mRef := mInRef.comp (PTM2.snd natListBitEnc refE)
  let mBase1 := mS.comp (PTM2.fst natEnc rawGateListEnc)
  let mOm1 := (mRho.pair (mR2.pair mP)).comp PTM2.natPowMod
  let mS1 := (mR2.pair ((((mP.pair (mR1.pair mR2)).pair (mBit.pair (mW.pair mOm1))).pair mInRef).pair mS)).comp ptmDftL1Loop
  let mBase2 := mS1.comp (PTM2.fst natEnc rawGateListEnc)
  let mR12 := (mR1.pair mR2).comp PTM2.natMul
  let mS2 := (mR12.pair ((((mP.pair (mR1.pair mR2)).pair (mW.pair (mRho.pair mBase1))).pair mRef).pair mS1)).comp ptmTwiddleL2Loop
  let mBase3 := mS2.comp (PTM2.fst natEnc rawGateListEnc)
  let mOm2 := (mRho.pair (mR1.pair mP)).comp PTM2.natPowMod
  let mS3 := (mR1.pair ((((mP.pair (mR2.pair mW)).pair (mOm2.pair ((PTM2.const fftFwdInEnc natEnc 1).pair mBase2))).pair mRef).pair mS2)).comp ptmDftContigLoop
  exact (mBase3.pair mS3).weaken (fun _ => rfl)
attribute [irreducible] ptmFftForward

abbrev fftInvIn := (((ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (RawState × (List ℕ × ℕ))
abbrev fftInvInEnc : fftInvIn → List Bool :=
  pairBitEnc (pairBitEnc (pairBitEnc (pairBitEnc natEnc nat2Enc) nat2Enc) (pairBitEnc nat2Enc nat2Enc))
    (pairBitEnc rawStateEnc (pairBitEnc natListBitEnc natEnc))

/-- Pure function computed by `ptmFftMulInv`. -/
def fftInvFn (q : fftInvIn) : ℕ × RawState :=
  let p := q.1.1.1.1; let R₁ := q.1.1.1.2.1; let R₂ := q.1.1.1.2.2
  let D := q.1.1.2.1; let w := q.1.1.2.2
  let ρVal := q.1.2.1.1; let D_inv := q.1.2.1.2
  let baseX := q.1.2.2.1; let baseY := q.1.2.2.2
  let s := q.2.1; let ref := q.2.2
  let ηVal := natPowMod ρVal (D - 1) p
  let base4 := s.1
  let s4 := if R₁ * R₂ ≤ fftCap ref.1 ref.2 then
    countedIter (fun k (ctx : pwMulCtx) (st : RawState) =>
      (st.1 + min ctx.1.1.2 (fftCap ctx.2.1 ctx.2.2),
        st.2 ++ [((7, [ctx.1.1.1, ctx.1.1.2]),
          rangeFromCap (ctx.1.2.1 + k * ctx.1.1.2) ctx.1.1.2 ctx.2.1 ctx.2.2 ++
          rangeFromCap (ctx.1.2.2 + k * ctx.1.1.2) ctx.1.1.2 ctx.2.1 ctx.2.2 ++
          rangeFromCap st.1 ctx.1.1.2 ctx.2.1 ctx.2.2)]))
      (((p, w), (baseX, baseY)), ref) s (R₁ * R₂)
    else s
  let base5a := s4.1
  let η₁ := natPowMod ηVal R₁ p
  let s5a := if R₁ ≤ fftCap ref.1 ref.2 then
    countedIter (fun k (ctx : dftContigCtx) (st : RawState) =>
      (st.1 + min (ctx.1.1.2.1 * ctx.1.1.2.2) (fftCap ctx.2.1 ctx.2.2),
        st.2 ++ [((8, [ctx.1.1.1, ctx.1.1.2.1, ctx.1.1.2.2, ctx.1.1.2.2, ctx.1.2.1, ctx.1.2.2.1]),
          rangeFromCap (ctx.1.2.2.2 + k * (ctx.1.1.2.1 * ctx.1.1.2.2)) (ctx.1.1.2.1 * ctx.1.1.2.2) ctx.2.1 ctx.2.2 ++
          rangeFromCap st.1 (ctx.1.1.2.1 * ctx.1.1.2.2) ctx.2.1 ctx.2.2)]))
      (((p, (R₂, w)), (η₁, (1, base4))), ref) s4 R₁
    else s4
  let base5b := s5a.1
  let s5b := if R₁ * R₂ ≤ fftCap ref.1 ref.2 then
    countedIter (fun k (ctx : twL5bCtx) (st : RawState) =>
      (st.1 + min ctx.1.1.2.2 (fftCap ctx.2.1 ctx.2.2),
        st.2 ++ [((8, [ctx.1.1.1, 1, ctx.1.1.2.2, ctx.1.1.2.2, 1,
          min (natPowMod ctx.1.2.1 ((k / ctx.1.1.2.1) * (k % ctx.1.1.2.1)) ctx.1.1.1) ctx.1.1.1]),
          rangeFromCap (ctx.1.2.2 + k * ctx.1.1.2.2) ctx.1.1.2.2 ctx.2.1 ctx.2.2 ++
          rangeFromCap st.1 ctx.1.1.2.2 ctx.2.1 ctx.2.2)]))
      (((p, (R₂, w)), (ηVal, base5a)), ref) s5a (R₁ * R₂)
    else s5a
  let base5c := s5b.1
  let η₂ := natPowMod ηVal R₂ p
  let s5c := if R₂ ≤ fftCap ref.1 ref.2 then
    countedIter (fun k (ctx : dftL5cCtx) (st : RawState) =>
      (st.1 + min (ctx.1.1.2.1 * ctx.1.2.1.1) (fftCap ctx.2.1 ctx.2.2),
        st.2 ++ [((8, [ctx.1.1.1, ctx.1.1.2.1, ctx.1.2.1.1, ctx.1.2.1.1, ctx.1.2.1.2, ctx.1.2.2.1]),
          dftL5cXFlat ctx.1.1.2.1 ctx.1.1.2.2 ctx.1.2.1.1 k ctx.1.2.2.2 ctx.2 ++
          rangeFromCap st.1 (ctx.1.1.2.1 * ctx.1.2.1.1) ctx.2.1 ctx.2.2)]))
      (((p, (R₁, R₂)), ((w, η₂), (D_inv, base5b))), ref) s5b R₂
    else s5b
  (base5c, s5c)

lemma fftInvFn_eq_rawFftMulInv (p R₁ R₂ D w ρVal D_inv baseX baseY : ℕ) (s : RawState) (ref : List ℕ × ℕ)
    (hp : 1 ≤ p) (hR1 : R₁ ≤ fftCap ref.1 ref.2) (hR2 : R₂ ≤ fftCap ref.1 ref.2)
    (hD : R₁ * R₂ ≤ fftCap ref.1 ref.2) (hw : w ≤ fftCap ref.1 ref.2)
    (hR1w : R₁ * w ≤ fftCap ref.1 ref.2) (hR2w : R₂ * w ≤ fftCap ref.1 ref.2) :
    fftInvFn ((((p, (R₁, R₂)), (D, w)), ((ρVal, D_inv), (baseX, baseY))), (s, ref)) =
      rawFftMulInv p R₁ R₂ D w ρVal D_inv baseX baseY s := by
  unfold fftInvFn rawFftMulInv; dsimp only
  rw [ptmPointwiseMulLoop_eq p w baseX baseY ref s (R₁ * R₂) hD hw]
  rw [ptmDftContigLoop_eq p R₂ w (natPowMod (natPowMod ρVal (D - 1) p) R₁ p) 1 s.1 ref _ R₁ hR1 hR2w]
  rw [ptmTwiddleL5bLoop_eq p R₂ w (natPowMod ρVal (D - 1) p) _ ref _ (R₁ * R₂) hp hD hw]
  rw [ptmDftL5cLoop_eq p R₁ R₂ w (natPowMod (natPowMod ρVal (D - 1) p) R₂ p) D_inv _ ref _ R₂ hR2 hR1 hw hR1w]

noncomputable def ptmFftMulInv : PTM2 fftInvInEnc (pairBitEnc natEnc rawStateEnc) fftInvFn := by
  let refE := pairBitEnc natListBitEnc natEnc
  let l1E := pairBitEnc (pairBitEnc natEnc nat2Enc) nat2Enc
  let l2E := pairBitEnc nat2Enc nat2Enc
  let mL := PTM2.fst (pairBitEnc l1E l2E) (pairBitEnc rawStateEnc refE)
  let mR := PTM2.snd (pairBitEnc l1E l2E) (pairBitEnc rawStateEnc refE)
  let mL1 := mL.comp (PTM2.fst l1E l2E); let mL2 := mL.comp (PTM2.snd l1E l2E)
  let mP := (mL1.comp (PTM2.fst (pairBitEnc natEnc nat2Enc) nat2Enc)).comp (PTM2.fst natEnc nat2Enc)
  let mR1 := ((mL1.comp (PTM2.fst (pairBitEnc natEnc nat2Enc) nat2Enc)).comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let mR2 := ((mL1.comp (PTM2.fst (pairBitEnc natEnc nat2Enc) nat2Enc)).comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let mD := (mL1.comp (PTM2.snd (pairBitEnc natEnc nat2Enc) nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let mW := (mL1.comp (PTM2.snd (pairBitEnc natEnc nat2Enc) nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let mRho := (mL2.comp (PTM2.fst nat2Enc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let mDinv := (mL2.comp (PTM2.fst nat2Enc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let mBX := (mL2.comp (PTM2.snd nat2Enc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let mBY := (mL2.comp (PTM2.snd nat2Enc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let mS := mR.comp (PTM2.fst rawStateEnc refE); let mRef := mR.comp (PTM2.snd rawStateEnc refE)
  let mEta := (mRho.pair ((mD.comp (PTM2.subConst 1)).pair mP)).comp PTM2.natPowMod
  let mBase4 := mS.comp (PTM2.fst natEnc rawGateListEnc)
  let mR12 := (mR1.pair mR2).comp PTM2.natMul
  let mS4 := (mR12.pair ((((mP.pair mW).pair (mBX.pair mBY)).pair mRef).pair mS)).comp ptmPointwiseMulLoop
  let mBase5a := mS4.comp (PTM2.fst natEnc rawGateListEnc)
  let mEta1 := (mEta.pair (mR1.pair mP)).comp PTM2.natPowMod
  let mS5a := (mR1.pair ((((mP.pair (mR2.pair mW)).pair (mEta1.pair ((PTM2.const fftInvInEnc natEnc 1).pair mBase4))).pair mRef).pair mS4)).comp ptmDftContigLoop
  let mBase5b := mS5a.comp (PTM2.fst natEnc rawGateListEnc)
  let mS5b := (mR12.pair ((((mP.pair (mR2.pair mW)).pair (mEta.pair mBase5a)).pair mRef).pair mS5a)).comp ptmTwiddleL5bLoop
  let mBase5c := mS5b.comp (PTM2.fst natEnc rawGateListEnc)
  let mEta2 := (mEta.pair (mR2.pair mP)).comp PTM2.natPowMod
  let mS5c := (mR2.pair ((((mP.pair (mR1.pair mR2)).pair ((mW.pair mEta2).pair (mDinv.pair mBase5b))).pair mRef).pair mS5b)).comp ptmDftL5cLoop
  exact (mBase5c.pair mS5c).weaken (fun _ => rfl)
attribute [irreducible] ptmFftMulInv

/-! ## Section 2: `ptmCarryLoop` and `ptmFftCarry` (Stage L6) -/

private lemma clampGatesAux_zero_len (ws : List ℕ) (Blen : ℕ)
    (hw : ∀ w ∈ ws, (natEnc w).length ≤ Blen) :
    (rawGateListEnc (clampGatesAux ws 0 [])).length ≤ ws.length * (30 * Blen + 50) + 1 := by
  rw [clampGatesAux_eq, List.reverse_nil, List.nil_append]
  suffices ∀ (gs : List RawGate),
      (∀ g ∈ gs, g.1.2.length ≤ 1 ∧ g.2.length ≤ 1 ∧ (natEnc g.1.1).length ≤ Blen ∧
        (∀ x ∈ g.1.2, (natEnc x).length ≤ Blen) ∧ (∀ w ∈ g.2, (natEnc w).length ≤ Blen)) →
      (rawGateListEnc gs).length ≤ gs.length * (30 * Blen + 50) + 1 by
    have h := this ((List.range ws.length).attach.map (fun ⟨j, hj⟩ =>
        gateSpecToRaw ⟨.constBit ((0 : ℕ).testBit j), [ws[j]'(List.mem_range.mp hj)]⟩))
      (fun g hg => by
        rcases List.mem_map.mp hg with ⟨⟨j, hj⟩, _, rfl⟩
        simp only [gateSpecToRaw, gateKindToRaw, gateKindTag, gateKindParams, Nat.zero_testBit,
          Bool.toNat_false, List.length_singleton, le_refl, true_and]
        have h0 : (natEnc 0).length = 0 := rfl
        refine ⟨by omega, fun x hx => by simp at hx; subst hx; omega, fun w hw' => by
          simp only [List.mem_singleton] at hw'; subst hw'; exact hw _ (List.getElem_mem _)⟩)
    simpa [List.length_map, List.length_attach, List.length_range] using h
  intro gs; induction gs with
  | nil => intro _; simp [rawGateListEnc, listBitEnc]
  | cons g gs ih =>
    intro h
    have hg := h g (by simp)
    have hge := rawGateEnc_len_of_bits g Blen hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2
    have hmul : (2 * g.1.2.length + g.2.length + 4) * (2 * Blen + 2) ≤ 7 * (2 * Blen + 2) :=
      Nat.mul_le_mul_right _ (by omega)
    have ht := ih (fun g' hg' => h g' (by simp [hg']))
    simp only [rawGateListEnc, listBitEnc_cons_len, List.length_cons] at ht ⊢
    rw [Nat.add_mul, one_mul]; omega

private lemma rawClampConst_zero_fst (s : RawState) (ws : List ℕ) :
    (rawClampConst s ws 0).1 = s.1 := by
  unfold rawClampConst ltTwoPowBool; simp

private lemma rawClampConst_zero_len (s : RawState) (ws : List ℕ) (Blen : ℕ)
    (hw : ∀ w ∈ ws, (natEnc w).length ≤ Blen) :
    (rawStateEnc (rawClampConst s ws 0)).length ≤
      (rawStateEnc s).length + ws.length * (30 * Blen + 50) + 2 * (natEnc s.1).length + 1 := by
  have h1 : rawClampConst s ws 0 = (s.1, s.2 ++ clampGatesAux ws 0 []) := by
    unfold rawClampConst ltTwoPowBool; simp
  rw [h1]
  have h2 := rawStateEnc_extend_len s.1 s.1 s.2 (clampGatesAux ws 0 [])
  have hsEq : (s.1, s.2) = s := rfl
  rw [hsEq] at h2
  have h3 := clampGatesAux_zero_len ws Blen hw
  omega

private lemma rawAdd_fst_eq (s : RawState) (xs ys zs : List ℕ) :
    (rawAdd s xs ys zs).1 = s.1 + xs.length + 2 := by
  unfold rawAdd rawAddCarry; dsimp only; omega

private lemma addCarryGatesAux_len_of_bits (xs ys zs : List ℕ) (c : ℕ) (Blen : ℕ)
    (hB : 4 ≤ Blen) (hx : ∀ w ∈ xs, (natEnc w).length ≤ Blen)
    (hy : ∀ w ∈ ys, (natEnc w).length ≤ Blen) (hz : ∀ w ∈ zs, (natEnc w).length ≤ Blen)
    (hc : ∀ j ≤ xs.length, (natEnc (c + j)).length ≤ Blen) :
    ∀ acc, (rawGateListEnc (addCarryGatesAux xs ys zs c acc)).length ≤
      (rawGateListEnc acc.reverse).length + xs.length * (40 * Blen + 40) + 1 := by
  induction xs generalizing ys zs c with
  | nil => intro acc; simp [addCarryGatesAux]
  | cons x xs ih =>
    intro acc
    have h4 : (natEnc 4).length ≤ Blen := le_trans (by decide : (natEnc 4).length ≤ 4) hB
    have h0 : (natEnc 0).length = 0 := rfl
    have hy0 : (natEnc (ys.headD 0)).length ≤ Blen := by
      cases ys with | nil => simp [h0] | cons y _ => exact hy y (by simp)
    have hz0 : (natEnc (zs.headD 0)).length ≤ Blen := by
      cases zs with | nil => simp [h0] | cons z _ => exact hz z (by simp)
    have hc0 : (natEnc c).length ≤ Blen := by simpa using hc 0 (Nat.zero_le _)
    have hc1 : (natEnc (c + 1)).length ≤ Blen := hc 1 (by simp)
    have hge := rawGateEnc_len_of_bits ((4, []), [x, ys.headD 0, c, zs.headD 0, c + 1]) Blen
      h4 (by simp) (by
        intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl
        · exact hx u (by simp)
        · exact hy0
        · exact hc0
        · exact hz0
        · exact hc1)
    have hih := ih ys.tail zs.tail (c + 1)
      (fun w hw => hx w (by simp [hw]))
      (fun w hw => hy w (List.mem_of_mem_tail hw))
      (fun w hw => hz w (List.mem_of_mem_tail hw))
      (fun j hj => by
        have := hc (j + 1) (by simp; omega)
        rwa [show c + (j + 1) = c + 1 + j by omega] at this)
      (((4, []), [x, ys.headD 0, c, zs.headD 0, c + 1]) :: acc)
    have hrev : (rawGateListEnc ((((4, []), [x, ys.headD 0, c, zs.headD 0, c + 1]) :: acc).reverse)).length ≤
        (rawGateListEnc acc.reverse).length + 2 * (rawGateEnc ((4, []), [x, ys.headD 0, c, zs.headD 0, c + 1])).length + 2 := by
      rw [List.reverse_cons]
      have ha := rawGateListEnc_append_len acc.reverse [((4, []), [x, ys.headD 0, c, zs.headD 0, c + 1])]
      have hs : (rawGateListEnc [((4, []), [x, ys.headD 0, c, zs.headD 0, c + 1])]).length =
          2 * (rawGateEnc ((4, []), [x, ys.headD 0, c, zs.headD 0, c + 1])).length + 2 := by
        simp [rawGateListEnc, listBitEnc_cons_len, listBitEnc_nil_len]
      omega
    simp only [addCarryGatesAux, List.length_cons, List.length_nil] at hge hih ⊢
    rw [Nat.add_mul, one_mul]; omega

private lemma rawAdd_len_of_bits (s : RawState) (xs ys zs : List ℕ) (Blen : ℕ)
    (hB : 4 ≤ Blen) (hs1 : (natEnc (s.1 + xs.length + 2)).length ≤ Blen)
    (hx : ∀ w ∈ xs, (natEnc w).length ≤ Blen)
    (hy : ∀ w ∈ ys, (natEnc w).length ≤ Blen)
    (hz : ∀ w ∈ zs, (natEnc w).length ≤ Blen) :
    (rawStateEnc (rawAdd s xs ys zs)).length ≤
      (rawStateEnc s).length + (xs.length + 4) * (40 * Blen + 40) := by
  unfold rawAdd rawAddCarry; dsimp only
  have hnw : s.1 + 1 + (xs.length + 1) = s.1 + xs.length + 2 := by omega
  have hnw_len : (natEnc (s.1 + 1 + (xs.length + 1))).length ≤ Blen := by rwa [hnw]
  have hle_s : ∀ j ≤ xs.length + 2, (natEnc (s.1 + j)).length ≤ Blen := fun j hj =>
    le_trans (natEnc_length_mono (by omega)) hs1
  have h0 : (natEnc 0).length ≤ Blen := by change 0 ≤ Blen; omega
  have h2 : (natEnc 2).length ≤ Blen := le_trans (by decide : (natEnc 2).length ≤ 4) hB
  have hgs_eq : s.2 ++ [((0, [0]), [s.1])] ++ ([((0, [0]), [s.1 + 1]), ((2, []), [s.1 + 1 + xs.length, s.1])] ++
      addCarryGatesAux xs ys zs (s.1 + 1) []) =
      s.2 ++ ([((0, [0]), [s.1]), ((0, [0]), [s.1 + 1]), ((2, []), [s.1 + 1 + xs.length, s.1])] ++
      addCarryGatesAux xs ys zs (s.1 + 1) []) := by simp [List.append_assoc]
  rw [hgs_eq]
  have hExt := rawStateEnc_extend_len s.1 (s.1 + 1 + (xs.length + 1)) s.2
    ([((0, [0]), [s.1]), ((0, [0]), [s.1 + 1]), ((2, []), [s.1 + 1 + xs.length, s.1])] ++
      addCarryGatesAux xs ys zs (s.1 + 1) [])
  have hsEq : (s.1, s.2) = s := rfl
  rw [hsEq] at hExt
  have hApp := rawGateListEnc_append_len
    [((0, [0]), [s.1]), ((0, [0]), [s.1 + 1]), ((2, []), [s.1 + 1 + xs.length, s.1])]
    (addCarryGatesAux xs ys zs (s.1 + 1) [])
  have hBody := addCarryGatesAux_len_of_bits xs ys zs (s.1 + 1) Blen hB hx hy hz
    (fun j hj => by have := hle_s (j + 1) (by omega); rwa [show s.1 + (j + 1) = s.1 + 1 + j by omega] at this) []
  have hG1 := rawGateEnc_len_of_bits ((0, [0]), [s.1]) Blen h0
    (by intro u hu; simp only [List.mem_singleton] at hu; subst hu; exact h0)
    (by intro u hu; simp only [List.mem_singleton] at hu; subst hu; exact hle_s 0 (by omega))
  have hG2 := rawGateEnc_len_of_bits ((0, [0]), [s.1 + 1]) Blen h0
    (by intro u hu; simp only [List.mem_singleton] at hu; subst hu; exact h0)
    (by intro u hu; simp only [List.mem_singleton] at hu; subst hu; exact hle_s 1 (by omega))
  have hG3 := rawGateEnc_len_of_bits ((2, []), [s.1 + 1 + xs.length, s.1]) Blen h2 (by simp) (by
    intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · have := hle_s (xs.length + 1) (by omega); rwa [show s.1 + (xs.length + 1) = s.1 + 1 + xs.length by omega] at this
    · exact hle_s 0 (by omega))
  have h3len : (rawGateListEnc [((0, [0]), [s.1]), ((0, [0]), [s.1 + 1]), ((2, []), [s.1 + 1 + xs.length, s.1])]).length =
      2 * (rawGateEnc ((0, [0]), [s.1])).length + 2 * (rawGateEnc ((0, [0]), [s.1 + 1])).length +
      2 * (rawGateEnc ((2, []), [s.1 + 1 + xs.length, s.1])).length + 6 := by
    simp [rawGateListEnc, listBitEnc_cons_len, listBitEnc_nil_len]; omega
  simp only [List.reverse_nil, listBitEnc_nil_len, Nat.zero_add,
    List.length_cons, List.length_nil] at hBody hG1 hG2 hG3
  change (rawGateListEnc (addCarryGatesAux xs ys zs (s.1 + 1) [])).length ≤
    xs.length * (40 * Blen + 40) + 1 at hBody
  have hmul : (xs.length + 4) * (40 * Blen + 40) = xs.length * (40 * Blen + 40) + 160 * Blen + 160 := by ring
  omega

abbrev carryCtx := ((ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) × (List ℕ × (List ℕ × ℕ))
abbrev carryCtxEnc : carryCtx → List Bool := dftL1CtxEnc

/-- Single step of `rawCarryLoop` with capped allocations (`b' = min b cap`). -/
def carryStepFn (L : ℕ) (ctx : carryCtx) (s : RawState) : RawState :=
  let R₁ := ctx.1.1.1; let R₂ := ctx.1.1.2.1; let b := ctx.1.1.2.2
  let w := ctx.1.2.1; let base5c := ctx.1.2.2.1; let carBase := ctx.1.2.2.2
  let zFull := ctx.2.1; let ref := ctx.2.2
  let bC := min b (fftCap ref.1 ref.2)
  let pad1 := rangeFromCap s.1 bC ref.1 ref.2
  let pad2 := rangeFromCap (s.1 + bC) bC ref.1 ref.2
  let s3 : RawState := (s.1 + bC + bC, s.2)
  let s4 := rawClampConst s3 pad1 0
  let s5 := rawClampConst s4 pad2 0
  let cBus := rangeFromCap (base5c + ((L % R₂) * R₁ + L / R₂) * w) w ref.1 ref.2
  let zBus := (zFull.drop (L * b)).take b
  let carL := rangeFromCap (carBase + L * w) w ref.1 ref.2
  let carL1 := rangeFromCap (carBase + (L + 1) * w) w ref.1 ref.2
  rawAdd s5 (cBus ++ pad1) (carL ++ pad2) (zBus ++ carL1)

private lemma carryStepFn_fst_le (L : ℕ) (ctx : carryCtx) (s : RawState) :
    (carryStepFn L ctx s).1 ≤ s.1 + 4 * fftCap ctx.2.2.1 ctx.2.2.2 + 2 := by
  unfold carryStepFn; dsimp only
  rw [rawAdd_fst_eq, rawClampConst_zero_fst, rawClampConst_zero_fst, List.length_append]
  have h1 := rangeFromCap_len_le (ctx.1.2.2.1 + ((L % ctx.1.1.2.1) * ctx.1.1.1 + L / ctx.1.1.2.1) * ctx.1.2.1)
    ctx.1.2.1 ctx.2.2.1 ctx.2.2.2
  have h2 := rangeFromCap_len_le s.1 (min ctx.1.1.2.2 (fftCap ctx.2.2.1 ctx.2.2.2)) ctx.2.2.1 ctx.2.2.2
  have h3 : min ctx.1.1.2.2 (fftCap ctx.2.2.1 ctx.2.2.2) ≤ fftCap ctx.2.2.1 ctx.2.2.2 := Nat.min_le_right _ _
  omega

private lemma countedIterFrom_carry_fst_le (ctx : carryCtx) :
    ∀ k i0 s0, (countedIterFrom carryStepFn ctx i0 k s0).1 ≤ s0.1 + k * (4 * fftCap ctx.2.2.1 ctx.2.2.2 + 2)
  | 0, _, s0 => by simp [countedIterFrom]
  | k + 1, i0, s0 => by
    rw [countedIterFrom_succ_right]
    have h1 := carryStepFn_fst_le (i0 + k) ctx (countedIterFrom carryStepFn ctx i0 k s0)
    have h2 := countedIterFrom_carry_fst_le ctx k i0 s0
    have h3 : (k + 1) * (4 * fftCap ctx.2.2.1 ctx.2.2.2 + 2) =
        k * (4 * fftCap ctx.2.2.1 ctx.2.2.2 + 2) + (4 * fftCap ctx.2.2.1 ctx.2.2.2 + 2) := by ring
    omega

private lemma carryCtxEnc_parts (c : carryCtx) :
    (natEnc c.1.1.1).length + (natEnc c.1.1.2.1).length + (natEnc c.1.1.2.2).length +
      (natEnc c.1.2.1).length + (natEnc c.1.2.2.1).length + (natEnc c.1.2.2.2).length +
      (natListBitEnc c.2.1).length + (pairBitEnc natListBitEnc natEnc (c.2.2.1, c.2.2.2)).length ≤ (carryCtxEnc c).length := by
  simp only [carryCtxEnc, dftL1CtxEnc, nat2Enc, pairBitEnc_length]; omega

noncomputable def ptmCarryLoop :
    PTM2 (pairBitEnc natEnc (pairBitEnc carryCtxEnc rawStateEnc)) rawStateEnc
      (fun q => if q.1 ≤ fftCap q.2.1.2.2.1 q.2.1.2.2.2 then
        countedIter carryStepFn q.2.1 q.2.2 q.1 else q.2.2) := by
  let refE := pairBitEnc natListBitEnc natEnc
  have hCap : ∃ Cc dc, ∀ c : carryCtx, fftCap c.2.2.1 c.2.2.2 + 1 ≤ Cc * ((carryCtxEnc c).length + 1) ^ dc :=
    ⟨9, 2, fun c => by
      set L := (carryCtxEnc c).length + 1
      have hL1 : 1 ≤ L := Nat.succ_pos _
      have hL2 : L ≤ L ^ 2 := by simpa using Nat.pow_le_pow_right hL1 (show 1 ≤ 2 by omega)
      have hP := carryCtxEnc_parts c
      have hfc := fftCap_le_sq c.2.2.1 c.2.2.2
      have hsq : 8 * ((pairBitEnc natListBitEnc natEnc (c.2.2.1, c.2.2.2)).length + 1) ^ 2 ≤ 8 * L ^ 2 :=
        Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by omega) 2)
      omega⟩
  have hGrow : ∃ Cg dg, ∀ (c : carryCtx) (s0 : RawState) (i0 k : ℕ), i0 + k < fftCap c.2.2.1 c.2.2.2 →
      (rawStateEnc (carryStepFn (i0 + k) c (countedIterFrom carryStepFn c i0 k s0))).length ≤
        (rawStateEnc (countedIterFrom carryStepFn c i0 k s0)).length +
          Cg * ((carryCtxEnc c).length + (rawStateEnc s0).length + 1) ^ dg := by
    refine ⟨50000, 3, fun c s0 i0 k hk => ?_⟩
    set L := (carryCtxEnc c).length + (rawStateEnc s0).length + 1
    have hL1 : 1 ≤ L := Nat.succ_pos _
    have hL2 : L ≤ L ^ 2 := by simpa using Nat.pow_le_pow_right hL1 (show 1 ≤ 2 by omega)
    have hL3 : L ^ 2 ≤ L ^ 3 := Nat.pow_le_pow_right hL1 (show 2 ≤ 3 by omega)
    have hP := carryCtxEnc_parts c
    have hS0 : (natEnc s0.1).length ≤ L := le_trans (natEnc_rawState_fst_le s0) (Nat.le_succ_of_le (Nat.le_add_left _ _))
    have hfcL : fftCap c.2.2.1 c.2.2.2 ≤ 8 * L ^ 2 :=
      le_trans (fftCap_le_sq c.2.2.1 c.2.2.2) (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by omega) 2))
    have hcapB := natEnc_fftCap_le c.2.2.1 c.2.2.2
    set cur := countedIterFrom carryStepFn c i0 k s0
    have hcur1 : cur.1 ≤ s0.1 + k * (4 * fftCap c.2.2.1 c.2.2.2 + 2) := countedIterFrom_carry_fst_le c k i0 s0
    set C := fftCap c.2.2.1 c.2.2.2
    set Blen := 30 * L
    have hB4 : 4 ≤ Blen := by omega
    have hC_step : ∀ u ≤ cur.1 + 5 * C + 4, (natEnc u).length ≤ Blen := fun u hu => by
      have hkm : k * (4 * C + 2) ≤ C * (4 * C + 2) := Nat.mul_le_mul (by omega) le_rfl
      have hu2 : u ≤ s0.1 + (4 * (C * C) + 7 * C + 4) := by nlinarith only [hu, hcur1, hkm]
      have hm0 := natEnc_length_mono hu2
      have hm1 := natEnc_length_add_le s0.1 (4 * (C * C) + 7 * C + 4)
      have hm2 := natEnc_length_add_le (4 * (C * C) + 7 * C) 4
      have hm3 := natEnc_length_add_le (4 * (C * C)) (7 * C)
      have hm4 := natEnc_length_mul_le 4 (C * C)
      have hm5 := natEnc_length_mul_le C C
      have hm6 := natEnc_length_mul_le 7 C
      have h4 := natEnc_length_le_self 4; have h7 := natEnc_length_le_self 7
      omega
    unfold carryStepFn; dsimp only
    set bC := min c.1.1.2.2 C
    set pad1 := rangeFromCap cur.1 bC c.2.2.1 c.2.2.2
    set pad2 := rangeFromCap (cur.1 + bC) bC c.2.2.1 c.2.2.2
    set s3 : RawState := (cur.1 + bC + bC, cur.2)
    set s4 := rawClampConst s3 pad1 0
    set s5 := rawClampConst s4 pad2 0
    set cBus := rangeFromCap (c.1.2.2.1 + (((i0 + k) % c.1.1.2.1) * c.1.1.1 + (i0 + k) / c.1.1.2.1) * c.1.2.1) c.1.2.1 c.2.2.1 c.2.2.2
    set zBus := (c.2.1.drop ((i0 + k) * c.1.1.2.2)).take c.1.1.2.2
    set carL := rangeFromCap (c.1.2.2.2 + (i0 + k) * c.1.2.1) c.1.2.1 c.2.2.1 c.2.2.2
    set carL1 := rangeFromCap (c.1.2.2.2 + (i0 + k + 1) * c.1.2.1) c.1.2.1 c.2.2.1 c.2.2.2
    have hbC : bC ≤ C := Nat.min_le_right _ _
    have hpad1_len : pad1.length ≤ C := rangeFromCap_len_le _ _ _ _
    have hpad2_len : pad2.length ≤ C := rangeFromCap_len_le _ _ _ _
    have hcBus_len : cBus.length ≤ C := rangeFromCap_len_le _ _ _ _
    have hpad1_w : ∀ w ∈ pad1, (natEnc w).length ≤ Blen := fun w hw => hC_step w (by have := rangeFromCap_mem_le hw; omega)
    have hpad2_w : ∀ w ∈ pad2, (natEnc w).length ≤ Blen := fun w hw => hC_step w (by have := rangeFromCap_mem_le hw; omega)
    have hcBus_w : ∀ w ∈ cBus, (natEnc w).length ≤ Blen := fun w hw => by
      have hle : w ≤ c.1.2.2.1 + (((i0 + k) % c.1.1.2.1) * c.1.1.1 + (i0 + k) / c.1.1.2.1) * c.1.2.1 + C :=
        rangeFromCap_mem_le hw
      have hm0 := natEnc_length_mono hle
      have hdiv : (i0 + k) / c.1.1.2.1 ≤ C := le_trans (Nat.div_le_self _ _) (by omega)
      have hmod : (i0 + k) % c.1.1.2.1 ≤ C := le_trans (Nat.mod_le _ _) (by omega)
      have hm1 := natEnc_length_add_le (c.1.2.2.1 + (((i0 + k) % c.1.1.2.1) * c.1.1.1 + (i0 + k) / c.1.1.2.1) * c.1.2.1) C
      have hm2 := natEnc_length_add_le c.1.2.2.1 ((((i0 + k) % c.1.1.2.1) * c.1.1.1 + (i0 + k) / c.1.1.2.1) * c.1.2.1)
      have hm3 := natEnc_length_mul_le (((i0 + k) % c.1.1.2.1) * c.1.1.1 + (i0 + k) / c.1.1.2.1) c.1.2.1
      have hm4 := natEnc_length_add_le (((i0 + k) % c.1.1.2.1) * c.1.1.1) ((i0 + k) / c.1.1.2.1)
      have hm5 := natEnc_length_mul_le ((i0 + k) % c.1.1.2.1) c.1.1.1
      have hdl := natEnc_length_mono hdiv; have hml := natEnc_length_mono hmod
      omega
    have hcarL_w : ∀ w ∈ carL, (natEnc w).length ≤ Blen := fun w hw => by
      have hle : w ≤ c.1.2.2.2 + (i0 + k) * c.1.2.1 + C := rangeFromCap_mem_le hw
      have hm0 := natEnc_length_mono hle
      have hm1 := natEnc_length_add_le (c.1.2.2.2 + (i0 + k) * c.1.2.1) C
      have hm2 := natEnc_length_add_le c.1.2.2.2 ((i0 + k) * c.1.2.1)
      have hm3 := natEnc_length_mul_le (i0 + k) c.1.2.1
      have hik := natEnc_length_mono (show i0 + k ≤ C by omega)
      omega
    have hcarL1_w : ∀ w ∈ carL1, (natEnc w).length ≤ Blen := fun w hw => by
      have hle : w ≤ c.1.2.2.2 + (i0 + k + 1) * c.1.2.1 + C := rangeFromCap_mem_le hw
      have hm0 := natEnc_length_mono hle
      have hm1 := natEnc_length_add_le (c.1.2.2.2 + (i0 + k + 1) * c.1.2.1) C
      have hm2 := natEnc_length_add_le c.1.2.2.2 ((i0 + k + 1) * c.1.2.1)
      have hm3 := natEnc_length_mul_le (i0 + k + 1) c.1.2.1
      have hik := natEnc_length_mono (show i0 + k + 1 ≤ C by omega)
      omega
    have hzBus_w : ∀ w ∈ zBus, (natEnc w).length ≤ Blen := fun w hw => by
      have hm := natListBitEnc_mem_len_le (List.mem_of_mem_drop (List.mem_of_mem_take hw))
      omega
    have hs3_eq : s3.1 = cur.1 + bC + bC := rfl
    have hs3_len : (rawStateEnc s3).length ≤ (rawStateEnc cur).length + 2 * Blen := by
      have h1 : (natEnc s3.1).length ≤ Blen := hC_step s3.1 (by omega)
      simp only [s3, rawStateEnc, pairBitEnc_length] at h1 ⊢; omega
    have hs4_len : (rawStateEnc s4).length ≤ (rawStateEnc s3).length + pad1.length * (30 * Blen + 50) + 2 * (natEnc s3.1).length + 1 :=
      rawClampConst_zero_len s3 pad1 Blen hpad1_w
    have hs5_len : (rawStateEnc s5).length ≤ (rawStateEnc s4).length + pad2.length * (30 * Blen + 50) + 2 * (natEnc s4.1).length + 1 :=
      rawClampConst_zero_len s4 pad2 Blen hpad2_w
    have hs3_fst : (natEnc s3.1).length ≤ Blen := hC_step s3.1 (by omega)
    have hs4_fst : s4.1 = s3.1 := rawClampConst_zero_fst s3 pad1
    have hs5_fst : s5.1 = s3.1 := by rw [rawClampConst_zero_fst, hs4_fst]
    have hAdd := rawAdd_len_of_bits s5 (cBus ++ pad1) (carL ++ pad2) (zBus ++ carL1) Blen hB4
      (by rw [hs5_fst, List.length_append]
          exact hC_step (s3.1 + (cBus.length + pad1.length) + 2) (by omega))
      (fun w hw => by rcases List.mem_append.mp hw with h | h; exact hcBus_w w h; exact hpad1_w w h)
      (fun w hw => by rcases List.mem_append.mp hw with h | h; exact hcarL_w w h; exact hpad2_w w h)
      (fun w hw => by rcases List.mem_append.mp hw with h | h; exact hzBus_w w h; exact hcarL1_w w h)
    have hP1 : pad1.length * (30 * Blen + 50) ≤ (8 * L ^ 2) * (900 * L + 50) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hP2 : pad2.length * (30 * Blen + 50) ≤ (8 * L ^ 2) * (900 * L + 50) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hP3 : ((cBus ++ pad1).length + 4) * (40 * Blen + 40) ≤ (16 * L ^ 2 + 4) * (1200 * L + 40) := by
      rw [List.length_append]; exact Nat.mul_le_mul (by omega) (by omega)
    have hE1 : (8 * L ^ 2) * (900 * L + 50) = 7200 * L ^ 3 + 400 * L ^ 2 := by ring
    have hE3 : (16 * L ^ 2 + 4) * (1200 * L + 40) = 19200 * L ^ 3 + 640 * L ^ 2 + 4800 * L + 160 := by ring
    have hs4_f : (natEnc s4.1).length ≤ Blen := by rw [hs4_fst]; exact hs3_fst
    have hBlen : Blen = 30 * L := rfl
    have hL1_3 : 1 ≤ L ^ 3 := Nat.one_le_pow 3 L hL1
    linarith only [hs3_len, hs4_len, hs5_len, hAdd, hP1, hP2, hP3, hE1, hE3, hs3_fst, hs4_f, hBlen, hL1, hL2, hL3, hL1_3]
  let mL := PTM2.fst natEnc (pairBitEnc carryCtxEnc rawStateEnc)
  let mCS := PTM2.snd natEnc (pairBitEnc carryCtxEnc rawStateEnc)
  let mC := mCS.comp (PTM2.fst carryCtxEnc rawStateEnc)
  let mS := mCS.comp (PTM2.snd carryCtxEnc rawStateEnc)
  let mCL := mC.comp (PTM2.fst (pairBitEnc (pairBitEnc natEnc nat2Enc) (pairBitEnc natEnc nat2Enc)) (pairBitEnc natListBitEnc refE))
  let mCR := mC.comp (PTM2.snd (pairBitEnc (pairBitEnc natEnc nat2Enc) (pairBitEnc natEnc nat2Enc)) (pairBitEnc natListBitEnc refE))
  let mA := mCL.comp (PTM2.fst (pairBitEnc natEnc nat2Enc) (pairBitEnc natEnc nat2Enc))
  let mB := mCL.comp (PTM2.snd (pairBitEnc natEnc nat2Enc) (pairBitEnc natEnc nat2Enc))
  let mR1 := mA.comp (PTM2.fst natEnc nat2Enc)
  let mR2 := (mA.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let mBit := (mA.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let mW := mB.comp (PTM2.fst natEnc nat2Enc)
  let mBase5c := (mB.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let mCarBase := (mB.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let mZFull := mCR.comp (PTM2.fst natListBitEnc refE); let mRef := mCR.comp (PTM2.snd natListBitEnc refE)
  let mNW := mS.comp (PTM2.fst natEnc rawGateListEnc); let mGs := mS.comp (PTM2.snd natEnc rawGateListEnc)
  let mBC := (mBit.pair (mRef.comp ptmFftCap)).comp ptmNatMin
  let mPad1 := ((mNW.pair mBC).pair mRef).comp ptmRangeCapped
  let mNW1 := (mNW.pair mBC).comp PTM2.natAdd
  let mPad2 := ((mNW1.pair mBC).pair mRef).comp ptmRangeCapped
  let mS3 := ((mNW1.pair mBC).comp PTM2.natAdd).pair mGs
  let mZero := PTM2.const (pairBitEnc natEnc (pairBitEnc carryCtxEnc rawStateEnc)) natEnc 0
  let mS4 := (mS3.pair (mPad1.pair mZero)).comp ptmClampConst
  let mS5 := (mS4.pair (mPad2.pair mZero)).comp ptmClampConst
  let mCBusOff := (((((mL.pair mR2).comp PTM2.natMod).pair mR1).comp PTM2.natMul).pair
    ((mL.pair mR2).comp PTM2.natDiv)).comp PTM2.natAdd |>.pair mW |>.comp PTM2.natMul
  let mCBus := (((mBase5c.pair mCBusOff).comp PTM2.natAdd).pair mW).pair mRef |>.comp ptmRangeCapped
  let mZBus := (mZFull.pair (((mL.pair mBit).comp PTM2.natMul).pair mBit)).comp ptmNatDropTake
  let mCarL := (((mCarBase.pair ((mL.pair mW).comp PTM2.natMul)).comp PTM2.natAdd).pair mW).pair mRef |>.comp ptmRangeCapped
  let mCarL1 := (((mCarBase.pair (((mL.comp (PTM2.addConst 1)).pair mW).comp PTM2.natMul)).comp PTM2.natAdd).pair mW).pair mRef |>.comp ptmRangeCapped
  let mA1 := (mCBus.pair mPad1).comp (PTM2.listAppend natEnc 0)
  let mA2 := (mCarL.pair mPad2).comp (PTM2.listAppend natEnc 0)
  let mA3 := (mZBus.pair mCarL1).comp (PTM2.listAppend natEnc 0)
  let mStep := (mS5.pair (mA1.pair (mA2.pair mA3))).comp ptmAdd
  let mCap : PTM2 carryCtxEnc natEnc (fun c => fftCap c.2.2.1 c.2.2.2) :=
    ((PTM2.snd (pairBitEnc (pairBitEnc natEnc nat2Enc) (pairBitEnc natEnc nat2Enc))
      (pairBitEnc natListBitEnc refE)).comp (PTM2.snd natListBitEnc refE)).comp ptmFftCap
  exact ptmCountedIter carryCtxEnc rawStateEnc carryStepFn (fun c => fftCap c.2.2.1 c.2.2.2)
    mStep mCap hCap hGrow
attribute [irreducible] ptmCarryLoop

lemma ptmCarryLoop_eq (R₁ R₂ b w base5c carBase : ℕ) (zFull : List ℕ) (ref : List ℕ × ℕ) (s : RawState) (N : ℕ)
    (hN : N ≤ fftCap ref.1 ref.2) (hb : b ≤ fftCap ref.1 ref.2) (hw : w ≤ fftCap ref.1 ref.2) :
    (if N ≤ fftCap ref.1 ref.2 then
      countedIter carryStepFn (((R₁, (R₂, b)), (w, (base5c, carBase))), (zFull, ref)) s N else s) =
    rawCarryLoop R₁ R₂ b w base5c carBase zFull s N := by
  rw [ite_eq_left hN]
  induction N with
  | zero => rfl
  | succ L ih =>
    rw [countedIter, ih (by omega), rawCarryLoop]
    unfold carryStepFn; dsimp only
    rw [min_eq_left hb]
    unfold rangeFromCap; simp only [ite_eq_left hb, ite_eq_left hw]

/-! ## Section 3: Complete `ptmFftMul` Machine & Equality to `mulGadget` -/

abbrev fftMulIn := (RawState × (List ℕ × (List ℕ × List ℕ))) × (ℕ × (ℕ × ℕ))
abbrev fftMulInEnc : fftMulIn → List Bool :=
  pairBitEnc (pairBitEnc rawStateEnc (pairBitEnc natListBitEnc (pairBitEnc natListBitEnc natListBitEnc))) nat3Enc

/-- Pure function computed by `ptmFftMul`. -/
def fftMulFn (q : fftMulIn) : RawState :=
  let s := q.1.1; let xs := q.1.2.1; let ys := q.1.2.2.1; let zs := q.1.2.2.2
  let p := q.2.1; let ρVal := q.2.2.1; let D_inv := q.2.2.2
  let ref := (xs, p)
  let W := xs.length
  let b := Nat.clog 2 W
  let K₀ := (W + b - 1) / b
  let D := twoPowByLen (Nat.clog 2 (2 * K₀)) xs
  let R₁ := twoPowByLen (Nat.log 2 D / 2) xs
  let R₂ := D / R₁
  let w := Nat.clog 2 p
  let lenX := min (D * b - W) (fftCap xs p)
  let lenZ := min (2 * K₀ * b - 2 * W) (fftCap xs p)
  let xPad := rangeFromCap s.1 lenX xs p
  let yPad := rangeFromCap (s.1 + lenX) lenX xs p
  let zPad := rangeFromCap (s.1 + lenX + lenX) lenZ xs p
  let s3 : RawState := (s.1 + lenX + lenX + lenZ, s.2)
  let s4 := rawClampConst s3 xPad 0
  let s5 := rawClampConst s4 yPad 0
  let s6 := rawClampConst s5 zPad 0
  let fx := fftFwdFn (((p, (R₁, R₂)), (b, (w, ρVal))), (s6, (xs ++ xPad, ref)))
  let fy := fftFwdFn (((p, (R₁, R₂)), (b, (w, ρVal))), (fx.2, (ys ++ yPad, ref)))
  let inv := fftInvFn ((((p, (R₁, R₂)), (D, w)), ((ρVal, D_inv), (fx.1, fy.1))), (fy.2, ref))
  let carBase := inv.2.1
  let carLen := min ((2 * K₀ + 1) * w) (fftCap xs p)
  let cs1 : RawState := (carBase + carLen, inv.2.2)
  let cs2 := rawClampConst cs1 (rangeFromCap carBase w xs p) 0
  let cs3 := rawClampConst cs2 (rangeFromCap (carBase + 2 * K₀ * w) w xs p) 0
  if 2 * K₀ ≤ fftCap xs p then
    countedIter carryStepFn (((R₁, (R₂, b)), (w, (inv.1, carBase))), (zs ++ zPad, ref)) cs3 (2 * K₀)
  else cs3

private abbrev fftPadOut :=
  (((ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) × (ℕ × (ℕ × ℕ))) ×
    (RawState × (List ℕ × (List ℕ × (List ℕ × (List ℕ × ℕ)))))
private abbrev fftPadOutEnc : fftPadOut → List Bool :=
  pairBitEnc
    (pairBitEnc (pairBitEnc (pairBitEnc natEnc nat2Enc) (pairBitEnc natEnc nat2Enc)) (pairBitEnc natEnc nat2Enc))
    (pairBitEnc rawStateEnc (pairBitEnc natListBitEnc (pairBitEnc natListBitEnc
      (pairBitEnc natListBitEnc (pairBitEnc natListBitEnc natEnc)))))

private def fftPadFn (q : fftMulIn) : fftPadOut :=
  let s := q.1.1; let xs := q.1.2.1; let ys := q.1.2.2.1; let zs := q.1.2.2.2
  let p := q.2.1; let ρVal := q.2.2.1; let D_inv := q.2.2.2
  let ref := (xs, p)
  let W := xs.length
  let b := Nat.clog 2 W
  let K₀ := (W + b - 1) / b
  let D := twoPowByLen (Nat.clog 2 (2 * K₀)) xs
  let R₁ := twoPowByLen (Nat.log 2 D / 2) xs
  let R₂ := D / R₁
  let w := Nat.clog 2 p
  let lenX := min (D * b - W) (fftCap xs p)
  let lenZ := min (2 * K₀ * b - 2 * W) (fftCap xs p)
  let xPad := rangeFromCap s.1 lenX xs p
  let yPad := rangeFromCap (s.1 + lenX) lenX xs p
  let zPad := rangeFromCap (s.1 + lenX + lenX) lenZ xs p
  let s3 : RawState := (s.1 + lenX + lenX + lenZ, s.2)
  let s4 := rawClampConst s3 xPad 0
  let s5 := rawClampConst s4 yPad 0
  let s6 := rawClampConst s5 zPad 0
  ((((p, (R₁, R₂)), (b, (w, ρVal))), (D, (D_inv, 2 * K₀))), (s6, (xs ++ xPad, (ys ++ yPad, (zs ++ zPad, ref)))))

private abbrev fftParamsOut :=
  ((((ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) × (ℕ × (ℕ × ℕ))) × (ℕ × ℕ)) ×
    (RawState × (List ℕ × (List ℕ × (List ℕ × (List ℕ × ℕ)))))
private abbrev fftParamsOutEnc : fftParamsOut → List Bool :=
  pairBitEnc
    (pairBitEnc
      (pairBitEnc (pairBitEnc (pairBitEnc natEnc nat2Enc) (pairBitEnc natEnc nat2Enc)) (pairBitEnc natEnc nat2Enc))
      nat2Enc)
    (pairBitEnc rawStateEnc (pairBitEnc natListBitEnc (pairBitEnc natListBitEnc
      (pairBitEnc natListBitEnc (pairBitEnc natListBitEnc natEnc)))))

private def fftParamsFn (q : fftMulIn) : fftParamsOut :=
  let s := q.1.1; let xs := q.1.2.1; let ys := q.1.2.2.1; let zs := q.1.2.2.2
  let p := q.2.1; let ρVal := q.2.2.1; let D_inv := q.2.2.2
  let ref := (xs, p)
  let W := xs.length
  let b := Nat.clog 2 W
  let K₀ := (W + b - 1) / b
  let D := twoPowByLen (Nat.clog 2 (2 * K₀)) xs
  let R₁ := twoPowByLen (Nat.log 2 D / 2) xs
  let R₂ := D / R₁
  let w := Nat.clog 2 p
  let lenX := min (D * b - W) (fftCap xs p)
  let lenZ := min (2 * K₀ * b - 2 * W) (fftCap xs p)
  (((((p, (R₁, R₂)), (b, (w, ρVal))), (D, (D_inv, 2 * K₀))), (lenX, lenZ)),
    (s, (xs, (ys, (zs, ref)))))

private def fftBitFn (xs : List ℕ) : ℕ := Nat.clog 2 xs.length
private def fftK0Fn (xs : List ℕ) : ℕ := (xs.length + fftBitFn xs - 1) / fftBitFn xs
private def fftDFn (xs : List ℕ) : ℕ := twoPowByLen (Nat.clog 2 (2 * fftK0Fn xs)) xs
private def fftR1Fn (xs : List ℕ) : ℕ := twoPowByLen (Nat.log 2 (fftDFn xs) / 2) xs
private def fftR2Fn (xs : List ℕ) : ℕ := fftDFn xs / fftR1Fn xs

private noncomputable def ptmFftParams : PTM2 fftMulInEnc fftParamsOutEnc fftParamsFn := by
  let b3E := pairBitEnc natListBitEnc (pairBitEnc natListBitEnc natListBitEnc)
  let lE := pairBitEnc rawStateEnc b3E
  let mL := PTM2.fst lE nat3Enc; let mR := PTM2.snd lE nat3Enc
  let mS : PTM2 fftMulInEnc rawStateEnc (fun q => q.1.1) := (mL.comp (PTM2.fst rawStateEnc b3E)).weaken (fun _ => rfl)
  let mB := mL.comp (PTM2.snd rawStateEnc b3E)
  let mXs : PTM2 fftMulInEnc natListBitEnc (fun q => q.1.2.1) := (mB.comp (PTM2.fst natListBitEnc (pairBitEnc natListBitEnc natListBitEnc))).weaken (fun _ => rfl)
  let mYZ := mB.comp (PTM2.snd natListBitEnc (pairBitEnc natListBitEnc natListBitEnc))
  let mYs : PTM2 fftMulInEnc natListBitEnc (fun q => q.1.2.2.1) := (mYZ.comp (PTM2.fst natListBitEnc natListBitEnc)).weaken (fun _ => rfl)
  let mZs : PTM2 fftMulInEnc natListBitEnc (fun q => q.1.2.2.2) := (mYZ.comp (PTM2.snd natListBitEnc natListBitEnc)).weaken (fun _ => rfl)
  let mP : PTM2 fftMulInEnc natEnc (fun q => q.2.1) := (mR.comp (PTM2.fst natEnc nat2Enc)).weaken (fun _ => rfl)
  let mRho : PTM2 fftMulInEnc natEnc (fun q => q.2.2.1) := ((mR.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.fst natEnc natEnc)).weaken (fun _ => rfl)
  let mDinv : PTM2 fftMulInEnc natEnc (fun q => q.2.2.2) := ((mR.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.snd natEnc natEnc)).weaken (fun _ => rfl)
  let mRef : PTM2 fftMulInEnc (pairBitEnc natListBitEnc natEnc) (fun q => (q.1.2.1, q.2.1)) := mXs.pair mP
  let mCap : PTM2 fftMulInEnc natEnc (fun q => fftCap q.1.2.1 q.2.1) := (mRef.comp ptmFftCap).weaken (fun _ => rfl)
  let mW : PTM2 fftMulInEnc natEnc (fun q => q.1.2.1.length) := (mXs.comp (PTM2.listLength natEnc 0)).weaken (fun _ => rfl)
  let mBit : PTM2 fftMulInEnc natEnc (fun q => fftBitFn q.1.2.1) := (mW.comp ptmClog2).weaken (fun _ => rfl)
  let mK0 : PTM2 fftMulInEnc natEnc (fun q => fftK0Fn q.1.2.1) :=
    (((((mW.pair mBit).comp PTM2.natAdd).comp (PTM2.subConst 1)).pair mBit).comp PTM2.natDiv).weaken (fun _ => rfl)
  let m2K0 : PTM2 fftMulInEnc natEnc (fun q => 2 * fftK0Fn q.1.2.1) :=
    (((PTM2.const fftMulInEnc natEnc 2).pair mK0).comp PTM2.natMul).weaken (fun _ => rfl)
  let mD : PTM2 fftMulInEnc natEnc (fun q => fftDFn q.1.2.1) :=
    (((m2K0.comp ptmClog2).pair mXs).comp ptmTwoPowByLen).weaken (fun _ => rfl)
  let mR1 : PTM2 fftMulInEnc natEnc (fun q => fftR1Fn q.1.2.1) :=
    (((((mD.comp PTM2.natLog2).pair (PTM2.const fftMulInEnc natEnc 2)).comp PTM2.natDiv).pair mXs).comp ptmTwoPowByLen).weaken (fun _ => rfl)
  let mR2 : PTM2 fftMulInEnc natEnc (fun q => fftR2Fn q.1.2.1) :=
    ((mD.pair mR1).comp PTM2.natDiv).weaken (fun _ => rfl)
  let mWord : PTM2 fftMulInEnc natEnc (fun q => Nat.clog 2 q.2.1) := (mP.comp ptmClog2).weaken (fun _ => rfl)
  let mLenX := (((((mD.pair mBit).comp PTM2.natMul).pair mW).comp PTM2.natSub).pair mCap).comp ptmNatMin
  let m2W := ((PTM2.const fftMulInEnc natEnc 2).pair mW).comp PTM2.natMul
  let mLenZ := (((((m2K0.pair mBit).comp PTM2.natMul).pair m2W).comp PTM2.natSub).pair mCap).comp ptmNatMin
  let mFwdPars := (mP.pair (mR1.pair mR2)).pair (mBit.pair (mWord.pair mRho))
  exact (((mFwdPars.pair (mD.pair (mDinv.pair m2K0))).pair (mLenX.pair mLenZ)).pair
    (mS.pair (mXs.pair (mYs.pair (mZs.pair mRef))))).weaken (fun _ => rfl)
attribute [irreducible] ptmFftParams

private noncomputable def ptmFftPadClamps : PTM2 fftParamsOutEnc fftPadOutEnc
    (fun q =>
      let s := q.2.1; let xs := q.2.2.1; let ys := q.2.2.2.1; let zs := q.2.2.2.2.1; let ref := q.2.2.2.2.2
      let lenX := q.1.2.1; let lenZ := q.1.2.2
      let xPad := rangeFromCap s.1 lenX ref.1 ref.2
      let yPad := rangeFromCap (s.1 + lenX) lenX ref.1 ref.2
      let zPad := rangeFromCap (s.1 + lenX + lenX) lenZ ref.1 ref.2
      let s3 : RawState := (s.1 + lenX + lenX + lenZ, s.2)
      let s4 := rawClampConst s3 xPad 0
      let s5 := rawClampConst s4 yPad 0
      let s6 := rawClampConst s5 zPad 0
      (q.1.1, (s6, (xs ++ xPad, (ys ++ yPad, (zs ++ zPad, ref)))))) := by
  let refE := pairBitEnc natListBitEnc natEnc
  let p1E := pairBitEnc (pairBitEnc (pairBitEnc natEnc nat2Enc) (pairBitEnc natEnc nat2Enc)) (pairBitEnc natEnc nat2Enc)
  let lE := pairBitEnc p1E nat2Enc
  let rE := pairBitEnc rawStateEnc (pairBitEnc natListBitEnc (pairBitEnc natListBitEnc (pairBitEnc natListBitEnc refE)))
  let mL := PTM2.fst lE rE; let mR := PTM2.snd lE rE
  let mP1 := mL.comp (PTM2.fst p1E nat2Enc)
  let mLenX := (mL.comp (PTM2.snd p1E nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let mLenZ := (mL.comp (PTM2.snd p1E nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let mS := mR.comp (PTM2.fst rawStateEnc (pairBitEnc natListBitEnc (pairBitEnc natListBitEnc (pairBitEnc natListBitEnc refE))))
  let mXYZ := mR.comp (PTM2.snd rawStateEnc (pairBitEnc natListBitEnc (pairBitEnc natListBitEnc (pairBitEnc natListBitEnc refE))))
  let mXs := mXYZ.comp (PTM2.fst natListBitEnc (pairBitEnc natListBitEnc (pairBitEnc natListBitEnc refE)))
  let mYZ := mXYZ.comp (PTM2.snd natListBitEnc (pairBitEnc natListBitEnc (pairBitEnc natListBitEnc refE)))
  let mYs := mYZ.comp (PTM2.fst natListBitEnc (pairBitEnc natListBitEnc refE))
  let mZRef := mYZ.comp (PTM2.snd natListBitEnc (pairBitEnc natListBitEnc refE))
  let mZs := mZRef.comp (PTM2.fst natListBitEnc refE); let mRef := mZRef.comp (PTM2.snd natListBitEnc refE)
  let mNW0 := mS.comp (PTM2.fst natEnc rawGateListEnc); let mGs0 := mS.comp (PTM2.snd natEnc rawGateListEnc)
  let mXPad := ((mNW0.pair mLenX).pair mRef).comp ptmRangeCapped
  let mNW1 := (mNW0.pair mLenX).comp PTM2.natAdd
  let mYPad := ((mNW1.pair mLenX).pair mRef).comp ptmRangeCapped
  let mNW2 := (mNW1.pair mLenX).comp PTM2.natAdd
  let mZPad := ((mNW2.pair mLenZ).pair mRef).comp ptmRangeCapped
  let mS3 := ((mNW2.pair mLenZ).comp PTM2.natAdd).pair mGs0
  let mZero := PTM2.const fftParamsOutEnc natEnc 0
  let mS4 := (mS3.pair (mXPad.pair mZero)).comp ptmClampConst
  let mS5 := (mS4.pair (mYPad.pair mZero)).comp ptmClampConst
  let mS6 := (mS5.pair (mZPad.pair mZero)).comp ptmClampConst
  let mXFull := (mXs.pair mXPad).comp (PTM2.listAppend natEnc 0)
  let mYFull := (mYs.pair mYPad).comp (PTM2.listAppend natEnc 0)
  let mZFull := (mZs.pair mZPad).comp (PTM2.listAppend natEnc 0)
  exact (mP1.pair (mS6.pair (mXFull.pair (mYFull.pair (mZFull.pair mRef))))).weaken (fun _ => rfl)
attribute [irreducible] ptmFftPadClamps

private noncomputable def ptmFftPad : PTM2 fftMulInEnc fftPadOutEnc fftPadFn :=
  (ptmFftParams.comp ptmFftPadClamps).weaken (fun _ => rfl)
attribute [irreducible] ptmFftPad

private abbrev fftCarIn := ((ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) × (RawState × (List ℕ × (List ℕ × ℕ)))
private abbrev fftCarInEnc : fftCarIn → List Bool := fftFwdInEnc

private def fftCarFn (q : fftCarIn) : RawState :=
  let twoK0 := q.1.1.1; let R₁ := q.1.1.2.1; let R₂ := q.1.1.2.2
  let b := q.1.2.1; let w := q.1.2.2.1; let invBase := q.1.2.2.2
  let invSt := q.2.1; let zFull := q.2.2.1; let ref := q.2.2.2
  let carBase := invSt.1
  let carLen := min ((twoK0 + 1) * w) (fftCap ref.1 ref.2)
  let cs1 : RawState := (carBase + carLen, invSt.2)
  let cs2 := rawClampConst cs1 (rangeFromCap carBase w ref.1 ref.2) 0
  let cs3 := rawClampConst cs2 (rangeFromCap (carBase + twoK0 * w) w ref.1 ref.2) 0
  if twoK0 ≤ fftCap ref.1 ref.2 then
    countedIter carryStepFn (((R₁, (R₂, b)), (w, (invBase, carBase))), (zFull, ref)) cs3 twoK0
  else cs3

private noncomputable def ptmFftCar : PTM2 fftCarInEnc rawStateEnc fftCarFn := by
  let refE := pairBitEnc natListBitEnc natEnc
  let pE := pairBitEnc (pairBitEnc natEnc nat2Enc) (pairBitEnc natEnc nat2Enc)
  let rE := pairBitEnc rawStateEnc (pairBitEnc natListBitEnc refE)
  let mL := PTM2.fst pE rE; let mR := PTM2.snd pE rE
  let mA := mL.comp (PTM2.fst (pairBitEnc natEnc nat2Enc) (pairBitEnc natEnc nat2Enc))
  let mB := mL.comp (PTM2.snd (pairBitEnc natEnc nat2Enc) (pairBitEnc natEnc nat2Enc))
  let m2K0 := mA.comp (PTM2.fst natEnc nat2Enc)
  let mR1 := (mA.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let mR2 := (mA.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let mBit := mB.comp (PTM2.fst natEnc nat2Enc)
  let mWord := (mB.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let mInvBase := (mB.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let mInvSt := mR.comp (PTM2.fst rawStateEnc (pairBitEnc natListBitEnc refE))
  let mZRef := mR.comp (PTM2.snd rawStateEnc (pairBitEnc natListBitEnc refE))
  let mRef := mZRef.comp (PTM2.snd natListBitEnc refE)
  let mCarBase := mInvSt.comp (PTM2.fst natEnc rawGateListEnc)
  let mInvGs := mInvSt.comp (PTM2.snd natEnc rawGateListEnc)
  let mCarLen := ((((m2K0.comp (PTM2.addConst 1)).pair mWord).comp PTM2.natMul).pair (mRef.comp ptmFftCap)).comp ptmNatMin
  let mCS1 := ((mCarBase.pair mCarLen).comp PTM2.natAdd).pair mInvGs
  let mCar0 := ((mCarBase.pair mWord).pair mRef).comp ptmRangeCapped
  let mCarTop := (((mCarBase.pair ((m2K0.pair mWord).comp PTM2.natMul)).comp PTM2.natAdd).pair mWord).pair mRef |>.comp ptmRangeCapped
  let mZero := PTM2.const fftCarInEnc natEnc 0
  let mCS2 := (mCS1.pair (mCar0.pair mZero)).comp ptmClampConst
  let mCS3 := (mCS2.pair (mCarTop.pair mZero)).comp ptmClampConst
  let mCarCtx := ((mR1.pair (mR2.pair mBit)).pair (mWord.pair (mInvBase.pair mCarBase))).pair mZRef
  exact (m2K0.pair (mCarCtx.pair mCS3)).comp ptmCarryLoop |>.weaken (fun _ => rfl)
attribute [irreducible] ptmFftCar

private noncomputable def ptmFftPostPad : PTM2 fftPadOutEnc rawStateEnc
    (fun q =>
      let fwdPars := q.1.1; let p := fwdPars.1.1; let R₁ := fwdPars.1.2.1; let R₂ := fwdPars.1.2.2
      let b := fwdPars.2.1; let w := fwdPars.2.2.1; let ρVal := fwdPars.2.2.2
      let D := q.1.2.1; let D_inv := q.1.2.2.1; let twoK0 := q.1.2.2.2
      let s6 := q.2.1; let xFull := q.2.2.1; let yFull := q.2.2.2.1; let zFull := q.2.2.2.2.1; let ref := q.2.2.2.2.2
      let fx := fftFwdFn (fwdPars, (s6, (xFull, ref)))
      let fy := fftFwdFn (fwdPars, (fx.2, (yFull, ref)))
      let inv := fftInvFn ((((p, (R₁, R₂)), (D, w)), ((ρVal, D_inv), (fx.1, fy.1))), (fy.2, ref))
      fftCarFn (((twoK0, (R₁, R₂)), (b, (w, inv.1))), (inv.2, (zFull, ref)))) := by
  let refE := pairBitEnc natListBitEnc natEnc
  let fwdE := pairBitEnc (pairBitEnc natEnc nat2Enc) (pairBitEnc natEnc nat2Enc)
  let lE := pairBitEnc fwdE (pairBitEnc natEnc nat2Enc)
  let rE := pairBitEnc rawStateEnc (pairBitEnc natListBitEnc (pairBitEnc natListBitEnc (pairBitEnc natListBitEnc refE)))
  let mL := PTM2.fst lE rE; let mR := PTM2.snd lE rE
  let mFwdPars := mL.comp (PTM2.fst fwdE (pairBitEnc natEnc nat2Enc))
  let mDDK := mL.comp (PTM2.snd fwdE (pairBitEnc natEnc nat2Enc))
  let mP12 := mFwdPars.comp (PTM2.fst (pairBitEnc natEnc nat2Enc) (pairBitEnc natEnc nat2Enc))
  let mR12 := mP12.comp (PTM2.snd natEnc nat2Enc)
  let mBW := mFwdPars.comp (PTM2.snd (pairBitEnc natEnc nat2Enc) (pairBitEnc natEnc nat2Enc))
  let mBit := mBW.comp (PTM2.fst natEnc nat2Enc)
  let mWord := (mBW.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let mRho := (mBW.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let mD := mDDK.comp (PTM2.fst natEnc nat2Enc)
  let mDinv := (mDDK.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let m2K0 := (mDDK.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let mS6 := mR.comp (PTM2.fst rawStateEnc (pairBitEnc natListBitEnc (pairBitEnc natListBitEnc (pairBitEnc natListBitEnc refE))))
  let mXYZ := mR.comp (PTM2.snd rawStateEnc (pairBitEnc natListBitEnc (pairBitEnc natListBitEnc (pairBitEnc natListBitEnc refE))))
  let mXFull := mXYZ.comp (PTM2.fst natListBitEnc (pairBitEnc natListBitEnc (pairBitEnc natListBitEnc refE)))
  let mYZ := mXYZ.comp (PTM2.snd natListBitEnc (pairBitEnc natListBitEnc (pairBitEnc natListBitEnc refE)))
  let mYFull := mYZ.comp (PTM2.fst natListBitEnc (pairBitEnc natListBitEnc refE))
  let mZRef := mYZ.comp (PTM2.snd natListBitEnc (pairBitEnc natListBitEnc refE))
  let mRef := mZRef.comp (PTM2.snd natListBitEnc refE)
  let mFX := (mFwdPars.pair (mS6.pair (mXFull.pair mRef))).comp ptmFftForward
  let mFXBase := mFX.comp (PTM2.fst natEnc rawStateEnc); let mFXSt := mFX.comp (PTM2.snd natEnc rawStateEnc)
  let mFY := (mFwdPars.pair (mFXSt.pair (mYFull.pair mRef))).comp ptmFftForward
  let mFYBase := mFY.comp (PTM2.fst natEnc rawStateEnc); let mFYSt := mFY.comp (PTM2.snd natEnc rawStateEnc)
  let mInvPars := (mP12.pair (mD.pair mWord)).pair ((mRho.pair mDinv).pair (mFXBase.pair mFYBase))
  let mInv := (mInvPars.pair (mFYSt.pair mRef)).comp ptmFftMulInv
  let mInvBase := mInv.comp (PTM2.fst natEnc rawStateEnc); let mInvSt := mInv.comp (PTM2.snd natEnc rawStateEnc)
  exact ((((m2K0.pair mR12).pair (mBit.pair (mWord.pair mInvBase))).pair (mInvSt.pair mZRef)).comp ptmFftCar).weaken (fun _ => rfl)
attribute [irreducible] ptmFftPostPad

noncomputable def ptmFftMul : PTM2 fftMulInEnc rawStateEnc fftMulFn :=
  (ptmFftPad.comp ptmFftPostPad).weaken (fun _ => rfl)
attribute [irreducible] ptmFftMul

/-- Exact match on abstract `F : FFTPrimeData xs.length` (keeps `leastFFTPrimeData` opaque). -/
lemma fftMulFn_eq_rawFftMul (s : RawState) (xs ys zs : List ℕ) (hW : 16 ≤ xs.length)
    (F : FFTPrimeData xs.length) :
    fftMulFn ((s, (xs, (ys, zs))), (F.p, (F.ρ.val, F.D_inv.val))) =
      rawFftMul s xs ys zs F.p F.ρ.val F.D_inv.val := by
  have hcap := fft_params_le_cap hW F
  dsimp only at hcap
  rcases hcap with ⟨hbC, hK0C, hDC, hR1C, hR2C, h2K0C, hDbC, h2KbC, hwC, hR1wC, hR2wC, hcarC, hclog⟩
  have hp1 : 1 ≤ F.p := F.hp.one_le
  have hD_eq : twoPowByLen (Nat.clog 2 (2 * (FFTParams xs.length).K₀)) xs = (FFTParams xs.length).D := by
    unfold twoPowByLen; rw [ite_eq_left hclog]; rfl
  have hlogD : Nat.log 2 (FFTParams xs.length).D / 2 ≤ Nat.log 2 (xs.length + 1) + 4 := by
    have h1 : Nat.log 2 (FFTParams xs.length).D = Nat.clog 2 (2 * (FFTParams xs.length).K₀) := by
      rw [FFTParams.D_def, Nat.log_pow (by decide : 1 < 2)]
    omega
  have hR1_eq : twoPowByLen (Nat.log 2 (FFTParams xs.length).D / 2) xs = (FFTParams xs.length).R₁ := by
    unfold twoPowByLen; rw [ite_eq_left hlogD]; rfl
  have hR12 : (FFTParams xs.length).R₁ * (FFTParams xs.length).R₂ = (FFTParams xs.length).D :=
    FFTParams.R₁_mul_R₂ xs.length
  unfold fftMulFn rawFftMul; dsimp only
  have hlenX : (FFTParams xs.length).D * (FFTParams xs.length).b - xs.length ≤ fftCap xs F.p := by omega
  have hlenZ : 2 * (FFTParams xs.length).K₀ * (FFTParams xs.length).b - 2 * xs.length ≤ fftCap xs F.p := by omega
  have hw_eq : Nat.clog 2 F.p = F.w := rfl
  simp only [FFTParams.b_def, FFTParams.K₀_def] at hD_eq hR1_eq hlenX hlenZ hR12 hDC hR1C hR2C h2K0C hbC hwC hR1wC hR2wC hcarC ⊢
  rw [hD_eq, hR1_eq]
  have hR2_def : (FFTParams xs.length).D / (FFTParams xs.length).R₁ = (FFTParams xs.length).R₂ := rfl
  rw [hR2_def, min_eq_left hlenX, min_eq_left hlenZ, hw_eq, min_eq_left hcarC]
  have hrcX : rangeFromCap s.1 ((FFTParams xs.length).D * (FFTParams xs.length).b - xs.length) xs F.p =
      rangeFrom s.1 ((FFTParams xs.length).D * (FFTParams xs.length).b - xs.length) := by
    unfold rangeFromCap; rw [ite_eq_left (show (FFTParams xs.length).D * (FFTParams xs.length).b - xs.length ≤ fftCap xs F.p by omega)]
  have hrcY : rangeFromCap (s.1 + ((FFTParams xs.length).D * (FFTParams xs.length).b - xs.length))
      ((FFTParams xs.length).D * (FFTParams xs.length).b - xs.length) xs F.p =
      rangeFrom (s.1 + ((FFTParams xs.length).D * (FFTParams xs.length).b - xs.length))
        ((FFTParams xs.length).D * (FFTParams xs.length).b - xs.length) := by
    unfold rangeFromCap; rw [ite_eq_left (show (FFTParams xs.length).D * (FFTParams xs.length).b - xs.length ≤ fftCap xs F.p by omega)]
  have hrcZ : rangeFromCap (s.1 + ((FFTParams xs.length).D * (FFTParams xs.length).b - xs.length) +
        ((FFTParams xs.length).D * (FFTParams xs.length).b - xs.length))
      (2 * (FFTParams xs.length).K₀ * (FFTParams xs.length).b - 2 * xs.length) xs F.p =
      rangeFrom (s.1 + ((FFTParams xs.length).D * (FFTParams xs.length).b - xs.length) +
        ((FFTParams xs.length).D * (FFTParams xs.length).b - xs.length))
        (2 * (FFTParams xs.length).K₀ * (FFTParams xs.length).b - 2 * xs.length) := by
    unfold rangeFromCap; rw [ite_eq_left (show 2 * (FFTParams xs.length).K₀ * (FFTParams xs.length).b - 2 * xs.length ≤ fftCap xs F.p by omega)]
  rw [FFTParams.b_def] at hrcX hrcY
  rw [FFTParams.K₀_def, FFTParams.b_def] at hrcZ
  rw [hrcX, hrcY, hrcZ]
  have hR12C : (FFTParams xs.length).R₁ * (FFTParams xs.length).R₂ ≤ fftCap xs F.p := by rw [hR12]; exact hDC
  generalize rawClampConst (rawClampConst (rawClampConst _ _ 0) _ 0) _ 0 = s6
  generalize xs ++ rangeFrom s.1 _ = xFull
  generalize ys ++ rangeFrom (s.1 + _) _ = yFull
  generalize zs ++ rangeFrom (s.1 + _ + _) _ = zFull
  rw [fftFwdFn_eq_rawFftForward F.p _ _ _ _ _ s6 xFull _ hp1 hR1C hR2C hR12C hwC hR1wC hR2wC]
  generalize rawFftForward F.p _ _ _ _ _ s6 xFull = fx
  rw [fftFwdFn_eq_rawFftForward F.p _ _ _ _ _ fx.2 yFull _ hp1 hR1C hR2C hR12C hwC hR1wC hR2wC]
  generalize rawFftForward F.p _ _ _ _ _ fx.2 yFull = fy
  rw [fftInvFn_eq_rawFftMulInv F.p _ _ _ _ _ _ fx.1 fy.1 fy.2 _ hp1 hR1C hR2C hR12C hwC hR1wC hR2wC]
  unfold rawFftCarry; dsimp only
  generalize rawFftMulInv F.p _ _ _ _ _ _ fx.1 fy.1 fy.2 = inv
  have hrcW : ∀ st, rangeFromCap st F.w xs F.p = rangeFrom st F.w := fun st => by
    unfold rangeFromCap; rw [ite_eq_left hwC]
  rw [hrcW, hrcW]
  exact ptmCarryLoop_eq (FFTParams xs.length).R₁ (FFTParams xs.length).R₂ (Nat.clog 2 xs.length)
    F.w inv.1 inv.2.1 zFull (xs, F.p) _ _ h2K0C hbC hwC

/-- Exact match: `fftMulFn` agrees with `mulGadget` on the nose for every `16 ≤ xs.length` and
`F := leastFFTPrimeData hW`. -/
theorem fftMulFn_eq_mulGadget (s : CircuitState) (xs ys zs : List ℕ) (hW : 16 ≤ xs.length)
    (hxy : xs.length = ys.length) (hxz : 2 * xs.length = zs.length)
    (hxs : ∀ w ∈ xs, w < s.nWires) (hys : ∀ w ∈ ys, w < s.nWires)
    (hzs : ∀ w ∈ zs, w < s.nWires) :
    let F := leastFFTPrimeData hW
    fftMulFn ((stateToRaw s, (xs, (ys, zs))), (F.p, (F.ρ.val, F.D_inv.val))) =
      stateToRaw (mulGadget s xs ys zs hxy hxz hxs hys hzs) := by
  dsimp only
  rw [fftMulFn_eq_rawFftMul (stateToRaw s) xs ys zs hW (leastFFTPrimeData hW)]
  exact rawFftMul_eq s xs ys zs hW hxy hxz hxs hys hzs

end PrimeDirichletTM2.TM2.SubexpLeastPrime
