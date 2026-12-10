import PrimeDirichletTM2.SubexpLeastPrime.GadgetBuildersFftLoopsTM2

/-!
# FFT Multiplication Inverse-NTT Loop `PTM2` Machines (`GadgetBuildersFftLoops2TM2`)

Irreducible `PTM2` machines for pointwise multiply and inverse Cooley–Tukey NTT stages:
`ptmPointwiseMulLoop`, `ptmTwiddleL5bLoop`, `ptmDftL5cLoop`.
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines
open PrimeDirichletTM2.TM2.BTNEngine PrimeDirichletTM2.BTNMath PrimeDirichletTM2.BTNMath.CircuitState

namespace PrimeDirichletTM2.TM2.SubexpLeastPrime

set_option Elab.async false

abbrev pwMulCtx := ((ℕ × ℕ) × (ℕ × ℕ)) × (List ℕ × ℕ)
abbrev pwMulCtxEnc : pwMulCtx → List Bool :=
  pairBitEnc (pairBitEnc nat2Enc nat2Enc) (pairBitEnc natListBitEnc natEnc)

/-- `PTM2` mirror of `rawPointwiseMulLoop` (exact when `N, w ≤ fftCap ref.1 ref.2`). -/
noncomputable def ptmPointwiseMulLoop :
    PTM2 (pairBitEnc natEnc (pairBitEnc pwMulCtxEnc rawStateEnc)) rawStateEnc
      (fun q =>
        let c := q.2.1
        if q.1 ≤ fftCap c.2.1 c.2.2 then
          countedIter (fun k (ctx : pwMulCtx) (s : RawState) =>
            let p := ctx.1.1.1; let w := ctx.1.1.2; let bx := ctx.1.2.1; let by_ := ctx.1.2.2
            let aBus := rangeFromCap (bx + k * w) w ctx.2.1 ctx.2.2
            let bBus := rangeFromCap (by_ + k * w) w ctx.2.1 ctx.2.2
            let cBus := rangeFromCap s.1 w ctx.2.1 ctx.2.2
            (s.1 + min w (fftCap ctx.2.1 ctx.2.2),
              s.2 ++ [((7, [p, w]), aBus ++ bBus ++ cBus)]))
            c q.2.2 q.1
        else q.2.2) := by
  let refE := pairBitEnc natListBitEnc natEnc
  let gE := pairBitEnc natEnc (pairBitEnc pwMulCtxEnc natEnc)
  let mK := PTM2.fst natEnc (pairBitEnc pwMulCtxEnc natEnc)
  let mCN := PTM2.snd natEnc (pairBitEnc pwMulCtxEnc natEnc)
  let mC := mCN.comp (PTM2.fst pwMulCtxEnc natEnc)
  let mNW := mCN.comp (PTM2.snd pwMulCtxEnc natEnc)
  let mL := mC.comp (PTM2.fst (pairBitEnc nat2Enc nat2Enc) refE)
  let mRef := mC.comp (PTM2.snd (pairBitEnc nat2Enc nat2Enc) refE)
  let mP := (mL.comp (PTM2.fst nat2Enc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let mW := (mL.comp (PTM2.fst nat2Enc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let mBX := (mL.comp (PTM2.snd nat2Enc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let mBY := (mL.comp (PTM2.snd nat2Enc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let mKW := (mK.pair mW).comp PTM2.natMul
  let mA := (((mBX.pair mKW).comp PTM2.natAdd).pair mW).pair mRef |>.comp ptmRangeCapped
  let mB := (((mBY.pair mKW).comp PTM2.natAdd).pair mW).pair mRef |>.comp ptmRangeCapped
  let mCbus := ((mNW.pair mW).pair mRef).comp ptmRangeCapped
  let mWires := (((mA.pair mB).comp (PTM2.listAppend natEnc 0)).pair mCbus).comp (PTM2.listAppend natEnc 0)
  let mGate := ((PTM2.const gE natEnc 7).pair ((mP.pair mW).comp (ptmList2 natEnc))).pair mWires
  let mCap : PTM2 pwMulCtxEnc natEnc (fun c => fftCap c.2.1 c.2.2) :=
    (PTM2.snd (pairBitEnc nat2Enc nat2Enc) refE).comp ptmFftCap
  let mDw : PTM2 pwMulCtxEnc natEnc (fun c => c.1.1.2) :=
    ((PTM2.fst (pairBitEnc nat2Enc nat2Enc) refE).comp (PTM2.fst nat2Enc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  refine ptmSingleGateLoop pwMulCtxEnc (fun c => fftCap c.2.1 c.2.2) (fun c => c.1.1.2)
    (fun k ctx nw =>
      ((7, [ctx.1.1.1, ctx.1.1.2]),
        rangeFromCap (ctx.1.2.1 + k * ctx.1.1.2) ctx.1.1.2 ctx.2.1 ctx.2.2 ++
        rangeFromCap (ctx.1.2.2 + k * ctx.1.1.2) ctx.1.1.2 ctx.2.1 ctx.2.2 ++
        rangeFromCap nw ctx.1.1.2 ctx.2.1 ctx.2.2))
    mCap mDw mGate
    ⟨9, 2, fun c => by
      set L := (pwMulCtxEnc c).length + 1
      have hL1 : 1 ≤ L := Nat.succ_pos _
      have hL2 : L ≤ L ^ 2 := by simpa using Nat.pow_le_pow_right hL1 (show 1 ≤ 2 by omega)
      have hfc : fftCap c.2.1 c.2.2 ≤ 8 * ((refE c.2).length + 1) ^ 2 := fftCap_le_sq c.2.1 c.2.2
      have hsub : (refE c.2).length + 1 ≤ L := by simp only [L, pwMulCtxEnc, refE, pairBitEnc_length]; omega
      have hsq : 8 * ((refE c.2).length + 1) ^ 2 ≤ 8 * L ^ 2 :=
        Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hsub 2)
      omega⟩
    ⟨24, 2, 24, 1, fun c s0 i0 k hk => by
      dsimp only
      set Lc := (pwMulCtxEnc c).length + 1
      set L := (pwMulCtxEnc c).length + (rawStateEnc s0).length + 1
      have hRefLc : (refE c.2).length + 1 ≤ Lc := by simp only [Lc, pwMulCtxEnc, refE, pairBitEnc_length]; omega
      have hfcLc : fftCap c.2.1 c.2.2 ≤ 8 * Lc ^ 2 :=
        le_trans (fftCap_le_sq c.2.1 c.2.2) (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hRefLc 2))
      have hcapB : (natEnc (fftCap c.2.1 c.2.2)).length ≤ 2 * ((refE c.2).length + 1) + 8 := natEnc_fftCap_le c.2.1 c.2.2
      have hS0 : (natEnc s0.1).length ≤ L := by simp only [L, rawStateEnc, pairBitEnc_length]; omega
      have hPars : (natEnc c.1.1.1).length ≤ L ∧ (natEnc c.1.1.2).length ≤ L ∧
          (natEnc c.1.2.1).length ≤ L ∧ (natEnc c.1.2.2).length ≤ L := by
        simp only [L, pwMulCtxEnc, nat2Enc, pairBitEnc_length]; omega
      have h7 : (natEnc 7).length ≤ 7 := natEnc_length_le_self 7
      refine ⟨by simp, ?_, by simp only [pow_one]; omega, ?_, ?_⟩
      · rw [List.length_append, List.length_append]
        have ha := rangeFromCap_len_le (c.1.2.1 + (i0 + k) * c.1.1.2) c.1.1.2 c.2.1 c.2.2
        have hb := rangeFromCap_len_le (c.1.2.2 + (i0 + k) * c.1.1.2) c.1.1.2 c.2.1 c.2.2
        have hc := rangeFromCap_len_le (s0.1 + k * min c.1.1.2 (fftCap c.2.1 c.2.2)) c.1.1.2 c.2.1 c.2.2
        omega
      · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> (simp only [pow_one]; omega)
      · intro w hw; rw [List.mem_append, List.mem_append] at hw
        have hik := natEnc_length_mono (show i0 + k ≤ fftCap c.2.1 c.2.2 by omega)
        rcases hw with (hw1 | hw2) | hw3
        · have hm0 := natEnc_length_mono (rangeFromCap_mem_le hw1)
          have hm1 := natEnc_length_add_le (c.1.2.1 + (i0 + k) * c.1.1.2) (fftCap c.2.1 c.2.2)
          have hm2 := natEnc_length_add_le c.1.2.1 ((i0 + k) * c.1.1.2)
          have hm3 := natEnc_length_mul_le (i0 + k) c.1.1.2
          simp only [pow_one]; omega
        · have hm0 := natEnc_length_mono (rangeFromCap_mem_le hw2)
          have hm1 := natEnc_length_add_le (c.1.2.2 + (i0 + k) * c.1.1.2) (fftCap c.2.1 c.2.2)
          have hm2 := natEnc_length_add_le c.1.2.2 ((i0 + k) * c.1.1.2)
          have hm3 := natEnc_length_mul_le (i0 + k) c.1.1.2
          simp only [pow_one]; omega
        · have hle := rangeFromCap_mem_le hw3
          have hkm : k * min c.1.1.2 (fftCap c.2.1 c.2.2) ≤ fftCap c.2.1 c.2.2 * fftCap c.2.1 c.2.2 :=
            Nat.mul_le_mul (by omega) (Nat.min_le_right _ _)
          have hm0 := natEnc_length_mono (show w ≤ s0.1 + (fftCap c.2.1 c.2.2 * fftCap c.2.1 c.2.2 + fftCap c.2.1 c.2.2) by omega)
          have hm1 := natEnc_length_add_le s0.1 (fftCap c.2.1 c.2.2 * fftCap c.2.1 c.2.2 + fftCap c.2.1 c.2.2)
          have hm2 := natEnc_length_add_le (fftCap c.2.1 c.2.2 * fftCap c.2.1 c.2.2) (fftCap c.2.1 c.2.2)
          have hm3 := natEnc_length_mul_le (fftCap c.2.1 c.2.2) (fftCap c.2.1 c.2.2)
          simp only [pow_one]; omega⟩
attribute [irreducible] ptmPointwiseMulLoop

lemma ptmPointwiseMulLoop_eq (p w baseX baseY : ℕ) (ref : List ℕ × ℕ) (s : RawState) (N : ℕ)
    (hN : N ≤ fftCap ref.1 ref.2) (hw : w ≤ fftCap ref.1 ref.2) :
    (if N ≤ fftCap ref.1 ref.2 then
      countedIter (fun k (ctx : pwMulCtx) (st : RawState) =>
        (st.1 + min ctx.1.1.2 (fftCap ctx.2.1 ctx.2.2),
          st.2 ++ [((7, [ctx.1.1.1, ctx.1.1.2]),
            rangeFromCap (ctx.1.2.1 + k * ctx.1.1.2) ctx.1.1.2 ctx.2.1 ctx.2.2 ++
            rangeFromCap (ctx.1.2.2 + k * ctx.1.1.2) ctx.1.1.2 ctx.2.1 ctx.2.2 ++
            rangeFromCap st.1 ctx.1.1.2 ctx.2.1 ctx.2.2)]))
        (((p, w), (baseX, baseY)), ref) s N
      else s) =
    rawPointwiseMulLoop p w baseX baseY s N := by
  rw [ite_eq_left hN]
  induction N with
  | zero => rfl
  | succ k ih =>
    rw [countedIter, ih (by omega), rawPointwiseMulLoop]; dsimp only
    rw [min_eq_left hw]; unfold rangeFromCap; simp only [ite_eq_left hw]

abbrev twL5bCtx := ((ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) × (List ℕ × ℕ)
abbrev twL5bCtxEnc : twL5bCtx → List Bool :=
  pairBitEnc (pairBitEnc (pairBitEnc natEnc nat2Enc) nat2Enc) (pairBitEnc natListBitEnc natEnc)

/-- `PTM2` mirror of `rawTwiddleL5bLoop` (exact when `N, w ≤ fftCap ref.1 ref.2` and `1 ≤ p`). -/
noncomputable def ptmTwiddleL5bLoop :
    PTM2 (pairBitEnc natEnc (pairBitEnc twL5bCtxEnc rawStateEnc)) rawStateEnc
      (fun q =>
        let c := q.2.1
        if q.1 ≤ fftCap c.2.1 c.2.2 then
          countedIter (fun k (ctx : twL5bCtx) (s : RawState) =>
            let p := ctx.1.1.1; let R₂ := ctx.1.1.2.1; let w := ctx.1.1.2.2
            let ηVal := ctx.1.2.1; let base5a := ctx.1.2.2
            let tw := min (natPowMod ηVal ((k / R₂) * (k % R₂)) p) p
            let xFlat := rangeFromCap (base5a + k * w) w ctx.2.1 ctx.2.2
            let yFlat := rangeFromCap s.1 w ctx.2.1 ctx.2.2
            (s.1 + min w (fftCap ctx.2.1 ctx.2.2),
              s.2 ++ [((8, [p, 1, w, w, 1, tw]), xFlat ++ yFlat)]))
            c q.2.2 q.1
        else q.2.2) := by
  let refE := pairBitEnc natListBitEnc natEnc
  let gE := pairBitEnc natEnc (pairBitEnc twL5bCtxEnc natEnc)
  let mK := PTM2.fst natEnc (pairBitEnc twL5bCtxEnc natEnc)
  let mCN := PTM2.snd natEnc (pairBitEnc twL5bCtxEnc natEnc)
  let mC := mCN.comp (PTM2.fst twL5bCtxEnc natEnc)
  let mNW := mCN.comp (PTM2.snd twL5bCtxEnc natEnc)
  let mL := mC.comp (PTM2.fst (pairBitEnc (pairBitEnc natEnc nat2Enc) nat2Enc) refE)
  let mRef := mC.comp (PTM2.snd (pairBitEnc (pairBitEnc natEnc nat2Enc) nat2Enc) refE)
  let mA := mL.comp (PTM2.fst (pairBitEnc natEnc nat2Enc) nat2Enc)
  let mB := mL.comp (PTM2.snd (pairBitEnc natEnc nat2Enc) nat2Enc)
  let mP := mA.comp (PTM2.fst natEnc nat2Enc)
  let mR2 := (mA.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let mW := (mA.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let mEta := mB.comp (PTM2.fst natEnc natEnc); let mBase := mB.comp (PTM2.snd natEnc natEnc)
  let mK1 := (mK.pair mR2).comp PTM2.natDiv; let mJ2 := (mK.pair mR2).comp PTM2.natMod
  let mTw := (((mEta.pair (((mK1.pair mJ2).comp PTM2.natMul).pair mP)).comp PTM2.natPowMod).pair mP).comp ptmNatMin
  let mXFlat := (((mBase.pair ((mK.pair mW).comp PTM2.natMul)).comp PTM2.natAdd).pair mW).pair mRef |>.comp ptmRangeCapped
  let mYFlat := ((mNW.pair mW).pair mRef).comp ptmRangeCapped
  let mParams := (mP.pair ((PTM2.const gE natEnc 1).pair (mW.pair (mW.pair ((PTM2.const gE natEnc 1).pair mTw))))).comp ptmList6
  let mGate := ((PTM2.const gE natEnc 8).pair mParams).pair ((mXFlat.pair mYFlat).comp (PTM2.listAppend natEnc 0))
  let mCap : PTM2 twL5bCtxEnc natEnc (fun c => fftCap c.2.1 c.2.2) :=
    (PTM2.snd (pairBitEnc (pairBitEnc natEnc nat2Enc) nat2Enc) refE).comp ptmFftCap
  let mDw : PTM2 twL5bCtxEnc natEnc (fun c => c.1.1.2.2) :=
    (((PTM2.fst (pairBitEnc (pairBitEnc natEnc nat2Enc) nat2Enc) refE).comp
      (PTM2.fst (pairBitEnc natEnc nat2Enc) nat2Enc)).comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  refine ptmSingleGateLoop twL5bCtxEnc (fun c => fftCap c.2.1 c.2.2) (fun c => c.1.1.2.2)
    (fun k ctx nw =>
      ((8, [ctx.1.1.1, 1, ctx.1.1.2.2, ctx.1.1.2.2, 1,
        min (natPowMod ctx.1.2.1 ((k / ctx.1.1.2.1) * (k % ctx.1.1.2.1)) ctx.1.1.1) ctx.1.1.1]),
        rangeFromCap (ctx.1.2.2 + k * ctx.1.1.2.2) ctx.1.1.2.2 ctx.2.1 ctx.2.2 ++
        rangeFromCap nw ctx.1.1.2.2 ctx.2.1 ctx.2.2))
    mCap mDw mGate
    ⟨9, 2, fun c => by
      set L := (twL5bCtxEnc c).length + 1
      have hL1 : 1 ≤ L := Nat.succ_pos _
      have hL2 : L ≤ L ^ 2 := by simpa using Nat.pow_le_pow_right hL1 (show 1 ≤ 2 by omega)
      have hfc : fftCap c.2.1 c.2.2 ≤ 8 * ((refE c.2).length + 1) ^ 2 := fftCap_le_sq c.2.1 c.2.2
      have hsub : (refE c.2).length + 1 ≤ L := by simp only [L, twL5bCtxEnc, refE, pairBitEnc_length]; omega
      have hsq : 8 * ((refE c.2).length + 1) ^ 2 ≤ 8 * L ^ 2 :=
        Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hsub 2)
      omega⟩
    ⟨16, 2, 24, 1, fun c s0 i0 k hk => by
      dsimp only
      set Lc := (twL5bCtxEnc c).length + 1
      set L := (twL5bCtxEnc c).length + (rawStateEnc s0).length + 1
      have hRefLc : (refE c.2).length + 1 ≤ Lc := by simp only [Lc, twL5bCtxEnc, refE, pairBitEnc_length]; omega
      have hfcLc : fftCap c.2.1 c.2.2 ≤ 8 * Lc ^ 2 :=
        le_trans (fftCap_le_sq c.2.1 c.2.2) (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hRefLc 2))
      have hcapB : (natEnc (fftCap c.2.1 c.2.2)).length ≤ 2 * ((refE c.2).length + 1) + 8 := natEnc_fftCap_le c.2.1 c.2.2
      have hS0 : (natEnc s0.1).length ≤ L := by simp only [L, rawStateEnc, pairBitEnc_length]; omega
      have hPars : (natEnc c.1.1.1).length ≤ L ∧ (natEnc c.1.1.2.2).length ≤ L ∧ (natEnc c.1.2.2).length ≤ L := by
        simp only [L, twL5bCtxEnc, nat2Enc, pairBitEnc_length]; omega
      have h8 : (natEnc 8).length ≤ 8 := natEnc_length_le_self 8
      have h1 : (natEnc 1).length ≤ 1 := natEnc_length_le_self 1
      refine ⟨by simp, ?_, by simp only [pow_one]; omega, ?_, ?_⟩
      · rw [List.length_append]
        have hx := rangeFromCap_len_le (c.1.2.2 + (i0 + k) * c.1.1.2.2) c.1.1.2.2 c.2.1 c.2.2
        have hy := rangeFromCap_len_le (s0.1 + k * min c.1.1.2.2 (fftCap c.2.1 c.2.2)) c.1.1.2.2 c.2.1 c.2.2
        omega
      · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · simp only [pow_one]; omega
        · simp only [pow_one]; omega
        · simp only [pow_one]; omega
        · simp only [pow_one]; omega
        · simp only [pow_one]; omega
        · have hm := natEnc_length_mono (Nat.min_le_right (natPowMod c.1.2.1 (((i0 + k) / c.1.1.2.1) * ((i0 + k) % c.1.1.2.1)) c.1.1.1) c.1.1.1)
          simp only [pow_one]; omega
      · intro w hw; rw [List.mem_append] at hw
        rcases hw with hw1 | hw2
        · have hm0 := natEnc_length_mono (rangeFromCap_mem_le hw1)
          have hm1 := natEnc_length_add_le (c.1.2.2 + (i0 + k) * c.1.1.2.2) (fftCap c.2.1 c.2.2)
          have hm2 := natEnc_length_add_le c.1.2.2 ((i0 + k) * c.1.1.2.2)
          have hm3 := natEnc_length_mul_le (i0 + k) c.1.1.2.2
          have hik := natEnc_length_mono (show i0 + k ≤ fftCap c.2.1 c.2.2 by omega)
          simp only [pow_one]; omega
        · have hle := rangeFromCap_mem_le hw2
          have hkm : k * min c.1.1.2.2 (fftCap c.2.1 c.2.2) ≤ fftCap c.2.1 c.2.2 * fftCap c.2.1 c.2.2 :=
            Nat.mul_le_mul (by omega) (Nat.min_le_right _ _)
          have hm0 := natEnc_length_mono (show w ≤ s0.1 + (fftCap c.2.1 c.2.2 * fftCap c.2.1 c.2.2 + fftCap c.2.1 c.2.2) by omega)
          have hm1 := natEnc_length_add_le s0.1 (fftCap c.2.1 c.2.2 * fftCap c.2.1 c.2.2 + fftCap c.2.1 c.2.2)
          have hm2 := natEnc_length_add_le (fftCap c.2.1 c.2.2 * fftCap c.2.1 c.2.2) (fftCap c.2.1 c.2.2)
          have hm3 := natEnc_length_mul_le (fftCap c.2.1 c.2.2) (fftCap c.2.1 c.2.2)
          simp only [pow_one]; omega⟩
attribute [irreducible] ptmTwiddleL5bLoop

lemma ptmTwiddleL5bLoop_eq (p R₂ w ηVal base5a : ℕ) (ref : List ℕ × ℕ) (s : RawState) (N : ℕ)
    (hp : 1 ≤ p) (hN : N ≤ fftCap ref.1 ref.2) (hw : w ≤ fftCap ref.1 ref.2) :
    (if N ≤ fftCap ref.1 ref.2 then
      countedIter (fun k (ctx : twL5bCtx) (st : RawState) =>
        (st.1 + min ctx.1.1.2.2 (fftCap ctx.2.1 ctx.2.2),
          st.2 ++ [((8, [ctx.1.1.1, 1, ctx.1.1.2.2, ctx.1.1.2.2, 1,
            min (natPowMod ctx.1.2.1 ((k / ctx.1.1.2.1) * (k % ctx.1.1.2.1)) ctx.1.1.1) ctx.1.1.1]),
            rangeFromCap (ctx.1.2.2 + k * ctx.1.1.2.2) ctx.1.1.2.2 ctx.2.1 ctx.2.2 ++
            rangeFromCap st.1 ctx.1.1.2.2 ctx.2.1 ctx.2.2)]))
        (((p, (R₂, w)), (ηVal, base5a)), ref) s N
      else s) =
    rawTwiddleL5bLoop p R₂ w ηVal base5a s N := by
  rw [ite_eq_left hN]
  induction N with
  | zero => rfl
  | succ k ih =>
    rw [countedIter, ih (by omega), rawTwiddleL5bLoop]; dsimp only
    have htw : min (natPowMod ηVal (k / R₂ * (k % R₂)) p) p = natPowMod ηVal (k / R₂ * (k % R₂)) p := by
      rw [natPowMod_eq_pow_mod (by omega)]
      exact min_eq_left (le_of_lt (Nat.mod_lt _ (by omega)))
    rw [htw, min_eq_left hw]; unfold rangeFromCap; simp only [ite_eq_left hw]

/-! ## Section 4: `ptmDftL5cLoop` (Stage L5c) -/

def dftL5cXFlat (R₁ R₂ w k base5b : ℕ) (ref : List ℕ × ℕ) : List ℕ :=
  if R₁ ≤ fftCap ref.1 ref.2 then
    countedIter (fun k₁ (c : (ℕ × (ℕ × ℕ)) × (ℕ × (List ℕ × ℕ))) acc =>
      acc ++ rangeFromCap (c.2.1 + (k₁ * c.1.1 + c.1.2.2) * c.1.2.1) c.1.2.1 c.2.2.1 c.2.2.2)
      ((R₂, (w, k)), (base5b, ref)) [] R₁
  else []

private lemma dftL5cXFlat_eq (R₁ R₂ w k base5b : ℕ) (ref : List ℕ × ℕ)
    (hR1 : R₁ ≤ fftCap ref.1 ref.2) (hw : w ≤ fftCap ref.1 ref.2) :
    dftL5cXFlat R₁ R₂ w k base5b ref =
      (List.range R₁).flatMap (fun k₁ => rangeFrom (base5b + (k₁ * R₂ + k) * w) w) := by
  unfold dftL5cXFlat; rw [ite_eq_left hR1]
  induction R₁ with
  | zero => rfl
  | succ r ih =>
    rw [countedIter, ih (by omega), List.range_succ, List.flatMap_append, List.flatMap_singleton]
    dsimp only; unfold rangeFromCap; simp only [ite_eq_left hw]

private lemma dftL5cXFlat_len_mem (R₁ R₂ w k base5b : ℕ) (ref : List ℕ × ℕ) :
    (dftL5cXFlat R₁ R₂ w k base5b ref).length ≤ fftCap ref.1 ref.2 * fftCap ref.1 ref.2 ∧
    (∀ u ∈ dftL5cXFlat R₁ R₂ w k base5b ref,
      u ≤ base5b + (fftCap ref.1 ref.2 * R₂ + k) * w + fftCap ref.1 ref.2) := by
  unfold dftL5cXFlat; split_ifs with hcap
  · suffices ∀ n ≤ fftCap ref.1 ref.2,
      (countedIter (fun k₁ (c : (ℕ × (ℕ × ℕ)) × (ℕ × (List ℕ × ℕ))) acc =>
        acc ++ rangeFromCap (c.2.1 + (k₁ * c.1.1 + c.1.2.2) * c.1.2.1) c.1.2.1 c.2.2.1 c.2.2.2)
        ((R₂, (w, k)), (base5b, ref)) [] n).length ≤ n * fftCap ref.1 ref.2 ∧
      (∀ u ∈ countedIter (fun k₁ (c : (ℕ × (ℕ × ℕ)) × (ℕ × (List ℕ × ℕ))) acc =>
        acc ++ rangeFromCap (c.2.1 + (k₁ * c.1.1 + c.1.2.2) * c.1.2.1) c.1.2.1 c.2.2.1 c.2.2.2)
        ((R₂, (w, k)), (base5b, ref)) [] n,
        u ≤ base5b + (fftCap ref.1 ref.2 * R₂ + k) * w + fftCap ref.1 ref.2) by
      have h := this R₁ hcap; exact ⟨le_trans h.1 (Nat.mul_le_mul_right _ hcap), h.2⟩
    intro n hn; induction n with
    | zero => simp [countedIter]
    | succ m ih =>
      have ihm := ih (by omega)
      simp only [countedIter, List.length_append, List.mem_append]
      have hl := rangeFromCap_len_le (base5b + (m * R₂ + k) * w) w ref.1 ref.2
      have hmul : (m + 1) * fftCap ref.1 ref.2 = m * fftCap ref.1 ref.2 + fftCap ref.1 ref.2 := by ring
      refine ⟨by omega, fun u hu => ?_⟩
      rcases hu with h1 | h2
      · exact ihm.2 u h1
      · have hm := rangeFromCap_mem_le h2
        have hmul : (m * R₂ + k) * w ≤ (fftCap ref.1 ref.2 * R₂ + k) * w :=
          Nat.mul_le_mul_right w (Nat.add_le_add_right (Nat.mul_le_mul_right R₂ (by omega)) k)
        omega
  · simp

private abbrev l5cXCtxE := pairBitEnc (pairBitEnc natEnc nat2Enc)
  (pairBitEnc natEnc (pairBitEnc natListBitEnc natEnc))

private noncomputable def ptmDftL5cXFlat :
    PTM2 (pairBitEnc natEnc l5cXCtxE) natListBitEnc
      (fun p => dftL5cXFlat p.1 p.2.1.1 p.2.1.2.1 p.2.1.2.2 p.2.2.1 p.2.2.2) := by
  let refE := pairBitEnc natListBitEnc natEnc
  let mK1 := PTM2.fst natEnc (pairBitEnc l5cXCtxE natListBitEnc)
  let mCS := PTM2.snd natEnc (pairBitEnc l5cXCtxE natListBitEnc)
  let mC := mCS.comp (PTM2.fst l5cXCtxE natListBitEnc)
  let mAcc := mCS.comp (PTM2.snd l5cXCtxE natListBitEnc)
  let mA := mC.comp (PTM2.fst (pairBitEnc natEnc nat2Enc) (pairBitEnc natEnc refE))
  let mB := mC.comp (PTM2.snd (pairBitEnc natEnc nat2Enc) (pairBitEnc natEnc refE))
  let mR2 := mA.comp (PTM2.fst natEnc nat2Enc)
  let mW := (mA.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let mK := (mA.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let mBase := mB.comp (PTM2.fst natEnc refE); let mRef := mB.comp (PTM2.snd natEnc refE)
  let mOff := ((((mK1.pair mR2).comp PTM2.natMul).pair mK).comp PTM2.natAdd).pair mW |>.comp PTM2.natMul
  let mChunk := (((mBase.pair mOff).comp PTM2.natAdd).pair mW).pair mRef |>.comp ptmRangeCapped
  let mStep := (mAcc.pair mChunk).comp (PTM2.listAppend natEnc 0)
  let mCap : PTM2 l5cXCtxE natEnc (fun c => fftCap c.2.2.1 c.2.2.2) :=
    ((PTM2.snd (pairBitEnc natEnc nat2Enc) (pairBitEnc natEnc refE)).comp (PTM2.snd natEnc refE)).comp ptmFftCap
  let mIter := ptmCountedIter l5cXCtxE natListBitEnc
    (fun k₁ (c : (ℕ × (ℕ × ℕ)) × (ℕ × (List ℕ × ℕ))) acc =>
      acc ++ rangeFromCap (c.2.1 + (k₁ * c.1.1 + c.1.2.2) * c.1.2.1) c.1.2.1 c.2.2.1 c.2.2.2)
    (fun c => fftCap c.2.2.1 c.2.2.2) mStep mCap
    ⟨9, 2, fun c => by
      set L := (l5cXCtxE c).length + 1
      have hL1 : 1 ≤ L := Nat.succ_pos _
      have hL2 : L ≤ L ^ 2 := by simpa using Nat.pow_le_pow_right hL1 (show 1 ≤ 2 by omega)
      have hfc : fftCap c.2.2.1 c.2.2.2 ≤ 8 * ((refE c.2.2).length + 1) ^ 2 := fftCap_le_sq c.2.2.1 c.2.2.2
      have hsub : (refE c.2.2).length + 1 ≤ L := by simp only [L, l5cXCtxE, refE, pairBitEnc_length]; omega
      have hsq : 8 * ((refE c.2.2).length + 1) ^ 2 ≤ 8 * L ^ 2 :=
        Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hsub 2)
      omega⟩
    ⟨400, 3, fun c s0 i0 k hk => by
      set L := (l5cXCtxE c).length + (natListBitEnc s0).length + 1
      have hL1 : 1 ≤ L := Nat.succ_pos _
      have hL2 : L ≤ L ^ 2 := by simpa using Nat.pow_le_pow_right hL1 (show 1 ≤ 2 by omega)
      have hL3 : L ^ 2 ≤ L ^ 3 := Nat.pow_le_pow_right hL1 (show 2 ≤ 3 by omega)
      have hRef : (refE c.2.2).length + 1 ≤ L := by simp only [L, l5cXCtxE, refE, pairBitEnc_length]; omega
      have hfc : fftCap c.2.2.1 c.2.2.2 ≤ 8 * L ^ 2 :=
        le_trans (fftCap_le_sq c.2.2.1 c.2.2.2) (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hRef 2))
      have hcapB : (natEnc (fftCap c.2.2.1 c.2.2.2)).length ≤ 2 * ((refE c.2.2).length + 1) + 8 := natEnc_fftCap_le c.2.2.1 c.2.2.2
      have hPars : (natEnc c.1.1).length ≤ L ∧ (natEnc c.1.2.1).length ≤ L ∧
          (natEnc c.1.2.2).length ≤ L ∧ (natEnc c.2.1).length ≤ L := by
        simp only [L, l5cXCtxE, nat2Enc, pairBitEnc_length]; omega
      have hchunk := natListBitEnc_len_of_bits
        (rangeFromCap (c.2.1 + ((i0 + k) * c.1.1 + c.1.2.2) * c.1.2.1) c.1.2.1 c.2.2.1 c.2.2.2)
        (20 * L) (fun u hu => by
          have hm0 := natEnc_length_mono (rangeFromCap_mem_le hu)
          have hm1 := natEnc_length_add_le (c.2.1 + ((i0 + k) * c.1.1 + c.1.2.2) * c.1.2.1) (fftCap c.2.2.1 c.2.2.2)
          have hm2 := natEnc_length_add_le c.2.1 (((i0 + k) * c.1.1 + c.1.2.2) * c.1.2.1)
          have hm3 := natEnc_length_mul_le ((i0 + k) * c.1.1 + c.1.2.2) c.1.2.1
          have hm4 := natEnc_length_add_le ((i0 + k) * c.1.1) c.1.2.2
          have hm5 := natEnc_length_mul_le (i0 + k) c.1.1
          have hik := natEnc_length_mono (show i0 + k ≤ fftCap c.2.2.1 c.2.2.2 by omega)
          omega)
      have hclen := rangeFromCap_len_le (c.2.1 + ((i0 + k) * c.1.1 + c.1.2.2) * c.1.2.1) c.1.2.1 c.2.2.1 c.2.2.2
      have hmul : (rangeFromCap (c.2.1 + ((i0 + k) * c.1.1 + c.1.2.2) * c.1.2.1) c.1.2.1 c.2.2.1 c.2.2.2).length *
          (2 * (20 * L) + 2) ≤ (8 * L ^ 2) * (40 * L + 2) := Nat.mul_le_mul (by omega) (by omega)
      have hexp : (8 * L ^ 2) * (40 * L + 2) = 320 * L ^ 3 + 16 * L ^ 2 := by ring
      have happ := natListBitEnc_append_len
        (countedIterFrom (fun k₁ (c : (ℕ × (ℕ × ℕ)) × (ℕ × (List ℕ × ℕ))) acc =>
          acc ++ rangeFromCap (c.2.1 + (k₁ * c.1.1 + c.1.2.2) * c.1.2.1) c.1.2.1 c.2.2.1 c.2.2.2) c i0 k s0)
        (rangeFromCap (c.2.1 + ((i0 + k) * c.1.1 + c.1.2.2) * c.1.2.1) c.1.2.1 c.2.2.1 c.2.2.2)
      omega⟩
  let inE := pairBitEnc natEnc l5cXCtxE
  exact (((PTM2.fst natEnc l5cXCtxE).pair ((PTM2.snd natEnc l5cXCtxE).pair (PTM2.listNil inE natEnc))).comp mIter).weaken
    (fun p => rfl)
attribute [irreducible] ptmDftL5cXFlat

abbrev dftL5cCtx := ((ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (List ℕ × ℕ)
abbrev dftL5cCtxEnc : dftL5cCtx → List Bool :=
  pairBitEnc (pairBitEnc (pairBitEnc natEnc nat2Enc) (pairBitEnc nat2Enc nat2Enc))
    (pairBitEnc natListBitEnc natEnc)

/-- `PTM2` mirror of `rawDftL5cLoop` (exact when `N, R₁, w, R₁ * w ≤ fftCap ref.1 ref.2`). -/
noncomputable def ptmDftL5cLoop :
    PTM2 (pairBitEnc natEnc (pairBitEnc dftL5cCtxEnc rawStateEnc)) rawStateEnc
      (fun q =>
        let c := q.2.1
        if q.1 ≤ fftCap c.2.1 c.2.2 then
          countedIter (fun k (ctx : dftL5cCtx) (s : RawState) =>
            let p := ctx.1.1.1; let R₁ := ctx.1.1.2.1; let R₂ := ctx.1.1.2.2
            let w := ctx.1.2.1.1; let η₂ := ctx.1.2.1.2
            let D_inv := ctx.1.2.2.1; let base5b := ctx.1.2.2.2
            let xFlat := dftL5cXFlat R₁ R₂ w k base5b ctx.2
            let yFlat := rangeFromCap s.1 (R₁ * w) ctx.2.1 ctx.2.2
            (s.1 + min (R₁ * w) (fftCap ctx.2.1 ctx.2.2),
              s.2 ++ [((8, [p, R₁, w, w, η₂, D_inv]), xFlat ++ yFlat)]))
            c q.2.2 q.1
        else q.2.2) := by
  let refE := pairBitEnc natListBitEnc natEnc
  let gE := pairBitEnc natEnc (pairBitEnc dftL5cCtxEnc natEnc)
  let mK := PTM2.fst natEnc (pairBitEnc dftL5cCtxEnc natEnc)
  let mCN := PTM2.snd natEnc (pairBitEnc dftL5cCtxEnc natEnc)
  let mC := mCN.comp (PTM2.fst dftL5cCtxEnc natEnc)
  let mNW := mCN.comp (PTM2.snd dftL5cCtxEnc natEnc)
  let mL := mC.comp (PTM2.fst (pairBitEnc (pairBitEnc natEnc nat2Enc) (pairBitEnc nat2Enc nat2Enc)) refE)
  let mRef := mC.comp (PTM2.snd (pairBitEnc (pairBitEnc natEnc nat2Enc) (pairBitEnc nat2Enc nat2Enc)) refE)
  let mA := mL.comp (PTM2.fst (pairBitEnc natEnc nat2Enc) (pairBitEnc nat2Enc nat2Enc))
  let mB := mL.comp (PTM2.snd (pairBitEnc natEnc nat2Enc) (pairBitEnc nat2Enc nat2Enc))
  let mP := mA.comp (PTM2.fst natEnc nat2Enc)
  let mR1 := (mA.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let mR2 := (mA.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let mW := (mB.comp (PTM2.fst nat2Enc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let mEta2 := (mB.comp (PTM2.fst nat2Enc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let mDinv := (mB.comp (PTM2.snd nat2Enc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let mBase := (mB.comp (PTM2.snd nat2Enc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let mParams := (mP.pair (mR1.pair (mW.pair (mW.pair (mEta2.pair mDinv))))).comp ptmList6
  let mXFlat := (mR1.pair ((mR2.pair (mW.pair mK)).pair (mBase.pair mRef))).comp ptmDftL5cXFlat
  let mYFlat := ((mNW.pair ((mR1.pair mW).comp PTM2.natMul)).pair mRef).comp ptmRangeCapped
  let mGate := ((PTM2.const gE natEnc 8).pair mParams).pair ((mXFlat.pair mYFlat).comp (PTM2.listAppend natEnc 0))
  let mCap : PTM2 dftL5cCtxEnc natEnc (fun c => fftCap c.2.1 c.2.2) :=
    (PTM2.snd (pairBitEnc (pairBitEnc natEnc nat2Enc) (pairBitEnc nat2Enc nat2Enc)) refE).comp ptmFftCap
  let mDw : PTM2 dftL5cCtxEnc natEnc (fun c => c.1.1.2.1 * c.1.2.1.1) :=
    let mL0 := PTM2.fst (pairBitEnc (pairBitEnc natEnc nat2Enc) (pairBitEnc nat2Enc nat2Enc)) refE
    let mR10 := ((mL0.comp (PTM2.fst (pairBitEnc natEnc nat2Enc) (pairBitEnc nat2Enc nat2Enc))).comp
      (PTM2.snd natEnc nat2Enc)).comp (PTM2.fst natEnc natEnc)
    let mW0 := ((mL0.comp (PTM2.snd (pairBitEnc natEnc nat2Enc) (pairBitEnc nat2Enc nat2Enc))).comp
      (PTM2.fst nat2Enc nat2Enc)).comp (PTM2.fst natEnc natEnc)
    (mR10.pair mW0).comp PTM2.natMul
  refine ptmSingleGateLoop dftL5cCtxEnc (fun c => fftCap c.2.1 c.2.2)
    (fun c => c.1.1.2.1 * c.1.2.1.1)
    (fun k ctx nw =>
      ((8, [ctx.1.1.1, ctx.1.1.2.1, ctx.1.2.1.1, ctx.1.2.1.1, ctx.1.2.1.2, ctx.1.2.2.1]),
        dftL5cXFlat ctx.1.1.2.1 ctx.1.1.2.2 ctx.1.2.1.1 k ctx.1.2.2.2 ctx.2 ++
        rangeFromCap nw (ctx.1.1.2.1 * ctx.1.2.1.1) ctx.2.1 ctx.2.2))
    mCap mDw mGate
    ⟨9, 2, fun c => by
      set L := (dftL5cCtxEnc c).length + 1
      have hL1 : 1 ≤ L := Nat.succ_pos _
      have hL2 : L ≤ L ^ 2 := by simpa using Nat.pow_le_pow_right hL1 (show 1 ≤ 2 by omega)
      have hfc : fftCap c.2.1 c.2.2 ≤ 8 * ((refE c.2).length + 1) ^ 2 := fftCap_le_sq c.2.1 c.2.2
      have hsub : (refE c.2).length + 1 ≤ L := by simp only [L, dftL5cCtxEnc, refE, pairBitEnc_length]; omega
      have hsq : 8 * ((refE c.2).length + 1) ^ 2 ≤ 8 * L ^ 2 :=
        Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hsub 2)
      omega⟩
    ⟨80, 4, 24, 1, fun c s0 i0 k hk => by
      dsimp only
      set Lc := (dftL5cCtxEnc c).length + 1
      set L := (dftL5cCtxEnc c).length + (rawStateEnc s0).length + 1
      have hLc1 : 1 ≤ Lc := Nat.succ_pos _
      have hLc24 : Lc ^ 2 ≤ Lc ^ 4 := Nat.pow_le_pow_right hLc1 (show 2 ≤ 4 by omega)
      have hRefLc : (refE c.2).length + 1 ≤ Lc := by simp only [Lc, dftL5cCtxEnc, refE, pairBitEnc_length]; omega
      have hfcLc : fftCap c.2.1 c.2.2 ≤ 8 * Lc ^ 2 :=
        le_trans (fftCap_le_sq c.2.1 c.2.2) (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hRefLc 2))
      have hX := dftL5cXFlat_len_mem c.1.1.2.1 c.1.1.2.2 c.1.2.1.1 (i0 + k) c.1.2.2.2 c.2
      have hYlen := rangeFromCap_len_le (s0.1 + k * min (c.1.1.2.1 * c.1.2.1.1) (fftCap c.2.1 c.2.2))
        (c.1.1.2.1 * c.1.2.1.1) c.2.1 c.2.2
      have hcapB : (natEnc (fftCap c.2.1 c.2.2)).length ≤ 2 * ((refE c.2).length + 1) + 8 := natEnc_fftCap_le c.2.1 c.2.2
      have hS0 : (natEnc s0.1).length ≤ L := by simp only [L, rawStateEnc, pairBitEnc_length]; omega
      have hPars : (natEnc c.1.1.1).length ≤ L ∧ (natEnc c.1.1.2.1).length ≤ L ∧
          (natEnc c.1.1.2.2).length ≤ L ∧ (natEnc c.1.2.1.1).length ≤ L ∧
          (natEnc c.1.2.1.2).length ≤ L ∧ (natEnc c.1.2.2.1).length ≤ L ∧
          (natEnc c.1.2.2.2).length ≤ L := by
        simp only [L, dftL5cCtxEnc, nat2Enc, pairBitEnc_length]; omega
      have h8 : (natEnc 8).length ≤ 8 := natEnc_length_le_self 8
      refine ⟨by simp, ?_, by simp only [pow_one]; omega, ?_, ?_⟩
      · rw [List.length_append]
        have hsq : fftCap c.2.1 c.2.2 * fftCap c.2.1 c.2.2 ≤ (8 * Lc ^ 2) * (8 * Lc ^ 2) :=
          Nat.mul_le_mul hfcLc hfcLc
        have hexp : (8 * Lc ^ 2) * (8 * Lc ^ 2) = 64 * Lc ^ 4 := by ring
        omega
      · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [pow_one]; omega)
      · intro w hw; rw [List.mem_append] at hw
        rcases hw with hw1 | hw2
        · have hm0 := natEnc_length_mono (hX.2 w hw1)
          have hm1 := natEnc_length_add_le (c.1.2.2.2 + (fftCap c.2.1 c.2.2 * c.1.1.2.2 + (i0 + k)) * c.1.2.1.1) (fftCap c.2.1 c.2.2)
          have hm2 := natEnc_length_add_le c.1.2.2.2 ((fftCap c.2.1 c.2.2 * c.1.1.2.2 + (i0 + k)) * c.1.2.1.1)
          have hm3 := natEnc_length_mul_le (fftCap c.2.1 c.2.2 * c.1.1.2.2 + (i0 + k)) c.1.2.1.1
          have hm4 := natEnc_length_add_le (fftCap c.2.1 c.2.2 * c.1.1.2.2) (i0 + k)
          have hm5 := natEnc_length_mul_le (fftCap c.2.1 c.2.2) c.1.1.2.2
          have hik := natEnc_length_mono (show i0 + k ≤ fftCap c.2.1 c.2.2 by omega)
          simp only [pow_one]; omega
        · have hle := rangeFromCap_mem_le hw2
          have hkm : k * min (c.1.1.2.1 * c.1.2.1.1) (fftCap c.2.1 c.2.2) ≤ fftCap c.2.1 c.2.2 * fftCap c.2.1 c.2.2 :=
            Nat.mul_le_mul (by omega) (Nat.min_le_right _ _)
          have hm0 := natEnc_length_mono (show w ≤ s0.1 + (fftCap c.2.1 c.2.2 * fftCap c.2.1 c.2.2 + fftCap c.2.1 c.2.2) by omega)
          have hm1 := natEnc_length_add_le s0.1 (fftCap c.2.1 c.2.2 * fftCap c.2.1 c.2.2 + fftCap c.2.1 c.2.2)
          have hm2 := natEnc_length_add_le (fftCap c.2.1 c.2.2 * fftCap c.2.1 c.2.2) (fftCap c.2.1 c.2.2)
          have hm3 := natEnc_length_mul_le (fftCap c.2.1 c.2.2) (fftCap c.2.1 c.2.2)
          simp only [pow_one]; omega⟩
attribute [irreducible] ptmDftL5cLoop

lemma ptmDftL5cLoop_eq (p R₁ R₂ w η₂ D_inv base5b : ℕ) (ref : List ℕ × ℕ) (s : RawState) (N : ℕ)
    (hN : N ≤ fftCap ref.1 ref.2) (hR1 : R₁ ≤ fftCap ref.1 ref.2)
    (hw : w ≤ fftCap ref.1 ref.2) (hR1w : R₁ * w ≤ fftCap ref.1 ref.2) :
    (if N ≤ fftCap ref.1 ref.2 then
      countedIter (fun k (ctx : dftL5cCtx) (st : RawState) =>
        (st.1 + min (ctx.1.1.2.1 * ctx.1.2.1.1) (fftCap ctx.2.1 ctx.2.2),
          st.2 ++ [((8, [ctx.1.1.1, ctx.1.1.2.1, ctx.1.2.1.1, ctx.1.2.1.1, ctx.1.2.1.2, ctx.1.2.2.1]),
            dftL5cXFlat ctx.1.1.2.1 ctx.1.1.2.2 ctx.1.2.1.1 k ctx.1.2.2.2 ctx.2 ++
            rangeFromCap st.1 (ctx.1.1.2.1 * ctx.1.2.1.1) ctx.2.1 ctx.2.2)]))
        (((p, (R₁, R₂)), ((w, η₂), (D_inv, base5b))), ref) s N
      else s) =
    rawDftL5cLoop p R₁ R₂ w η₂ D_inv base5b s N := by
  rw [ite_eq_left hN]
  induction N with
  | zero => rfl
  | succ k ih =>
    rw [countedIter, ih (by omega), rawDftL5cLoop]; dsimp only
    rw [dftL5cXFlat_eq R₁ R₂ w k base5b ref hR1 hw, min_eq_left hR1w]
    unfold rangeFromCap; simp only [ite_eq_left hR1w]

end PrimeDirichletTM2.TM2.SubexpLeastPrime
