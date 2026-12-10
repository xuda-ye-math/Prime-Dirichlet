import PrimeDirichletTM2.AffineCounting.CoupledTermEvalTM2
import PrimeDirichletTM2.SubexpLeastPrime.PiJSigmaEvalTM2

/-!
# Three-Level Subexponential `FinTM2` Accumulator Loops (`CoupledSubsetLoopTM2`)

Reuses `SubexpLeastPrime.subexp_sumLoop_tm2` three times to assemble the full coupled
accumulator `coupledTotalAccInt M₀ _ p` on `encodeCoupledEvalInput`:

1. **Loop 1 (`coupledBoxAccMachine_exists`)**: sums `coupledTermInt a qIdx` over
   `qIdx < coupledQuadTotalCard a.mask a.ℓd (coupledPquad r a.M')` to produce `coupledBoxAccInt a`.
2. **Loop 2 (`coupledSubsetAccMachine_exists`)**: sums `coupledBoxAccInt` over
   `bIdx < coupledBoxTotalCount mask M'` (decoding `(ℓd, ℓm, ℓy)` via `ptmDecodeBoxLists`) to
   produce `coupledSubsetAccInt M₀ _ p mask hMask`.
3. **Loop 3 (`coupledTotalAccMachine_exists`)**: sums over all `2^r - 1` non-empty subset
   bitmasks `mIdx < 2^r - 1`, left-shifting each subset accumulator by `E_* - E_I` via
   `tmIntShiftL`, and absorbs `r * (x.M + 1 + M₀)` into `x.M` via `subexp_time_absorb` to obtain
   bit time `≤ 2^(C_t * x.M / √(log x.M))` and working space `≤ C_s * x.M ^ d_s`.
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory PrimeDirichletTM2.QuadratureMath
open PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines PrimeDirichletTM2.TM2.BTNEngine
open PrimeDirichletTM2.TM2.ArithSubroutines PrimeDirichletTM2.TM2.SubexpLeastPrime
open PrimeDirichletTM2.TM2.MultSummatory

namespace PrimeDirichletTM2.TM2.AffineCounting

set_option Elab.async false

/-! ## Section 0: Shared Subexponential Composition Arithmetic Helper -/

private lemma subexp_comp_arith {t_all t_sub A_tb A_os A_ot d_tb D_os D_ot s : ℕ} {c_t : ℝ}
    (hc : 0 < c_t) (hs2 : 2 ≤ s) (h1 : D_os ≤ D_ot) (h2 : d_tb ≤ D_ot)
    (hAot : 4 * A_tb + A_os ≤ A_ot)
    (hSplit : t_all ≤ 4 * t_sub + A_os * s ^ D_os)
    (hSub : (t_sub : ℝ) ≤ (A_tb : ℝ) * (s : ℝ) ^ d_tb *
      (2 : ℝ) ^ (c_t * (s : ℝ) / Real.sqrt (Real.log (s : ℝ)))) :
    (t_all : ℝ) ≤ (A_ot : ℝ) * (s : ℝ) ^ D_ot *
      (2 : ℝ) ^ (c_t * (s : ℝ) / Real.sqrt (Real.log (s : ℝ))) := by
  have hExpGe1 : (1 : ℝ) ≤ (2 : ℝ) ^ (c_t * (s : ℝ) / Real.sqrt (Real.log (s : ℝ))) :=
    one_le_two_rpow_subexp hc hs2
  have hs1R : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
  set E := (s : ℝ) ^ D_ot * (2 : ℝ) ^ (c_t * (s : ℝ) / Real.sqrt (Real.log (s : ℝ)))
  have hE_nn : 0 ≤ E := by positivity
  have hSub_r : (t_sub : ℝ) ≤ (A_tb : ℝ) * E := by
    have hp := pow_le_pow_right₀ hs1R h2
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity : (0 : ℝ) ≤ (A_tb : ℝ)))
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (c_t * (s : ℝ) / Real.sqrt (Real.log (s : ℝ))))
    simpa only [E, mul_assoc] using le_trans hSub hmul
  have hPoly_r : (A_os : ℝ) * (s : ℝ) ^ D_os ≤ (A_os : ℝ) * E := by
    have hp := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs1R h1) (by positivity : (0 : ℝ) ≤ (A_os : ℝ))
    calc (A_os : ℝ) * (s : ℝ) ^ D_os ≤ (A_os : ℝ) * (s : ℝ) ^ D_ot * 1 := by simpa only [mul_one] using hp
      _ ≤ (A_os : ℝ) * (s : ℝ) ^ D_ot * (2 : ℝ) ^ (c_t * (s : ℝ) / Real.sqrt (Real.log (s : ℝ))) :=
        mul_le_mul_of_nonneg_left hExpGe1 (by positivity)
      _ = (A_os : ℝ) * E := by dsimp only [E]; ring
  have hSplitR : (t_all : ℝ) ≤ 4 * (t_sub : ℝ) + (A_os : ℝ) * (s : ℝ) ^ D_os := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hSplit
  have hAotR : 4 * (A_tb : ℝ) + (A_os : ℝ) ≤ (A_ot : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hAot
  calc (t_all : ℝ) ≤ 4 * (t_sub : ℝ) + (A_os : ℝ) * (s : ℝ) ^ D_os := hSplitR
    _ ≤ 4 * ((A_tb : ℝ) * E) + (A_os : ℝ) * E :=
        add_le_add (mul_le_mul_of_nonneg_left hSub_r (by norm_num)) hPoly_r
    _ = (4 * (A_tb : ℝ) + (A_os : ℝ)) * E := by ring
    _ ≤ (A_ot : ℝ) * E := mul_le_mul_of_nonneg_right hAotR hE_nn
    _ = (A_ot : ℝ) * (s : ℝ) ^ D_ot * (2 : ℝ) ^ (c_t * (s : ℝ) / Real.sqrt (Real.log (s : ℝ))) := by
        dsimp only [E]; ring

/-! ## Section 1: Loop 1 — `coupledBoxAccInt` Machine (`coupledBoxAccMachine_exists`) -/

private abbrev boxJmE := pairBitEnc BTNEngine.natListBitEnc natEnc
private abbrev boxA1E := pairBitEnc (fun l : List Bool => l) boxJmE
private abbrev boxL3E := pairBitEnc BTNEngine.natListBitEnc (pairBitEnc BTNEngine.natListBitEnc BTNEngine.natListBitEnc)
private abbrev boxA2E := pairBitEnc boolListBitEnc boxL3E
private abbrev boxHdrE := pairBitEnc boxA1E boxA2E

private noncomputable def ptmBoxCoupledQuadCard (r M₀ : ℕ) :
    PTM2 (eCoupledBoxInst (r := r) (M₀ := M₀)) natEnc
      (fun a => coupledQuadTotalCard a.mask a.ℓd (coupledPquad r a.M')) :=
  let mHdr := PTM2.pullback (PTM2.fst boxHdrE boolListBitEnc)
    (fun a : CoupledBoxInstance r M₀ =>
      (((encodeAffineSpec a.x, (List.ofFn a.j, a.M')),
        (List.ofFn a.mask, (List.ofFn a.ℓd, (List.ofFn a.ℓm, List.ofFn a.ℓy)))),
       List.replicate a.M' false)) _ (fun _ => rfl)
  let mM' := ((mHdr.comp (PTM2.fst boxA1E boxA2E)).comp (PTM2.snd (fun l : List Bool => l) boxJmE)).comp
    (PTM2.snd BTNEngine.natListBitEnc natEnc)
  let mA2 := mHdr.comp (PTM2.snd boxA1E boxA2E)
  let mMask := mA2.comp (PTM2.fst boolListBitEnc boxL3E)
  let mLds := (mA2.comp (PTM2.snd boolListBitEnc boxL3E)).comp
    (PTM2.fst BTNEngine.natListBitEnc (pairBitEnc BTNEngine.natListBitEnc BTNEngine.natListBitEnc))
  let mPq := ((PTM2.const (eCoupledBoxInst (r := r) (M₀ := M₀)) natEnc (10 * r)).pair mM').comp PTM2.natMul
  ((mMask.pair mLds).pair mPq).comp (ptmCoupledQuadCardAux r) |>.weaken (fun _ => rfl)
attribute [irreducible] ptmBoxCoupledQuadCard

/-- **Loop 1 Machine**: computes `coupledBoxAccInt a` for every dyadic box
`a : CoupledBoxInstance r M₀` in subexponential time in `r * a.M'` and polynomial space. -/
theorem coupledBoxAccMachine_exists (r : ℕ) (hr : 1 ≤ r)
    (hBTN : Model.BTNOracleTM2) (hL : Model.UnconditionalLinnik5) :
    ∃ (M₀ : ℕ), 1024 ≤ M₀ ∧ 16 * r ≤ M₀ ∧
      ∃ (M_box : TM2Spec (eCoupledBoxInst (r := r) (M₀ := M₀)) intBitEnc coupledBoxAccInt)
        (c_t : ℝ) (A_t d_t A_s d_s : ℕ),
        0 < c_t ∧ 1 ≤ A_t ∧ 1 ≤ A_s ∧
        ∀ a : CoupledBoxInstance r M₀,
          (M_box.timeOf a : ℝ) ≤ (A_t : ℝ) * ((r * a.M' : ℕ) : ℝ) ^ d_t *
            (2 : ℝ) ^ (c_t * ((r * a.M' : ℕ) : ℝ) / Real.sqrt (Real.log ((r * a.M' : ℕ) : ℝ))) ∧
          M_box.spaceOf a ≤ A_s * (r * a.M') ^ d_s := by
  obtain ⟨M₀, hM₀, hrM₀, M_term, c_t, A_t0, d_t0, A_s0, d_s0, hc, hAt0, hAs0, hTerm⟩ :=
    coupledTermMachine_exists r hr hBTN hL
  have hM16 : 16 ≤ M₀ := by omega
  let N : CoupledBoxInstance r M₀ → ℕ := fun a => coupledQuadTotalCard a.mask a.ℓd (coupledPquad r a.M')
  let toCQ : SumQuery (CoupledBoxInstance r M₀) N → CoupledQuadQuery r M₀ := fun p => ⟨p.val.1, p.val.2, p.property⟩
  let M_term' : TM2Spec (sumQueryEnc eCoupledBoxInst N) intBitEnc (fun p => coupledTermInt p.val.1 p.val.2) :=
    { tm := M_term.tm, inputAlphabet := M_term.inputAlphabet, outputAlphabet := M_term.outputAlphabet,
      timeOf := fun p => M_term.timeOf (toCQ p), spaceOf := fun p => M_term.spaceOf (toCQ p),
      runs := fun p => M_term.runs (toCQ p) }
  have hSize : ∀ a : CoupledBoxInstance r M₀, 2 ≤ r * a.M' := fun a => by
    have := le_trans (le_trans hM₀ a.hM') (Nat.le_mul_of_pos_left _ hr); omega
  have hIn : ∀ a : CoupledBoxInstance r M₀, (eCoupledBoxInst a).length ≤ 220 * (r * a.M') ^ 1 := fun a => by
    have hb := (eCoupledBoxInst_len_bounds hM16 a).2
    have hMle : a.M' ≤ r * a.M' := Nat.le_mul_of_pos_left _ hr
    have h1 : (120 * r + 100) * a.M' = 120 * (r * a.M') + 100 * a.M' := by ring
    rw [pow_one]; omega
  have hMN : PolySize (fun a : CoupledBoxInstance r M₀ => r * a.M') (ptmBoxCoupledQuadCard r M₀).spec :=
    polySize_of_polyTM2 hSize (ptmBoxCoupledQuadCard r M₀).poly hIn
  obtain ⟨M_sum, A_t', d_t', A_s', d_s', hAt', hAs', hSum⟩ :=
    subexp_sumLoop_tm2 (fun a : CoupledBoxInstance r M₀ => r * a.M') hSize hIn N
      (fun a => coupledQuadTotalCard_pos a.mask a.ℓd (by
        unfold coupledPquad
        have h1 : 1024 ≤ r * a.M' := le_trans (le_trans hM₀ a.hM') (Nat.le_mul_of_pos_left _ hr)
        have h2 : 10 * r * a.M' = 10 * (r * a.M') := by ring
        omega))
      (fun a => coupledQuadTotalCard_le_poly hr (by have := le_trans hM₀ a.hM'; omega) a.mask a.ℓd a.hℓd_lt)
      (ptmBoxCoupledQuadCard r M₀).spec hMN
      (fun p => coupledTermInt p.val.1 p.val.2) M_term'
      hc hAt0 hAs0 (fun p => hTerm (toCQ p))
  exact ⟨M₀, hM₀, hrM₀, M_sum, c_t, A_t', d_t', A_s', d_s', hc, hAt', hAs', hSum⟩

/-! ## Section 2: Loop 2 — `coupledSubsetAccInt` Machine (`coupledSubsetAccMachine_exists`) -/

/-- Query `(p, mask)` for one non-empty active subset `mask` of `Fin r`. -/
structure CoupledSubsetQuery (r M₀ : ℕ) where
  p : CoupledEvalInput r
  mask : Fin r → Bool
  hMask : ∃ i, mask i = true

/-- Canonical binary encoding of `CoupledSubsetQuery r M₀`. -/
def eCoupledSubsetQuery {r M₀ : ℕ} (q : CoupledSubsetQuery r M₀) : List Bool :=
  pairBitEnc (encodeCoupledEvalInput (r := r)) boolListBitEnc (q.p, List.ofFn q.mask)

lemma eCoupledSubsetQuery_len_le {r M₀ : ℕ} (hr : 1 ≤ r) (hM₀ : 1024 ≤ M₀) (hrM₀ : 16 * r ≤ M₀)
    (q : CoupledSubsetQuery r M₀) :
    (eCoupledSubsetQuery q).length ≤ 60 * (r * coupledM' M₀ q.p.val.1) := by
  have h1 := encodeCoupledEvalInput_length_le q.p
  have hM3 : 3 ≤ q.p.val.1.M := q.p.val.1.hM_ge
  have hM_le : q.p.val.1.M ≤ coupledM' M₀ q.p.val.1 := by unfold coupledM'; omega
  have hM'1024 : 1024 ≤ coupledM' M₀ q.p.val.1 := by unfold coupledM'; omega
  have hrM' : 16 * r ≤ coupledM' M₀ q.p.val.1 := by unfold coupledM'; omega
  have hM'le : coupledM' M₀ q.p.val.1 ≤ r * coupledM' M₀ q.p.val.1 := Nat.le_mul_of_pos_left _ hr
  have hIn1 : (encodeCoupledEvalInput q.p).length ≤ 28 * (r * coupledM' M₀ q.p.val.1) := by
    have ha : r * q.p.val.1.M ≤ r * coupledM' M₀ q.p.val.1 := Nat.mul_le_mul_left r hM_le
    have hb : q.p.val.1.M ≤ r * coupledM' M₀ q.p.val.1 := le_trans hM_le hM'le
    have hc : (6 * r + 4) * q.p.val.1.M = 6 * (r * q.p.val.1.M) + 4 * q.p.val.1.M := by ring
    have hd : r ≤ r * q.p.val.1.M := Nat.le_mul_of_pos_right r (by omega)
    omega
  have hMaskLen : (boolListBitEnc (List.ofFn q.mask)).length = 4 * r := by
    rw [boolListBitEnc_length_eq, List.length_ofFn]
  unfold eCoupledSubsetQuery
  rw [pairBitEnc_length]; dsimp only
  omega

/-- Compute `boxTotalCount M' ^ countTrueAux mask k` structurally. -/
private def powMaskAux (mask : List Bool) (B1 : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => powMaskAux mask B1 k * if mask.getD k false then B1 else 1

private lemma powMaskAux_eq {r : ℕ} (mask : Fin r → Bool) (B1 : ℕ) :
    ∀ (k : ℕ) (_hk : k ≤ r),
      powMaskAux (List.ofFn mask) B1 k = B1 ^ countTrueAux (List.ofFn mask) k
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [powMaskAux, countTrueAux]
    rw [powMaskAux_eq mask B1 k (by omega)]
    split_ifs <;> simp [pow_succ]

private noncomputable def ptmPowMaskAux :
    (k : ℕ) → PTM2 (pairBitEnc boolListBitEnc natEnc) natEnc (fun p => powMaskAux p.1 p.2 k)
  | 0 => PTM2.const (pairBitEnc boolListBitEnc natEnc) natEnc 1
  | k + 1 =>
    let inE := pairBitEnc boolListBitEnc natEnc
    let mPrev := ptmPowMaskAux k
    let mMask := PTM2.fst boolListBitEnc natEnc
    let mB1 := PTM2.snd boolListBitEnc natEnc
    let mBit := (mMask.pair (PTM2.const inE natEnc k)).comp (PTM2.listGetD boolBitEnc false)
    let mFac := mBit.cond mB1 (PTM2.const inE natEnc 1)
    ((mPrev.pair mFac).comp PTM2.natMul).weaken (fun _ => rfl)
attribute [irreducible] ptmPowMaskAux

noncomputable def ptmEvalM' (r M₀ : ℕ) (hr : 1 ≤ r) :
    PTM2 (encodeCoupledEvalInput (r := r)) natEnc (fun p => coupledM' M₀ p.val.1) :=
  let rawE := pairBitEnc (fun l : List Bool => l) BTNEngine.natListBitEnc
  let mRaw : PTM2 rawE natEnc (fun q => (q.1.length - r) / (2 * r + 1) + M₀) :=
    let mBits := (PTM2.fst (fun l : List Bool => l) BTNEngine.natListBitEnc).comp
      ⟨tmRawBitsToBoolListBit, polyTM2_rawBitsToBoolListBit⟩
    let mLen := mBits.comp (PTM2.listLength boolBitEnc false)
    let mW := (((mLen.pair (PTM2.const rawE natEnc r)).comp PTM2.natSub).pair
      (PTM2.const rawE natEnc (2 * r + 1))).comp PTM2.natDiv
    (mW.pair (PTM2.const rawE natEnc M₀)).comp PTM2.natAdd
  (PTM2.pullback mRaw (fun p : CoupledEvalInput r => (encodeAffineSpec p.val.1, List.ofFn p.val.2))
    _ (fun _ => rfl)).weaken (fun p => by
      dsimp only
      rw [encodeAffineSpec_length, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by omega)]
      rfl)
attribute [irreducible] ptmEvalM'

private noncomputable def ptmSubsetBoxCount (r M₀ : ℕ) (hr : 1 ≤ r) :
    PTM2 (eCoupledSubsetQuery (r := r) (M₀ := M₀)) natEnc
      (fun q => coupledBoxTotalCount q.mask (coupledM' M₀ q.p.val.1)) :=
  let mP := PTM2.pullback (PTM2.fst (encodeCoupledEvalInput (r := r)) boolListBitEnc)
    (fun q : CoupledSubsetQuery r M₀ => (q.p, List.ofFn q.mask)) _ (fun _ => rfl)
  let mMask := PTM2.pullback (PTM2.snd (encodeCoupledEvalInput (r := r)) boolListBitEnc)
    (fun q : CoupledSubsetQuery r M₀ => (q.p, List.ofFn q.mask)) _ (fun _ => rfl)
  let mM' := mP.comp (ptmEvalM' r M₀ hr)
  let m1 := mM'.comp (PTM2.subConst 1)
  let m2 := mM'.comp (PTM2.subConst 2)
  let mB1 := (m1.pair ((m1.pair m2).comp PTM2.natMul)).comp PTM2.natMul
  ((mMask.pair mB1).comp (ptmPowMaskAux r)).weaken (fun q => by
    dsimp only; rw [powMaskAux_eq q.mask _ r le_rfl, countTrueAux_r]; rfl)
attribute [irreducible] ptmSubsetBoxCount

/-- `PTM2` computing `decodeBoxLists mask M' bIdx k` on `(mask, (M', bIdx))`. -/
private abbrev DecodeBoxIn := List Bool × (ℕ × ℕ)
private abbrev decodeBoxInEnc : DecodeBoxIn → List Bool := pairBitEnc boolListBitEnc nat2Enc

private noncomputable def ptmDecodeBoxLists :
    (k : ℕ) → PTM2 decodeBoxInEnc boxL3E (fun p => decodeBoxLists p.1 p.2.1 p.2.2 k)
  | 0 =>
    let mNil := PTM2.listNil decodeBoxInEnc natEnc
    mNil.pair (mNil.pair mNil)
  | k + 1 =>
    let mMask := PTM2.fst boolListBitEnc nat2Enc
    let mMB := PTM2.snd boolListBitEnc nat2Enc
    let mM' := mMB.comp (PTM2.fst natEnc natEnc)
    let mBIdx := mMB.comp (PTM2.snd natEnc natEnc)
    let mS2 := mM'.comp (PTM2.subConst 2)
    let mS1 := ((mM'.comp (PTM2.subConst 1)).pair mS2).comp PTM2.natMul
    let mB1 := ((mM'.comp (PTM2.subConst 1)).pair mS1).comp PTM2.natMul
    let mBit := (mMask.pair (PTM2.const decodeBoxInEnc natEnc k)).comp (PTM2.listGetD boolBitEnc false)
    let mDiv := (mBIdx.pair mB1).comp PTM2.natDiv
    let mMod := (mBIdx.pair mB1).comp PTM2.natMod
    let mLd := ((mMod.pair mS1).comp PTM2.natDiv).comp (PTM2.addConst 1)
    let mRem := (mMod.pair mS1).comp PTM2.natMod
    let mLm := ((mRem.pair mS2).comp PTM2.natDiv).comp (PTM2.addConst 1)
    let mLy := ((mRem.pair mS2).comp PTM2.natMod).comp (PTM2.addConst 2)
    let mPrevT := (mMask.pair (mM'.pair mDiv)).comp (ptmDecodeBoxLists k)
    let mPrevF := (mMask.pair (mM'.pair mBIdx)).comp (ptmDecodeBoxLists k)
    let appList {fL : (List Bool × ℕ × ℕ) → List ℕ} {fV : (List Bool × ℕ × ℕ) → ℕ}
        (mL : PTM2 decodeBoxInEnc BTNEngine.natListBitEnc fL)
        (mV : PTM2 decodeBoxInEnc natEnc fV) :=
      (mL.pair ((mV.pair (PTM2.listNil decodeBoxInEnc natEnc)).comp (PTM2.listCons natEnc))).comp
        (PTM2.listAppend natEnc 0)
    let m0 := PTM2.const decodeBoxInEnc natEnc 0
    let mT := (appList (mPrevT.comp (PTM2.fst BTNEngine.natListBitEnc (pairBitEnc BTNEngine.natListBitEnc BTNEngine.natListBitEnc))) mLd).pair
      ((appList ((mPrevT.comp (PTM2.snd BTNEngine.natListBitEnc (pairBitEnc BTNEngine.natListBitEnc BTNEngine.natListBitEnc))).comp
          (PTM2.fst BTNEngine.natListBitEnc BTNEngine.natListBitEnc)) mLm).pair
       (appList ((mPrevT.comp (PTM2.snd BTNEngine.natListBitEnc (pairBitEnc BTNEngine.natListBitEnc BTNEngine.natListBitEnc))).comp
          (PTM2.snd BTNEngine.natListBitEnc BTNEngine.natListBitEnc)) mLy))
    let mF := (appList (mPrevF.comp (PTM2.fst BTNEngine.natListBitEnc (pairBitEnc BTNEngine.natListBitEnc BTNEngine.natListBitEnc))) m0).pair
      ((appList ((mPrevF.comp (PTM2.snd BTNEngine.natListBitEnc (pairBitEnc BTNEngine.natListBitEnc BTNEngine.natListBitEnc))).comp
          (PTM2.fst BTNEngine.natListBitEnc BTNEngine.natListBitEnc)) m0).pair
       (appList ((mPrevF.comp (PTM2.snd BTNEngine.natListBitEnc (pairBitEnc BTNEngine.natListBitEnc BTNEngine.natListBitEnc))).comp
          (PTM2.snd BTNEngine.natListBitEnc BTNEngine.natListBitEnc)) m0))
    (mBit.cond mT mF).weaken (fun q => by
      dsimp only [decodeBoxLists]
      cases q.1.getD k false <;> rfl)
attribute [irreducible] ptmDecodeBoxLists

private abbrev subsetBoxRawEnc : (((List Bool × List ℕ) × List Bool) × ℕ) → List Bool :=
  pairBitEnc (pairBitEnc (pairBitEnc (fun l : List Bool => l) BTNEngine.natListBitEnc) boolListBitEnc) natEnc

private noncomputable def ptmSubsetBoxHdr (r M₀ : ℕ) :
    PTM2 subsetBoxRawEnc boxHdrE
      (fun q =>
        let M' := (q.1.1.1.length - r) / (2 * r + 1) + M₀
        ((q.1.1.1, (q.1.1.2, M')), (q.1.2, decodeBoxLists q.1.2 M' q.2 r))) :=
  let evalE := pairBitEnc (fun l : List Bool => l) BTNEngine.natListBitEnc
  let subE := pairBitEnc evalE boolListBitEnc
  let mSub := PTM2.fst subE natEnc
  let mBIdx := PTM2.snd subE natEnc
  let mEval := mSub.comp (PTM2.fst evalE boolListBitEnc)
  let mMask := mSub.comp (PTM2.snd evalE boolListBitEnc)
  let mRawBits := mEval.comp (PTM2.fst (fun l : List Bool => l) BTNEngine.natListBitEnc)
  let mJs := mEval.comp (PTM2.snd (fun l : List Bool => l) BTNEngine.natListBitEnc)
  let mBits := mRawBits.comp ⟨tmRawBitsToBoolListBit, polyTM2_rawBitsToBoolListBit⟩
  let mLen := mBits.comp (PTM2.listLength boolBitEnc false)
  let mM' := ((((mLen.pair (PTM2.const subsetBoxRawEnc natEnc r)).comp PTM2.natSub).pair
    (PTM2.const subsetBoxRawEnc natEnc (2 * r + 1))).comp PTM2.natDiv).pair
    (PTM2.const subsetBoxRawEnc natEnc M₀) |>.comp PTM2.natAdd
  let mL3 := (mMask.pair (mM'.pair mBIdx)).comp (ptmDecodeBoxLists r)
  ((mRawBits.pair (mJs.pair mM')).pair (mMask.pair mL3)).weaken (fun _ => rfl)
attribute [irreducible] ptmSubsetBoxHdr

private noncomputable def ptmSubsetBoxGetM' (r M₀ : ℕ) :
    PTM2 subsetBoxRawEnc natEnc (fun q => (q.1.1.1.length - r) / (2 * r + 1) + M₀) :=
  (((ptmSubsetBoxHdr r M₀).comp (PTM2.fst boxA1E boxA2E)).comp
    (PTM2.snd (fun l : List Bool => l) boxJmE)).comp (PTM2.snd BTNEngine.natListBitEnc natEnc)
attribute [irreducible] ptmSubsetBoxGetM'

private noncomputable def tmSubsetMkBoxRaw (r M₀ : ℕ) :
    TM2Spec subsetBoxRawEnc (pairBitEnc boxHdrE boolListBitEnc)
      (fun q =>
        let M' := (q.1.1.1.length - r) / (2 * r + 1) + M₀
        (((q.1.1.1, (q.1.1.2, M')), (q.1.2, decodeBoxLists q.1.2 M' q.2 r)), List.replicate M' false)) :=
  TM2Spec.pair (ptmSubsetBoxHdr r M₀).spec
    (TM2Spec.comp (ptmSubsetBoxGetM' r M₀).spec tmReplicateFalse)
attribute [irreducible] tmSubsetMkBoxRaw

/-- **Loop 2 Machine**: computes `coupledSubsetAccInt M₀ _ q.p q.mask q.hMask` for every
`q : CoupledSubsetQuery r M₀` in subexponential time in `r * coupledM' M₀ q.p.val.1` and
polynomial space. -/
theorem coupledSubsetAccMachine_exists (r : ℕ) (hr : 1 ≤ r)
    (hBTN : Model.BTNOracleTM2) (hL : Model.UnconditionalLinnik5) :
    ∃ (M₀ : ℕ) (hM₀ : 1024 ≤ M₀) (_hrM₀ : 16 * r ≤ M₀)
      (M_sub : TM2Spec (eCoupledSubsetQuery (r := r) (M₀ := M₀)) intBitEnc
        (fun q => coupledSubsetAccInt M₀ (by omega) q.p q.mask q.hMask))
      (c_t : ℝ) (A_t d_t A_s d_s : ℕ),
      0 < c_t ∧ 1 ≤ A_t ∧ 1 ≤ A_s ∧
      ∀ q : CoupledSubsetQuery r M₀,
        let s := r * coupledM' M₀ q.p.val.1
        (M_sub.timeOf q : ℝ) ≤ (A_t : ℝ) * (s : ℝ) ^ d_t *
          (2 : ℝ) ^ (c_t * (s : ℝ) / Real.sqrt (Real.log (s : ℝ))) ∧
        M_sub.spaceOf q ≤ A_s * s ^ d_s := by
  obtain ⟨M₀, hM₀, hrM₀, M_box, c_t, A_tb, d_tb, A_sb, d_sb, hc, hAtb, hAsb, hBox⟩ :=
    coupledBoxAccMachine_exists r hr hBTN hL
  have hM16 : 16 ≤ M₀ := by omega
  let size : CoupledSubsetQuery r M₀ → ℕ := fun q => r * coupledM' M₀ q.p.val.1
  have hSize1024 : ∀ q : CoupledSubsetQuery r M₀, 1024 ≤ size q := fun q => by
    have h1 : 1024 ≤ coupledM' M₀ q.p.val.1 := by unfold coupledM'; omega
    exact le_trans h1 (Nat.le_mul_of_pos_left _ hr)
  have hSize2 : ∀ q : CoupledSubsetQuery r M₀, 2 ≤ size q := fun q => by have := hSize1024 q; omega
  have hIn : ∀ q : CoupledSubsetQuery r M₀, (eCoupledSubsetQuery q).length ≤ 60 * (size q) ^ 1 := fun q => by
    simpa only [pow_one] using eCoupledSubsetQuery_len_le hr hM₀ hrM₀ q
  let N : CoupledSubsetQuery r M₀ → ℕ := fun q => coupledBoxTotalCount q.mask (coupledM' M₀ q.p.val.1)
  have hN_pos : ∀ q : CoupledSubsetQuery r M₀, 1 ≤ N q := fun q => by
    unfold N coupledBoxTotalCount boxTotalCount
    have hM' : 1024 ≤ coupledM' M₀ q.p.val.1 := by unfold coupledM'; omega
    exact Nat.pow_pos (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega)))
  have hN_le : ∀ q : CoupledSubsetQuery r M₀, N q ≤ 1 * (size q) ^ (3 * r) := fun q => by
    have hM' : 1024 ≤ coupledM' M₀ q.p.val.1 := by unfold coupledM'; omega
    have hMle : coupledM' M₀ q.p.val.1 ≤ size q := Nat.le_mul_of_pos_left _ hr
    have hB1 : boxTotalCount (coupledM' M₀ q.p.val.1) ≤ (size q) ^ 3 := by
      unfold boxTotalCount; rw [pow_succ, pow_succ, pow_one, mul_assoc]
      exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
    unfold N coupledBoxTotalCount; rw [one_mul]
    calc (boxTotalCount (coupledM' M₀ q.p.val.1)) ^ maskCard q.mask
        ≤ ((size q) ^ 3) ^ maskCard q.mask := Nat.pow_le_pow_left hB1 _
      _ ≤ ((size q) ^ 3) ^ r := Nat.pow_le_pow_right (Nat.pow_pos (by have := hSize2 q; omega)) (maskCard_le q.mask)
      _ = (size q) ^ (3 * r) := by rw [← pow_mul]
  have hMN : PolySize size (ptmSubsetBoxCount r M₀ hr).spec :=
    polySize_of_polyTM2 hSize2 (ptmSubsetBoxCount r M₀ hr).poly hIn
  -- Lift `tmSubsetMkBoxRaw` to `SumQuery (CoupledSubsetQuery r M₀) N → CoupledBoxInstance r M₀`.
  let mkBox : SumQuery (CoupledSubsetQuery r M₀) N → CoupledBoxInstance r M₀ := fun p =>
    coupledBoxOfFlatIdx M₀ hM16 p.val.1.p p.val.1.mask p.val.1.hMask p.val.2
  let toRaw : SumQuery (CoupledSubsetQuery r M₀) N → ((List Bool × List ℕ) × List Bool) × ℕ := fun p =>
    (((encodeAffineSpec p.val.1.p.val.1, List.ofFn p.val.1.p.val.2), List.ofFn p.val.1.mask), p.val.2)
  have hOutEq : ∀ p : SumQuery (CoupledSubsetQuery r M₀) N,
      eCoupledBoxInst (mkBox p) =
      pairBitEnc boxHdrE boolListBitEnc
        (let M' := ((toRaw p).1.1.1.length - r) / (2 * r + 1) + M₀
         ((((toRaw p).1.1.1, ((toRaw p).1.1.2, M')), ((toRaw p).1.2, decodeBoxLists (toRaw p).1.2 M' (toRaw p).2 r)),
          List.replicate M' false)) := fun p => by
    have hw : ((encodeAffineSpec p.val.1.p.val.1).length - r) / (2 * r + 1) = p.val.1.p.val.1.M + 1 := by
      rw [encodeAffineSpec_length, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by omega)]
    have hlists := coupledBoxOfFlatIdx_lists M₀ hM16 p.val.1.p p.val.1.mask p.val.1.hMask p.val.2
    dsimp only [toRaw, mkBox, eCoupledBoxInst]
    rw [hw]
    change pairBitEnc boxHdrE boolListBitEnc
      ((((encodeAffineSpec p.val.1.p.val.1, (List.ofFn p.val.1.p.val.2, coupledM' M₀ p.val.1.p.val.1)),
        (List.ofFn p.val.1.mask, (List.ofFn (mkBox p).ℓd, (List.ofFn (mkBox p).ℓm, List.ofFn (mkBox p).ℓy)))),
       List.replicate (coupledM' M₀ p.val.1.p.val.1) false)) = _
    rw [hlists.1, hlists.2.1, hlists.2.2]; rfl
  let mMkBox : TM2Spec (sumQueryEnc eCoupledSubsetQuery N) (eCoupledBoxInst (r := r) (M₀ := M₀)) mkBox :=
    (tmSubsetMkBoxRaw r M₀).pullback toRaw (fun _ => rfl) hOutEq
  -- Polynomial bound on `mMkBox` in `size p.val.1`.
  have hMkPoly : ∃ Cmk dmk : ℕ, ∀ p : SumQuery (CoupledSubsetQuery r M₀) N,
      mMkBox.timeOf p ≤ Cmk * (size p.val.1) ^ dmk ∧ mMkBox.spaceOf p ≤ Cmk * (size p.val.1) ^ dmk := by
    have hQIn : ∀ p : SumQuery (CoupledSubsetQuery r M₀) N,
        (subsetBoxRawEnc (toRaw p)).length + 1 ≤ 130 * size p.val.1 := fun p => by
      have h1 := hIn p.val.1; rw [pow_one] at h1
      have hlt : p.val.2 < 2 ^ (3 * size p.val.1) := by
        have hlt0 : p.val.2 < (size p.val.1) ^ (3 * r) := lt_of_lt_of_le p.property (by simpa using hN_le p.val.1)
        have hM' : 1024 ≤ coupledM' M₀ p.val.1.p.val.1 := by unfold coupledM'; omega
        have hrM' : 16 * r ≤ coupledM' M₀ p.val.1.p.val.1 := by unfold coupledM'; omega
        have hbox : coupledBoxTotalCount p.val.1.mask (coupledM' M₀ p.val.1.p.val.1) ≤ 2 ^ (3 * size p.val.1) := by
          unfold coupledBoxTotalCount boxTotalCount
          have hMlt : coupledM' M₀ p.val.1.p.val.1 < 2 ^ coupledM' M₀ p.val.1.p.val.1 := Nat.lt_two_pow_self
          have hB : (coupledM' M₀ p.val.1.p.val.1 - 1) * ((coupledM' M₀ p.val.1.p.val.1 - 1) * (coupledM' M₀ p.val.1.p.val.1 - 2)) ≤
              2 ^ (3 * coupledM' M₀ p.val.1.p.val.1) := by
            calc _ ≤ coupledM' M₀ p.val.1.p.val.1 * (coupledM' M₀ p.val.1.p.val.1 * coupledM' M₀ p.val.1.p.val.1) :=
                  Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
              _ ≤ 2 ^ coupledM' M₀ p.val.1.p.val.1 * (2 ^ coupledM' M₀ p.val.1.p.val.1 * 2 ^ coupledM' M₀ p.val.1.p.val.1) :=
                  Nat.mul_le_mul (le_of_lt hMlt) (Nat.mul_le_mul (le_of_lt hMlt) (le_of_lt hMlt))
              _ = 2 ^ (3 * coupledM' M₀ p.val.1.p.val.1) := by rw [← pow_add, ← pow_add]; congr 1; omega
          calc _ ≤ (2 ^ (3 * coupledM' M₀ p.val.1.p.val.1)) ^ maskCard p.val.1.mask := Nat.pow_le_pow_left hB _
            _ ≤ (2 ^ (3 * coupledM' M₀ p.val.1.p.val.1)) ^ r :=
                Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by decide)) (maskCard_le p.val.1.mask)
            _ = 2 ^ (3 * size p.val.1) := by rw [← pow_mul]; congr 1; dsimp only [size]; ring
        exact lt_of_lt_of_le p.property hbox
      have hIdxL : (natEnc p.val.2).length ≤ 3 * size p.val.1 + 1 := by
        by_cases h0 : p.val.2 = 0
        · rw [h0, natEnc_length_zero]; have := hSize1024 p.val.1; omega
        · have hlog := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) h0).mpr hlt
          have hl := natEnc_length_le_log2_add_one p.val.2; omega
      change (pairBitEnc eCoupledSubsetQuery natEnc p.val).length + 1 ≤ _
      rw [pairBitEnc_length]; have := hSize1024 p.val.1; omega
    obtain ⟨Ch, dh, hHdr⟩ := (ptmSubsetBoxHdr r M₀).poly
    obtain ⟨Cg, dg, hGet⟩ := (ptmSubsetBoxGetM' r M₀).poly
    obtain ⟨Cr, dr, hRep⟩ := tmReplicateFalse_poly
    set d1 := max 1 (max dh (max dg dr))
    set C1 := 40 * (Ch * 130 ^ dh + Cg * 130 ^ dg + Cr * 2 ^ dr + 500)
    refine ⟨C1, d1, fun p => ?_⟩
    set s := size p.val.1
    have hs1 : 1 ≤ s := by have := hSize1024 p.val.1; omega
    have h1d1 : 1 ≤ s ^ d1 := one_le_pow₀ hs1
    have hInL := hQIn p
    have hIn_s : (subsetBoxRawEnc (toRaw p)).length ≤ 130 * s ^ d1 :=
      le_trans (show (subsetBoxRawEnc (toRaw p)).length ≤ 130 * s by omega)
        (Nat.mul_le_mul_left 130 (by simpa only [pow_one] using Nat.pow_le_pow_right hs1 (le_max_left 1 _)))
    have hHdrPow : ((subsetBoxRawEnc (toRaw p)).length + 1) ^ dh ≤ 130 ^ dh * s ^ d1 := by
      calc _ ≤ (130 * s) ^ dh := Nat.pow_le_pow_left hInL dh
        _ = 130 ^ dh * s ^ dh := mul_pow 130 s dh
        _ ≤ 130 ^ dh * s ^ d1 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (by omega))
    have hGetPow : ((subsetBoxRawEnc (toRaw p)).length + 1) ^ dg ≤ 130 ^ dg * s ^ d1 := by
      calc _ ≤ (130 * s) ^ dg := Nat.pow_le_pow_left hInL dg
        _ = 130 ^ dg * s ^ dg := mul_pow 130 s dg
        _ ≤ 130 ^ dg * s ^ d1 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (by omega))
    have hM'eq : ((toRaw p).1.1.1.length - r) / (2 * r + 1) + M₀ = coupledM' M₀ p.val.1.p.val.1 := by
      dsimp only [toRaw]
      rw [encodeAffineSpec_length, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by omega)]
      rfl
    have hM'le : ((toRaw p).1.1.1.length - r) / (2 * r + 1) + M₀ + 1 ≤ 2 * s := by
      rw [hM'eq]; have : coupledM' M₀ p.val.1.p.val.1 ≤ s := Nat.le_mul_of_pos_left _ hr; omega
    have hRepPow : (((toRaw p).1.1.1.length - r) / (2 * r + 1) + M₀ + 1) ^ dr ≤ 2 ^ dr * s ^ d1 := by
      calc _ ≤ (2 * s) ^ dr := Nat.pow_le_pow_left hM'le dr
        _ = 2 ^ dr * s ^ dr := mul_pow 2 s dr
        _ ≤ 2 ^ dr * s ^ d1 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (by omega))
    have hHT : (ptmSubsetBoxHdr r M₀).spec.timeOf (toRaw p) ≤ Ch * 130 ^ dh * s ^ d1 := by
      simpa only [mul_assoc] using le_trans (hHdr (toRaw p)).1 (Nat.mul_le_mul_left Ch hHdrPow)
    have hHS : (ptmSubsetBoxHdr r M₀).spec.spaceOf (toRaw p) ≤ Ch * 130 ^ dh * s ^ d1 := by
      simpa only [mul_assoc] using le_trans (hHdr (toRaw p)).2 (Nat.mul_le_mul_left Ch hHdrPow)
    have hHO : (boxHdrE _).length ≤ Ch * 130 ^ dh * s ^ d1 :=
      le_trans (tm2Spec_output_length_le_spaceOf (ptmSubsetBoxHdr r M₀).spec (toRaw p)) hHS
    have hGT : (ptmSubsetBoxGetM' r M₀).spec.timeOf (toRaw p) ≤ Cg * 130 ^ dg * s ^ d1 := by
      simpa only [mul_assoc] using le_trans (hGet (toRaw p)).1 (Nat.mul_le_mul_left Cg hGetPow)
    have hGS : (ptmSubsetBoxGetM' r M₀).spec.spaceOf (toRaw p) ≤ Cg * 130 ^ dg * s ^ d1 := by
      simpa only [mul_assoc] using le_trans (hGet (toRaw p)).2 (Nat.mul_le_mul_left Cg hGetPow)
    have hGO : (natEnc _).length ≤ Cg * 130 ^ dg * s ^ d1 :=
      le_trans (tm2Spec_output_length_le_spaceOf (ptmSubsetBoxGetM' r M₀).spec (toRaw p)) hGS
    have hRT : tmReplicateFalse.timeOf (((toRaw p).1.1.1.length - r) / (2 * r + 1) + M₀) ≤ Cr * 2 ^ dr * s ^ d1 := by
      simpa only [mul_assoc] using le_trans (hRep _).1 (Nat.mul_le_mul_left Cr hRepPow)
    have hRS : tmReplicateFalse.spaceOf (((toRaw p).1.1.1.length - r) / (2 * r + 1) + M₀) ≤ Cr * 2 ^ dr * s ^ d1 := by
      simpa only [mul_assoc] using le_trans (hRep _).2 (Nat.mul_le_mul_left Cr hRepPow)
    have hRO : (boolListBitEnc (List.replicate (((toRaw p).1.1.1.length - r) / (2 * r + 1) + M₀) false)).length ≤
        Cr * 2 ^ dr * s ^ d1 := le_trans (tm2Spec_output_length_le_spaceOf tmReplicateFalse _) hRS
    have hC1 : C1 * s ^ d1 = 40 * (Ch * 130 ^ dh * s ^ d1) + 40 * (Cg * 130 ^ dg * s ^ d1) +
        40 * (Cr * 2 ^ dr * s ^ d1) + 20000 * s ^ d1 := by dsimp only [C1]; ring
    change (tmSubsetMkBoxRaw r M₀).timeOf (toRaw p) ≤ C1 * s ^ d1 ∧
      (tmSubsetMkBoxRaw r M₀).spaceOf (toRaw p) ≤ C1 * s ^ d1
    unfold tmSubsetMkBoxRaw
    have hpt := tm2Spec_pair_timeOf (ptmSubsetBoxHdr r M₀).spec
      (TM2Spec.comp (ptmSubsetBoxGetM' r M₀).spec tmReplicateFalse) (toRaw p)
    have hps := tm2Spec_pair_spaceOf_le (ptmSubsetBoxHdr r M₀).spec
      (TM2Spec.comp (ptmSubsetBoxGetM' r M₀).spec tmReplicateFalse) (toRaw p)
    have hct := tm2Spec_comp_timeOf (ptmSubsetBoxGetM' r M₀).spec tmReplicateFalse (toRaw p)
    have hcs := tm2Spec_comp_spaceOf_le (ptmSubsetBoxGetM' r M₀).spec tmReplicateFalse (toRaw p)
    constructor <;> [rw [hpt, hct]; skip] <;> omega
  -- Compose `mMkBox` with `M_box`.
  let M_midTerm : TM2Spec (sumQueryEnc eCoupledSubsetQuery N) intBitEnc (fun p => coupledBoxAccInt (mkBox p)) :=
    TM2Spec.comp mMkBox M_box
  rcases hMkPoly with ⟨Cmk, dmk, hMkB⟩
  set D_os := max 1 (max dmk d_sb)
  set A_os := 20 * (Cmk + A_sb + 400)
  set D_ot := max D_os d_tb
  set A_ot := 20 * (A_tb + A_os + 10)
  have hMidTerm : ∀ p : SumQuery (CoupledSubsetQuery r M₀) N,
      (M_midTerm.timeOf p : ℝ) ≤ (A_ot : ℝ) * (size p.val.1 : ℝ) ^ D_ot *
        (2 : ℝ) ^ (c_t * (size p.val.1 : ℝ) / Real.sqrt (Real.log (size p.val.1 : ℝ))) ∧
      M_midTerm.spaceOf p ≤ A_os * (size p.val.1) ^ D_os := by
    intro p
    set s := size p.val.1
    have hs1 : 1 ≤ s := by have := hSize1024 p.val.1; omega
    have h1Dos : 1 ≤ s ^ D_os := one_le_pow₀ hs1
    have hSeq : r * (mkBox p).M' = s := rfl
    have hMk_t : mMkBox.timeOf p ≤ Cmk * s ^ D_os :=
      le_trans (hMkB p).1 (Nat.mul_le_mul_left Cmk (Nat.pow_le_pow_right hs1 (by omega)))
    have hMk_s : mMkBox.spaceOf p ≤ Cmk * s ^ D_os :=
      le_trans (hMkB p).2 (Nat.mul_le_mul_left Cmk (Nat.pow_le_pow_right hs1 (by omega)))
    have hBox_p := hBox (mkBox p)
    rw [hSeq] at hBox_p
    have hBox_s : M_box.spaceOf (mkBox p) ≤ A_sb * s ^ D_os :=
      le_trans hBox_p.2 (Nat.mul_le_mul_left A_sb (Nat.pow_le_pow_right hs1 (by omega)))
    have hBox_o : (intBitEnc (coupledBoxAccInt (mkBox p))).length ≤ A_sb * s ^ D_os :=
      le_trans (tm2Spec_output_length_le_spaceOf M_box (mkBox p)) hBox_s
    have hMid_l : (eCoupledBoxInst (mkBox p)).length ≤ 220 * s ^ D_os := by
      have hb := (eCoupledBoxInst_len_bounds hM16 (mkBox p)).2
      have hMle : (mkBox p).M' ≤ s := by rw [← hSeq]; exact Nat.le_mul_of_pos_left _ hr
      have h1 : (120 * r + 100) * (mkBox p).M' = 120 * (r * (mkBox p).M') + 100 * (mkBox p).M' := by ring
      have h2 : (eCoupledBoxInst (mkBox p)).length ≤ 220 * s := by rw [hSeq] at h1; omega
      exact le_trans h2 (Nat.mul_le_mul_left 220 (by simpa only [pow_one] using Nat.pow_le_pow_right hs1 (le_max_left 1 _)))
    have hIn_Ds : (sumQueryEnc eCoupledSubsetQuery N p).length ≤ 130 * s ^ D_os := by
      have h1 := hIn p.val.1; rw [pow_one] at h1
      have hlt : p.val.2 < (size p.val.1) ^ (3 * r) := lt_of_lt_of_le p.property (by simpa using hN_le p.val.1)
      have hIdxL : (natEnc p.val.2).length ≤ 3 * s + 1 := by
        have hbox : coupledBoxTotalCount p.val.1.mask (coupledM' M₀ p.val.1.p.val.1) ≤ 2 ^ (3 * s) := by
          unfold coupledBoxTotalCount boxTotalCount
          have hMlt : coupledM' M₀ p.val.1.p.val.1 < 2 ^ coupledM' M₀ p.val.1.p.val.1 := Nat.lt_two_pow_self
          have hB : (coupledM' M₀ p.val.1.p.val.1 - 1) * ((coupledM' M₀ p.val.1.p.val.1 - 1) * (coupledM' M₀ p.val.1.p.val.1 - 2)) ≤
              2 ^ (3 * coupledM' M₀ p.val.1.p.val.1) := by
            calc _ ≤ coupledM' M₀ p.val.1.p.val.1 * (coupledM' M₀ p.val.1.p.val.1 * coupledM' M₀ p.val.1.p.val.1) :=
                  Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
              _ ≤ 2 ^ coupledM' M₀ p.val.1.p.val.1 * (2 ^ coupledM' M₀ p.val.1.p.val.1 * 2 ^ coupledM' M₀ p.val.1.p.val.1) :=
                  Nat.mul_le_mul (le_of_lt hMlt) (Nat.mul_le_mul (le_of_lt hMlt) (le_of_lt hMlt))
              _ = 2 ^ (3 * coupledM' M₀ p.val.1.p.val.1) := by rw [← pow_add, ← pow_add]; congr 1; omega
          calc _ ≤ (2 ^ (3 * coupledM' M₀ p.val.1.p.val.1)) ^ maskCard p.val.1.mask := Nat.pow_le_pow_left hB _
            _ ≤ (2 ^ (3 * coupledM' M₀ p.val.1.p.val.1)) ^ r :=
                Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by decide)) (maskCard_le p.val.1.mask)
            _ = 2 ^ (3 * s) := by rw [← pow_mul]; congr 1; dsimp only [s, size]; ring
        have hlt2 := lt_of_lt_of_le p.property hbox
        by_cases h0 : p.val.2 = 0
        · rw [h0, natEnc_length_zero]; have := hSize1024 p.val.1; omega
        · have hlog := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) h0).mpr hlt2
          have hl := natEnc_length_le_log2_add_one p.val.2; omega
      have hlen : (sumQueryEnc eCoupledSubsetQuery N p).length ≤ 130 * s := by
        simp only [sumQueryEnc, pairBitEnc_length]; have := hSize1024 p.val.1; omega
      exact le_trans hlen (Nat.mul_le_mul_left 130 (by simpa only [pow_one] using Nat.pow_le_pow_right hs1 (le_max_left 1 _)))
    have hAos : A_os * s ^ D_os = 20 * (Cmk * s ^ D_os) + 20 * (A_sb * s ^ D_os) + 8000 * s ^ D_os := by
      dsimp only [A_os]; ring
    have hSp : M_midTerm.spaceOf p ≤ A_os * s ^ D_os := by
      have h := tm2Spec_comp_spaceOf_le mMkBox M_box p; dsimp only [M_midTerm]; omega
    have hTmNat : M_midTerm.timeOf p ≤ 4 * M_box.timeOf (mkBox p) + A_os * s ^ D_os := by
      dsimp only [M_midTerm]; rw [tm2Spec_comp_timeOf]; omega
    have hAot_ge : 4 * A_tb + A_os ≤ A_ot := by
      dsimp only [A_ot]; generalize A_tb = X; generalize A_os = Y; clear * -; omega
    exact ⟨subexp_comp_arith hc (hSize2 p.val.1) (le_max_left _ _) (le_max_right _ _)
      hAot_ge hTmNat hBox_p.1, hSp⟩
  obtain ⟨M_sub, A_t', d_t', A_s', d_s', hAt', hAs', hSub⟩ :=
    subexp_sumLoop_tm2 size hSize2 hIn N hN_pos hN_le (ptmSubsetBoxCount r M₀ hr).spec hMN
      (fun p => coupledBoxAccInt (mkBox p)) M_midTerm hc
      (by dsimp only [A_ot]; omega) (by dsimp only [A_os]; omega) hMidTerm
  exact ⟨M₀, hM₀, hrM₀, M_sub, c_t, A_t', d_t', A_s', d_s', hc, hAt', hAs', hSub⟩

/-! ## Section 3: Loop 3 — `coupledTotalAccInt` Machine (`coupledTotalAccMachine_exists`) -/

private noncomputable def ptmMaskOfNat :
    (k : ℕ) → PTM2 natEnc boolListBitEnc (fun m => List.ofFn (maskOfNat k m))
  | 0 => PTM2.listNil natEnc boolBitEnc
  | k + 1 =>
    let mPrev := ptmMaskOfNat k
    let mDiv := ((PTM2.id natEnc).pair (PTM2.const natEnc natEnc (2 ^ k))).comp PTM2.natDiv
    let mMod := (mDiv.pair (PTM2.const natEnc natEnc 2)).comp PTM2.natMod
    let mBit := (mMod.pair (PTM2.const natEnc natEnc 1)).comp PTM2.natEq
    let mSing := (mBit.pair (PTM2.listNil natEnc boolBitEnc)).comp (PTM2.listCons boolBitEnc)
    ((mPrev.pair mSing).comp (PTM2.listAppend boolBitEnc false)).weaken (fun m => by
      dsimp only
      rw [List.ofFn_succ', List.concat_eq_append]
      congr 1
      simp only [maskOfNat, Nat.testBit_eq_decide_div_mod_eq]
      rfl)
attribute [irreducible] ptmMaskOfNat

private noncomputable def ptmCoupledShiftE (r : ℕ) :
    PTM2 nat2Enc natEnc (fun p => coupledShiftE r p.1 p.2) :=
  let mK := PTM2.fst natEnc natEnc
  let mM' := PTM2.snd natEnc natEnc
  let mPfac := ((PTM2.const nat2Enc natEnc ((840 * r + 30) * r)).pair mM').comp PTM2.natMul
  let mTerm1 := (mK.pair mPfac).comp PTM2.natMul
  let m4kM := ((((PTM2.const nat2Enc natEnc 4).pair mK).comp PTM2.natMul).pair mM').comp PTM2.natMul
  let m20rM := ((PTM2.const nat2Enc natEnc (20 * r)).pair mM').comp PTM2.natMul
  let mP0 := (mM'.pair (m4kM.pair m20rM)).comp ⟨tmMcP0 r 3 840, polyTM2_mcP0 r 3 840⟩
  let mTerm2 := (m4kM.pair mP0).comp PTM2.natMul
  ((mTerm1.pair mTerm2).comp PTM2.natAdd).weaken (fun _ => rfl)
attribute [irreducible] ptmCoupledShiftE

/-- `PTM2` computing `coupledShiftEMax r (coupledM' M₀ p.val.1)` from `encodeCoupledEvalInput p`. -/
noncomputable def ptmCoupledShiftEMaxOfEval (r M₀ : ℕ) (hr : 1 ≤ r) :
    PTM2 (encodeCoupledEvalInput (r := r)) natEnc (fun p => coupledShiftEMax r (coupledM' M₀ p.val.1)) :=
  (((PTM2.const (encodeCoupledEvalInput (r := r)) natEnc r).pair (ptmEvalM' r M₀ hr)).comp
    (ptmCoupledShiftE r)).weaken (fun _ => rfl)
attribute [irreducible] ptmCoupledShiftEMaxOfEval

private noncomputable def ptmOuterShiftDiff (r M₀ : ℕ) (hr : 1 ≤ r) :
    PTM2 (pairBitEnc (encodeCoupledEvalInput (r := r)) natEnc) natEnc
      (fun q =>
        let M' := coupledM' M₀ q.1.val.1
        coupledShiftEMax r M' - coupledShiftE r (maskCard (maskOfNat r (q.2 + 1))) M') :=
  let mP := PTM2.fst (encodeCoupledEvalInput (r := r)) natEnc
  let mIdx := PTM2.snd (encodeCoupledEvalInput (r := r)) natEnc
  let mM' := mP.comp (ptmEvalM' r M₀ hr)
  let mMask := (mIdx.comp (PTM2.addConst 1)).comp (ptmMaskOfNat r)
  let mK := mMask.comp (ptmCountTrueAux r)
  let mEmax := mP.comp (ptmCoupledShiftEMaxOfEval r M₀ hr)
  let mEI := (mK.pair mM').comp (ptmCoupledShiftE r)
  ((mEmax.pair mEI).comp PTM2.natSub).weaken (fun q => by
    dsimp only; rw [countTrueAux_r])
attribute [irreducible] ptmOuterShiftDiff

private noncomputable def ptmOuterMkSubRaw (r : ℕ) :
    PTM2 (pairBitEnc (encodeCoupledEvalInput (r := r)) natEnc)
      (pairBitEnc (encodeCoupledEvalInput (r := r)) boolListBitEnc)
      (fun q => (q.1, List.ofFn (maskOfNat r (q.2 + 1)))) :=
  (PTM2.fst (encodeCoupledEvalInput (r := r)) natEnc).pair
    (((PTM2.snd (encodeCoupledEvalInput (r := r)) natEnc).comp (PTM2.addConst 1)).comp (ptmMaskOfNat r))
attribute [irreducible] ptmOuterMkSubRaw

private lemma coupledOuterTerm_exists (r : ℕ) (hr : 1 ≤ r)
    (hBTN : Model.BTNOracleTM2) (hL : Model.UnconditionalLinnik5) :
    ∃ (M₀ : ℕ) (hM₀ : 1024 ≤ M₀) (_hrM₀ : 16 * r ≤ M₀)
      (M_outTerm : TM2Spec (sumQueryEnc (encodeCoupledEvalInput (r := r)) (fun _ => 2 ^ r - 1)) intBitEnc
        (fun q =>
          let hMask : ∃ i, maskOfNat r (q.val.2 + 1) i = true := maskOfNat_nonempty (by omega)
            (by have hq := q.property; dsimp only at hq; have := Nat.one_le_pow r 2 (by decide); omega)
          coupledSubsetAccInt M₀ (by omega) q.val.1 (maskOfNat r (q.val.2 + 1)) hMask *
            ((2 ^ (coupledShiftEMax r (coupledM' M₀ q.val.1.val.1) -
              coupledShiftE r (maskCard (maskOfNat r (q.val.2 + 1))) (coupledM' M₀ q.val.1.val.1)) : ℕ) : ℤ)))
      (c_t : ℝ) (A_ot D_ot A_os D_os : ℕ),
      0 < c_t ∧ 1 ≤ A_ot ∧ 1 ≤ A_os ∧
      ∀ q : SumQuery (CoupledEvalInput r) (fun _ => 2 ^ r - 1),
        (M_outTerm.timeOf q : ℝ) ≤ (A_ot : ℝ) * ((r * coupledM' M₀ q.val.1.val.1 : ℕ) : ℝ) ^ D_ot *
          (2 : ℝ) ^ (c_t * ((r * coupledM' M₀ q.val.1.val.1 : ℕ) : ℝ) /
            Real.sqrt (Real.log ((r * coupledM' M₀ q.val.1.val.1 : ℕ) : ℝ))) ∧
        M_outTerm.spaceOf q ≤ A_os * (r * coupledM' M₀ q.val.1.val.1) ^ D_os := by
  obtain ⟨M₀, hM₀, hrM₀, M_sub, c_t, A_ts, d_ts, A_ss, d_ss, hc, hAts, hAss, hSub⟩ :=
    coupledSubsetAccMachine_exists r hr hBTN hL
  have hM16 : 16 ≤ M₀ := by omega
  let size : CoupledEvalInput r → ℕ := fun p => r * coupledM' M₀ p.val.1
  have hSize1024 : ∀ p : CoupledEvalInput r, 1024 ≤ size p := fun p => by
    have h1 : 1024 ≤ coupledM' M₀ p.val.1 := by unfold coupledM'; omega
    exact le_trans h1 (Nat.le_mul_of_pos_left _ hr)
  have hSize2 : ∀ p : CoupledEvalInput r, 2 ≤ size p := fun p => by have := hSize1024 p; omega
  have hIn : ∀ p : CoupledEvalInput r, (encodeCoupledEvalInput p).length ≤ 30 * (size p) ^ 1 := fun p => by
    have h1 := encodeCoupledEvalInput_length_le p
    have hM3 : 3 ≤ p.val.1.M := p.val.1.hM_ge
    have hM_le : p.val.1.M ≤ coupledM' M₀ p.val.1 := by unfold coupledM'; omega
    have hM'le : coupledM' M₀ p.val.1 ≤ size p := Nat.le_mul_of_pos_left _ hr
    have ha : r * p.val.1.M ≤ size p := Nat.mul_le_mul_left r hM_le
    have hb : p.val.1.M ≤ size p := le_trans hM_le hM'le
    have hr1 : (6 * r + 4) * p.val.1.M = 6 * (r * p.val.1.M) + 4 * p.val.1.M := by ring
    have hr2 : r ≤ r * p.val.1.M := Nat.le_mul_of_pos_right r (by omega)
    have hs1024 := hSize1024 p
    rw [pow_one]; omega
  let N : CoupledEvalInput r → ℕ := fun _ => 2 ^ r - 1
  let mkSub : SumQuery (CoupledEvalInput r) N → CoupledSubsetQuery r M₀ := fun q =>
    ⟨q.val.1, maskOfNat r (q.val.2 + 1),
      maskOfNat_nonempty (by omega) (by have := q.property; dsimp only [N] at this; have := Nat.one_le_pow r 2 (by decide); omega)⟩
  let mMkSub : TM2Spec (sumQueryEnc (encodeCoupledEvalInput (r := r)) N) (eCoupledSubsetQuery (r := r) (M₀ := M₀)) mkSub :=
    (ptmOuterMkSubRaw r).spec.pullback (fun q => q.val) (fun _ => rfl) (fun _ => rfl)
  let mSubCall := TM2Spec.comp mMkSub M_sub
  let mShift : TM2Spec (sumQueryEnc (encodeCoupledEvalInput (r := r)) N) natEnc
      (fun q => coupledShiftEMax r (coupledM' M₀ q.val.1.val.1) -
        coupledShiftE r (maskCard (maskOfNat r (q.val.2 + 1))) (coupledM' M₀ q.val.1.val.1)) :=
    (ptmOuterShiftDiff r M₀ hr).spec.pullback (fun q => q.val) (fun _ => rfl) (fun _ => rfl)
  let M_outTerm : TM2Spec (sumQueryEnc (encodeCoupledEvalInput (r := r)) N) intBitEnc
      (fun q => coupledSubsetAccInt M₀ hM16 q.val.1 (maskOfNat r (q.val.2 + 1)) (mkSub q).hMask *
        ((2 ^ (coupledShiftEMax r (coupledM' M₀ q.val.1.val.1) -
          coupledShiftE r (maskCard (maskOfNat r (q.val.2 + 1))) (coupledM' M₀ q.val.1.val.1)) : ℕ) : ℤ)) :=
    TM2Spec.comp (TM2Spec.pair mSubCall mShift) tmIntShiftL
  obtain ⟨Cm, dm, hMkB⟩ := (ptmOuterMkSubRaw r).poly
  obtain ⟨Cd, dd, hShB⟩ := (ptmOuterShiftDiff r M₀ hr).poly
  set E_c := 8000 * r + 2000
  set D_os0 := max 2 (max dm (max dd d_ss))
  set B_in := 65 + r
  set B_w := A_ss + E_c + 10
  set A_os := 10 ^ 7 * (Cm * B_in ^ dm + Cd * B_in ^ dd + B_w ^ 2 + 500)
  set D_os := 2 * D_os0
  set D_ot := max D_os d_ts
  set A_ot := 20 * (A_ts + A_os + 10)
  have hAos1 : 1 ≤ A_os := by dsimp only [A_os]; generalize Cm * B_in ^ dm = X; generalize Cd * B_in ^ dd = Y; generalize B_w ^ 2 = Z; clear * -; omega
  have hAot1 : 1 ≤ A_ot := by dsimp only [A_ot]; generalize A_ts = X; generalize A_os = Y; clear * -; omega
  refine ⟨M₀, hM₀, hrM₀, M_outTerm, c_t, A_ot, D_ot, A_os, D_os, hc, hAot1, hAos1, ?_⟩
  · intro q
    set s := size q.val.1
    have hs1024 : 1024 ≤ s := hSize1024 q.val.1
    have hs1 : 1 ≤ s := by omega
    have hM'16 : 16 ≤ coupledM' M₀ q.val.1.val.1 := by unfold coupledM'; omega
    have hInLen : (sumQueryEnc (encodeCoupledEvalInput (r := r)) N q).length + 1 ≤ B_in * s := by
      have h1 := hIn q.val.1; rw [pow_one] at h1
      have h2 : (natEnc q.val.2).length ≤ r + 1 := by
        have hlt : q.val.2 ≤ 2 ^ r := le_trans (le_of_lt q.property) (Nat.sub_le _ _)
        exact natEnc_length_le_of_le_two_pow hlt
      have h3 : r ≤ s := by
        have : 1 ≤ coupledM' M₀ q.val.1.val.1 := by omega
        exact Nat.le_mul_of_pos_right r this
      simp only [sumQueryEnc, pairBitEnc_length]; dsimp only [B_in]
      have hB : (65 + r) * s = 65 * s + r * s := by ring
      have hrs : r ≤ r * s := Nat.le_mul_of_pos_right r hs1
      omega
    have hIn_Ds0 : (sumQueryEnc (encodeCoupledEvalInput (r := r)) N q).length ≤ B_in * s ^ D_os0 :=
      le_trans (show (sumQueryEnc (encodeCoupledEvalInput (r := r)) N q).length ≤ B_in * s by omega)
        (Nat.mul_le_mul_left B_in (by simpa only [pow_one] using Nat.pow_le_pow_right hs1 (by omega : 1 ≤ D_os0)))
    have hMkPow : ((sumQueryEnc (encodeCoupledEvalInput (r := r)) N q).length + 1) ^ dm ≤ B_in ^ dm * s ^ D_os0 := by
      calc _ ≤ (B_in * s) ^ dm := Nat.pow_le_pow_left hInLen dm
        _ = B_in ^ dm * s ^ dm := mul_pow _ _ _
        _ ≤ B_in ^ dm * s ^ D_os0 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (by omega))
    have hShPow : ((sumQueryEnc (encodeCoupledEvalInput (r := r)) N q).length + 1) ^ dd ≤ B_in ^ dd * s ^ D_os0 := by
      calc _ ≤ (B_in * s) ^ dd := Nat.pow_le_pow_left hInLen dd
        _ = B_in ^ dd * s ^ dd := mul_pow _ _ _
        _ ≤ B_in ^ dd * s ^ D_os0 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (by omega))
    have hMk_t : mMkSub.timeOf q ≤ Cm * B_in ^ dm * s ^ D_os0 := by
      change (ptmOuterMkSubRaw r).spec.timeOf q.val ≤ _
      simpa only [mul_assoc] using le_trans (hMkB q.val).1 (Nat.mul_le_mul_left Cm hMkPow)
    have hMk_s : mMkSub.spaceOf q ≤ Cm * B_in ^ dm * s ^ D_os0 := by
      change (ptmOuterMkSubRaw r).spec.spaceOf q.val ≤ _
      simpa only [mul_assoc] using le_trans (hMkB q.val).2 (Nat.mul_le_mul_left Cm hMkPow)
    have hMk_o : (eCoupledSubsetQuery (mkSub q)).length ≤ 60 * s ^ D_os0 :=
      le_trans (eCoupledSubsetQuery_len_le hr hM₀ hrM₀ (mkSub q))
        (Nat.mul_le_mul_left 60 (by simpa only [pow_one] using Nat.pow_le_pow_right hs1 (by omega : 1 ≤ D_os0)))
    have hSh_t : mShift.timeOf q ≤ Cd * B_in ^ dd * s ^ D_os0 := by
      change (ptmOuterShiftDiff r M₀ hr).spec.timeOf q.val ≤ _
      simpa only [mul_assoc] using le_trans (hShB q.val).1 (Nat.mul_le_mul_left Cd hShPow)
    have hSh_s : mShift.spaceOf q ≤ Cd * B_in ^ dd * s ^ D_os0 := by
      change (ptmOuterShiftDiff r M₀ hr).spec.spaceOf q.val ≤ _
      simpa only [mul_assoc] using le_trans (hShB q.val).2 (Nat.mul_le_mul_left Cd hShPow)
    have hSub_p := hSub (mkSub q)
    have hSub_s : M_sub.spaceOf (mkSub q) ≤ A_ss * s ^ D_os0 :=
      le_trans hSub_p.2 (Nat.mul_le_mul_left A_ss (Nat.pow_le_pow_right hs1 (by omega)))
    have hSub_o : (intBitEnc (coupledSubsetAccInt M₀ hM16 q.val.1 (maskOfNat r (q.val.2 + 1)) (mkSub q).hMask)).length ≤
        A_ss * s ^ D_os0 := le_trans (tm2Spec_output_length_le_spaceOf M_sub (mkSub q)) hSub_s
    set shVal := coupledShiftEMax r (coupledM' M₀ q.val.1.val.1) -
      coupledShiftE r (maskCard (maskOfNat r (q.val.2 + 1))) (coupledM' M₀ q.val.1.val.1)
    have hShVal_le : shVal ≤ E_c * s ^ D_os0 := by
      have h1 : shVal ≤ coupledShiftEMax r (coupledM' M₀ q.val.1.val.1) := Nat.sub_le _ _
      have h2 := coupledShiftEMax_le hr hM'16
      exact le_trans h1 (le_trans h2 (Nat.mul_le_mul_left E_c (Nat.pow_le_pow_right hs1 (by omega : 2 ≤ D_os0))))
    have hSh_o : (natEnc shVal).length ≤ E_c * s ^ D_os0 := le_trans (natEnc_length_le_self shVal) hShVal_le
    set zVal := coupledSubsetAccInt M₀ hM16 q.val.1 (maskOfNat r (q.val.2 + 1)) (mkSub q).hMask
    have hZAbsL : (natEnc zVal.natAbs).length ≤ A_ss * s ^ D_os0 := by
      have h := hSub_o; rw [intBitEnc_length] at h; omega
    have hW_le : (natEnc zVal.natAbs).length + shVal + 1 ≤ B_w * s ^ D_os0 := by
      have h1 : 1 ≤ s ^ D_os0 := one_le_pow₀ hs1
      have hBw : B_w * s ^ D_os0 = A_ss * s ^ D_os0 + E_c * s ^ D_os0 + 10 * s ^ D_os0 := by dsimp only [B_w]; ring
      omega
    have hShL_t : tmIntShiftL.timeOf (zVal, shVal) ≤ 2 * 10 ^ 6 * (B_w ^ 2 * s ^ D_os) := by
      have hc0 := tmIntShiftL_timeOf_le (zVal, shVal)
      dsimp only at hc0
      have h1 : (shVal + 1) * ((natEnc zVal.natAbs).length + shVal + 1) ≤ (B_w * s ^ D_os0) * (B_w * s ^ D_os0) :=
        Nat.mul_le_mul (by omega) hW_le
      have hsq : (B_w * s ^ D_os0) * (B_w * s ^ D_os0) = B_w ^ 2 * s ^ D_os := by
        dsimp only [D_os]; rw [two_mul, pow_add]; ring
      have h1p : 1 ≤ B_w ^ 2 * s ^ D_os := Nat.mul_pos (Nat.pow_pos (by dsimp only [B_w]; omega)) (one_le_pow₀ hs1)
      rw [hsq] at h1; omega
    have hShL_s : tmIntShiftL.spaceOf (zVal, shVal) ≤ 6000 * (B_w * s ^ D_os0) := by
      have hc0 := tmIntShiftL_spaceOf_le (zVal, shVal)
      dsimp only at hc0
      have h1p : 1 ≤ B_w * s ^ D_os0 := Nat.mul_pos (by dsimp only [B_w]; omega) (one_le_pow₀ hs1)
      omega
    have hShL_o : (intBitEnc (zVal * ((2 ^ shVal : ℕ) : ℤ))).length ≤ 6000 * (B_w * s ^ D_os0) :=
      le_trans (tm2Spec_output_length_le_spaceOf tmIntShiftL (zVal, shVal)) hShL_s
    -- Lift `s ^ D_os0 ≤ s ^ D_os` and finish space + time bounds.
    have hD0_D : s ^ D_os0 ≤ s ^ D_os := Nat.pow_le_pow_right hs1 (by dsimp only [D_os]; omega)
    have hBw_le : B_w * s ^ D_os0 ≤ B_w ^ 2 * s ^ D_os := by
      have h1 : B_w ≤ B_w ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ (by dsimp only [B_w]; omega)
      exact Nat.mul_le_mul h1 hD0_D
    have h1Dos : 1 ≤ s ^ D_os := one_le_pow₀ hs1
    have hAos_exp : A_os * s ^ D_os = 10 ^ 7 * (Cm * B_in ^ dm * s ^ D_os) + 10 ^ 7 * (Cd * B_in ^ dd * s ^ D_os) +
        10 ^ 7 * (B_w ^ 2 * s ^ D_os) + 500 * 10 ^ 7 * s ^ D_os := by dsimp only [A_os]; ring
    have hIn_D : (sumQueryEnc (encodeCoupledEvalInput (r := r)) N q).length ≤ 100 * s ^ D_os + (B_w ^ 2 * s ^ D_os) := by
      have hB1 : B_in ≤ 100 + B_w := by dsimp only [B_in, B_w, E_c]; omega
      have hB2 : B_w ≤ B_w ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ (by dsimp only [B_w]; omega)
      have h3 : (100 + B_w ^ 2) * s ^ D_os = 100 * s ^ D_os + B_w ^ 2 * s ^ D_os := by ring
      exact le_trans (le_trans hIn_Ds0 (Nat.mul_le_mul_left _ hD0_D))
        (le_trans (Nat.mul_le_mul_right _ (by omega : B_in ≤ 100 + B_w ^ 2)) (le_of_eq h3))
    have hMk_tD : mMkSub.timeOf q ≤ Cm * B_in ^ dm * s ^ D_os := le_trans hMk_t (Nat.mul_le_mul_left _ hD0_D)
    have hMk_sD : mMkSub.spaceOf q ≤ Cm * B_in ^ dm * s ^ D_os := le_trans hMk_s (Nat.mul_le_mul_left _ hD0_D)
    have hMk_oD : (eCoupledSubsetQuery (mkSub q)).length ≤ 60 * s ^ D_os := le_trans hMk_o (Nat.mul_le_mul_left _ hD0_D)
    have hSh_tD : mShift.timeOf q ≤ Cd * B_in ^ dd * s ^ D_os := le_trans hSh_t (Nat.mul_le_mul_left _ hD0_D)
    have hSh_sD : mShift.spaceOf q ≤ Cd * B_in ^ dd * s ^ D_os := le_trans hSh_s (Nat.mul_le_mul_left _ hD0_D)
    have hSub_sD : M_sub.spaceOf (mkSub q) ≤ B_w ^ 2 * s ^ D_os :=
      le_trans (le_trans hSub_s (Nat.mul_le_mul_right _ (by dsimp only [B_w]; omega : A_ss ≤ B_w))) hBw_le
    have hSub_oD : (intBitEnc zVal).length ≤ B_w ^ 2 * s ^ D_os :=
      le_trans (le_trans hSub_o (Nat.mul_le_mul_right _ (by dsimp only [B_w]; omega : A_ss ≤ B_w))) hBw_le
    have hSh_oD : (natEnc shVal).length ≤ B_w ^ 2 * s ^ D_os :=
      le_trans (le_trans hSh_o (Nat.mul_le_mul_right _ (by dsimp only [B_w]; omega : E_c ≤ B_w))) hBw_le
    have hPair_oD : (pairBitEnc intBitEnc natEnc (zVal, shVal)).length ≤ 3 * (B_w ^ 2 * s ^ D_os) + 2 := by
      rw [pairBitEnc_length]; dsimp only; linarith only [hSub_oD, hSh_oD]
    have hShL_sD : tmIntShiftL.spaceOf (zVal, shVal) ≤ 6000 * (B_w ^ 2 * s ^ D_os) :=
      le_trans hShL_s (Nat.mul_le_mul_left 6000 hBw_le)
    have hShL_oD : (intBitEnc (zVal * ((2 ^ shVal : ℕ) : ℤ))).length ≤ 6000 * (B_w ^ 2 * s ^ D_os) :=
      le_trans hShL_o (Nat.mul_le_mul_left 6000 hBw_le)
    have hSubC_s := tm2Spec_comp_spaceOf_le mMkSub M_sub q
    have hPair_s := tm2Spec_pair_spaceOf_le mSubCall mShift q
    have hOut_s := tm2Spec_comp_spaceOf_le (TM2Spec.pair mSubCall mShift) tmIntShiftL q
    have hSp : M_outTerm.spaceOf q ≤ A_os * s ^ D_os := by
      dsimp only [M_outTerm, mSubCall] at hSubC_s hPair_s hOut_s ⊢
      dsimp only [mkSub] at hSubC_s hPair_s hOut_s hSub_sD hMk_oD ⊢
      dsimp only [zVal, shVal] at hSub_oD hSh_oD hPair_oD hShL_sD hShL_oD
      linarith only [hSubC_s, hPair_s, hOut_s, hIn_D, hMk_sD, hMk_oD, hSh_sD, hSub_sD, hSub_oD,
        hSh_oD, hPair_oD, hShL_sD, hShL_oD, h1Dos, hAos_exp]
    have hSubC_t := tm2Spec_comp_timeOf mMkSub M_sub q
    have hPair_t := tm2Spec_pair_timeOf mSubCall mShift q
    have hOut_t := tm2Spec_comp_timeOf (TM2Spec.pair mSubCall mShift) tmIntShiftL q
    have hTmNat : M_outTerm.timeOf q ≤ 8 * M_sub.timeOf (mkSub q) + A_os * s ^ D_os := by
      dsimp only [M_outTerm, mSubCall] at hSubC_t hPair_t hOut_t ⊢
      rw [hOut_t, hPair_t, hSubC_t]
      dsimp only [mkSub] at hMk_oD ⊢
      dsimp only [zVal, shVal] at hSub_oD hSh_oD hPair_oD hShL_t hShL_oD
      linarith only [hIn_D, hMk_tD, hMk_oD, hSh_tD, hSub_oD, hSh_oD, hPair_oD, hShL_t, hShL_oD,
        h1Dos, hAos_exp]
    have hTmNat' : M_outTerm.timeOf q ≤ 4 * (2 * M_sub.timeOf (mkSub q)) + A_os * s ^ D_os := by
      linarith only [hTmNat]
    have hSub_p' : (M_sub.timeOf (mkSub q) : ℝ) ≤ (A_ts : ℝ) * (s : ℝ) ^ d_ts *
        (2 : ℝ) ^ (c_t * (s : ℝ) / Real.sqrt (Real.log (s : ℝ))) := by
      have h1 := hSub_p.1
      dsimp only [mkSub] at h1
      have hs_eq : ((r * coupledM' M₀ q.val.1.val.1 : ℕ) : ℝ) = (s : ℝ) := rfl
      simpa only [Nat.cast_mul, hs_eq] using h1
    have hSub2 : ((2 * M_sub.timeOf (mkSub q) : ℕ) : ℝ) ≤ ((2 * A_ts : ℕ) : ℝ) * (s : ℝ) ^ d_ts *
        (2 : ℝ) ^ (c_t * (s : ℝ) / Real.sqrt (Real.log (s : ℝ))) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using
        mul_le_mul_of_nonneg_left hSub_p' (by norm_num : (0 : ℝ) ≤ 2)
    have hAot_ge : 4 * (2 * A_ts) + A_os ≤ A_ot := by
      dsimp only [A_ot]; generalize A_ts = X; generalize A_os = Y; clear * -; omega
    exact ⟨subexp_comp_arith hc (hSize2 q.val.1) (le_max_left _ _) (le_max_right _ _)
      hAot_ge hTmNat' hSub2, hSp⟩

/-- **Loop 3 Machine (`coupledTotalAccMachine_exists`)**: computes `coupledTotalAccInt M₀ _ p`
for every `p : CoupledEvalInput r` in bit time `≤ 2^(C_t * p.val.1.M / √(log p.val.1.M))` and
working space `≤ C_s * p.val.1.M ^ d_s`. -/
theorem coupledTotalAccMachine_exists (r : ℕ) (hr : 1 ≤ r)
    (hBTN : Model.BTNOracleTM2) (hL : Model.UnconditionalLinnik5) :
    ∃ (M₀ : ℕ) (hM₀ : 1024 ≤ M₀) (_hrM₀ : 16 * r ≤ M₀)
      (M_tot : TM2Spec (encodeCoupledEvalInput (r := r)) intBitEnc (coupledTotalAccInt M₀ (by omega)))
      (C_t : ℝ) (C_s d_s : ℕ),
      0 < C_t ∧
      ∀ p : CoupledEvalInput r,
        (M_tot.timeOf p : ℝ) ≤ (2 : ℝ) ^ (C_t * (p.val.1.M : ℝ) / Real.sqrt (Real.log (p.val.1.M : ℝ))) ∧
        M_tot.spaceOf p ≤ C_s * p.val.1.M ^ d_s := by
  obtain ⟨M₀, hM₀, hrM₀, M_outTerm, c_t, A_ot, D_ot, A_os, D_os, hc, hAot1, hAos1, hOutTerm⟩ :=
    coupledOuterTerm_exists r hr hBTN hL
  have hM16 : 16 ≤ M₀ := by omega
  let size : CoupledEvalInput r → ℕ := fun p => r * coupledM' M₀ p.val.1
  have hSize1024 : ∀ p : CoupledEvalInput r, 1024 ≤ size p := fun p => by
    have h1 : 1024 ≤ coupledM' M₀ p.val.1 := by unfold coupledM'; omega
    exact le_trans h1 (Nat.le_mul_of_pos_left _ hr)
  have hSize2 : ∀ p : CoupledEvalInput r, 2 ≤ size p := fun p => by have := hSize1024 p; omega
  have hIn : ∀ p : CoupledEvalInput r, (encodeCoupledEvalInput p).length ≤ 30 * (size p) ^ 1 := fun p => by
    have h1 := encodeCoupledEvalInput_length_le p
    have hM3 : 3 ≤ p.val.1.M := p.val.1.hM_ge
    have hM_le : p.val.1.M ≤ coupledM' M₀ p.val.1 := by unfold coupledM'; omega
    have hM'le : coupledM' M₀ p.val.1 ≤ size p := Nat.le_mul_of_pos_left _ hr
    have ha : r * p.val.1.M ≤ size p := Nat.mul_le_mul_left r hM_le
    have hb : p.val.1.M ≤ size p := le_trans hM_le hM'le
    have hr1 : (6 * r + 4) * p.val.1.M = 6 * (r * p.val.1.M) + 4 * p.val.1.M := by ring
    have hr2 : r ≤ r * p.val.1.M := Nat.le_mul_of_pos_right r (by omega)
    have hs1024 := hSize1024 p
    rw [pow_one]; omega
  let N : CoupledEvalInput r → ℕ := fun _ => 2 ^ r - 1
  have hN_pos : ∀ p : CoupledEvalInput r, 1 ≤ N p := fun _ => by
    have h2r : 2 ≤ 2 ^ r := by simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) hr
    dsimp only [N]; omega
  have hN_le : ∀ p : CoupledEvalInput r, N p ≤ (2 ^ r) * (size p) ^ 0 := fun _ => by
    dsimp only [N]; rw [pow_zero, mul_one]; exact Nat.sub_le _ _
  let mN : PTM2 (encodeCoupledEvalInput (r := r)) natEnc N := PTM2.const _ natEnc (2 ^ r - 1)
  have hMN : PolySize size mN.spec := polySize_of_polyTM2 hSize2 mN.poly hIn
  obtain ⟨M_tot, A_t', d_t', A_s', d_s', _, _, hTot⟩ :=
    subexp_sumLoop_tm2 size hSize2 hIn N hN_pos hN_le mN.spec hMN
      (fun q =>
        let hMask : ∃ i, maskOfNat r (q.val.2 + 1) i = true := maskOfNat_nonempty (by omega)
          (by have := q.property; dsimp only [N] at this; have := Nat.one_le_pow r 2 (by decide); omega)
        coupledSubsetAccInt M₀ hM16 q.val.1 (maskOfNat r (q.val.2 + 1)) hMask *
          ((2 ^ (coupledShiftEMax r (coupledM' M₀ q.val.1.val.1) -
            coupledShiftE r (maskCard (maskOfNat r (q.val.2 + 1))) (coupledM' M₀ q.val.1.val.1)) : ℕ) : ℤ))
      M_outTerm hc hAot1 hAos1 hOutTerm
  let M_tot' : TM2Spec (encodeCoupledEvalInput (r := r)) intBitEnc (coupledTotalAccInt M₀ hM16) :=
    M_tot.weaken (fun p => by unfold coupledTotalAccInt; rfl) M_tot.timeOf M_tot.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)
  obtain ⟨C_t, hCt_pos, hAbs⟩ := subexp_time_absorb A_t' d_t' c_t hc r (r * (M₀ + 1))
  refine ⟨M₀, hM₀, hrM₀, M_tot', C_t, A_s' * (r * (M₀ + 2)) ^ d_s', d_s', hCt_pos, fun p => ?_⟩
  have hM3 : 3 ≤ p.val.1.M := p.val.1.hM_ge
  have hS_lin : size p ≤ r * p.val.1.M + r * (M₀ + 1) := by
    dsimp only [size, coupledM']; rw [show p.val.1.M + 1 + M₀ = p.val.1.M + (M₀ + 1) by omega, Nat.mul_add]
  have hS_mul : size p ≤ (r * (M₀ + 2)) * p.val.1.M := by
    have h1 : r * (M₀ + 1) ≤ r * (M₀ + 1) * p.val.1.M := Nat.le_mul_of_pos_right _ (by omega)
    have h2 : (r * (M₀ + 2)) * p.val.1.M = r * p.val.1.M + r * (M₀ + 1) * p.val.1.M := by ring
    omega
  have hTot_p := hTot p
  change (M_tot.timeOf p : ℝ) ≤ _ ∧ M_tot.spaceOf p ≤ _
  refine ⟨le_trans hTot_p.1 (hAbs p.val.1.M (size p) (by omega) (hSize2 p) hS_lin), ?_⟩
  calc M_tot.spaceOf p ≤ A_s' * (size p) ^ d_s' := hTot_p.2
    _ ≤ A_s' * ((r * (M₀ + 2)) * p.val.1.M) ^ d_s' := Nat.mul_le_mul_left A_s' (Nat.pow_le_pow_left hS_mul d_s')
    _ = A_s' * (r * (M₀ + 2)) ^ d_s' * p.val.1.M ^ d_s' := by rw [mul_pow, mul_assoc]

end PrimeDirichletTM2.TM2.AffineCounting
