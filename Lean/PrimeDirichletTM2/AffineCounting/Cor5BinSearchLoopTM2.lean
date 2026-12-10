import PrimeDirichletTM2.AffineCounting.Cor5FixedCountTM2

/-!
# Corollary 5 Dyadic Binary Search Loop (`Cor5BinSearchLoopTM2`)

Implements the `O(M)`-iteration `FinTM2` binary search loop `tmCor5Loop` over `[x.N, 2 * x.N]`
using `tmFixedCount` and `tmLoopBounded`, proving its termination, exactness (`cor5Final_spec`),
and sharp subexponential time / polynomial space bounds (`tmCor5Loop_bounds`).
-/

open Turing Computability StateTransition BigOperators Finset
open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory PrimeDirichletTM2.QuadratureMath
open PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines PrimeDirichletTM2.TM2.Main
open PrimeDirichletTM2.TM2.BTNEngine PrimeDirichletTM2.TM2.ArithSubroutines PrimeDirichletTM2.BTNMath

namespace PrimeDirichletTM2.TM2.AffineCounting

set_option Elab.async false

/-- Binary search state `((x, cLo), (lo, hi))` with `cLo ≤ x.N` and `x.N ≤ lo ≤ hi ≤ 2 * x.N`. -/
abbrev Cor5State :=
  { s : (NatGe2 × ℕ) × (ℕ × ℕ) //
    s.1.2 ≤ s.1.1.N ∧ s.1.1.N ≤ s.2.1 ∧ s.2.1 ≤ s.2.2 ∧ s.2.2 ≤ 2 * s.1.1.N }

abbrev Cor5Raw := (List Bool × ℕ) × (ℕ × ℕ)
abbrev cor5RawEnc : Cor5Raw → List Bool :=
  pairBitEnc (pairBitEnc boolListBitEnc natEnc) nat2Enc

def cor5StateEnc (s : Cor5State) : List Bool :=
  cor5RawEnc ((encodeNatGe2 s.val.1.1, s.val.1.2), s.val.2)

lemma cor5StateEnc_length_le (s : Cor5State) :
    (cor5StateEnc s).length ≤ 25 * s.val.1.1.M + 30 := by
  have hN := natGe2_N_lt_two_pow s.val.1.1
  have h2N : 2 * s.val.1.1.N ≤ 2 ^ (s.val.1.1.M + 1) := by rw [pow_succ']; omega
  have hcL := natEnc_length_le_of_le_two_pow (le_trans s.property.1 (le_of_lt hN))
  have hloL := natEnc_length_le_of_le_two_pow (le_trans (le_trans s.property.2.2.1 s.property.2.2.2) h2N)
  have hhiL := natEnc_length_le_of_le_two_pow (le_trans s.property.2.2.2 h2N)
  have hrw : (encodeNatGe2 s.val.1.1).length = s.val.1.1.M := by simp [encodeNatGe2, fixedWidthBits]
  simp only [cor5StateEnc, cor5RawEnc, pairBitEnc_length, boolListBitEnc_length_eq, hrw]
  omega

private def cor5ToMidQuery (s : Cor5State) : FixedQuery :=
  ⟨(s.val.1.1, (s.val.2.1 + s.val.2.2) / 2), by
    dsimp only; have hN := s.val.1.1.hN; have := s.property.2.1; have := s.property.2.2.1; omega,
    by dsimp only; have := s.property.2.2.1; have := s.property.2.2.2; omega⟩

private noncomputable def ptmCor5ToMidRaw :
    PTM2 cor5RawEnc (pairBitEnc boolListBitEnc natEnc) (fun s => (s.1.1, (s.2.1 + s.2.2) / 2)) :=
  let mR := (PTM2.fst (pairBitEnc boolListBitEnc natEnc) nat2Enc).comp (PTM2.fst boolListBitEnc natEnc)
  let mLH := PTM2.snd (pairBitEnc boolListBitEnc natEnc) nat2Enc
  let mMid := (mLH.comp PTM2.natAdd).comp PTM2.natShiftR1
  mR.pair mMid

private noncomputable def tmCor5ToMidRaw := ptmCor5ToMidRaw.spec
private lemma polyTM2_cor5ToMidRaw : PolyTM2 tmCor5ToMidRaw := ptmCor5ToMidRaw.poly
attribute [irreducible] tmCor5ToMidRaw

private noncomputable def tmCor5ToMid : TM2Spec cor5StateEnc fixedQueryEnc cor5ToMidQuery :=
  tmCor5ToMidRaw.pullback (fun s => ((encodeNatGe2 s.val.1.1, s.val.1.2), s.val.2))
    (fun _ => rfl) (fun _ => rfl)

private lemma tmCor5ToMid_poly :
    ∃ C d : ℕ, ∀ s : Cor5State,
      tmCor5ToMid.timeOf s ≤ C * s.val.1.1.M ^ d ∧ tmCor5ToMid.spaceOf s ≤ C * s.val.1.1.M ^ d := by
  rcases polyTM2_cor5ToMidRaw with ⟨C0, d0, hC0⟩
  set D := max d0 1
  refine ⟨(C0 + 1) * 40 ^ D, D, fun s => ?_⟩
  have hM3 : 3 ≤ s.val.1.1.M := le_max_left 3 _
  have hL : (cor5StateEnc s).length + 1 ≤ 40 * s.val.1.1.M := by
    have h := cor5StateEnc_length_le s; omega
  have hp : ((cor5StateEnc s).length + 1) ^ d0 ≤ 40 ^ D * s.val.1.1.M ^ D := by
    calc _ ≤ (40 * s.val.1.1.M) ^ d0 := Nat.pow_le_pow_left hL d0
      _ ≤ (40 * s.val.1.1.M) ^ D := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
      _ = 40 ^ D * s.val.1.1.M ^ D := Nat.mul_pow 40 _ D
  have hc : C0 * (40 ^ D * s.val.1.1.M ^ D) ≤ (C0 + 1) * 40 ^ D * s.val.1.1.M ^ D := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  exact ⟨le_trans (hC0 _).1 (le_trans (Nat.mul_le_mul_left _ hp) hc),
         le_trans (hC0 _).2 (le_trans (Nat.mul_le_mul_left _ hp) hc)⟩
attribute [irreducible] tmCor5ToMid

private def cor5UpdateRaw (p : Cor5Raw × ℕ) : Cor5Raw ⊕ ℕ :=
  let s := p.1
  let cMid := p.2
  if decide (s.2.2 ≤ s.2.1) then .inr s.2.1
  else
    let mid := (s.2.1 + s.2.2) / 2
    if decide (s.1.2 < cMid) then .inl (s.1, (s.2.1, mid))
    else .inl (s.1, (mid + 1, s.2.2))

private noncomputable def ptmCor5Update :
    PTM2 (pairBitEnc cor5RawEnc natEnc) (sumBitEnc cor5RawEnc natEnc) cor5UpdateRaw :=
  let mS := PTM2.fst cor5RawEnc natEnc
  let mCM := PTM2.snd cor5RawEnc natEnc
  let m1 := mS.comp (PTM2.fst (pairBitEnc boolListBitEnc natEnc) nat2Enc)
  let mCLo := m1.comp (PTM2.snd boolListBitEnc natEnc)
  let m2 := mS.comp (PTM2.snd (pairBitEnc boolListBitEnc natEnc) nat2Enc)
  let mLo := m2.comp (PTM2.fst natEnc natEnc)
  let mHi := m2.comp (PTM2.snd natEnc natEnc)
  let mDone := (mHi.pair mLo).comp PTM2.natLe
  let mMid := (m2.comp PTM2.natAdd).comp PTM2.natShiftR1
  let mLeft := (mCLo.pair mCM).comp PTM2.natLt
  let mInlL := (m1.pair (mLo.pair mMid)).comp (PTM2.inl cor5RawEnc natEnc)
  let mInlR := (m1.pair ((mMid.comp (PTM2.addConst 1)).pair mHi)).comp (PTM2.inl cor5RawEnc natEnc)
  (mDone.cond (mLo.comp (PTM2.inr cor5RawEnc natEnc)) (mLeft.cond mInlL mInlR)).weaken (fun _ => rfl)

private noncomputable def tmCor5UpdateRaw := ptmCor5Update.spec
private lemma polyTM2_cor5UpdateRaw : PolyTM2 tmCor5UpdateRaw := ptmCor5Update.poly
attribute [irreducible] tmCor5UpdateRaw

noncomputable def cor5StepFn {r : ℕ} (a : Fin r → ℕ) (b : Fin r → ℤ) (s : Cor5State) :
    Cor5State ⊕ ℕ :=
  if _h : s.val.2.2 ≤ s.val.2.1 then .inr s.val.2.1
  else
    let mid := (s.val.2.1 + s.val.2.2) / 2
    if s.val.1.2 < piAffineFixed a b mid then
      .inl ⟨(s.val.1, (s.val.2.1, mid)), s.property.1, s.property.2.1,
        by dsimp only; have := s.property.2.2.1; omega, by dsimp only; have := s.property.2.2.2; omega⟩
    else
      .inl ⟨(s.val.1, (mid + 1, s.val.2.2)), s.property.1,
        by dsimp only; have := s.property.2.1; have := s.property.2.2.1; omega,
        by dsimp only; omega, s.property.2.2.2⟩

noncomputable def cor5Final {r : ℕ} (a : Fin r → ℕ) (b : Fin r → ℤ) (s : Cor5State) : ℕ :=
  if _h : s.val.2.2 ≤ s.val.2.1 then s.val.2.1
  else
    let mid := (s.val.2.1 + s.val.2.2) / 2
    if s.val.1.2 < piAffineFixed a b mid then
      cor5Final a b ⟨(s.val.1, (s.val.2.1, mid)), s.property.1, s.property.2.1,
        by dsimp only; have := s.property.2.2.1; omega, by dsimp only; have := s.property.2.2.2; omega⟩
    else
      cor5Final a b ⟨(s.val.1, (mid + 1, s.val.2.2)), s.property.1,
        by dsimp only; have := s.property.2.1; have := s.property.2.2.1; omega,
        by dsimp only; omega, s.property.2.2.2⟩
termination_by binSearchMeas s.val.2.1 s.val.2.2
decreasing_by
  · exact binSearchMeas_left_lt (by omega)
  · exact binSearchMeas_right_lt (by omega)

lemma cor5Final_le_two_mul {r : ℕ} (a : Fin r → ℕ) (b : Fin r → ℤ) :
    ∀ k (s : Cor5State), binSearchMeas s.val.2.1 s.val.2.2 = k → cor5Final a b s ≤ 2 * s.val.1.1.N := by
  intro k; induction k using Nat.strong_induction_on with
  | h k ih =>
    intro s hk
    rw [cor5Final]
    by_cases h1 : s.val.2.2 ≤ s.val.2.1
    · simp only [h1, ↓reduceDIte]
      exact le_trans s.property.2.2.1 s.property.2.2.2
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : s.val.1.2 < piAffineFixed a b ((s.val.2.1 + s.val.2.2) / 2)
      · simp only [h2, ↓reduceIte]
        exact ih _ (by dsimp only; exact hk ▸ binSearchMeas_left_lt (by omega)) _ rfl
      · simp only [h2, ↓reduceIte]
        exact ih _ (by dsimp only; exact hk ▸ binSearchMeas_right_lt (by omega)) _ rfl

lemma cor5Final_spec {r : ℕ} (a : Fin r → ℕ) (b : Fin r → ℤ) :
    ∀ k (s : Cor5State), binSearchMeas s.val.2.1 s.val.2.2 = k →
      s.val.1.2 = piAffineFixed a b (s.val.1.1.N - 1) →
      piAffineFixed a b (s.val.2.1 - 1) = s.val.1.2 →
      s.val.1.2 < piAffineFixed a b s.val.2.2 →
      let p := cor5Final a b s
      s.val.1.1.N ≤ p ∧ p ≤ 2 * s.val.1.1.N ∧
      piAffineFixed a b (p - 1) = s.val.1.2 ∧ s.val.1.2 < piAffineFixed a b p := by
  intro k; induction k using Nat.strong_induction_on with
  | h k ih =>
    intro s hk hcLo hlo hhi
    rw [cor5Final]
    by_cases hdone : s.val.2.2 ≤ s.val.2.1
    · simp only [hdone, ↓reduceDIte]
      have heq : s.val.2.1 = s.val.2.2 := le_antisymm s.property.2.2.1 hdone
      exact ⟨s.property.2.1, le_trans s.property.2.2.1 s.property.2.2.2, hlo, heq ▸ hhi⟩
    · simp only [hdone, ↓reduceDIte]
      have hlt : s.val.2.1 < s.val.2.2 := by omega
      by_cases hleft : s.val.1.2 < piAffineFixed a b ((s.val.2.1 + s.val.2.2) / 2)
      · simp only [hleft, ↓reduceIte]
        let sL : Cor5State := ⟨(s.val.1, (s.val.2.1, (s.val.2.1 + s.val.2.2) / 2)),
          s.property.1, s.property.2.1, by dsimp only; have := s.property.2.2.1; omega,
          by dsimp only; have := s.property.2.2.2; omega⟩
        exact ih (binSearchMeas sL.val.2.1 sL.val.2.2) (hk ▸ binSearchMeas_left_lt hlt) sL rfl hcLo hlo hleft
      · simp only [hleft, ↓reduceIte]
        have hmid_eq : piAffineFixed a b ((s.val.2.1 + s.val.2.2) / 2) = s.val.1.2 := by
          have hmono := piAffineFixed_mono a b (show s.val.2.1 - 1 ≤ (s.val.2.1 + s.val.2.2) / 2 by omega)
          omega
        let sR : Cor5State := ⟨(s.val.1, ((s.val.2.1 + s.val.2.2) / 2 + 1, s.val.2.2)),
          s.property.1, by dsimp only; have := s.property.2.1; have := s.property.2.2.1; omega,
          by dsimp only; omega, s.property.2.2.2⟩
        exact ih (binSearchMeas sR.val.2.1 sR.val.2.2) (hk ▸ binSearchMeas_right_lt hlt) sR rfl hcLo
          (by simpa [sR, Nat.add_sub_cancel] using hmid_eq) hhi

private noncomputable def tmCor5Step {r : ℕ} (a : Fin r → ℕ) (ha : ∀ i, 0 < a i) (b : Fin r → ℤ)
    (M₁ : TM2ComputableInTimeSpace (encodeAffineSpec (r := r)) natBitEnc piAffine)
    (hIO : TM2IODiscipline M₁.tm) :
    TM2Spec cor5StateEnc (sumBitEnc cor5StateEnc natEnc) (cor5StepFn a b) :=
  let mMid := TM2Spec.comp tmCor5ToMid (tmFixedCount a ha b M₁ hIO)
  let mPair := TM2Spec.pair (TM2Spec.id cor5StateEnc) mMid
  let mUp : TM2Spec (pairBitEnc cor5StateEnc natEnc) (sumBitEnc cor5StateEnc natEnc)
      (fun p : Cor5State × ℕ =>
        if _h : p.1.val.2.2 ≤ p.1.val.2.1 then .inr p.1.val.2.1
        else
          let mid := (p.1.val.2.1 + p.1.val.2.2) / 2
          if p.1.val.1.2 < p.2 then
            .inl ⟨(p.1.val.1, (p.1.val.2.1, mid)), p.1.property.1, p.1.property.2.1,
              by dsimp only; have := p.1.property.2.2.1; omega, by dsimp only; have := p.1.property.2.2.2; omega⟩
          else
            .inl ⟨(p.1.val.1, (mid + 1, p.1.val.2.2)), p.1.property.1,
              by dsimp only; have := p.1.property.2.1; have := p.1.property.2.2.1; omega,
              by dsimp only; omega, p.1.property.2.2.2⟩) :=
    tmCor5UpdateRaw.pullback (fun p => (((encodeNatGe2 p.1.val.1.1, p.1.val.1.2), p.1.val.2), p.2))
      (fun _ => rfl)
      (fun p => by
        unfold cor5UpdateRaw; dsimp only
        by_cases h1 : p.1.val.2.2 ≤ p.1.val.2.1
        · simp only [h1, decide_true, ↓reduceIte, ↓reduceDIte]; rfl
        · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
          by_cases h2 : p.1.val.1.2 < p.2 <;> simp only [h2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] <;> rfl)
  (TM2Spec.comp mPair mUp).weaken (fun _ => rfl) _ _ (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmCor5Step_space {r : ℕ} (a : Fin r → ℕ) (ha : ∀ i, 0 < a i) (b : Fin r → ℤ)
    (M₁ : TM2ComputableInTimeSpace (encodeAffineSpec (r := r)) natBitEnc piAffine)
    (hIO : TM2IODiscipline M₁.tm)
    {Cm dm Af Asf dsf Cu du D : ℕ}
    (hCm : ∀ s : Cor5State, tmCor5ToMid.timeOf s ≤ Cm * s.val.1.1.M ^ dm ∧ tmCor5ToMid.spaceOf s ≤ Cm * s.val.1.1.M ^ dm)
    (hFs_all : ∀ q : FixedQuery, (tmFixedCount a ha b M₁ hIO).spaceOf q ≤ Asf * q.val.1.M ^ dsf)
    (hCu : ∀ p : Cor5Raw × ℕ, tmCor5UpdateRaw.timeOf p ≤ Cu * ((pairBitEnc cor5RawEnc natEnc p).length + 1) ^ du ∧
      tmCor5UpdateRaw.spaceOf p ≤ Cu * ((pairBitEnc cor5RawEnc natEnc p).length + 1) ^ du)
    (hdm : dm ≤ D) (hdsf : dsf ≤ D) (hdu : du ≤ D) (h1D_le : 1 ≤ D) (s : Cor5State) :
    let Ku := (Cu + 1) * 100 ^ D
    let K := 100 * (Cm + Af + Asf + Ku + 500)
    (tmCor5Step a ha b M₁ hIO).spaceOf s ≤ K * s.val.1.1.M ^ D := by
  intro Ku K
  set M := s.val.1.1.M
  have hM3 : 3 ≤ M := le_max_left 3 _
  have hM1 : 1 ≤ M := by omega
  have hMD : M ≤ M ^ D := by simpa only [pow_one] using Nat.pow_le_pow_right hM1 h1D_le
  have hStL : (cor5StateEnc s).length ≤ 25 * M + 30 := cor5StateEnc_length_le s
  have hMidQL : (fixedQueryEnc (cor5ToMidQuery s)).length ≤ 10 * M + 10 := fixedQueryEnc_length_le _
  have hcMidL : (natEnc (piAffineFixed a b (cor5ToMidQuery s).val.2)).length ≤ M + 2 := by
    have hN : s.val.1.1.N < 2 ^ M := natGe2_N_lt_two_pow s.val.1.1
    have h2 : 2 * s.val.1.1.N ≤ 2 ^ (M + 1) := by rw [pow_succ']; omega
    exact natEnc_length_le_of_le_two_pow (le_trans (piAffineFixed_le_n a b _) (le_trans (cor5ToMidQuery s).property.2 h2))
  have hPairL : (pairBitEnc cor5StateEnc natEnc (s, piAffineFixed a b (cor5ToMidQuery s).val.2)).length ≤ 60 * M + 70 := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hOutL : (sumBitEnc cor5StateEnc natEnc (cor5StepFn a b s)).length ≤ 25 * M + 32 := by
    unfold cor5StepFn; dsimp only
    by_cases h1 : s.val.2.2 ≤ s.val.2.1
    · simp only [h1, ↓reduceDIte, sumBitEnc_inr_len]
      have hN : s.val.1.1.N < 2 ^ M := natGe2_N_lt_two_pow s.val.1.1
      have h2N : 2 * s.val.1.1.N ≤ 2 ^ (M + 1) := by rw [pow_succ']; omega
      have := natEnc_length_le_of_le_two_pow (le_trans (le_trans s.property.2.2.1 s.property.2.2.2) h2N)
      omega
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : s.val.1.2 < piAffineFixed a b ((s.val.2.1 + s.val.2.2) / 2)
      · simp only [h2, ↓reduceIte, sumBitEnc_inl_len]
        have hlen := cor5StateEnc_length_le ⟨(s.val.1, (s.val.2.1, (s.val.2.1 + s.val.2.2) / 2)),
          s.property.1, s.property.2.1, by dsimp only; have := s.property.2.2.1; omega, by dsimp only; have := s.property.2.2.2; omega⟩
        change _ ≤ 25 * M + 30 at hlen; omega
      · simp only [h2, ↓reduceIte, sumBitEnc_inl_len]
        have hlen := cor5StateEnc_length_le ⟨(s.val.1, ((s.val.2.1 + s.val.2.2) / 2 + 1, s.val.2.2)),
          s.property.1, by dsimp only; have := s.property.2.1; have := s.property.2.2.1; omega, by dsimp only; omega, s.property.2.2.2⟩
        change _ ≤ 25 * M + 30 at hlen; omega
  have hCmS : tmCor5ToMid.spaceOf s ≤ Cm * M ^ D :=
    le_trans (hCm s).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 hdm))
  have hFs : (tmFixedCount a ha b M₁ hIO).spaceOf (cor5ToMidQuery s) ≤ Asf * M ^ D :=
    le_trans (hFs_all (cor5ToMidQuery s)) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 hdsf))
  set upIn : Cor5Raw × ℕ := (((encodeNatGe2 s.val.1.1, s.val.1.2), s.val.2), piAffineFixed a b (cor5ToMidQuery s).val.2)
  have hCuS : tmCor5UpdateRaw.spaceOf upIn ≤ Ku * M ^ D := by
    have h1 : (pairBitEnc cor5RawEnc natEnc upIn).length + 1 ≤ 100 * M := by
      change (pairBitEnc cor5StateEnc natEnc (s, piAffineFixed a b (cor5ToMidQuery s).val.2)).length + 1 ≤ _; omega
    have h2 : ((pairBitEnc cor5RawEnc natEnc upIn).length + 1) ^ du ≤ 100 ^ D * M ^ D := by
      calc _ ≤ (100 * M) ^ du := Nat.pow_le_pow_left h1 du
        _ ≤ (100 * M) ^ D := Nat.pow_le_pow_right (by omega) hdu
        _ = 100 ^ D * M ^ D := Nat.mul_pow 100 M D
    have h3 : Cu * (100 ^ D * M ^ D) ≤ Ku * M ^ D := by
      dsimp only [Ku]; rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    exact le_trans (hCu upIn).2 (le_trans (Nat.mul_le_mul_left _ h2) h3)
  let mMid := TM2Spec.comp tmCor5ToMid (tmFixedCount a ha b M₁ hIO)
  let mPair := TM2Spec.pair (TM2Spec.id cor5StateEnc) mMid
  have hIdS : (TM2Spec.id cor5StateEnc).spaceOf s = 3 * (cor5StateEnc s).length + 1 :=
    tm2Spec_id_spaceOf cor5StateEnc s
  have hSpMid : mMid.spaceOf s ≤ Cm * M ^ D + Asf * M ^ D + 100 * M ^ D := by
    have h1 : mMid.spaceOf s ≤ _ := tm2Spec_comp_spaceOf_le tmCor5ToMid (tmFixedCount a ha b M₁ hIO) s
    have hlin : 2 * (cor5StateEnc s).length + (fixedQueryEnc (cor5ToMidQuery s)).length +
        2 * (natEnc (piAffineFixed a b (cor5ToMidQuery s).val.2)).length + 1 ≤ 100 * M ^ D :=
      le_trans (by omega) (Nat.mul_le_mul_left 100 hMD)
    omega
  have hSpPair : mPair.spaceOf s ≤ Cm * M ^ D + Asf * M ^ D + 500 * M ^ D := by
    have h1 : mPair.spaceOf s ≤ _ := tm2Spec_pair_spaceOf_le (TM2Spec.id cor5StateEnc) mMid s
    have hlin : 3 * (cor5StateEnc s).length + 1 + 4 * (cor5StateEnc s).length +
        3 * (cor5StateEnc s).length + 2 * (natEnc (piAffineFixed a b (cor5ToMidQuery s).val.2)).length + 10 ≤
        400 * M ^ D := le_trans (by omega) (Nat.mul_le_mul_left 400 hMD)
    omega
  have hSpAll : (tmCor5Step a ha b M₁ hIO).spaceOf s ≤
      mPair.spaceOf s + tmCor5UpdateRaw.spaceOf upIn +
      2 * (cor5StateEnc s).length + (pairBitEnc cor5StateEnc natEnc (s, piAffineFixed a b (cor5ToMidQuery s).val.2)).length +
      2 * (sumBitEnc cor5StateEnc natEnc (cor5StepFn a b s)).length + 1 :=
    tm2Spec_comp_spaceOf_le mPair _ s
  have hLinAll : 2 * (cor5StateEnc s).length + (pairBitEnc cor5StateEnc natEnc (s, piAffineFixed a b (cor5ToMidQuery s).val.2)).length +
      2 * (sumBitEnc cor5StateEnc natEnc (cor5StepFn a b s)).length + 1 ≤ 500 * M ^ D :=
    le_trans (by omega) (Nat.mul_le_mul_left 500 hMD)
  have hKeq : K * M ^ D = 100 * (Cm * M ^ D) + 100 * (Af * M ^ D) + 100 * (Asf * M ^ D) +
      100 * (Ku * M ^ D) + 50000 * M ^ D := by dsimp only [K]; ring
  omega

private lemma tmCor5Step_bounds {r : ℕ} (hr : 1 ≤ r) (a : Fin r → ℕ) (ha : ∀ i, 0 < a i)
    (b : Fin r → ℤ)
    (M₁ : TM2ComputableInTimeSpace (encodeAffineSpec (r := r)) natBitEnc piAffine)
    (hIO : TM2IODiscipline M₁.tm)
    {C_t C_s : ℝ} {d_s : ℕ} (hCt : 0 < C_t) (hCs : 0 < C_s)
    (hB : ∀ x : AffineSpec r,
      (M₁.time (encodeAffineSpec x).length : ℝ) ≤
        (2 : ℝ) ^ (C_t * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
      (M₁.space (encodeAffineSpec x).length : ℝ) ≤ C_s * (x.M : ℝ) ^ d_s) :
    let c' : ℝ := ((fixedShift a b + 1 : ℕ) : ℝ) * C_t
    ∃ A_t d_t A_s d_s' : ℕ, ∀ s : Cor5State,
      ((tmCor5Step a ha b M₁ hIO).timeOf s : ℝ) ≤ (A_t : ℝ) * (s.val.1.1.M : ℝ) ^ d_t *
        (2 : ℝ) ^ (c' * (s.val.1.1.M : ℝ) / Real.sqrt (Real.log (s.val.1.1.M : ℝ))) ∧
      (tmCor5Step a ha b M₁ hIO).spaceOf s ≤ A_s * s.val.1.1.M ^ d_s' := by
  intro c'
  obtain ⟨Cm, dm, hCm⟩ := tmCor5ToMid_poly
  obtain ⟨Af, df, Asf, dsf, hF⟩ := tmFixedCount_bounds hr a ha b M₁ hIO hCt hCs hB
  rcases polyTM2_cor5UpdateRaw with ⟨Cu, du, hCu⟩
  set D := max (max (max dm df) (max dsf du)) 1
  set Ku := (Cu + 1) * 100 ^ D
  set K := 100 * (Cm + Af + Asf + Ku + 500)
  have hdm : dm ≤ D := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hdf : df ≤ D := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hdsf : dsf ≤ D := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hdu : du ≤ D := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have h1D_le : 1 ≤ D := le_max_right (max (max dm df) (max dsf du)) 1
  refine ⟨K, D, K, D, fun s => ⟨?_, tmCor5Step_space a ha b M₁ hIO hCm (fun q => (hF q).2) hCu hdm hdsf hdu h1D_le s⟩⟩
  set M := s.val.1.1.M
  have hM3 : 3 ≤ M := le_max_left 3 _
  have hM1 : 1 ≤ M := by omega
  have hM2 : 2 ≤ M := by omega
  have hMD : M ≤ M ^ D := by simpa only [pow_one] using Nat.pow_le_pow_right hM1 h1D_le
  have hStL : (cor5StateEnc s).length ≤ 25 * M + 30 := cor5StateEnc_length_le s
  have hMidQL : (fixedQueryEnc (cor5ToMidQuery s)).length ≤ 10 * M + 10 := fixedQueryEnc_length_le _
  have hcMidL : (natEnc (piAffineFixed a b (cor5ToMidQuery s).val.2)).length ≤ M + 2 := by
    have hN : s.val.1.1.N < 2 ^ M := natGe2_N_lt_two_pow s.val.1.1
    have h2 : 2 * s.val.1.1.N ≤ 2 ^ (M + 1) := by rw [pow_succ']; omega
    exact natEnc_length_le_of_le_two_pow (le_trans (piAffineFixed_le_n a b _) (le_trans (cor5ToMidQuery s).property.2 h2))
  have hPairL : (pairBitEnc cor5StateEnc natEnc (s, piAffineFixed a b (cor5ToMidQuery s).val.2)).length ≤ 60 * M + 70 := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hOutL : (sumBitEnc cor5StateEnc natEnc (cor5StepFn a b s)).length ≤ 25 * M + 32 := by
    unfold cor5StepFn; dsimp only
    by_cases h1 : s.val.2.2 ≤ s.val.2.1
    · simp only [h1, ↓reduceDIte, sumBitEnc_inr_len]
      have hN : s.val.1.1.N < 2 ^ M := natGe2_N_lt_two_pow s.val.1.1
      have h2N : 2 * s.val.1.1.N ≤ 2 ^ (M + 1) := by rw [pow_succ']; omega
      have := natEnc_length_le_of_le_two_pow (le_trans (le_trans s.property.2.2.1 s.property.2.2.2) h2N)
      omega
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : s.val.1.2 < piAffineFixed a b ((s.val.2.1 + s.val.2.2) / 2)
      · simp only [h2, ↓reduceIte, sumBitEnc_inl_len]
        have hlen := cor5StateEnc_length_le ⟨(s.val.1, (s.val.2.1, (s.val.2.1 + s.val.2.2) / 2)),
          s.property.1, s.property.2.1, by dsimp only; have := s.property.2.2.1; omega, by dsimp only; have := s.property.2.2.2; omega⟩
        change _ ≤ 25 * M + 30 at hlen; omega
      · simp only [h2, ↓reduceIte, sumBitEnc_inl_len]
        have hlen := cor5StateEnc_length_le ⟨(s.val.1, ((s.val.2.1 + s.val.2.2) / 2 + 1, s.val.2.2)),
          s.property.1, by dsimp only; have := s.property.2.1; have := s.property.2.2.1; omega, by dsimp only; omega, s.property.2.2.2⟩
        change _ ≤ 25 * M + 30 at hlen; omega
  have hCmT : tmCor5ToMid.timeOf s ≤ Cm * M ^ D :=
    le_trans (hCm s).1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 hdm))
  set upIn : Cor5Raw × ℕ := (((encodeNatGe2 s.val.1.1, s.val.1.2), s.val.2), piAffineFixed a b (cor5ToMidQuery s).val.2)
  have hCuT : tmCor5UpdateRaw.timeOf upIn ≤ Ku * M ^ D := by
    have h1 : (pairBitEnc cor5RawEnc natEnc upIn).length + 1 ≤ 100 * M := by
      change (pairBitEnc cor5StateEnc natEnc (s, piAffineFixed a b (cor5ToMidQuery s).val.2)).length + 1 ≤ _; omega
    have h2 : ((pairBitEnc cor5RawEnc natEnc upIn).length + 1) ^ du ≤ 100 ^ D * M ^ D := by
      calc _ ≤ (100 * M) ^ du := Nat.pow_le_pow_left h1 du
        _ ≤ (100 * M) ^ D := Nat.pow_le_pow_right (by omega) hdu
        _ = 100 ^ D * M ^ D := Nat.mul_pow 100 M D
    have h3 : Cu * (100 ^ D * M ^ D) ≤ Ku * M ^ D := by
      dsimp only [Ku]; rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    exact le_trans (hCu upIn).1 (le_trans (Nat.mul_le_mul_left _ h2) h3)
  have hF' := hF (cor5ToMidQuery s)
  let mMid := TM2Spec.comp tmCor5ToMid (tmFixedCount a ha b M₁ hIO)
  let mPair := TM2Spec.pair (TM2Spec.id cor5StateEnc) mMid
  have hEqT : (tmCor5Step a ha b M₁ hIO).timeOf s =
      2 * mPair.timeOf s + 2 * tmCor5UpdateRaw.timeOf upIn +
      4 * (cor5StateEnc s).length + 4 * (pairBitEnc cor5StateEnc natEnc (s, piAffineFixed a b (cor5ToMidQuery s).val.2)).length +
      4 * (sumBitEnc cor5StateEnc natEnc (cor5StepFn a b s)).length + 18 := by
    change (TM2Spec.comp mPair _).timeOf s = _
    rw [tm2Spec_comp_timeOf]; rfl
  have hPairT : mPair.timeOf s = 2 * (TM2Spec.id cor5StateEnc).timeOf s + 2 * mMid.timeOf s +
      6 * (cor5StateEnc s).length + 4 * (cor5StateEnc s).length +
      4 * (natEnc (piAffineFixed a b (cor5ToMidQuery s).val.2)).length + 22 := by
    dsimp only [mPair]; rw [tm2Spec_pair_timeOf]
  have hMidT : mMid.timeOf s = 2 * tmCor5ToMid.timeOf s + 2 * (tmFixedCount a ha b M₁ hIO).timeOf (cor5ToMidQuery s) +
      4 * (cor5StateEnc s).length + 4 * (fixedQueryEnc (cor5ToMidQuery s)).length +
      4 * (natEnc (piAffineFixed a b (cor5ToMidQuery s).val.2)).length + 18 := by
    dsimp only [mMid]; rw [tm2Spec_comp_timeOf]
  have hIdT : (TM2Spec.id cor5StateEnc).timeOf s ≤ 4 * (cor5StateEnc s).length + 8 := by
    rw [tm2Spec_id_timeOf]; omega
  set E := (2 : ℝ) ^ (c' * (M : ℝ) / Real.sqrt (Real.log (M : ℝ)))
  have hc'pos : 0 < c' := mul_pos (by positivity) hCt
  have hE1 : (1 : ℝ) ≤ E := one_le_two_rpow_subexp hc'pos hM2
  have hFt : ((tmFixedCount a ha b M₁ hIO).timeOf (cor5ToMidQuery s) : ℝ) ≤ (Af : ℝ) * (M : ℝ) ^ D * E :=
    le_trans hF'.1 (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast hM1) hdf) (by positivity))
      (by positivity))
  have hCmR : (tmCor5ToMid.timeOf s : ℝ) ≤ (Cm : ℝ) * (M : ℝ) ^ D * E :=
    le_trans (by exact_mod_cast hCmT) (le_mul_of_one_le_right (by positivity) hE1)
  have hCuR : (tmCor5UpdateRaw.timeOf upIn : ℝ) ≤ (Ku : ℝ) * (M : ℝ) ^ D * E :=
    le_trans (by exact_mod_cast hCuT) (le_mul_of_one_le_right (by positivity) hE1)
  have hCombN : (tmCor5Step a ha b M₁ hIO).timeOf s ≤
      8 * tmCor5ToMid.timeOf s + 8 * (tmFixedCount a ha b M₁ hIO).timeOf (cor5ToMidQuery s) +
      2 * tmCor5UpdateRaw.timeOf upIn + 5000 * M ^ D := by
    have hlin : 100 * (cor5StateEnc s).length + 20 * (fixedQueryEnc (cor5ToMidQuery s)).length +
        30 * (natEnc (piAffineFixed a b (cor5ToMidQuery s).val.2)).length +
        4 * (pairBitEnc cor5StateEnc natEnc (s, piAffineFixed a b (cor5ToMidQuery s).val.2)).length +
        4 * (sumBitEnc cor5StateEnc natEnc (cor5StepFn a b s)).length + 200 ≤ 5000 * M ^ D :=
      le_trans (by omega) (Nat.mul_le_mul_left 5000 hMD)
    linarith only [hEqT, hPairT, hMidT, hIdT, hlin]
  have hCombR : ((tmCor5Step a ha b M₁ hIO).timeOf s : ℝ) ≤
      8 * (tmCor5ToMid.timeOf s : ℝ) +
      8 * ((tmFixedCount a ha b M₁ hIO).timeOf (cor5ToMidQuery s) : ℝ) +
      2 * (tmCor5UpdateRaw.timeOf upIn : ℝ) + 5000 * ((M : ℝ) ^ D * E) := by
    have h1 : ((tmCor5Step a ha b M₁ hIO).timeOf s : ℝ) ≤
        8 * (tmCor5ToMid.timeOf s : ℝ) +
        8 * ((tmFixedCount a ha b M₁ hIO).timeOf (cor5ToMidQuery s) : ℝ) +
        2 * (tmCor5UpdateRaw.timeOf upIn : ℝ) + 5000 * (M : ℝ) ^ D := by exact_mod_cast hCombN
    have h2 : 5000 * (M : ℝ) ^ D ≤ 5000 * ((M : ℝ) ^ D * E) := by
      rw [← mul_assoc]; exact le_mul_of_one_le_right (by positivity) hE1
    linarith only [h1, h2]
  have hKeq : (K : ℝ) * (M : ℝ) ^ D * E =
      100 * ((Cm : ℝ) * (M : ℝ) ^ D * E) + 100 * ((Af : ℝ) * (M : ℝ) ^ D * E) +
      100 * ((Asf : ℝ) * (M : ℝ) ^ D * E) + 100 * ((Ku : ℝ) * (M : ℝ) ^ D * E) +
      50000 * ((M : ℝ) ^ D * E) := by dsimp only [K]; push_cast; ring
  have hP1 : (0 : ℝ) ≤ (Cm : ℝ) * (M : ℝ) ^ D * E := by positivity
  have hP2 : (0 : ℝ) ≤ (Af : ℝ) * (M : ℝ) ^ D * E := by positivity
  have hP3 : (0 : ℝ) ≤ (Asf : ℝ) * (M : ℝ) ^ D * E := by positivity
  have hP4 : (0 : ℝ) ≤ (Ku : ℝ) * (M : ℝ) ^ D * E := by positivity
  have hPM : (0 : ℝ) ≤ (M : ℝ) ^ D * E := by positivity
  rw [hKeq]; linarith only [hCombR, hCmR, hFt, hCuR, hP1, hP2, hP3, hP4, hPM]

attribute [irreducible] tmCor5Step

/-- Binary search loop `tmCor5Loop` running `≤ s0.val.1.1.M + 2` iterations of `tmCor5Step`. -/
noncomputable def tmCor5Loop {r : ℕ} (hr : 1 ≤ r) (a : Fin r → ℕ) (ha : ∀ i, 0 < a i)
    (b : Fin r → ℤ)
    (M₁ : TM2ComputableInTimeSpace (encodeAffineSpec (r := r)) natBitEnc piAffine)
    (hIO : TM2IODiscipline M₁.tm)
    {C_t C_s : ℝ} {d_s : ℕ} (hCt : 0 < C_t) (hCs : 0 < C_s)
    (hB : ∀ x : AffineSpec r,
      (M₁.time (encodeAffineSpec x).length : ℝ) ≤
        (2 : ℝ) ^ (C_t * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
      (M₁.space (encodeAffineSpec x).length : ℝ) ≤ C_s * (x.M : ℝ) ^ d_s) :
    TM2Spec cor5StateEnc natEnc (cor5Final a b) :=
  let hSt := tmCor5Step_bounds hr a ha b M₁ hIO hCt hCs hB
  let At := Classical.choose hSt
  let dt := Classical.choose (Classical.choose_spec hSt)
  let As := Classical.choose (Classical.choose_spec (Classical.choose_spec hSt))
  let ds := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hSt)))
  let c' : ℝ := ((fixedShift a b + 1 : ℕ) : ℝ) * C_t
  let stepT : Cor5State → ℕ := fun s0 =>
    6 * expBudget c' At dt s0.val.1.1.M + 400 * s0.val.1.1.M + 500
  let stepS : Cor5State → ℕ := fun s0 =>
    As * s0.val.1.1.M ^ ds + 200 * s0.val.1.1.M + 300
  tmLoopBounded (cor5Final a b) (tmCor5Step a ha b M₁ hIO)
    (fun s0 => (s0.val.1.1.M + 2) * stepT s0) stepS
    (fun s0 => by
      have hStep : ∀ s : Cor5State,
          ((tmCor5Step a ha b M₁ hIO).timeOf s : ℝ) ≤ (At : ℝ) * (s.val.1.1.M : ℝ) ^ dt *
            (2 : ℝ) ^ (c' * (s.val.1.1.M : ℝ) / Real.sqrt (Real.log (s.val.1.1.M : ℝ))) ∧
          (tmCor5Step a ha b M₁ hIO).spaceOf s ≤ As * s.val.1.1.M ^ ds :=
        Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hSt)))
      refine loopTrace_of_measure_le
        (fun s : Cor5State => s.val.1.1 = s0.val.1.1 ∧ cor5Final a b s = cor5Final a b s0)
        (fun s => binSearchMeas s.val.2.1 s.val.2.2) (cor5Final a b)
        (s0.val.1.1.M + 2) (stepT s0) (stepS s0)
        (fun s ⟨hx, hfin⟩ => by
          have hMs : s.val.1.1.M = s0.val.1.1.M := by rw [hx]
          have hStL : (cor5StateEnc s).length ≤ 25 * s0.val.1.1.M + 30 := by
            rw [← hMs]; exact cor5StateEnc_length_le s
          have hOutL : (match cor5StepFn a b s with
              | .inl x' => (cor5StateEnc x').length
              | .inr y => (natEnc y).length) ≤ 25 * s0.val.1.1.M + 30 := by
            unfold cor5StepFn; dsimp only
            by_cases h1 : s.val.2.2 ≤ s.val.2.1
            · simp only [h1, ↓reduceDIte]
              have hN := natGe2_N_lt_two_pow s.val.1.1
              have h2N : 2 * s.val.1.1.N ≤ 2 ^ (s.val.1.1.M + 1) := by rw [pow_succ']; omega
              have := natEnc_length_le_of_le_two_pow (le_trans (le_trans s.property.2.2.1 s.property.2.2.2) h2N)
              omega
            · simp only [h1, ↓reduceDIte]
              by_cases h2 : s.val.1.2 < piAffineFixed a b ((s.val.2.1 + s.val.2.2) / 2)
              · simp only [h2, ↓reduceIte]; rw [← hMs]; exact cor5StateEnc_length_le _
              · simp only [h2, ↓reduceIte]; rw [← hMs]; exact cor5StateEnc_length_le _
          have hS := hStep s
          rw [hMs] at hS
          have hT_le : (tmCor5Step a ha b M₁ hIO).timeOf s ≤ expBudget c' At dt s0.val.1.1.M := by
            have h1 : ((tmCor5Step a ha b M₁ hIO).timeOf s : ℝ) ≤ (expBudget c' At dt s0.val.1.1.M : ℝ) := by
              unfold expBudget
              have hc := Nat.le_ceil ((At : ℝ) * (s0.val.1.1.M : ℝ) ^ dt *
                (2 : ℝ) ^ (c' * (s0.val.1.1.M : ℝ) / Real.sqrt (Real.log (s0.val.1.1.M : ℝ))))
              push_cast; linarith only [hS.1, hc]
            exact Nat.cast_le.mp h1
          refine ⟨by cases hst : cor5StepFn a b s <;> rw [hst] at hOutL <;> dsimp only [stepT] at hOutL ⊢ <;> omega,
            by cases hst : cor5StepFn a b s <;> rw [hst] at hOutL <;> dsimp only [stepS] at hOutL ⊢ <;> omega, ?_⟩
          unfold cor5StepFn; dsimp only
          by_cases hdone : s.val.2.2 ≤ s.val.2.1
          · simp only [hdone, ↓reduceDIte]
            rw [cor5Final]; simp [hdone]
          · simp only [hdone, ↓reduceDIte]
            have hlt : s.val.2.1 < s.val.2.2 := by omega
            by_cases hleft : s.val.1.2 < piAffineFixed a b ((s.val.2.1 + s.val.2.2) / 2)
            · simp only [hleft, ↓reduceIte]
              have hfin' : cor5Final a b ⟨(s.val.1, (s.val.2.1, (s.val.2.1 + s.val.2.2) / 2)),
                  s.property.1, s.property.2.1, by dsimp only; have := s.property.2.2.1; omega,
                  by dsimp only; have := s.property.2.2.2; omega⟩ = cor5Final a b s := by
                conv_rhs => rw [cor5Final]
                simp [hdone, hleft]
              exact ⟨⟨hx, hfin'.trans hfin⟩, hfin', binSearchMeas_left_lt hlt⟩
            · simp only [hleft, ↓reduceIte]
              have hfin' : cor5Final a b ⟨(s.val.1, ((s.val.2.1 + s.val.2.2) / 2 + 1, s.val.2.2)),
                  s.property.1, by dsimp only; have := s.property.2.1; have := s.property.2.2.1; omega,
                  by dsimp only; omega, s.property.2.2.2⟩ = cor5Final a b s := by
                conv_rhs => rw [cor5Final]
                simp [hdone, hleft]
              exact ⟨⟨hx, hfin'.trans hfin⟩, hfin', binSearchMeas_right_lt hlt⟩)
        s0 ⟨rfl, rfl⟩ (by
          have hN := natGe2_N_lt_two_pow s0.val.1.1
          have hdiff : s0.val.2.2 - s0.val.2.1 < 2 ^ (s0.val.1.1.M + 1) := by
            have := s0.property.2.1; have := s0.property.2.2.2; rw [pow_succ']; omega
          have := binSearchMeas_le_of_lt_two_pow hdiff
          omega))

private lemma tmCor5Loop_timeOf {r : ℕ} (hr : 1 ≤ r) (a : Fin r → ℕ) (ha : ∀ i, 0 < a i)
    (b : Fin r → ℤ)
    (M₁ : TM2ComputableInTimeSpace (encodeAffineSpec (r := r)) natBitEnc piAffine)
    (hIO : TM2IODiscipline M₁.tm)
    {C_t C_s : ℝ} {d_s : ℕ} (hCt : 0 < C_t) (hCs : 0 < C_s)
    (hB : ∀ x : AffineSpec r,
      (M₁.time (encodeAffineSpec x).length : ℝ) ≤
        (2 : ℝ) ^ (C_t * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
      (M₁.space (encodeAffineSpec x).length : ℝ) ≤ C_s * (x.M : ℝ) ^ d_s) (s0 : Cor5State) :
    let hSt := tmCor5Step_bounds hr a ha b M₁ hIO hCt hCs hB
    let At := Classical.choose hSt
    let dt := Classical.choose (Classical.choose_spec hSt)
    let c' : ℝ := ((fixedShift a b + 1 : ℕ) : ℝ) * C_t
    (tmCor5Loop hr a ha b M₁ hIO hCt hCs hB).timeOf s0 =
      4 * (cor5StateEnc s0).length + (s0.val.1.1.M + 2) * (6 * expBudget c' At dt s0.val.1.1.M + 400 * s0.val.1.1.M + 500) +
      4 * (natEnc (cor5Final a b s0)).length + 14 := by
  dsimp only [tmCor5Loop]; rw [tmLoopBounded_timeOf]

private lemma tmCor5Loop_spaceOf {r : ℕ} (hr : 1 ≤ r) (a : Fin r → ℕ) (ha : ∀ i, 0 < a i)
    (b : Fin r → ℤ)
    (M₁ : TM2ComputableInTimeSpace (encodeAffineSpec (r := r)) natBitEnc piAffine)
    (hIO : TM2IODiscipline M₁.tm)
    {C_t C_s : ℝ} {d_s : ℕ} (hCt : 0 < C_t) (hCs : 0 < C_s)
    (hB : ∀ x : AffineSpec r,
      (M₁.time (encodeAffineSpec x).length : ℝ) ≤
        (2 : ℝ) ^ (C_t * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
      (M₁.space (encodeAffineSpec x).length : ℝ) ≤ C_s * (x.M : ℝ) ^ d_s) (s0 : Cor5State) :
    let hSt := tmCor5Step_bounds hr a ha b M₁ hIO hCt hCs hB
    let As := Classical.choose (Classical.choose_spec (Classical.choose_spec hSt))
    let ds := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hSt)))
    (tmCor5Loop hr a ha b M₁ hIO hCt hCs hB).spaceOf s0 =
      max (As * s0.val.1.1.M ^ ds + 200 * s0.val.1.1.M + 300)
        (max (cor5StateEnc s0).length (natEnc (cor5Final a b s0)).length) +
      1 + (cor5StateEnc s0).length + (natEnc (cor5Final a b s0)).length := by
  dsimp only [tmCor5Loop]; rw [tmLoopBounded_spaceOf]

attribute [irreducible] tmCor5Loop

lemma tmCor5Loop_bounds {r : ℕ} (hr : 1 ≤ r) (a : Fin r → ℕ) (ha : ∀ i, 0 < a i)
    (b : Fin r → ℤ)
    (M₁ : TM2ComputableInTimeSpace (encodeAffineSpec (r := r)) natBitEnc piAffine)
    (hIO : TM2IODiscipline M₁.tm)
    {C_t C_s : ℝ} {d_s : ℕ} (hCt : 0 < C_t) (hCs : 0 < C_s)
    (hB : ∀ x : AffineSpec r,
      (M₁.time (encodeAffineSpec x).length : ℝ) ≤
        (2 : ℝ) ^ (C_t * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
      (M₁.space (encodeAffineSpec x).length : ℝ) ≤ C_s * (x.M : ℝ) ^ d_s) :
    let c' : ℝ := ((fixedShift a b + 1 : ℕ) : ℝ) * C_t
    ∃ A_t d_t A_s d_s' : ℕ, ∀ s0 : Cor5State,
      ((tmCor5Loop hr a ha b M₁ hIO hCt hCs hB).timeOf s0 : ℝ) ≤ (A_t : ℝ) * (s0.val.1.1.M : ℝ) ^ d_t *
        (2 : ℝ) ^ (c' * (s0.val.1.1.M : ℝ) / Real.sqrt (Real.log (s0.val.1.1.M : ℝ))) ∧
      (tmCor5Loop hr a ha b M₁ hIO hCt hCs hB).spaceOf s0 ≤ A_s * s0.val.1.1.M ^ d_s' := by
  intro c'
  let hSt := tmCor5Step_bounds hr a ha b M₁ hIO hCt hCs hB
  let At := Classical.choose hSt
  let dt := Classical.choose (Classical.choose_spec hSt)
  let As := Classical.choose (Classical.choose_spec (Classical.choose_spec hSt))
  let ds := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hSt)))
  set Dt := max dt 1 + 1
  set Ds := max ds 1
  refine ⟨100 * (At + 100), Dt, 10 * (As + 200), Ds, fun s0 => ?_⟩
  set M := s0.val.1.1.M
  have hM3 : 3 ≤ M := le_max_left 3 _
  have hM1 : 1 ≤ M := by omega
  have hM2 : 2 ≤ M := by omega
  have hStL : (cor5StateEnc s0).length ≤ 25 * M + 30 := cor5StateEnc_length_le s0
  have hOutL : (natEnc (cor5Final a b s0)).length ≤ M + 2 := by
    have hN : s0.val.1.1.N < 2 ^ M := natGe2_N_lt_two_pow s0.val.1.1
    have h2N : 2 * s0.val.1.1.N ≤ 2 ^ (M + 1) := by rw [pow_succ']; omega
    exact natEnc_length_le_of_le_two_pow (le_trans (cor5Final_le_two_mul a b _ s0 rfl) h2N)
  have hTimeEq : (tmCor5Loop hr a ha b M₁ hIO hCt hCs hB).timeOf s0 =
      4 * (cor5StateEnc s0).length + (M + 2) * (6 * expBudget c' At dt M + 400 * M + 500) +
      4 * (natEnc (cor5Final a b s0)).length + 14 :=
    tmCor5Loop_timeOf hr a ha b M₁ hIO hCt hCs hB s0
  have hSpaceEq : (tmCor5Loop hr a ha b M₁ hIO hCt hCs hB).spaceOf s0 =
      max (As * M ^ ds + 200 * M + 300)
        (max (cor5StateEnc s0).length (natEnc (cor5Final a b s0)).length) +
      1 + (cor5StateEnc s0).length + (natEnc (cor5Final a b s0)).length :=
    tmCor5Loop_spaceOf hr a ha b M₁ hIO hCt hCs hB s0
  constructor
  · rw [hTimeEq]
    set E := (2 : ℝ) ^ (c' * (M : ℝ) / Real.sqrt (Real.log (M : ℝ)))
    have hc'pos : 0 < c' := mul_pos (by positivity) hCt
    have hE1 : (1 : ℝ) ≤ E := one_le_two_rpow_subexp hc'pos hM2
    have hM1r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    have hEB := expBudget_le_real hc'pos (A_t := At) (d_t := dt) hM2
    have hMdt : (M : ℝ) ^ dt ≤ (M : ℝ) ^ max dt 1 := pow_le_pow_right₀ hM1r (le_max_left _ _)
    have hM1D : (M : ℝ) ≤ (M : ℝ) ^ max dt 1 := by simpa only [pow_one] using pow_le_pow_right₀ hM1r (le_max_right dt 1)
    have h1D : (1 : ℝ) ≤ (M : ℝ) ^ max dt 1 := one_le_pow₀ hM1r
    have hStepR : (6 * (expBudget c' At dt M : ℝ) + 400 * (M : ℝ) + 500) ≤
        (6 * ((At + 2 : ℕ) : ℝ) + 900) * (M : ℝ) ^ max dt 1 * E := by
      have h1 : (expBudget c' At dt M : ℝ) ≤ ((At + 2 : ℕ) : ℝ) * (M : ℝ) ^ max dt 1 * E :=
        le_trans hEB (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMdt (by positivity)) (by positivity))
      have h2 : (400 * (M : ℝ) + 500) ≤ 900 * ((M : ℝ) ^ max dt 1 * E) := by
        have ha : (400 * (M : ℝ) + 500) ≤ 900 * (M : ℝ) ^ max dt 1 := by linarith only [hM1D, h1D]
        exact le_trans ha (by rw [← mul_assoc]; exact le_mul_of_one_le_right (by positivity) hE1)
      have hP : (0 : ℝ) ≤ (M : ℝ) ^ max dt 1 * E := by positivity
      linarith only [h1, h2, hP]
    have hM3le : ((M + 2 : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by
      have : M + 2 ≤ 2 * M := by omega
      exact_mod_cast this
    have hPow : (M : ℝ) * (M : ℝ) ^ max dt 1 = (M : ℝ) ^ Dt := by
      dsimp only [Dt]; rw [pow_succ']
    have hMain : ((M + 2 : ℕ) : ℝ) * (6 * (expBudget c' At dt M : ℝ) + 400 * (M : ℝ) + 500) ≤
        (12 * ((At + 2 : ℕ) : ℝ) + 1800) * (M : ℝ) ^ Dt * E := by
      calc _ ≤ (2 * (M : ℝ)) * ((6 * ((At + 2 : ℕ) : ℝ) + 900) * (M : ℝ) ^ max dt 1 * E) :=
            mul_le_mul hM3le hStepR (by positivity) (by positivity)
        _ = (12 * ((At + 2 : ℕ) : ℝ) + 1800) * ((M : ℝ) * (M : ℝ) ^ max dt 1) * E := by ring
        _ = _ := by rw [hPow]
    have hMDt : (M : ℝ) ≤ (M : ℝ) ^ Dt := by
      have : 1 ≤ Dt := by dsimp only [Dt]; omega
      simpa only [pow_one] using pow_le_pow_right₀ hM1r this
    have hLin : (4 * (cor5StateEnc s0).length + 4 * (natEnc (cor5Final a b s0)).length + 14 : ℝ) ≤
        200 * ((M : ℝ) ^ Dt * E) := by
      have hn : 4 * (cor5StateEnc s0).length + 4 * (natEnc (cor5Final a b s0)).length + 14 ≤ 200 * M := by omega
      have hr : (4 * (cor5StateEnc s0).length + 4 * (natEnc (cor5Final a b s0)).length + 14 : ℝ) ≤ 200 * (M : ℝ) := by
        exact_mod_cast hn
      have h2 : 200 * (M : ℝ) ≤ 200 * ((M : ℝ) ^ Dt * E) := by
        have ha : 200 * (M : ℝ) ≤ 200 * (M : ℝ) ^ Dt := mul_le_mul_of_nonneg_left hMDt (by norm_num)
        have hb : 200 * (M : ℝ) ^ Dt ≤ 200 * ((M : ℝ) ^ Dt * E) := by
          rw [← mul_assoc]; exact le_mul_of_one_le_right (by positivity) hE1
        linarith only [ha, hb]
      linarith only [hr, h2]
    have hKeq : ((100 * (At + 100) : ℕ) : ℝ) * (M : ℝ) ^ Dt * E =
        100 * ((At : ℝ) * (M : ℝ) ^ Dt * E) + 10000 * ((M : ℝ) ^ Dt * E) := by push_cast; ring
    have hMeq : (12 * ((At + 2 : ℕ) : ℝ) + 1800) * (M : ℝ) ^ Dt * E =
        12 * ((At : ℝ) * (M : ℝ) ^ Dt * E) + 1824 * ((M : ℝ) ^ Dt * E) := by push_cast; ring
    have hPA : (0 : ℝ) ≤ (At : ℝ) * (M : ℝ) ^ Dt * E := by positivity
    have hPM : (0 : ℝ) ≤ (M : ℝ) ^ Dt * E := by positivity
    rw [hKeq]; rw [hMeq] at hMain; push_cast at hMain ⊢; linarith only [hMain, hLin, hPA, hPM]
  · rw [hSpaceEq]
    have hMds : M ^ ds ≤ M ^ Ds := Nat.pow_le_pow_right hM1 (le_max_left _ _)
    have hMD : M ≤ M ^ Ds := by simpa only [pow_one] using Nat.pow_le_pow_right hM1 (le_max_right ds 1)
    have hAs : As * M ^ ds ≤ As * M ^ Ds := Nat.mul_le_mul_left As hMds
    have hLin : 200 * M + 300 + (cor5StateEnc s0).length + (natEnc (cor5Final a b s0)).length + 1 ≤ 500 * M ^ Ds :=
      le_trans (by omega) (Nat.mul_le_mul_left 500 hMD)
    have hKeq : 10 * (As + 200) * M ^ Ds = 10 * (As * M ^ Ds) + 2000 * M ^ Ds := by ring
    omega

end PrimeDirichletTM2.TM2.AffineCounting
