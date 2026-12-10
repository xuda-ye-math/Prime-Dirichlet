import PrimeDirichletTM2.AffineCounting.CoupledEvalCoreTM2

/-!
# Outer `FinTM2` Coordinatewise Möbius Inversion for Theorem 3 (`MobiusInversionTM2`)

Builds the full `M^r` coordinatewise Möbius inversion `FinTM2` machine over common denominator
`L_M^(2 * r)` in a signed integer accumulator (`SignedIntArith`), given any Lemma 11 oracle
`ora : CoupledEvalOracleTM2 r hr` (from `CoupledEvalCoreTM2`).

Main exported theorems:
- `tmPiAffineOfCoupledEval`: deterministic `FinTM2` (`TM2Spec`) computing `piAffine x` from
  `encodeAffineSpec x` in sharp bit time `2^(O_r(M / √(log M)))` and working space `poly(M)`.
- `theorem3_piAffine_of_coupledEval`: strict-IO conjunct 1 of `Model.Theorem3_AffineCounting`.
- `theorem3_body_of_coupledEval`: BOTH strict-IO conjuncts (`M₁` for `piAffine` and `M₂` for
  `PiAffine_rat x (fun _ => 1)`) from `ora : CoupledEvalOracleTM2 r hr`.
- `theorem3_of_coupledEval`: direct implication to `Model.Theorem3_AffineCounting r hr`.
-/

open Turing Computability StateTransition BigOperators Finset
open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory PrimeDirichletTM2.QuadratureMath
open PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines
open PrimeDirichletTM2.TM2.BTNEngine PrimeDirichletTM2.TM2.ArithSubroutines

namespace PrimeDirichletTM2.TM2.AffineCounting

set_option Elab.async false

/-! ## Section 1: Loop State, Exact Integer Summand, and Bijection with Lemma 12 -/

abbrev MobInvRaw (r : ℕ) := AffineSpec r × ((ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℤ)))

def MobInvInvar {r : ℕ} (s : MobInvRaw r) : Prop :=
  s.2.1.1 = s.1.M ∧
  s.2.1.2.1 = L_M s.1.M ∧
  s.2.1.2.2 = (L_M s.1.M) ^ r ∧
  s.2.2.2.1 = s.1.M ^ r

/-- Loop state `(x, ((M, (L, L_r)), (idx, (M_r, acc))))` carrying the structural invariants
`M = x.M`, `L = L_M x.M`, `L_r = (L_M x.M)^r`, and `M_r = x.M^r`. -/
abbrev MobInvState (r : ℕ) := { s : MobInvRaw r // MobInvInvar s }

abbrev mobInvAuxEnc : ((ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℤ))) → List Bool :=
  pairBitEnc (pairBitEnc natEnc nat2Enc) (pairBitEnc natEnc (pairBitEnc natEnc intBitEnc))

def mobInvStateEnc {r : ℕ} (s : MobInvState r) : List Bool :=
  pairBitEnc (encodeAffineSpec (r := r)) mobInvAuxEnc s.val

abbrev mobInvOutEnc : (ℤ × ℕ) → List Bool := pairBitEnc intBitEnc natEnc

/-- Exact integer contribution of index `idx` over common denominator `L_M^(2r)`. -/
noncomputable def mobInvTermRaw (r : ℕ) (x : AffineSpec r) (idx : ℕ) : ℤ :=
  let q := PiAffine_rat x (decodeTuple r x.M idx)
  mobiusProdWeight r (L_M x.M) x.M idx * Int.fdiv (q.num * (((L_M x.M) ^ r : ℕ) : ℤ)) (q.den : ℤ)

lemma mobInvTermRaw_eq_mobiusAffineNum {r : ℕ} (x : AffineSpec r) (idx : ℕ) :
    (mobInvTermRaw r x idx : ℚ) =
      mobiusAffineNum x (decodeTupleFin r x.M (by have := x.hM_ge; omega) idx) := by
  have hMpos : 1 ≤ x.M := by have := x.hM_ge; omega
  have hj_eq : decodeTuple r x.M idx = fun i => (decodeTupleFin r x.M hMpos idx i).val + 1 := rfl
  obtain ⟨zPi, hzPi⟩ := L_M_pow_mul_PiAffine_rat_isInt x (decodeTuple r x.M idx)
    (fun i => (decodeTuple_bounds hMpos i).1)
  have hzPi' : (((L_M x.M) ^ r : ℕ) : ℚ) * PiAffine_rat x (decodeTuple r x.M idx) = zPi := by
    push_cast; exact hzPi
  have hcl := rat_clear_den_spec (pow_pos (L_M_pos x.M) r) hzPi'
  unfold mobInvTermRaw
  simp only [hcl.2.1]
  rw [Int.cast_mul, mobiusProdWeight_cast_rat hMpos, ← hzPi]
  unfold mobiusAffineNum
  have hj_i : ∀ i : Fin r, (decodeTupleFin r x.M hMpos idx i).val + 1 = decodeTuple r x.M idx i := fun _ => rfl
  have hfn : (fun i : Fin r => (decodeTupleFin r x.M hMpos idx i).val + 1) = decodeTuple r x.M idx := rfl
  rw [two_mul, pow_add, hfn]
  simp only [hj_i]; ring

lemma mobInvTermRaw_natAbs_le {r : ℕ} (hr : 1 ≤ r) (x : AffineSpec r) (idx : ℕ) :
    (mobInvTermRaw r x idx).natAbs ≤ 2 ^ ((4 * r + 1) * x.M) := by
  set M := x.M
  have hM1 : 1 ≤ M := by have := x.hM_ge; omega
  obtain ⟨zPi, hzPi⟩ := L_M_pow_mul_PiAffine_rat_isInt x (decodeTuple r M idx)
    (fun i => (decodeTuple_bounds hM1 i).1)
  have hzPi' : (((L_M M) ^ r : ℕ) : ℚ) * PiAffine_rat x (decodeTuple r M idx) = zPi := by
    push_cast; exact hzPi
  have hcl := rat_clear_den_spec (pow_pos (L_M_pos M) r) hzPi'
  have hzPi_abs : zPi.natAbs ≤ 2 ^ ((2 * r + 1) * M) := by
    have h0 : 0 ≤ (zPi : ℚ) := by rw [← hzPi]; exact mul_nonneg (by positivity) (PiAffine_rat_nonneg _ _)
    have hle : (zPi : ℚ) ≤ (2 : ℚ) ^ ((2 * r + 1) * M) := by
      rw [← hzPi]
      have hL2 : (L_M M : ℚ) ^ r ≤ ((2 : ℚ) ^ (2 * M)) ^ r :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast L_M_le_two_pow_two_mul M) r
      have hN2 : PiAffine_rat x (decodeTuple r M idx) ≤ (2 : ℚ) ^ M :=
        le_trans (PiAffine_rat_le_N _ _) (by exact_mod_cast affineSpec_N_le_two_pow hr x)
      calc (L_M M : ℚ) ^ r * PiAffine_rat x (decodeTuple r M idx)
          ≤ ((2 : ℚ) ^ (2 * M)) ^ r * (2 : ℚ) ^ M := mul_le_mul hL2 hN2 (PiAffine_rat_nonneg _ _) (by positivity)
        _ = (2 : ℚ) ^ ((2 * r + 1) * M) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    have h0z : 0 ≤ zPi := by exact_mod_cast h0
    have hlez : zPi ≤ ((2 ^ ((2 * r + 1) * M) : ℕ) : ℤ) := by exact_mod_cast hle
    omega
  have hzm_abs : (mobiusProdWeight r (L_M M) M idx).natAbs ≤ 2 ^ (2 * r * M) := by
    calc _ ≤ (L_M M) ^ r := mobiusProdWeight_natAbs_le r (L_M M) M idx
      _ ≤ (2 ^ (2 * M)) ^ r := Nat.pow_le_pow_left (L_M_le_two_pow_two_mul M) r
      _ = 2 ^ (2 * r * M) := by rw [← pow_mul]; congr 1; ring
  have hterm : (mobInvTermRaw r x idx).natAbs =
      (mobiusProdWeight r (L_M M) M idx).natAbs * zPi.natAbs := by
    unfold mobInvTermRaw; dsimp only [M]; rw [hcl.2.1, Int.natAbs_mul]
  rw [hterm]
  calc (mobiusProdWeight r (L_M M) M idx).natAbs * zPi.natAbs
      ≤ 2 ^ (2 * r * M) * 2 ^ ((2 * r + 1) * M) := Nat.mul_le_mul hzm_abs hzPi_abs
    _ = 2 ^ ((4 * r + 1) * M) := by rw [← pow_add]; congr 1; ring

lemma mobInvSum_eq_piAffine {r : ℕ} (x : AffineSpec r) :
    (Int.fdiv (∑ k ∈ Finset.range (x.M ^ r), mobInvTermRaw r x k)
      ((((L_M x.M) ^ r * (L_M x.M) ^ r : ℕ) : ℤ))).natAbs = piAffine x := by
  have hM1 : 1 ≤ x.M := by have := x.hM_ge; omega
  have hSumQ : ((∑ k ∈ Finset.range (x.M ^ r), mobInvTermRaw r x k : ℤ) : ℚ) =
      ((L_M x.M : ℚ) ^ (2 * r)) * (piAffine x : ℚ) := by
    rw [Int.cast_sum, L_M_pow_two_mul_piAffine_eq_sum]
    refine Finset.sum_bij (fun k _ => decodeTupleFin r x.M hM1 k) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro k₁ hk₁ k₂ hk₂ heq
      have h1 := encodeTupleFin_decodeTupleFin hM1 (Finset.mem_range.mp hk₁)
      have h2 := encodeTupleFin_decodeTupleFin hM1 (Finset.mem_range.mp hk₂)
      rw [heq] at h1; omega
    · intro j _
      exact ⟨encodeTupleFin j, Finset.mem_range.mpr (encodeTupleFin_lt hM1 j),
        decodeTupleFin_encodeTupleFin hM1 j⟩
    · intro k _; exact mobInvTermRaw_eq_mobiusAffineNum x k
  have hDenEq : (L_M x.M) ^ r * (L_M x.M) ^ r = (L_M x.M) ^ (2 * r) := by
    rw [← pow_add, two_mul]
  have hSumZ : (∑ k ∈ Finset.range (x.M ^ r), mobInvTermRaw r x k) =
      (piAffine x : ℤ) * ((((L_M x.M) ^ r * (L_M x.M) ^ r : ℕ) : ℤ)) := by
    have hq : ((∑ k ∈ Finset.range (x.M ^ r), mobInvTermRaw r x k : ℤ) : ℚ) =
        (((piAffine x : ℤ) * ((((L_M x.M) ^ r * (L_M x.M) ^ r : ℕ) : ℤ)) : ℤ) : ℚ) := by
      rw [hSumQ, hDenEq]; push_cast; ring
    exact_mod_cast hq
  have hDenPos : 0 < (L_M x.M) ^ r * (L_M x.M) ^ r := by
    rw [hDenEq]; exact pow_pos (L_M_pos x.M) (2 * r)
  rw [hSumZ, Int.fdiv_eq_ediv_of_nonneg _ (Int.natCast_nonneg _),
    Int.mul_ediv_cancel _ (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hDenPos)), Int.natAbs_natCast]

noncomputable def mobInvStepFn (r : ℕ) (s : MobInvState r) : MobInvState r ⊕ (ℤ × ℕ) :=
  let M_r := s.val.2.2.2.1
  let idx := s.val.2.2.1
  let acc := s.val.2.2.2.2
  let L_r := s.val.2.1.2.2
  if M_r ≤ idx then Sum.inr (acc, L_r)
  else Sum.inl ⟨(s.val.1, (s.val.2.1, (idx + 1, (M_r, acc + mobInvTermRaw r s.val.1 idx)))), s.property⟩

noncomputable def mobInvFinal (r : ℕ) (s : MobInvState r) : ℤ × ℕ :=
  (s.val.2.2.2.2 + ∑ k ∈ Finset.Ico s.val.2.2.1 (s.val.1.M ^ r), mobInvTermRaw r s.val.1 k,
   (L_M s.val.1.M) ^ r)

/-- Size parameter `W(s) = x.M + |idx| + |acc|` controlling all step bit-lengths. -/
def mobW {r : ℕ} (s : MobInvState r) : ℕ :=
  s.val.1.M + (natEnc s.val.2.2.1).length + (intBitEnc s.val.2.2.2.2).length

lemma mobInvStateEnc_length_le {r : ℕ} (s : MobInvState r) :
    (mobInvStateEnc s).length ≤ (40 * r + 40) * mobW s := by
  rcases s.property with ⟨hM, hL, hLr, hMr⟩
  set M := s.val.1.M
  have hM3 : 3 ≤ M := s.val.1.hM_ge
  have hXL : (encodeAffineSpec s.val.1).length ≤ (4 * r + 4) * M := by
    have h := encodeAffineSpec_length s.val.1; nlinarith only [h, hM3]
  have hML : (natEnc s.val.2.1.1).length ≤ M := by rw [hM]; exact natEnc_length_le_self M
  have hLL : (natEnc s.val.2.1.2.1).length ≤ 2 * M + 1 := by
    rw [hL]; exact natEnc_length_le_of_le_two_pow (L_M_le_two_pow_two_mul M)
  have hLrL : (natEnc s.val.2.1.2.2).length ≤ 2 * r * M + 1 := by
    rw [hLr]; refine natEnc_length_le_of_le_two_pow ?_
    calc (L_M M) ^ r ≤ (2 ^ (2 * M)) ^ r := Nat.pow_le_pow_left (L_M_le_two_pow_two_mul M) r
      _ = 2 ^ (2 * r * M) := by rw [← pow_mul]; congr 1; ring
  have hMrL : (natEnc s.val.2.2.2.1).length ≤ r * M + 1 := by
    rw [hMr]; refine natEnc_length_le_of_le_two_pow ?_
    calc M ^ r ≤ (2 ^ M) ^ r := Nat.pow_le_pow_left (le_of_lt Nat.lt_two_pow_self) r
      _ = 2 ^ (r * M) := by rw [← pow_mul]; congr 1; ring
  have hW_ge : M ≤ mobW s := by unfold mobW; omega
  have hIdx_le : (natEnc s.val.2.2.1).length ≤ mobW s := by unfold mobW; omega
  have hAcc_le : (intBitEnc s.val.2.2.2.2).length ≤ mobW s := by unfold mobW; omega
  simp only [mobInvStateEnc, mobInvAuxEnc, pairBitEnc_length]
  nlinarith only [hXL, hML, hLL, hLrL, hMrL, hW_ge, hIdx_le, hAcc_le, hM3]

/-! ## Section 2: Single-Step Machine `tmMobInvStep` and Cost Bounds -/

private def mobInvToOracleIn {r : ℕ} (s : MobInvState r) : CoupledEvalInput r :=
  ⟨(s.val.1, decodeTuple r s.val.2.1.1 s.val.2.2.1),
   fun i => by
     have hM : s.val.2.1.1 = s.val.1.M := s.property.1
     have h1 := decodeTuple_bounds (r := r) (M := s.val.2.1.1) (idx := s.val.2.2.1)
       (by have := s.val.1.hM_ge; omega) i
     dsimp only; rw [← hM]; exact h1⟩

private noncomputable def ptmMobInvBuildOracleIn (r : ℕ) :
    PTM2 (pairBitEnc _root_.id mobInvAuxEnc) (pairBitEnc _root_.id BTNEngine.natListBitEnc)
      (fun p => (p.1, decodeTupleList r p.2.1.1 p.2.2.1)) :=
  let mX := PTM2.fst _root_.id mobInvAuxEnc
  let mAux := PTM2.snd _root_.id mobInvAuxEnc
  let mM := (mAux.comp (PTM2.fst _ _)).comp (PTM2.fst natEnc nat2Enc)
  let mIdx := (mAux.comp (PTM2.snd _ _)).comp (PTM2.fst natEnc _)
  mX.pair ((mM.pair mIdx).comp (ptmDecodeTupleList r))

private noncomputable def tmMobInvBuildOracleIn (r : ℕ) :
    TM2Spec (mobInvStateEnc (r := r)) (encodeCoupledEvalInput (r := r)) (mobInvToOracleIn (r := r)) :=
  (ptmMobInvBuildOracleIn r).spec.pullback (fun s : MobInvState r => (encodeAffineSpec s.val.1, s.val.2))
    (fun _ => rfl) (fun s => by
      simp only [encodeCoupledEvalInput, mobInvToOracleIn, decodeTupleList_eq_ofFn]; rfl)

private lemma tmMobInvBuildOracleIn_poly (r : ℕ) :
    ∃ C d : ℕ, ∀ s : MobInvState r,
      (tmMobInvBuildOracleIn r).timeOf s ≤ C * ((mobInvStateEnc s).length + 1) ^ d ∧
      (tmMobInvBuildOracleIn r).spaceOf s ≤ C * ((mobInvStateEnc s).length + 1) ^ d := by
  rcases (ptmMobInvBuildOracleIn r).poly with ⟨C, d, hC⟩
  exact ⟨C, d, fun s => hC (encodeAffineSpec s.val.1, s.val.2)⟩
attribute [irreducible] tmMobInvBuildOracleIn

private noncomputable def ptmMobInvProjLMI :
    PTM2 (pairBitEnc _root_.id mobInvAuxEnc) nat3Enc (fun p => (p.2.1.2.1, p.2.1.1, p.2.2.1)) :=
  let mAux := PTM2.snd _root_.id mobInvAuxEnc
  let mP1 := mAux.comp (PTM2.fst _ _)
  let mP2 := mAux.comp (PTM2.snd _ _)
  let mM := mP1.comp (PTM2.fst natEnc nat2Enc)
  let mL := (mP1.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let mIdx := mP2.comp (PTM2.fst natEnc _)
  mL.pair (mM.pair mIdx)

private noncomputable def tmMobInvProjLMI (r : ℕ) :
    TM2Spec (mobInvStateEnc (r := r)) nat3Enc (fun s => (s.val.2.1.2.1, s.val.2.1.1, s.val.2.2.1)) :=
  ptmMobInvProjLMI.spec.pullback (fun s : MobInvState r => (encodeAffineSpec s.val.1, s.val.2))
    (fun _ => rfl) (fun _ => rfl)

private lemma tmMobInvProjLMI_poly (r : ℕ) :
    ∃ C d : ℕ, ∀ s : MobInvState r,
      (tmMobInvProjLMI r).timeOf s ≤ C * ((mobInvStateEnc s).length + 1) ^ d ∧
      (tmMobInvProjLMI r).spaceOf s ≤ C * ((mobInvStateEnc s).length + 1) ^ d := by
  rcases ptmMobInvProjLMI.poly with ⟨C, d, hC⟩
  exact ⟨C, d, fun s => hC (encodeAffineSpec s.val.1, s.val.2)⟩
attribute [irreducible] tmMobInvProjLMI

private noncomputable def ptmMobInvCond :
    PTM2 (pairBitEnc _root_.id mobInvAuxEnc) boolBitEnc (fun p => decide (p.2.2.2.1 ≤ p.2.2.1)) :=
  let mP2 := (PTM2.snd _root_.id mobInvAuxEnc).comp (PTM2.snd _ _)
  let mIdx := mP2.comp (PTM2.fst natEnc _)
  let mMr := (mP2.comp (PTM2.snd natEnc _)).comp (PTM2.fst natEnc intBitEnc)
  (mMr.pair mIdx).comp PTM2.natLe

private noncomputable def tmMobInvCond (r : ℕ) :
    TM2Spec (mobInvStateEnc (r := r)) boolBitEnc (fun s => decide (s.val.2.2.2.1 ≤ s.val.2.2.1)) :=
  ptmMobInvCond.spec.pullback (fun s : MobInvState r => (encodeAffineSpec s.val.1, s.val.2))
    (fun _ => rfl) (fun _ => rfl)

private lemma tmMobInvCond_poly (r : ℕ) :
    ∃ C d : ℕ, ∀ s : MobInvState r,
      (tmMobInvCond r).timeOf s ≤ C * ((mobInvStateEnc s).length + 1) ^ d ∧
      (tmMobInvCond r).spaceOf s ≤ C * ((mobInvStateEnc s).length + 1) ^ d := by
  rcases ptmMobInvCond.poly with ⟨C, d, hC⟩
  exact ⟨C, d, fun s => hC (encodeAffineSpec s.val.1, s.val.2)⟩
attribute [irreducible] tmMobInvCond

private noncomputable def ptmMobInvDone :
    PTM2 (pairBitEnc _root_.id mobInvAuxEnc) (sumBitEnc (pairBitEnc _root_.id mobInvAuxEnc) mobInvOutEnc)
      (fun p => Sum.inr (p.2.2.2.2, p.2.1.2.2)) :=
  let mAux := PTM2.snd _root_.id mobInvAuxEnc
  let mLr := ((mAux.comp (PTM2.fst _ _)).comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let mAcc := ((mAux.comp (PTM2.snd _ _)).comp (PTM2.snd natEnc _)).comp (PTM2.snd natEnc intBitEnc)
  (mAcc.pair mLr).comp (PTM2.inr _ mobInvOutEnc)

private noncomputable def tmMobInvDone (r : ℕ) :
    TM2Spec (mobInvStateEnc (r := r)) (sumBitEnc (mobInvStateEnc (r := r)) mobInvOutEnc)
      (fun s => Sum.inr (s.val.2.2.2.2, s.val.2.1.2.2)) :=
  ptmMobInvDone.spec.pullback (fun s : MobInvState r => (encodeAffineSpec s.val.1, s.val.2))
    (fun _ => rfl) (fun _ => rfl)

private lemma tmMobInvDone_poly (r : ℕ) :
    ∃ C d : ℕ, ∀ s : MobInvState r,
      (tmMobInvDone r).timeOf s ≤ C * ((mobInvStateEnc s).length + 1) ^ d ∧
      (tmMobInvDone r).spaceOf s ≤ C * ((mobInvStateEnc s).length + 1) ^ d := by
  rcases ptmMobInvDone.poly with ⟨C, d, hC⟩
  exact ⟨C, d, fun s => hC (encodeAffineSpec s.val.1, s.val.2)⟩
attribute [irreducible] tmMobInvDone

private abbrev MobStepArgEnc :=
  pairBitEnc (pairBitEnc _root_.id mobInvAuxEnc) (pairBitEnc (pairBitEnc intBitEnc natEnc) intBitEnc)

private noncomputable def ptmMobInvCombine :
    PTM2 MobStepArgEnc (sumBitEnc (pairBitEnc _root_.id mobInvAuxEnc) mobInvOutEnc)
      (fun p =>
        let raw := p.1
        let qNum := p.2.1.1
        let qDen := p.2.1.2
        let zM := p.2.2
        let L_r := raw.2.1.2.2
        let idx := raw.2.2.1
        let M_r := raw.2.2.2.1
        let acc := raw.2.2.2.2
        Sum.inl (raw.1, (raw.2.1, (idx + 1, (M_r, acc + zM * Int.fdiv (qNum * (L_r : ℤ)) (qDen : ℤ)))))) :=
  let mRaw := PTM2.fst (pairBitEnc _root_.id mobInvAuxEnc) (pairBitEnc (pairBitEnc intBitEnc natEnc) intBitEnc)
  let mRes := PTM2.snd (pairBitEnc _root_.id mobInvAuxEnc) (pairBitEnc (pairBitEnc intBitEnc natEnc) intBitEnc)
  let mX := mRaw.comp (PTM2.fst _root_.id mobInvAuxEnc)
  let mAux := mRaw.comp (PTM2.snd _root_.id mobInvAuxEnc)
  let mP1 := mAux.comp (PTM2.fst _ _)
  let mP2 := mAux.comp (PTM2.snd _ _)
  let mLr := (mP1.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let mIdx := mP2.comp (PTM2.fst natEnc _)
  let mP22 := mP2.comp (PTM2.snd natEnc _)
  let mMr := mP22.comp (PTM2.fst natEnc intBitEnc)
  let mAcc := mP22.comp (PTM2.snd natEnc intBitEnc)
  let mRat := mRes.comp (PTM2.fst (pairBitEnc intBitEnc natEnc) intBitEnc)
  let mQNum := mRat.comp (PTM2.fst intBitEnc natEnc)
  let mQDen := mRat.comp (PTM2.snd intBitEnc natEnc)
  let mZM := mRes.comp (PTM2.snd (pairBitEnc intBitEnc natEnc) intBitEnc)
  let mZPi := ((mQNum.pair (mLr.comp ptmNatToInt)).comp ptmIntMul |>.pair (mQDen.comp ptmNatToInt)).comp ptmIntDivFloor
  let mTerm := (mZM.pair mZPi).comp ptmIntMul
  let mAcc' := (mAcc.pair mTerm).comp ptmIntAdd
  let mIdx' := mIdx.comp (PTM2.addConst 1)
  (mX.pair (mP1.pair (mIdx'.pair (mMr.pair mAcc')))).comp (PTM2.inl _ mobInvOutEnc)

private noncomputable def tmMobInvCombineRaw := ptmMobInvCombine.spec
private lemma polyTM2_mobInvCombineRaw : PolyTM2 tmMobInvCombineRaw := ptmMobInvCombine.poly
attribute [irreducible] tmMobInvCombineRaw

private noncomputable def tmMobInvCombine (r : ℕ) :
    TM2Spec (pairBitEnc (mobInvStateEnc (r := r)) (pairBitEnc (pairBitEnc intBitEnc natEnc) intBitEnc))
      (sumBitEnc (mobInvStateEnc (r := r)) mobInvOutEnc)
      (fun p =>
        let s := p.1
        let qNum := p.2.1.1
        let qDen := p.2.1.2
        let zM := p.2.2
        let L_r := s.val.2.1.2.2
        let idx := s.val.2.2.1
        let M_r := s.val.2.2.2.1
        let acc := s.val.2.2.2.2
        Sum.inl ⟨(s.val.1, (s.val.2.1, (idx + 1, (M_r, acc + zM * Int.fdiv (qNum * (L_r : ℤ)) (qDen : ℤ))))), s.property⟩) :=
  tmMobInvCombineRaw.pullback
    (fun p : MobInvState r × ((ℤ × ℕ) × ℤ) => ((encodeAffineSpec p.1.val.1, p.1.val.2), p.2))
    (fun _ => rfl) (fun _ => rfl)

private lemma tmMobInvCombine_poly (r : ℕ) :
    ∃ C d : ℕ, ∀ p : MobInvState r × ((ℤ × ℕ) × ℤ),
      (tmMobInvCombine r).timeOf p ≤ C * ((pairBitEnc (mobInvStateEnc (r := r)) (pairBitEnc (pairBitEnc intBitEnc natEnc) intBitEnc) p).length + 1) ^ d ∧
      (tmMobInvCombine r).spaceOf p ≤ C * ((pairBitEnc (mobInvStateEnc (r := r)) (pairBitEnc (pairBitEnc intBitEnc natEnc) intBitEnc) p).length + 1) ^ d := by
  rcases polyTM2_mobInvCombineRaw with ⟨C, d, hC⟩
  exact ⟨C, d, fun p => hC ((encodeAffineSpec p.1.val.1, p.1.val.2), p.2)⟩
attribute [irreducible] tmMobInvCombine

private noncomputable def tmCoupledEvalPair {r : ℕ} {hr : 1 ≤ r} (ora : CoupledEvalOracleTM2 r hr) :
    TM2Spec (encodeCoupledEvalInput (r := r)) (pairBitEnc intBitEnc natEnc)
      (fun p => ((PiAffine_rat p.val.1 p.val.2).num, (PiAffine_rat p.val.1 p.val.2).den)) :=
  TM2Spec.comp (tmCoupledEval ora) tmDecodeRatEnc

private noncomputable def tmMobInvGetRat {r : ℕ} {hr : 1 ≤ r} (ora : CoupledEvalOracleTM2 r hr) :
    TM2Spec (mobInvStateEnc (r := r)) (pairBitEnc intBitEnc natEnc)
      (fun s => ((PiAffine_rat (mobInvToOracleIn s).val.1 (mobInvToOracleIn s).val.2).num,
                 (PiAffine_rat (mobInvToOracleIn s).val.1 (mobInvToOracleIn s).val.2).den)) :=
  TM2Spec.comp (tmMobInvBuildOracleIn r) (tmCoupledEvalPair ora)

private noncomputable def tmMobInvGetWeight (r : ℕ) :
    TM2Spec (mobInvStateEnc (r := r)) intBitEnc
      (fun s => mobiusProdWeight r s.val.2.1.2.1 s.val.2.1.1 s.val.2.2.1) :=
  TM2Spec.comp (tmMobInvProjLMI r) (tmMobiusProdWeight r)

private noncomputable def tmMobInvCont {r : ℕ} {hr : 1 ≤ r} (ora : CoupledEvalOracleTM2 r hr) :
    TM2Spec (mobInvStateEnc (r := r)) (sumBitEnc (mobInvStateEnc (r := r)) mobInvOutEnc)
      (fun s => Sum.inl ⟨(s.val.1, (s.val.2.1, (s.val.2.2.1 + 1, (s.val.2.2.2.1, s.val.2.2.2.2 + mobInvTermRaw r s.val.1 s.val.2.2.1)))), s.property⟩) :=
  let mBoth := TM2Spec.pair (TM2Spec.id (mobInvStateEnc (r := r)))
    (TM2Spec.pair (tmMobInvGetRat ora) (tmMobInvGetWeight r))
  let m := TM2Spec.comp mBoth (tmMobInvCombine r)
  m.weaken
    (fun s => by
      rcases s.property with ⟨hM, hL, hLr, _⟩
      dsimp only [m, mBoth, mobInvTermRaw, mobInvToOracleIn]
      simp only [hM, hL, hLr])
    m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

/-- One step of the `M^r` coordinatewise Möbius inversion loop. -/
noncomputable def tmMobInvStep {r : ℕ} {hr : 1 ≤ r} (ora : CoupledEvalOracleTM2 r hr) :
    TM2Spec (mobInvStateEnc (r := r)) (sumBitEnc (mobInvStateEnc (r := r)) mobInvOutEnc) (mobInvStepFn r) :=
  let m := TM2Spec.cond (tmMobInvCond r) (tmMobInvDone r) (tmMobInvCont ora)
  m.weaken
    (fun s => by unfold mobInvStepFn; by_cases h : s.val.2.2.2.1 ≤ s.val.2.2.1 <;> simp [h])
    m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmMobInvGetWeight_cost (r : ℕ) :
    ∃ C d : ℕ, ∀ s : MobInvState r,
      (tmMobInvGetWeight r).timeOf s ≤ C * (mobW s) ^ d ∧
      (tmMobInvGetWeight r).spaceOf s ≤ C * (mobW s) ^ d := by
  obtain ⟨Cp, dp, hCp⟩ := tmMobInvProjLMI_poly r
  obtain ⟨Cw, dw, hCw⟩ := tmMobiusProdWeight_bound r
  set D := max (max dp dw) 2
  set Wc := 100 * r + 100
  set K := 100 * (Cp + Cw + 10) * Wc ^ D
  refine ⟨K, D, fun s => ?_⟩
  set M := s.val.1.M
  set W := mobW s
  have hM3 : 3 ≤ M := s.val.1.hM_ge
  have hMW : M ≤ W := by dsimp only [W, mobW]; omega
  have hW3 : 3 ≤ W := le_trans hM3 hMW
  have hW1 : 1 ≤ W := by omega
  have hWc1 : 1 ≤ Wc := by dsimp only [Wc]; omega
  rcases s.property with ⟨hM_eq, hL_eq, _, _⟩
  have hStL : (mobInvStateEnc s).length ≤ (40 * r + 40) * W := mobInvStateEnc_length_le s
  have hLL_W : (natEnc s.val.2.1.2.1).length ≤ 3 * W := by
    have h1 : (natEnc (L_M M)).length ≤ 2 * M + 1 := natEnc_length_le_of_le_two_pow (L_M_le_two_pow_two_mul M)
    have h2 : s.val.2.1.2.1 = L_M M := hL_eq
    rw [h2]; omega
  have hIdx_W : (natEnc s.val.2.2.1).length ≤ 3 * W := by dsimp only [W, mobW]; omega
  have hProjL : (nat3Enc (s.val.2.1.2.1, s.val.2.1.1, s.val.2.2.1)).length ≤ 14 * W := by
    rw [BTNEngine.nat3Enc_len]; dsimp only
    have hML : (natEnc s.val.2.1.1).length ≤ M := by rw [hM_eq]; exact natEnc_length_le_self M
    omega
  have hW_L : (intBitEnc (mobiusProdWeight r s.val.2.1.2.1 s.val.2.1.1 s.val.2.2.1)).length ≤ (2 * r + 2) * W := by
    rw [intBitEnc_length, hL_eq]
    have h1 := mobiusProdWeight_natAbs_le r (L_M M) s.val.2.1.1 s.val.2.2.1
    have h2 : (L_M M) ^ r ≤ 2 ^ (2 * r * M) := by
      calc (L_M M) ^ r ≤ (2 ^ (2 * M)) ^ r := Nat.pow_le_pow_left (L_M_le_two_pow_two_mul M) r
        _ = 2 ^ (2 * r * M) := by rw [← pow_mul]; congr 1; ring
    have h3 := natEnc_length_le_of_le_two_pow (le_trans h1 h2)
    nlinarith only [h3, hM3, hMW]
  set U := (Cp + Cw + 10) * Wc ^ D * W ^ D
  have hpow : ∀ {X e : ℕ}, X ≤ Wc * W → e ≤ D → X ^ e ≤ Wc ^ D * W ^ D := fun {X e} hX he => by
    calc X ^ e ≤ (Wc * W) ^ e := Nat.pow_le_pow_left hX e
      _ ≤ (Wc * W) ^ D := Nat.pow_le_pow_right (Nat.mul_pos hWc1 hW1) he
      _ = Wc ^ D * W ^ D := Nat.mul_pow Wc W D
  have h1D : 1 ≤ D := le_trans (by decide : 1 ≤ 2) (le_max_right _ _)
  have hWcW_U : Wc * W ≤ U := by
    have h1 : Wc * W ≤ Wc ^ D * W ^ D := by simpa only [pow_one] using hpow (X := Wc * W) (e := 1) le_rfl h1D
    dsimp only [U]; rw [mul_assoc]; exact le_trans h1 (Nat.le_mul_of_pos_left _ (by omega))
  have h1U : 1 ≤ U := le_trans (Nat.mul_pos hWc1 hW1) hWcW_U
  have hProj_b : (tmMobInvProjLMI r).timeOf s ≤ U ∧ (tmMobInvProjLMI r).spaceOf s ≤ U := by
    have h := hCp s
    have hp := hpow (X := (mobInvStateEnc s).length + 1) (e := dp) (by dsimp only [Wc]; nlinarith only [hStL, hW3])
      (le_trans (le_max_left _ _) (le_max_left _ _))
    have h1 : Cp * (Wc ^ D * W ^ D) ≤ U := by
      rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    exact ⟨le_trans h.1 (le_trans (Nat.mul_le_mul_left _ hp) h1), le_trans h.2 (le_trans (Nat.mul_le_mul_left _ hp) h1)⟩
  have hMob_b : (tmMobiusProdWeight r).timeOf (s.val.2.1.2.1, s.val.2.1.1, s.val.2.2.1) ≤ U ∧
      (tmMobiusProdWeight r).spaceOf (s.val.2.1.2.1, s.val.2.1.1, s.val.2.2.1) ≤ U := by
    have h := hCw s.val.2.1.2.1 s.val.2.1.1 s.val.2.2.1 (3 * W) (by omega) (by omega) (by omega) hLL_W hIdx_W
    have hp := hpow (X := 3 * W) (e := dw) (by dsimp only [Wc]; nlinarith only [hW3])
      (le_trans (le_max_right _ _) (le_max_left _ _))
    have h1 : Cw * (Wc ^ D * W ^ D) ≤ U := by
      rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    exact ⟨le_trans h.1 (le_trans (Nat.mul_le_mul_left _ hp) h1), le_trans h.2 (le_trans (Nat.mul_le_mul_left _ hp) h1)⟩
  have hStU : (mobInvStateEnc s).length ≤ 4 * U := by dsimp only [Wc] at hWcW_U; nlinarith only [hStL, hWcW_U, hW3]
  have hProjU : (nat3Enc (s.val.2.1.2.1, s.val.2.1.1, s.val.2.2.1)).length ≤ 4 * U := by dsimp only [Wc] at hWcW_U; nlinarith only [hProjL, hWcW_U, hW3]
  have hWU : (intBitEnc (mobiusProdWeight r s.val.2.1.2.1 s.val.2.1.1 s.val.2.2.1)).length ≤ 4 * U := by dsimp only [Wc] at hWcW_U; nlinarith only [hW_L, hWcW_U, hW3]
  have hKU : 100 * U = K * W ^ D := by dsimp only [K, U]; ring
  dsimp only [tmMobInvGetWeight]
  constructor
  · rw [tm2Spec_comp_timeOf]; dsimp only
    have h := comp_lin_time_le (U := U) (a := 1) (b := 1)
      (by simpa only [one_mul] using hProj_b.1) (by simpa only [one_mul] using hMob_b.1) hStU hProjU hWU h1U
    omega
  · have h := le_trans (tm2Spec_comp_spaceOf_le (tmMobInvProjLMI r) (tmMobiusProdWeight r) s)
      (comp_lin_space_le (U := U) (a := 1) (b := 1) (by simpa only [one_mul] using hProj_b.2) (by simpa only [one_mul] using hMob_b.2) hStU hProjU hWU h1U)
    omega

attribute [irreducible] tmMobInvGetWeight

private lemma tmMobInvGetRat_cost {r : ℕ} {hr : 1 ≤ r} (ora : CoupledEvalOracleTM2 r hr) :
    ∃ A_t d_t A_s d_s : ℕ, ∀ s : MobInvState r,
      ((tmMobInvGetRat ora).timeOf s : ℝ) ≤ (A_t : ℝ) * (mobW s : ℝ) ^ d_t *
        (2 : ℝ) ^ (ora.c_t * (s.val.1.M : ℝ) / Real.sqrt (Real.log (s.val.1.M : ℝ))) ∧
      (tmMobInvGetRat ora).spaceOf s ≤ A_s * (mobW s) ^ d_s := by
  obtain ⟨Cb, db, hCb⟩ := tmMobInvBuildOracleIn_poly r
  set D := max (max db (max ora.d_s 1)) 2
  set Dt := max ora.d_t D
  set Wc := 100 * r + 100
  set Kpoly := (Cb + ora.A_s + 20 * r + 100) * Wc ^ D
  set As := 100 * Kpoly
  set At := 10 * ora.A_t + 300 * Kpoly
  refine ⟨At, Dt, As, D, fun s => ?_⟩
  set M := s.val.1.M
  set W := mobW s
  have hM3 : 3 ≤ M := s.val.1.hM_ge
  have hM1 : 1 ≤ M := by omega
  have hM2 : 2 ≤ M := by omega
  have hMW : M ≤ W := by dsimp only [W, mobW]; omega
  have hW3 : 3 ≤ W := le_trans hM3 hMW
  have hW1 : 1 ≤ W := by omega
  have hW1r : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW1
  have hE1 : (1 : ℝ) ≤ (2 : ℝ) ^ (ora.c_t * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))) :=
    one_le_two_rpow_subexp ora.hc_t hM2
  have hM_eq : s.val.2.1.1 = M := s.property.1
  have hStL : (mobInvStateEnc s).length ≤ (40 * r + 40) * W := mobInvStateEnc_length_le s
  have hOraInL : (encodeCoupledEvalInput (mobInvToOracleIn s)).length ≤ (10 * r + 8) * W := by
    have h : (encodeCoupledEvalInput (mobInvToOracleIn s)).length ≤ (6 * r + 4) * M + 8 * r + 4 :=
      encodeCoupledEvalInput_length_le (mobInvToOracleIn s)
    nlinarith only [h, hM3, hMW]
  have hRatParts := piAffine_rat_parts_bound hr s.val.1 (decodeTuple r M s.val.2.2.1)
    (fun i => (decodeTuple_bounds hM1 i).1)
  have hRatL : (ratEnc (PiAffine_rat (mobInvToOracleIn s).val.1 (mobInvToOracleIn s).val.2)).length ≤ (5 * r + 5) * W := by
    dsimp only [mobInvToOracleIn]; rw [hM_eq]; nlinarith only [hRatParts.2.2.2.2, hM3, hMW]
  have hRatPairL : (pairBitEnc intBitEnc natEnc
      ((PiAffine_rat (mobInvToOracleIn s).val.1 (mobInvToOracleIn s).val.2).num,
       (PiAffine_rat (mobInvToOracleIn s).val.1 (mobInvToOracleIn s).val.2).den)).length ≤ (10 * r + 10) * W := by
    dsimp only [mobInvToOracleIn]; rw [hM_eq, pairBitEnc_length]; nlinarith only [hRatParts.2.2.1, hRatParts.2.2.2.1, hM3, hMW]
  have hWc1 : 1 ≤ Wc := by dsimp only [Wc]; omega
  have hpow : ∀ {X e : ℕ}, X ≤ Wc * W → e ≤ D → X ^ e ≤ Wc ^ D * W ^ D := fun {X e} hX he => by
    calc X ^ e ≤ (Wc * W) ^ e := Nat.pow_le_pow_left hX e
      _ ≤ (Wc * W) ^ D := Nat.pow_le_pow_right (Nat.mul_pos hWc1 hW1) he
      _ = Wc ^ D * W ^ D := Nat.mul_pow Wc W D
  set U := Kpoly * W ^ D
  have h1D : 1 ≤ D := le_trans (by decide : 1 ≤ 2) (le_max_right _ _)
  have hWcW_U : Wc * W ≤ U := by
    have h1 : Wc * W ≤ Wc ^ D * W ^ D := by simpa only [pow_one] using hpow (X := Wc * W) (e := 1) le_rfl h1D
    dsimp only [U, Kpoly]; rw [mul_assoc]; exact le_trans h1 (Nat.le_mul_of_pos_left _ (by omega))
  have h1U : 1 ≤ U := le_trans (Nat.mul_pos hWc1 hW1) hWcW_U
  have hBuild_b : (tmMobInvBuildOracleIn r).timeOf s ≤ U ∧ (tmMobInvBuildOracleIn r).spaceOf s ≤ U := by
    have h := hCb s
    have hp := hpow (X := (mobInvStateEnc s).length + 1) (e := db) (by dsimp only [Wc]; nlinarith only [hStL, hW3])
      (le_trans (le_max_left _ _) (le_max_left _ _))
    have h1 : Cb * (Wc ^ D * W ^ D) ≤ U := by
      dsimp only [U, Kpoly]; rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    exact ⟨le_trans h.1 (le_trans (Nat.mul_le_mul_left _ hp) h1), le_trans h.2 (le_trans (Nat.mul_le_mul_left _ hp) h1)⟩
  have hOra_ts := tmCoupledEval_time_space ora (mobInvToOracleIn s)
  have hOra_S : (tmCoupledEval ora).spaceOf (mobInvToOracleIn s) ≤ U := by
    have hMeq' : (mobInvToOracleIn s).val.1.M = M := rfl
    rw [hMeq'] at hOra_ts
    have hp := hpow (X := M) (e := max ora.d_s 1) (by dsimp only [Wc]; nlinarith only [hMW, hW3])
      (le_trans (le_max_right _ _) (le_max_left _ _))
    have h1 : (ora.A_s + 20 * r + 20) * (Wc ^ D * W ^ D) ≤ U := by
      dsimp only [U, Kpoly]; rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    exact le_trans hOra_ts.2 (le_trans (Nat.mul_le_mul_left _ hp) h1)
  have hOra_T : ((tmCoupledEval ora).timeOf (mobInvToOracleIn s) : ℝ) ≤
      (ora.A_t : ℝ) * (W : ℝ) ^ Dt * (2 : ℝ) ^ (ora.c_t * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))) := by
    have hMeq' : (mobInvToOracleIn s).val.1.M = M := rfl
    rw [hMeq'] at hOra_ts
    have hMWr : (M : ℝ) ≤ (W : ℝ) := by exact_mod_cast hMW
    have hpow1 : (M : ℝ) ^ ora.d_t ≤ (W : ℝ) ^ ora.d_t := pow_le_pow_left₀ (by positivity) hMWr _
    have hpow2 : (W : ℝ) ^ ora.d_t ≤ (W : ℝ) ^ Dt := pow_le_pow_right₀ hW1r (le_max_left _ _)
    exact le_trans hOra_ts.1 (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_trans hpow1 hpow2) (by positivity)) (by positivity))
  have hDecRat_b : tmDecodeRatEnc.timeOf (PiAffine_rat (mobInvToOracleIn s).val.1 (mobInvToOracleIn s).val.2) ≤ U ∧
      tmDecodeRatEnc.spaceOf (PiAffine_rat (mobInvToOracleIn s).val.1 (mobInvToOracleIn s).val.2) ≤ U := by
    have h := tmDecodeRatEnc_cost (PiAffine_rat (mobInvToOracleIn s).val.1 (mobInvToOracleIn s).val.2)
    dsimp only [Wc] at hWcW_U; exact ⟨by nlinarith only [h.1, hRatL, hWcW_U, hW3], by nlinarith only [h.2, hRatL, hWcW_U, hW3]⟩
  have hStU : (mobInvStateEnc s).length ≤ 4 * U := by dsimp only [Wc] at hWcW_U; nlinarith only [hStL, hWcW_U, hW3]
  have hOraInU : (encodeCoupledEvalInput (mobInvToOracleIn s)).length ≤ 4 * U := by dsimp only [Wc] at hWcW_U; nlinarith only [hOraInL, hWcW_U, hW3]
  have hRatU : (ratEnc (PiAffine_rat (mobInvToOracleIn s).val.1 (mobInvToOracleIn s).val.2)).length ≤ 4 * U := by dsimp only [Wc] at hWcW_U; nlinarith only [hRatL, hWcW_U, hW3]
  have hRatPairU : (pairBitEnc intBitEnc natEnc ((PiAffine_rat (mobInvToOracleIn s).val.1 (mobInvToOracleIn s).val.2).num,
      (PiAffine_rat (mobInvToOracleIn s).val.1 (mobInvToOracleIn s).val.2).den)).length ≤ 4 * U := by
    dsimp only [Wc] at hWcW_U; nlinarith only [hRatPairL, hWcW_U, hW3]
  dsimp only [tmMobInvGetRat, tmCoupledEvalPair]
  constructor
  · rw [tm2Spec_comp_timeOf, tm2Spec_comp_timeOf]
    set E := (2 : ℝ) ^ (ora.c_t * (M : ℝ) / Real.sqrt (Real.log (M : ℝ)))
    have hUD : (U : ℝ) ≤ (Kpoly : ℝ) * (W : ℝ) ^ Dt * E := by
      have h1 : (U : ℝ) ≤ (Kpoly : ℝ) * (W : ℝ) ^ Dt := by
        dsimp only [U]; push_cast
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hW1r (le_max_right _ _)) (by positivity)
      exact le_trans h1 (le_mul_of_one_le_right (by positivity) hE1)
    have hRem : 2 * (tmMobInvBuildOracleIn r).timeOf s +
        2 * (2 * tmDecodeRatEnc.timeOf (PiAffine_rat (mobInvToOracleIn s).val.1 (mobInvToOracleIn s).val.2) +
          4 * (encodeCoupledEvalInput (mobInvToOracleIn s)).length +
          4 * (ratEnc (PiAffine_rat (mobInvToOracleIn s).val.1 (mobInvToOracleIn s).val.2)).length +
          4 * (pairBitEnc intBitEnc natEnc ((PiAffine_rat (mobInvToOracleIn s).val.1 (mobInvToOracleIn s).val.2).num,
            (PiAffine_rat (mobInvToOracleIn s).val.1 (mobInvToOracleIn s).val.2).den)).length + 18) +
        4 * (mobInvStateEnc s).length + 4 * (encodeCoupledEvalInput (mobInvToOracleIn s)).length +
        4 * (pairBitEnc intBitEnc natEnc ((PiAffine_rat (mobInvToOracleIn s).val.1 (mobInvToOracleIn s).val.2).num,
          (PiAffine_rat (mobInvToOracleIn s).val.1 (mobInvToOracleIn s).val.2).den)).length + 18 ≤ 300 * U := by
      omega
    have hRemR : ((2 * (tmMobInvBuildOracleIn r).timeOf s +
        2 * (2 * tmDecodeRatEnc.timeOf (PiAffine_rat (mobInvToOracleIn s).val.1 (mobInvToOracleIn s).val.2) +
          4 * (encodeCoupledEvalInput (mobInvToOracleIn s)).length +
          4 * (ratEnc (PiAffine_rat (mobInvToOracleIn s).val.1 (mobInvToOracleIn s).val.2)).length +
          4 * (pairBitEnc intBitEnc natEnc ((PiAffine_rat (mobInvToOracleIn s).val.1 (mobInvToOracleIn s).val.2).num,
            (PiAffine_rat (mobInvToOracleIn s).val.1 (mobInvToOracleIn s).val.2).den)).length + 18) +
        4 * (mobInvStateEnc s).length + 4 * (encodeCoupledEvalInput (mobInvToOracleIn s)).length +
        4 * (pairBitEnc intBitEnc natEnc ((PiAffine_rat (mobInvToOracleIn s).val.1 (mobInvToOracleIn s).val.2).num,
          (PiAffine_rat (mobInvToOracleIn s).val.1 (mobInvToOracleIn s).val.2).den)).length + 18 : ℕ) : ℝ) ≤
        300 * (U : ℝ) := by exact_mod_cast hRem
    have hAtE : (At : ℝ) * (W : ℝ) ^ Dt * E =
        10 * ((ora.A_t : ℝ) * (W : ℝ) ^ Dt * E) + 300 * ((Kpoly : ℝ) * (W : ℝ) ^ Dt * E) := by
      dsimp only [At]; push_cast; ring
    have hPosA : (0 : ℝ) ≤ (ora.A_t : ℝ) * (W : ℝ) ^ Dt * E := by positivity
    push_cast at hRemR ⊢; linarith only [hOra_T, hRemR, hUD, hAtE, hPosA]
  · have h1 := le_trans (tm2Spec_comp_spaceOf_le (tmCoupledEval ora) tmDecodeRatEnc (mobInvToOracleIn s))
      (comp_lin_space_le (U := U) (a := 1) (b := 1) (by simpa only [one_mul] using hOra_S) (by simpa only [one_mul] using hDecRat_b.2) hOraInU hRatU hRatPairU h1U)
    have h2 := le_trans (tm2Spec_comp_spaceOf_le (tmMobInvBuildOracleIn r) _ s)
      (comp_lin_space_le (U := U) (a := 1) (b := 23) (by simpa only [one_mul] using hBuild_b.2) h1 hStU hOraInU hRatPairU h1U)
    have hAsE : As * W ^ D = 100 * U := by dsimp only [As, U]; ring
    omega

attribute [irreducible] tmMobInvGetRat

private lemma tmMobInvCont_cost {r : ℕ} {hr : 1 ≤ r} (ora : CoupledEvalOracleTM2 r hr) :
    ∃ A_t d_t A_s d_s : ℕ, ∀ s : MobInvState r,
      ((tmMobInvCont ora).timeOf s : ℝ) ≤ (A_t : ℝ) * (mobW s : ℝ) ^ d_t *
        (2 : ℝ) ^ (ora.c_t * (s.val.1.M : ℝ) / Real.sqrt (Real.log (s.val.1.M : ℝ))) ∧
      (tmMobInvCont ora).spaceOf s ≤ A_s * (mobW s) ^ d_s := by
  obtain ⟨CrT, drT, CrS, drS, hRat⟩ := tmMobInvGetRat_cost ora
  obtain ⟨Cw, dw, hWgt⟩ := tmMobInvGetWeight_cost r
  obtain ⟨Ck, dk, hCk⟩ := tmMobInvCombine_poly r
  set D := max (max dk dw) (max drS 2)
  set Dt := max drT D
  set Wc := 200 * r + 200
  set Kpoly := (Ck + Cw + CrS + 100) * Wc ^ D
  set As := 130 * Kpoly
  set At := 10 * CrT + 900 * Kpoly
  refine ⟨At, Dt, As, D, fun s => ?_⟩
  set M := s.val.1.M
  set W := mobW s
  have hM3 : 3 ≤ M := s.val.1.hM_ge
  have hM1 : 1 ≤ M := by omega
  have hM2 : 2 ≤ M := by omega
  have hMW : M ≤ W := by dsimp only [W, mobW]; omega
  have hW3 : 3 ≤ W := le_trans hM3 hMW
  have hW1 : 1 ≤ W := by omega
  have hW1r : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW1
  have hE1 : (1 : ℝ) ≤ (2 : ℝ) ^ (ora.c_t * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))) :=
    one_le_two_rpow_subexp ora.hc_t hM2
  rcases s.property with ⟨hM_eq, hL_eq, hLr_eq, hMr_eq⟩
  have hStL : (mobInvStateEnc s).length ≤ (40 * r + 40) * W := mobInvStateEnc_length_le s
  have hRatParts := piAffine_rat_parts_bound hr s.val.1 (decodeTuple r M s.val.2.2.1)
    (fun i => (decodeTuple_bounds hM1 i).1)
  have hRatPairL : (pairBitEnc intBitEnc natEnc
      ((PiAffine_rat (mobInvToOracleIn s).val.1 (mobInvToOracleIn s).val.2).num,
       (PiAffine_rat (mobInvToOracleIn s).val.1 (mobInvToOracleIn s).val.2).den)).length ≤ (10 * r + 10) * W := by
    dsimp only [mobInvToOracleIn]; rw [hM_eq, pairBitEnc_length]; nlinarith only [hRatParts.2.2.1, hRatParts.2.2.2.1, hM3, hMW]
  have hW_L : (intBitEnc (mobiusProdWeight r s.val.2.1.2.1 s.val.2.1.1 s.val.2.2.1)).length ≤ (2 * r + 2) * W := by
    rw [intBitEnc_length, hL_eq]
    have h1 := mobiusProdWeight_natAbs_le r (L_M M) s.val.2.1.1 s.val.2.2.1
    have h2 : (L_M M) ^ r ≤ 2 ^ (2 * r * M) := by
      calc (L_M M) ^ r ≤ (2 ^ (2 * M)) ^ r := Nat.pow_le_pow_left (L_M_le_two_pow_two_mul M) r
        _ = 2 ^ (2 * r * M) := by rw [← pow_mul]; congr 1; ring
    have h3 := natEnc_length_le_of_le_two_pow (le_trans h1 h2)
    nlinarith only [h3, hM3, hMW]
  have hNextStL' : (mobInvStateEnc ⟨(s.val.1, (s.val.2.1, (s.val.2.2.1 + 1, (s.val.2.2.2.1, s.val.2.2.2.2 + mobInvTermRaw r s.val.1 s.val.2.2.1)))), s.property⟩).length ≤
      (60 * r + 60) * W := by
    have hXL : (encodeAffineSpec s.val.1).length ≤ (4 * r + 4) * M := by
      have h := encodeAffineSpec_length s.val.1; nlinarith only [h, hM3]
    have hML : (natEnc s.val.2.1.1).length ≤ M := by rw [hM_eq]; exact natEnc_length_le_self M
    have hLL : (natEnc s.val.2.1.2.1).length ≤ 2 * M + 1 := by
      have h1 : (natEnc (L_M M)).length ≤ 2 * M + 1 := natEnc_length_le_of_le_two_pow (L_M_le_two_pow_two_mul M)
      rw [hL_eq]; exact h1
    have hLrL : (natEnc s.val.2.1.2.2).length ≤ 2 * r * M + 1 := by
      rw [hLr_eq]; refine natEnc_length_le_of_le_two_pow ?_
      calc (L_M M) ^ r ≤ (2 ^ (2 * M)) ^ r := Nat.pow_le_pow_left (L_M_le_two_pow_two_mul M) r
        _ = 2 ^ (2 * r * M) := by rw [← pow_mul]; congr 1; ring
    have hMrL : (natEnc s.val.2.2.2.1).length ≤ r * M + 1 := by
      rw [hMr_eq]; refine natEnc_length_le_of_le_two_pow ?_
      calc M ^ r ≤ (2 ^ M) ^ r := Nat.pow_le_pow_left (le_of_lt Nat.lt_two_pow_self) r
        _ = 2 ^ (r * M) := by rw [← pow_mul]; congr 1; ring
    have hIdx1 : (natEnc (s.val.2.2.1 + 1)).length ≤ W + 1 := by
      have := BTNEngine.natEnc_length_succ_le s.val.2.2.1; dsimp only [W, mobW]; omega
    have hAcc1 : (intBitEnc (s.val.2.2.2.2 + mobInvTermRaw r s.val.1 s.val.2.2.1)).length ≤
        W + (4 * r + 1) * M + 3 := by
      rw [intBitEnc_length]
      have h1 := natEnc_length_mono (Int.natAbs_add_le s.val.2.2.2.2 (mobInvTermRaw r s.val.1 s.val.2.2.1))
      have h2 := natEnc_length_add_le s.val.2.2.2.2.natAbs (mobInvTermRaw r s.val.1 s.val.2.2.1).natAbs
      have h3 : (natEnc (mobInvTermRaw r s.val.1 s.val.2.2.1).natAbs).length ≤ (4 * r + 1) * M + 1 :=
        natEnc_length_le_of_le_two_pow (mobInvTermRaw_natAbs_le hr s.val.1 s.val.2.2.1)
      have h4 : (natEnc s.val.2.2.2.2.natAbs).length ≤ W := by
        have := intBitEnc_length s.val.2.2.2.2; dsimp only [W, mobW]; omega
      omega
    simp only [mobInvStateEnc, mobInvAuxEnc, pairBitEnc_length]
    nlinarith only [hXL, hML, hLL, hLrL, hMrL, hIdx1, hAcc1, hM3, hMW]
  have hWc1 : 1 ≤ Wc := by dsimp only [Wc]; omega
  have hpow : ∀ {X e : ℕ}, X ≤ Wc * W → e ≤ D → X ^ e ≤ Wc ^ D * W ^ D := fun {X e} hX he => by
    calc X ^ e ≤ (Wc * W) ^ e := Nat.pow_le_pow_left hX e
      _ ≤ (Wc * W) ^ D := Nat.pow_le_pow_right (Nat.mul_pos hWc1 hW1) he
      _ = Wc ^ D * W ^ D := Nat.mul_pow Wc W D
  set U := Kpoly * W ^ D
  have h1D : 1 ≤ D := le_trans (by decide : 1 ≤ 2) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hWcW_U : Wc * W ≤ U := by
    have h1 : Wc * W ≤ Wc ^ D * W ^ D := by simpa only [pow_one] using hpow (X := Wc * W) (e := 1) le_rfl h1D
    dsimp only [U, Kpoly]; rw [mul_assoc]; exact le_trans h1 (Nat.le_mul_of_pos_left _ (by omega))
  have h1U : 1 ≤ U := le_trans (Nat.mul_pos hWc1 hW1) hWcW_U
  have hSubB : ∀ (C' d' X : ℕ), C' ≤ Ck + Cw + CrS + 100 → d' ≤ D → X ≤ Wc * W → C' * X ^ d' ≤ U := fun C' d' X hC' hd' hX => by
    calc C' * X ^ d' ≤ C' * (Wc ^ D * W ^ D) := Nat.mul_le_mul_left _ (hpow hX hd')
      _ = (C' * Wc ^ D) * W ^ D := by ring
      _ ≤ Kpoly * W ^ D := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hC')
  have hW_WcW : W ≤ Wc * W := by dsimp only [Wc]; nlinarith only [hW3]
  have hGetW_b : (tmMobInvGetWeight r).timeOf s ≤ U ∧ (tmMobInvGetWeight r).spaceOf s ≤ U :=
    let h := hWgt s; let hb := hSubB Cw dw W (by omega) (le_trans (le_max_right _ _) (le_max_left _ _)) hW_WcW
    ⟨le_trans h.1 hb, le_trans h.2 hb⟩
  have hGetRat_ts := hRat s
  have hGetRat_S : (tmMobInvGetRat ora).spaceOf s ≤ U :=
    le_trans hGetRat_ts.2 (hSubB CrS drS W (by omega) (le_trans (le_max_left _ _) (le_max_right _ _)) hW_WcW)
  have hGetRat_T : ((tmMobInvGetRat ora).timeOf s : ℝ) ≤
      (CrT : ℝ) * (W : ℝ) ^ Dt * (2 : ℝ) ^ (ora.c_t * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))) :=
    le_trans hGetRat_ts.1 (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hW1r (le_max_left _ _)) (by positivity)) (by positivity))
  let argC : MobInvState r × ((ℤ × ℕ) × ℤ) :=
    (s, (((PiAffine_rat (mobInvToOracleIn s).val.1 (mobInvToOracleIn s).val.2).num,
          (PiAffine_rat (mobInvToOracleIn s).val.1 (mobInvToOracleIn s).val.2).den),
         mobiusProdWeight r s.val.2.1.2.1 s.val.2.1.1 s.val.2.2.1))
  have hArgCL : (pairBitEnc (mobInvStateEnc (r := r)) (pairBitEnc (pairBitEnc intBitEnc natEnc) intBitEnc) argC).length + 1 ≤ Wc * W := by
    dsimp only [argC]; rw [pairBitEnc_length, pairBitEnc_length]; dsimp only [Wc]
    nlinarith only [hStL, hRatPairL, hW_L, hW3]
  have hComb_b : (tmMobInvCombine r).timeOf argC ≤ U ∧ (tmMobInvCombine r).spaceOf argC ≤ U :=
    let h := hCk argC; let hb := hSubB Ck dk _ (by omega) (le_trans (le_max_left _ _) (le_max_left _ _)) hArgCL
    ⟨le_trans h.1 hb, le_trans h.2 hb⟩
  have hStU : (mobInvStateEnc s).length ≤ 4 * U := by dsimp only [Wc] at hWcW_U; nlinarith only [hStL, hWcW_U, hW3]
  have hRatPairU : (pairBitEnc intBitEnc natEnc ((PiAffine_rat (mobInvToOracleIn s).val.1 (mobInvToOracleIn s).val.2).num,
      (PiAffine_rat (mobInvToOracleIn s).val.1 (mobInvToOracleIn s).val.2).den)).length ≤ 4 * U := by
    dsimp only [Wc] at hWcW_U; nlinarith only [hRatPairL, hWcW_U, hW3]
  have hWU : (intBitEnc (mobiusProdWeight r s.val.2.1.2.1 s.val.2.1.1 s.val.2.2.1)).length ≤ 4 * U := by
    dsimp only [Wc] at hWcW_U; nlinarith only [hW_L, hWcW_U, hW3]
  have hPairInU : (pairBitEnc (pairBitEnc intBitEnc natEnc) intBitEnc
      (((PiAffine_rat (mobInvToOracleIn s).val.1 (mobInvToOracleIn s).val.2).num,
        (PiAffine_rat (mobInvToOracleIn s).val.1 (mobInvToOracleIn s).val.2).den),
       mobiusProdWeight r s.val.2.1.2.1 s.val.2.1.1 s.val.2.2.1)).length ≤ 4 * U := by
    rw [pairBitEnc_length]; dsimp only [Wc] at hWcW_U; nlinarith only [hRatPairL, hW_L, hWcW_U, hW3]
  have hArgCU : (pairBitEnc (mobInvStateEnc (r := r)) (pairBitEnc (pairBitEnc intBitEnc natEnc) intBitEnc) argC).length ≤ 4 * U := by omega
  have hNextOutU : (sumBitEnc (mobInvStateEnc (r := r)) mobInvOutEnc
      (Sum.inl ⟨(s.val.1, (s.val.2.1, (s.val.2.2.1 + 1, (s.val.2.2.2.1,
        s.val.2.2.2.2 + mobiusProdWeight r s.val.2.1.2.1 s.val.2.1.1 s.val.2.2.1 *
        Int.fdiv ((PiAffine_rat (mobInvToOracleIn s).val.1 (mobInvToOracleIn s).val.2).num * (s.val.2.1.2.2 : ℤ))
          ((PiAffine_rat (mobInvToOracleIn s).val.1 (mobInvToOracleIn s).val.2).den : ℤ))))), s.property⟩)).length ≤ 4 * U := by
    have h1 : (sumBitEnc (mobInvStateEnc (r := r)) mobInvOutEnc
        (Sum.inl ⟨(s.val.1, (s.val.2.1, (s.val.2.2.1 + 1, (s.val.2.2.2.1, s.val.2.2.2.2 + mobInvTermRaw r s.val.1 s.val.2.2.1)))), s.property⟩)).length ≤ 4 * U := by
      simp only [sumBitEnc, List.length_cons]; dsimp only [Wc] at hWcW_U; nlinarith only [hNextStL', hWcW_U, hW3]
    simpa only [mobInvTermRaw, mobInvToOracleIn, hM_eq, hL_eq, hLr_eq] using h1
  constructor
  · have hEq : (tmMobInvCont ora).timeOf s = (TM2Spec.comp (TM2Spec.pair (TM2Spec.id (mobInvStateEnc (r := r)))
        (TM2Spec.pair (tmMobInvGetRat ora) (tmMobInvGetWeight r))) (tmMobInvCombine r)).timeOf s := rfl
    rw [hEq, tm2Spec_comp_timeOf, tm2Spec_pair_timeOf, tm2Spec_id_timeOf, tm2Spec_pair_timeOf]
    set E := (2 : ℝ) ^ (ora.c_t * (M : ℝ) / Real.sqrt (Real.log (M : ℝ)))
    have hUD : (U : ℝ) ≤ (Kpoly : ℝ) * (W : ℝ) ^ Dt * E := by
      have h1 : (U : ℝ) ≤ (Kpoly : ℝ) * (W : ℝ) ^ Dt := by
        dsimp only [U]; push_cast
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hW1r (le_max_right _ _)) (by positivity)
      exact le_trans h1 (le_mul_of_one_le_right (by positivity) hE1)
    have h1R : ((tmMobInvGetWeight r).timeOf s : ℝ) ≤ (U : ℝ) := by exact_mod_cast hGetW_b.1
    have h2R : ((tmMobInvCombine r).timeOf argC : ℝ) ≤ (U : ℝ) := by exact_mod_cast hComb_b.1
    have h3R : ((mobInvStateEnc s).length : ℝ) ≤ 4 * (U : ℝ) := by exact_mod_cast hStU
    have h4R : ((pairBitEnc intBitEnc natEnc ((PiAffine_rat (mobInvToOracleIn s).val.1 (mobInvToOracleIn s).val.2).num,
        (PiAffine_rat (mobInvToOracleIn s).val.1 (mobInvToOracleIn s).val.2).den)).length : ℝ) ≤ 4 * (U : ℝ) := by exact_mod_cast hRatPairU
    have h5R : ((intBitEnc (mobiusProdWeight r s.val.2.1.2.1 s.val.2.1.1 s.val.2.2.1)).length : ℝ) ≤ 4 * (U : ℝ) := by exact_mod_cast hWU
    have h6R : ((pairBitEnc (pairBitEnc intBitEnc natEnc) intBitEnc
        (((PiAffine_rat (mobInvToOracleIn s).val.1 (mobInvToOracleIn s).val.2).num,
          (PiAffine_rat (mobInvToOracleIn s).val.1 (mobInvToOracleIn s).val.2).den),
         mobiusProdWeight r s.val.2.1.2.1 s.val.2.1.1 s.val.2.2.1)).length : ℝ) ≤ 4 * (U : ℝ) := by exact_mod_cast hPairInU
    have h7R : ((pairBitEnc (mobInvStateEnc (r := r)) (pairBitEnc (pairBitEnc intBitEnc natEnc) intBitEnc) argC).length : ℝ) ≤ 4 * (U : ℝ) := by exact_mod_cast hArgCU
    have h8R : ((sumBitEnc (mobInvStateEnc (r := r)) mobInvOutEnc
        (Sum.inl ⟨(s.val.1, (s.val.2.1, (s.val.2.2.1 + 1, (s.val.2.2.2.1,
          s.val.2.2.2.2 + mobiusProdWeight r s.val.2.1.2.1 s.val.2.1.1 s.val.2.2.1 *
          Int.fdiv ((PiAffine_rat (mobInvToOracleIn s).val.1 (mobInvToOracleIn s).val.2).num * (s.val.2.1.2.2 : ℤ))
            ((PiAffine_rat (mobInvToOracleIn s).val.1 (mobInvToOracleIn s).val.2).den : ℤ))))), s.property⟩)).length : ℝ) ≤ 4 * (U : ℝ) := by exact_mod_cast hNextOutU
    have h9R : (1 : ℝ) ≤ (U : ℝ) := by exact_mod_cast h1U
    have hAtE : (At : ℝ) * (W : ℝ) ^ Dt * E =
        10 * ((CrT : ℝ) * (W : ℝ) ^ Dt * E) + 900 * ((Kpoly : ℝ) * (W : ℝ) ^ Dt * E) := by
      dsimp only [At]; push_cast; ring
    have hPosA : (0 : ℝ) ≤ (CrT : ℝ) * (W : ℝ) ^ Dt * E := by positivity
    dsimp only [argC] at h2R h7R
    push_cast; linarith only [hGetRat_T, h1R, h2R, h3R, h4R, h5R, h6R, h7R, h8R, h9R, hUD, hAtE, hPosA]
  · have hId_S : (TM2Spec.id (mobInvStateEnc (r := r))).spaceOf s ≤ 13 * U := by rw [tm2Spec_id_spaceOf]; omega
    have hPairIn_S : (TM2Spec.pair (tmMobInvGetRat ora) (tmMobInvGetWeight r)).spaceOf s ≤ 37 * U :=
      le_trans (tm2Spec_pair_spaceOf_le (tmMobInvGetRat ora) (tmMobInvGetWeight r) s)
        (pair_lin_space_le (U := U) (a := 1) (b := 1) (by simpa only [one_mul] using hGetRat_S) (by simpa only [one_mul] using hGetW_b.2) hStU hRatPairU hWU h1U)
    have hPairOut_S : (TM2Spec.pair (TM2Spec.id (mobInvStateEnc (r := r)))
        (TM2Spec.pair (tmMobInvGetRat ora) (tmMobInvGetWeight r))).spaceOf s ≤ 85 * U :=
      le_trans (tm2Spec_pair_spaceOf_le (TM2Spec.id (mobInvStateEnc (r := r))) _ s)
        (pair_lin_space_le (U := U) (a := 13) (b := 37) hId_S hPairIn_S hStU hStU hPairInU h1U)
    have hEq : (tmMobInvCont ora).spaceOf s = (TM2Spec.comp (TM2Spec.pair (TM2Spec.id (mobInvStateEnc (r := r)))
        (TM2Spec.pair (tmMobInvGetRat ora) (tmMobInvGetWeight r))) (tmMobInvCombine r)).spaceOf s := rfl
    rw [hEq]
    have h1 : (tmMobInvCombine r).spaceOf argC ≤ 1 * U := by simpa only [one_mul] using hComb_b.2
    have h := le_trans (tm2Spec_comp_spaceOf_le
        (TM2Spec.pair (TM2Spec.id (mobInvStateEnc (r := r))) (TM2Spec.pair (tmMobInvGetRat ora) (tmMobInvGetWeight r)))
        (tmMobInvCombine r) s)
      (comp_lin_space_le (U := U) (a := 85) (b := 1) hPairOut_S h1 hStU hArgCU hNextOutU h1U)
    have hAsE : As * W ^ D = 130 * U := by dsimp only [As, U]; ring
    omega

attribute [irreducible] tmMobInvCont

lemma tmMobInvStep_cost {r : ℕ} {hr : 1 ≤ r} (ora : CoupledEvalOracleTM2 r hr) :
    ∃ A_t d_t A_s d_s : ℕ, ∀ s : MobInvState r,
      ((tmMobInvStep ora).timeOf s : ℝ) ≤ (A_t : ℝ) * (mobW s : ℝ) ^ d_t *
        (2 : ℝ) ^ (ora.c_t * (s.val.1.M : ℝ) / Real.sqrt (Real.log (s.val.1.M : ℝ))) ∧
      (tmMobInvStep ora).spaceOf s ≤ A_s * (mobW s) ^ d_s := by
  obtain ⟨Ct, dt, Cs, ds, hCont⟩ := tmMobInvCont_cost ora
  obtain ⟨Cc, dc, hCc⟩ := tmMobInvCond_poly r
  obtain ⟨Cd, dd, hCd⟩ := tmMobInvDone_poly r
  set D := max (max dc dd) (max ds 2)
  set Dt := max dt D
  set Wc := 100 * r + 100
  set Kpoly := (Cc + Cd + Cs + 100) * Wc ^ D
  set As := 100 * Kpoly
  set At := 10 * Ct + 100 * Kpoly
  refine ⟨At, Dt, As, D, fun s => ?_⟩
  set M := s.val.1.M
  set W := mobW s
  have hM3 : 3 ≤ M := s.val.1.hM_ge
  have hM2 : 2 ≤ M := by omega
  have hMW : M ≤ W := by dsimp only [W, mobW]; omega
  have hW3 : 3 ≤ W := le_trans hM3 hMW
  have hW1 : 1 ≤ W := by omega
  have hW1r : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW1
  have hE1 : (1 : ℝ) ≤ (2 : ℝ) ^ (ora.c_t * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))) :=
    one_le_two_rpow_subexp ora.hc_t hM2
  have hStL : (mobInvStateEnc s).length ≤ (40 * r + 40) * W := mobInvStateEnc_length_le s
  have hWc1 : 1 ≤ Wc := by dsimp only [Wc]; omega
  have hpow : ∀ {X e : ℕ}, X ≤ Wc * W → e ≤ D → X ^ e ≤ Wc ^ D * W ^ D := fun {X e} hX he => by
    calc X ^ e ≤ (Wc * W) ^ e := Nat.pow_le_pow_left hX e
      _ ≤ (Wc * W) ^ D := Nat.pow_le_pow_right (Nat.mul_pos hWc1 hW1) he
      _ = Wc ^ D * W ^ D := Nat.mul_pow Wc W D
  set U := Kpoly * W ^ D
  have h1D : 1 ≤ D := le_trans (by decide : 1 ≤ 2) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hWcW_U : Wc * W ≤ U := by
    have h1 : Wc * W ≤ Wc ^ D * W ^ D := by simpa only [pow_one] using hpow (X := Wc * W) (e := 1) le_rfl h1D
    dsimp only [U, Kpoly]; rw [mul_assoc]; exact le_trans h1 (Nat.le_mul_of_pos_left _ (by omega))
  have h1U : 1 ≤ U := le_trans (Nat.mul_pos hWc1 hW1) hWcW_U
  have hSubB : ∀ (C' d' X : ℕ), C' ≤ Cc + Cd + Cs + 100 → d' ≤ D → X ≤ Wc * W → C' * X ^ d' ≤ U := fun C' d' X hC' hd' hX => by
    calc C' * X ^ d' ≤ C' * (Wc ^ D * W ^ D) := Nat.mul_le_mul_left _ (hpow hX hd')
      _ = (C' * Wc ^ D) * W ^ D := by ring
      _ ≤ Kpoly * W ^ D := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hC')
  have hStL1 : (mobInvStateEnc s).length + 1 ≤ Wc * W := by dsimp only [Wc]; nlinarith only [hStL, hW3]
  have hCond_b : (tmMobInvCond r).timeOf s ≤ U ∧ (tmMobInvCond r).spaceOf s ≤ U :=
    let h := hCc s; let hb := hSubB Cc dc _ (by omega) (le_trans (le_max_left _ _) (le_max_left _ _)) hStL1
    ⟨le_trans h.1 hb, le_trans h.2 hb⟩
  have hDone_b : (tmMobInvDone r).timeOf s ≤ U ∧ (tmMobInvDone r).spaceOf s ≤ U :=
    let h := hCd s; let hb := hSubB Cd dd _ (by omega) (le_trans (le_max_right _ _) (le_max_left _ _)) hStL1
    ⟨le_trans h.1 hb, le_trans h.2 hb⟩
  have hCont_ts := hCont s
  have hCont_S : (tmMobInvCont ora).spaceOf s ≤ U :=
    le_trans hCont_ts.2 (hSubB Cs ds W (by omega) (le_trans (le_max_left _ _) (le_max_right _ _)) (by dsimp only [Wc]; nlinarith only [hW3]))
  have hCont_T : ((tmMobInvCont ora).timeOf s : ℝ) ≤
      (Ct : ℝ) * (W : ℝ) ^ Dt * (2 : ℝ) ^ (ora.c_t * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))) :=
    le_trans hCont_ts.1 (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hW1r (le_max_left _ _)) (by positivity)) (by positivity))
  have hStU : (mobInvStateEnc s).length ≤ 4 * U := by dsimp only [Wc] at hWcW_U; nlinarith only [hStL, hWcW_U, hW3]
  have hStepOutU : (sumBitEnc (mobInvStateEnc (r := r)) mobInvOutEnc
      (if decide (s.val.2.2.2.1 ≤ s.val.2.2.1) = true then Sum.inr (s.val.2.2.2.2, s.val.2.1.2.2) else
       Sum.inl ⟨(s.val.1, (s.val.2.1, (s.val.2.2.1 + 1, (s.val.2.2.2.1, s.val.2.2.2.2 + mobInvTermRaw r s.val.1 s.val.2.2.1)))), s.property⟩)).length ≤ 4 * U := by
    split_ifs
    · exact le_trans (tm2Spec_output_length_le_spaceOf (tmMobInvDone r) s) (by omega)
    · exact le_trans (tm2Spec_output_length_le_spaceOf (tmMobInvCont ora) s) (by omega)
  have hStepEqT : (tmMobInvStep ora).timeOf s = (TM2Spec.cond (tmMobInvCond r) (tmMobInvDone r) (tmMobInvCont ora)).timeOf s := rfl
  have hStepEqS : (tmMobInvStep ora).spaceOf s = (TM2Spec.cond (tmMobInvCond r) (tmMobInvDone r) (tmMobInvCont ora)).spaceOf s := rfl
  rw [hStepEqT, hStepEqS]
  constructor
  · rw [tm2Spec_cond_timeOf]
    set E := (2 : ℝ) ^ (ora.c_t * (M : ℝ) / Real.sqrt (Real.log (M : ℝ)))
    have hUD : (U : ℝ) ≤ (Kpoly : ℝ) * (W : ℝ) ^ Dt * E := by
      have h1 : (U : ℝ) ≤ (Kpoly : ℝ) * (W : ℝ) ^ Dt := by
        dsimp only [U]; push_cast
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hW1r (le_max_right _ _)) (by positivity)
      exact le_trans h1 (le_mul_of_one_le_right (by positivity) hE1)
    have hCondR : ((tmMobInvCond r).timeOf s : ℝ) ≤ (U : ℝ) := by exact_mod_cast hCond_b.1
    have hBrR : ((if decide (s.val.2.2.2.1 ≤ s.val.2.2.1) = true then (tmMobInvDone r).timeOf s else (tmMobInvCont ora).timeOf s) : ℝ) ≤
        (Ct : ℝ) * (W : ℝ) ^ Dt * E + (U : ℝ) := by
      split_ifs
      · have h1 : ((tmMobInvDone r).timeOf s : ℝ) ≤ (U : ℝ) := by exact_mod_cast hDone_b.1
        have hpos : (0 : ℝ) ≤ (Ct : ℝ) * (W : ℝ) ^ Dt * E := by positivity
        linarith only [h1, hpos]
      · have hpos : (0 : ℝ) ≤ (U : ℝ) := by positivity
        linarith only [hCont_T, hpos]
    have hStR : ((mobInvStateEnc s).length : ℝ) ≤ 4 * (U : ℝ) := by exact_mod_cast hStU
    have hOutR : ((sumBitEnc (mobInvStateEnc (r := r)) mobInvOutEnc
        (if decide (s.val.2.2.2.1 ≤ s.val.2.2.1) = true then Sum.inr (s.val.2.2.2.2, s.val.2.1.2.2) else
         Sum.inl ⟨(s.val.1, (s.val.2.1, (s.val.2.2.1 + 1, (s.val.2.2.2.1, s.val.2.2.2.2 + mobInvTermRaw r s.val.1 s.val.2.2.1)))), s.property⟩)).length : ℝ) ≤ 4 * (U : ℝ) := by
      exact_mod_cast hStepOutU
    have h1UR : (1 : ℝ) ≤ (U : ℝ) := by exact_mod_cast h1U
    have hAtE : (At : ℝ) * (W : ℝ) ^ Dt * E =
        10 * ((Ct : ℝ) * (W : ℝ) ^ Dt * E) + 100 * ((Kpoly : ℝ) * (W : ℝ) ^ Dt * E) := by
      dsimp only [At]; push_cast; ring
    have hPosC : (0 : ℝ) ≤ (Ct : ℝ) * (W : ℝ) ^ Dt * E := by positivity
    push_cast; linarith only [hCondR, hBrR, hStR, hOutR, h1UR, hUD, hAtE, hPosC]
  · have hc := tm2Spec_cond_spaceOf_le (tmMobInvCond r) (tmMobInvDone r) (tmMobInvCont ora) s
    have hBrS : (if decide (s.val.2.2.2.1 ≤ s.val.2.2.1) = true then (tmMobInvDone r).spaceOf s else (tmMobInvCont ora).spaceOf s) ≤ U := by
      split_ifs
      · exact hDone_b.2
      · exact hCont_S
    have hAs : As * W ^ D = 100 * U := by dsimp only [As, U]; ring
    omega

attribute [irreducible] tmMobInvStep

end PrimeDirichletTM2.TM2.AffineCounting
