import PrimeDirichletTM2.ArithSubroutines.Transcendentals.SinCosDoubleLoop

/-!
# Parameter & Input-Preparation Machines for `sinCosFixed` (`Transcendentals.SinCosParams`)

Provides `[irreducible]` parameter wrappers (`sM`, `sS`, `sG`, `sB'`, `sK`, `sY`, `sP0`, `sPs`)
and `[irreducible]` `FinTM2` sub-machines `tmScParams`, `tmScY`, `tmScTayIn` with
quadratic time and linear space bounds in `N = B + (natEnc θ.natAbs).length + 1`.
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines

namespace PrimeDirichletTM2.TM2.ArithSubroutines.Transcendentals

set_option Elab.async false

/-! ## Section 1: Irreducible Parameter Wrappers & Bounds -/

def sM (θ : ℤ) (B : ℕ) : ℕ := scM θ B
def sS (θ : ℤ) (B : ℕ) : ℕ := scS θ B
def sG (θ : ℤ) (B : ℕ) : ℕ := scG θ B
def sB' (θ : ℤ) (B : ℕ) : ℕ := scB' θ B
def sK (θ : ℤ) (B : ℕ) : ℕ := scK θ B

lemma sM_eq (θ : ℤ) (B : ℕ) : sM θ B = θ.natAbs / 2 ^ B + 1 := rfl
lemma sS_eq (θ : ℤ) (B : ℕ) : sS θ B = (natEnc (sM θ B)).length + 1 := rfl
lemma sG_eq (θ : ℤ) (B : ℕ) : sG θ B = 4 * sS θ B + B + 24 := rfl
lemma sB'_eq (θ : ℤ) (B : ℕ) : sB' θ B = B + sG θ B := rfl
lemma sK_eq (θ : ℤ) (B : ℕ) : sK θ B = sB' θ B + 8 := rfl

lemma sM_spec (θ : ℤ) (B : ℕ) : sM θ B = scM θ B := rfl
lemma sS_spec (θ : ℤ) (B : ℕ) : sS θ B = scS θ B := rfl
lemma sG_spec (θ : ℤ) (B : ℕ) : sG θ B = scG θ B := rfl
lemma sB'_spec (θ : ℤ) (B : ℕ) : sB' θ B = scB' θ B := rfl
lemma sK_spec (θ : ℤ) (B : ℕ) : sK θ B = scK θ B := rfl

attribute [irreducible] sM sS sG sB' sK

def sY (θ : ℤ) (B : ℕ) : ℤ := θ * ((2 ^ (sG θ B - sS θ B) : ℕ) : ℤ)
def sP0 (θ : ℤ) (B : ℕ) : ℤ × ℤ :=
  sinCosTaylorLoop (sY θ B) (sB' θ B) (sK θ B) 0 0 ((2 ^ sB' θ B : ℕ) : ℤ) 0
def sPs (θ : ℤ) (B : ℕ) : ℤ × ℤ := sinCosDoubleLoop (sB' θ B) (sS θ B) (sP0 θ B)

lemma sY_eq (θ : ℤ) (B : ℕ) : sY θ B = θ * ((2 ^ (sG θ B - sS θ B) : ℕ) : ℤ) := rfl
lemma sP0_eq (θ : ℤ) (B : ℕ) :
    sP0 θ B = sinCosTaylorLoop (sY θ B) (sB' θ B) (sK θ B) 0 0 ((2 ^ sB' θ B : ℕ) : ℤ) 0 := rfl
lemma sPs_eq (θ : ℤ) (B : ℕ) : sPs θ B = sinCosDoubleLoop (sB' θ B) (sS θ B) (sP0 θ B) := rfl

attribute [irreducible] sY sP0 sPs

lemma sParams_bounds (θ : ℤ) (B : ℕ) :
    let N := B + (natEnc θ.natAbs).length + 1
    sS θ B ≤ 2 * N ∧ sG θ B ≤ 33 * N ∧ sB' θ B ≤ 34 * N ∧ sK θ B ≤ 42 * N := by
  intro N
  have hS : sS θ B = (natEnc (sM θ B)).length + 1 := sS_eq θ B
  have hG : sG θ B = 4 * sS θ B + B + 24 := sG_eq θ B
  have hB' : sB' θ B = B + sG θ B := sB'_eq θ B
  have hK : sK θ B = sB' θ B + 8 := sK_eq θ B
  have hML : (natEnc (sM θ B)).length ≤ (natEnc θ.natAbs).length + 1 := by
    rw [sM_eq]
    exact le_trans (natEnc_length_succ_le _) (Nat.add_le_add_right (natEnc_length_div_le _ _) 1)
  omega

lemma sParams_lens (θ : ℤ) (B : ℕ) :
    let N := B + (natEnc θ.natAbs).length + 1
    (natEnc (sS θ B)).length ≤ N + 4 ∧ (natEnc (sG θ B)).length ≤ N + 8 ∧
    (natEnc (sB' θ B)).length ≤ N + 8 ∧ (natEnc (sK θ B)).length ≤ N + 8 ∧
    (nat4Enc ((sS θ B, sG θ B), (sB' θ B, sK θ B))).length ≤ 20 * N + 80 := by
  intro N
  have hpb := sParams_bounds θ B
  have hNlen := natEnc_length_le_self N
  have h33 : (natEnc 33).length ≤ 6 := by decide
  have h34 : (natEnc 34).length ≤ 6 := by decide
  have h42 : (natEnc 42).length ≤ 6 := by decide
  have hS : (natEnc (sS θ B)).length ≤ N + 4 :=
    le_trans (natEnc_length_mono hpb.1) (le_trans (natEnc_length_two_mul_le N) (by omega))
  have hG : (natEnc (sG θ B)).length ≤ N + 8 :=
    le_trans (natEnc_length_mono hpb.2.1) (le_trans (natEnc_length_mul_le 33 N) (by omega))
  have hB' : (natEnc (sB' θ B)).length ≤ N + 8 :=
    le_trans (natEnc_length_mono hpb.2.2.1) (le_trans (natEnc_length_mul_le 34 N) (by omega))
  have hK : (natEnc (sK θ B)).length ≤ N + 8 :=
    le_trans (natEnc_length_mono hpb.2.2.2) (le_trans (natEnc_length_mul_le 42 N) (by omega))
  refine ⟨hS, hG, hB', hK, ?_⟩
  simp only [nat4Enc, nat2Enc, pairBitEnc_length]; omega

/-! ## Section 2: `tmScS`, `tmScG`, `tmScParams` -/

private noncomputable def tmScS :
    TM2Spec (pairBitEnc intBitEnc natEnc) natEnc (fun p : ℤ × ℕ => sS p.1 p.2) :=
  let mAbs := TM2Spec.comp (TM2Spec.fst intBitEnc natEnc) tmIntNatAbs
  let mDiv := TM2Spec.comp (TM2Spec.pair mAbs (TM2Spec.snd intBitEnc natEnc)) tmNatShiftR
  let mM := TM2Spec.comp mDiv (tmAddConst 1)
  let m := TM2Spec.comp (TM2Spec.comp mM tmNatBitLen) (tmAddConst 1)
  m.weaken (fun p => by dsimp only; rw [sS_eq, sM_eq]) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmScS_cost (p : ℤ × ℕ) :
    let N := p.2 + (natEnc p.1.natAbs).length + 1
    tmScS.timeOf p ≤ 3 * 10 ^ 6 * N ^ 2 + 3 * 10 ^ 6 ∧
    tmScS.spaceOf p ≤ 2 * 10 ^ 4 * N + 2 * 10 ^ 4 := by
  rcases p with ⟨θ, B⟩
  set N := B + (natEnc θ.natAbs).length + 1
  have hN1 : 1 ≤ N := by omega
  have hNsq : N ≤ N ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left N hN1
  have hBL : (natEnc B).length ≤ B := natEnc_length_le_self B
  have h1L : (natEnc 1).length ≤ 1 := by decide
  have hDivL : (natEnc (θ.natAbs / 2 ^ B)).length ≤ (natEnc θ.natAbs).length := natEnc_length_div_le _ _
  have hML : (natEnc (θ.natAbs / 2 ^ B + 1)).length ≤ (natEnc θ.natAbs).length + 1 :=
    le_trans (natEnc_length_succ_le _) (by omega)
  have hMLL : (natEnc (natEnc (θ.natAbs / 2 ^ B + 1)).length).length ≤ (natEnc θ.natAbs).length + 1 :=
    le_trans (natEnc_length_le_self _) hML
  have hSL : (natEnc ((natEnc (θ.natAbs / 2 ^ B + 1)).length + 1)).length ≤ (natEnc θ.natAbs).length + 2 :=
    le_trans (natEnc_length_succ_le _) (by omega)
  have hInL : (pairBitEnc intBitEnc natEnc (θ, B)).length ≤ 10 * N + 10 := by
    simp only [pairBitEnc_length, intBitEnc_length]; omega
  dsimp only [tmScS, TM2Spec.weaken]
  have hF : (TM2Spec.fst intBitEnc natEnc).timeOf (θ, B) ≤ 50 * N + 50 ∧
      (TM2Spec.fst intBitEnc natEnc).spaceOf (θ, B) ≤ 30 * N + 30 := by
    rw [tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf]; simp only [intBitEnc_length]; omega
  have hSn : (TM2Spec.snd intBitEnc natEnc).timeOf (θ, B) ≤ 50 * N + 50 ∧
      (TM2Spec.snd intBitEnc natEnc).spaceOf (θ, B) ≤ 30 * N + 30 := by
    rw [tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf]; simp only [intBitEnc_length]; omega
  have hAbs := comp_ts_big (c₂ := 50) (s₂ := 50) (cT := 3000) (cS := 1500) _ tmIntNatAbs (θ, B) hF
    ⟨le_trans (tmIntNatAbs_cost θ).1 (by omega), le_trans (tmIntNatAbs_cost θ).2 (by omega)⟩
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hP := pair_ts_big (cT := 10 ^ 4) (cS := 3000) _ _ (θ, B) hAbs hSn
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hPsq : (TM2Spec.pair _ _).timeOf (θ, B) ≤ 10 ^ 4 * N ^ 2 + 10 ^ 4 ∧
      (TM2Spec.pair _ _).spaceOf (θ, B) ≤ 3000 * N + 3000 :=
    ⟨le_trans hP.1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hNsq) _), hP.2⟩
  have hSR := tmNatShiftR_cost (θ.natAbs, B)
  have hSRprod : ((natEnc θ.natAbs).length + 1) * ((natEnc θ.natAbs).length + (natEnc B).length + 1) ≤ N ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  have hSR2 : tmNatShiftR.timeOf (θ.natAbs, B) ≤ 80000 * N ^ 2 + 80000 ∧
      tmNatShiftR.spaceOf (θ.natAbs, B) ≤ 1000 * N + 1000 :=
    ⟨le_trans hSR.1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hSRprod) _),
     le_trans hSR.2 (by dsimp only; omega)⟩
  have hDiv := comp_ts_big (c₂ := 80000) (s₂ := 1000) (cT := 2 * 10 ^ 5) (cS := 6000) _ tmNatShiftR (θ, B) hPsq hSR2
    (lin_le_2000 hNsq (by omega) (by dsimp only; simp only [pairBitEnc_length]; omega) (by dsimp only; omega)).1
    (lin_le_2000 hNsq (by omega) (by dsimp only; simp only [pairBitEnc_length]; omega) (by dsimp only; omega)).2.1
    (by norm_num) (by norm_num)
  have hM := comp_ts_big (c₂ := 500) (s₂ := 200) (cT := 5 * 10 ^ 5) (cS := 8000) _ (tmAddConst 1) (θ, B) hDiv
    ⟨le_trans (tmAddConst_cost 1 _).1 (le_trans (by dsimp only; omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hNsq) _)),
     le_trans (tmAddConst_cost 1 _).2 (by dsimp only; omega)⟩
    (lin_le_2000 hNsq (by omega) (by dsimp only; omega) (by dsimp only; omega)).1
    (lin_le_2000 hNsq (by omega) (by dsimp only; omega) (by dsimp only; omega)).2.1 (by norm_num) (by norm_num)
  have hBLen := comp_ts_big (c₂ := 50) (s₂ := 50) (cT := 12 * 10 ^ 5) (cS := 10 ^ 4) _ tmNatBitLen (θ, B) hM
    ⟨le_trans (tmNatBitLen_timeOf_le _) (le_trans (by dsimp only; omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hNsq) _)),
     le_trans (tmNatBitLen_spaceOf_le _) (by dsimp only; omega)⟩
    (lin_le_2000 hNsq (by omega) (by dsimp only; omega) (by dsimp only; omega)).1
    (lin_le_2000 hNsq (by omega) (by dsimp only; omega) (by dsimp only; omega)).2.1 (by norm_num) (by norm_num)
  exact comp_ts_big (c₂ := 500) (s₂ := 200) (cT := 3 * 10 ^ 6) (cS := 2 * 10 ^ 4) _ (tmAddConst 1) (θ, B) hBLen
    ⟨le_trans (tmAddConst_cost 1 _).1 (le_trans (by dsimp only; omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hNsq) _)),
     le_trans (tmAddConst_cost 1 _).2 (by dsimp only; omega)⟩
    (lin_le_2000 hNsq (by omega) (by dsimp only; omega) (by dsimp only; omega)).1
    (lin_le_2000 hNsq (by omega) (by dsimp only; omega) (by dsimp only; omega)).2.1 (by norm_num) (by norm_num)

attribute [irreducible] tmScS

private noncomputable def tmScG :
    TM2Spec (pairBitEnc intBitEnc natEnc) natEnc (fun p : ℤ × ℕ => sG p.1 p.2) :=
  let m2S := TM2Spec.comp tmScS tmNatShiftL1
  let m4S := TM2Spec.comp m2S tmNatShiftL1
  let m4SB := TM2Spec.comp (TM2Spec.pair m4S (TM2Spec.snd intBitEnc natEnc)) tmNatAdd
  let m := TM2Spec.comp m4SB (tmAddConst 24)
  m.weaken (fun p => by dsimp only; rw [sG_eq]; omega) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmScG_cost (p : ℤ × ℕ) :
    let N := p.2 + (natEnc p.1.natAbs).length + 1
    tmScG.timeOf p ≤ 2 * 10 ^ 8 * N ^ 2 + 2 * 10 ^ 8 ∧
    tmScG.spaceOf p ≤ 10 ^ 5 * N + 10 ^ 5 := by
  rcases p with ⟨θ, B⟩
  set N := B + (natEnc θ.natAbs).length + 1
  have hN1 : 1 ≤ N := by omega
  have hNsq : N ≤ N ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left N hN1
  have hpl := sParams_lens θ B
  have hBL : (natEnc B).length ≤ N := le_trans (natEnc_length_le_self _) (by omega)
  have h24L : (natEnc 24).length ≤ 5 := by decide
  have h2SL : (natEnc (2 * sS θ B)).length ≤ N + 6 :=
    le_trans (natEnc_length_two_mul_le _) (by omega)
  have h4SL : (natEnc (2 * (2 * sS θ B))).length ≤ N + 8 :=
    le_trans (natEnc_length_two_mul_le _) (by omega)
  have h4SBL : (natEnc (2 * (2 * sS θ B) + B)).length ≤ N + 9 :=
    le_trans (natEnc_length_add_le _ _) (by omega)
  have hGL : (natEnc (2 * (2 * sS θ B) + B + 24)).length ≤ N + 10 :=
    le_trans (natEnc_length_add_le _ _) (by omega)
  have hInL : (pairBitEnc intBitEnc natEnc (θ, B)).length ≤ 10 * N + 10 := by
    simp only [pairBitEnc_length, intBitEnc_length]; omega
  dsimp only [tmScG, TM2Spec.weaken]
  have hS : tmScS.timeOf (θ, B) ≤ 3 * 10 ^ 6 * N ^ 2 + 3 * 10 ^ 6 ∧
      tmScS.spaceOf (θ, B) ≤ 2 * 10 ^ 4 * N + 2 * 10 ^ 4 := tmScS_cost (θ, B)
  have h2S := comp_ts_big (c₂ := 500) (s₂ := 200) (cT := 7 * 10 ^ 6) (cS := 25 * 10 ^ 3) tmScS tmNatShiftL1 (θ, B) hS
    ⟨le_trans (tmNatShiftL1_timeOf_le _) (le_trans (by dsimp only; omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hNsq) _)),
     le_trans (tmNatShiftL1_spaceOf_le _) (by dsimp only; omega)⟩
    (lin_le_2000 hNsq (by omega) (by dsimp only; omega) (by dsimp only; omega)).1
    (lin_le_2000 hNsq (by omega) (by dsimp only; omega) (by dsimp only; omega)).2.1 (by norm_num) (by norm_num)
  have h4S := comp_ts_big (c₂ := 500) (s₂ := 200) (cT := 15 * 10 ^ 6) (cS := 30 * 10 ^ 3) _ tmNatShiftL1 (θ, B) h2S
    ⟨le_trans (tmNatShiftL1_timeOf_le _) (le_trans (by dsimp only; omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hNsq) _)),
     le_trans (tmNatShiftL1_spaceOf_le _) (by dsimp only; omega)⟩
    (lin_le_2000 hNsq (by omega) (by dsimp only; omega) (by dsimp only; omega)).1
    (lin_le_2000 hNsq (by omega) (by dsimp only; omega) (by dsimp only; omega)).2.1 (by norm_num) (by norm_num)
  have hB : (TM2Spec.snd intBitEnc natEnc).timeOf (θ, B) ≤ 50 * N ^ 2 + 50 ∧
      (TM2Spec.snd intBitEnc natEnc).spaceOf (θ, B) ≤ 30 * N + 30 := by
    rw [tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf]; simp only [intBitEnc_length]
    exact ⟨le_trans (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left 50 hNsq) _), by omega⟩
  have h4SBp := pair_ts_big (cT := 31 * 10 ^ 6) (cS := 35 * 10 ^ 3) _ _ (θ, B) h4S hB
    (lin_le_2000 hNsq (by omega) (by dsimp only; omega) (by dsimp only; omega)).2.2.1
    (lin_le_2000 hNsq (by omega) (by dsimp only; omega) (by dsimp only; omega)).2.2.2 (by norm_num) (by norm_num)
  have h4SB := comp_ts_big (c₂ := 500) (s₂ := 200) (cT := 7 * 10 ^ 7) (cS := 4 * 10 ^ 4) _ tmNatAdd (θ, B) h4SBp
    ⟨le_trans (tmNatAdd_timeOf_le _) (le_trans (by dsimp only; omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hNsq) _)),
     le_trans (tmNatAdd_spaceOf_le _) (by dsimp only; omega)⟩
    (lin_le_2000 hNsq (by omega) (by dsimp only; simp only [pairBitEnc_length]; omega) (by dsimp only; omega)).1
    (lin_le_2000 hNsq (by omega) (by dsimp only; simp only [pairBitEnc_length]; omega) (by dsimp only; omega)).2.1
    (by norm_num) (by norm_num)
  exact comp_ts_big (c₂ := 5000) (s₂ := 2000) (cT := 2 * 10 ^ 8) (cS := 10 ^ 5) _ (tmAddConst 24) (θ, B) h4SB
    ⟨le_trans (tmAddConst_cost 24 _).1 (le_trans (by dsimp only; omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hNsq) _)),
     le_trans (tmAddConst_cost 24 _).2 (by dsimp only; omega)⟩
    (lin_le_2000 hNsq (by omega) (by dsimp only; omega) (by dsimp only; omega)).1
    (lin_le_2000 hNsq (by omega) (by dsimp only; omega) (by dsimp only; omega)).2.1 (by norm_num) (by norm_num)

attribute [irreducible] tmScG

noncomputable def tmScParams :
    TM2Spec (pairBitEnc intBitEnc natEnc) nat4Enc
      (fun p : ℤ × ℕ => ((sS p.1 p.2, sG p.1 p.2), (sB' p.1 p.2, sK p.1 p.2))) :=
  let mB' := TM2Spec.comp (TM2Spec.pair (TM2Spec.snd intBitEnc natEnc) tmScG) tmNatAdd
  let mK := TM2Spec.comp mB' (tmAddConst 8)
  let m := TM2Spec.pair (TM2Spec.pair tmScS tmScG) (TM2Spec.pair mB' mK)
  m.weaken (fun p => by dsimp only; rw [sB'_eq, sK_eq, sB'_eq]) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma tmScParams_cost (p : ℤ × ℕ) :
    let N := p.2 + (natEnc p.1.natAbs).length + 1
    tmScParams.timeOf p ≤ 2 * 10 ^ 10 * N ^ 2 + 2 * 10 ^ 10 ∧
    tmScParams.spaceOf p ≤ 8 * 10 ^ 5 * N + 8 * 10 ^ 5 := by
  rcases p with ⟨θ, B⟩
  set N := B + (natEnc θ.natAbs).length + 1
  have hN1 : 1 ≤ N := by omega
  have hNsq : N ≤ N ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left N hN1
  have hpl := sParams_lens θ B
  have hBL : (natEnc B).length ≤ N := le_trans (natEnc_length_le_self _) (by omega)
  have h8L : (natEnc 8).length ≤ 4 := by decide
  have hB'L : (natEnc (B + sG θ B)).length ≤ N + 8 := by rw [← sB'_eq]; exact hpl.2.2.1
  have hKL : (natEnc (B + sG θ B + 8)).length ≤ N + 8 := by rw [← sB'_eq, ← sK_eq]; exact hpl.2.2.2.1
  have hInL : (pairBitEnc intBitEnc natEnc (θ, B)).length ≤ 10 * N + 10 := by
    simp only [pairBitEnc_length, intBitEnc_length]; omega
  dsimp only [tmScParams, TM2Spec.weaken]
  have hS : tmScS.timeOf (θ, B) ≤ 3 * 10 ^ 6 * N ^ 2 + 3 * 10 ^ 6 ∧
      tmScS.spaceOf (θ, B) ≤ 2 * 10 ^ 4 * N + 2 * 10 ^ 4 := tmScS_cost (θ, B)
  have hG : tmScG.timeOf (θ, B) ≤ 2 * 10 ^ 8 * N ^ 2 + 2 * 10 ^ 8 ∧
      tmScG.spaceOf (θ, B) ≤ 10 ^ 5 * N + 10 ^ 5 := tmScG_cost (θ, B)
  have hB : (TM2Spec.snd intBitEnc natEnc).timeOf (θ, B) ≤ 50 * N ^ 2 + 50 ∧
      (TM2Spec.snd intBitEnc natEnc).spaceOf (θ, B) ≤ 30 * N + 30 := by
    rw [tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf]; simp only [intBitEnc_length]
    exact ⟨le_trans (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left 50 hNsq) _), by omega⟩
  have hBG := pair_ts_big (cT := 5 * 10 ^ 8) (cS := 11 * 10 ^ 4) _ tmScG (θ, B) hB hG
    (lin_le_2000 hNsq (by omega) (by dsimp only; omega) (by dsimp only; omega)).2.2.1
    (lin_le_2000 hNsq (by omega) (by dsimp only; omega) (by dsimp only; omega)).2.2.2 (by norm_num) (by norm_num)
  have hB' := comp_ts_big (c₂ := 500) (s₂ := 200) (cT := 11 * 10 ^ 8) (cS := 12 * 10 ^ 4) _ tmNatAdd (θ, B) hBG
    ⟨le_trans (tmNatAdd_timeOf_le (B, sG θ B)) (le_trans (by dsimp only; omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hNsq) _)),
     le_trans (tmNatAdd_spaceOf_le (B, sG θ B)) (by dsimp only; omega)⟩
    (lin_le_2000 hNsq (by omega) (by dsimp only; simp only [pairBitEnc_length]; omega) (by dsimp only; omega)).1
    (lin_le_2000 hNsq (by omega) (by dsimp only; simp only [pairBitEnc_length]; omega) (by dsimp only; omega)).2.1
    (by norm_num) (by norm_num)
  have hK := comp_ts_big (c₂ := 10 ^ 4) (s₂ := 3000) (cT := 23 * 10 ^ 8) (cS := 15 * 10 ^ 4) _ (tmAddConst 8) (θ, B) hB'
    ⟨le_trans (tmAddConst_cost 8 _).1 (le_trans (by dsimp only; omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hNsq) _)),
     le_trans (tmAddConst_cost 8 _).2 (by dsimp only; omega)⟩
    (lin_le_2000 hNsq (by omega) (by dsimp only; omega) (by dsimp only; omega)).1
    (lin_le_2000 hNsq (by omega) (by dsimp only; omega) (by dsimp only; omega)).2.1 (by norm_num) (by norm_num)
  have hSG := pair_ts_big (cT := 5 * 10 ^ 8) (cS := 15 * 10 ^ 4) tmScS tmScG (θ, B) hS hG
    (lin_le_2000 hNsq (by omega) (by dsimp only; omega) (by dsimp only; omega)).2.2.1
    (lin_le_2000 hNsq (by omega) (by dsimp only; omega) (by dsimp only; omega)).2.2.2 (by norm_num) (by norm_num)
  have hB'K := pair_ts_big (cT := 7 * 10 ^ 9) (cS := 3 * 10 ^ 5) _ _ (θ, B) hB' hK
    (lin_le_2000 hNsq (by omega) (by dsimp only; omega) (by dsimp only; omega)).2.2.1
    (lin_le_2000 hNsq (by omega) (by dsimp only; omega) (by dsimp only; omega)).2.2.2 (by norm_num) (by norm_num)
  have hLL := lin_le_2000 hNsq
    (a := (pairBitEnc intBitEnc natEnc (θ, B)).length)
    (b := (nat2Enc (sS θ B, sG θ B)).length)
    (c := (nat2Enc (B + sG θ B, B + sG θ B + 8)).length)
    (by omega) (by simp only [nat2Enc, pairBitEnc_length]; omega) (by simp only [nat2Enc, pairBitEnc_length]; omega)
  exact pair_ts_big (cT := 2 * 10 ^ 10) (cS := 8 * 10 ^ 5) _ _ (θ, B) hSG hB'K hLL.2.2.1 hLL.2.2.2
    (by norm_num) (by norm_num)

attribute [irreducible] tmScParams

/-! ## Section 3: `tmScY` & `tmScTayIn` -/

noncomputable def tmScY :
    TM2Spec (pairBitEnc intBitEnc natEnc) intBitEnc (fun p : ℤ × ℕ => sY p.1 p.2) :=
  let mS := TM2Spec.comp tmScParams tmP4_1
  let mG := TM2Spec.comp tmScParams tmP4_2
  let mGS := TM2Spec.comp (TM2Spec.pair mG mS) tmNatSub
  let m := TM2Spec.comp (TM2Spec.pair (TM2Spec.fst intBitEnc natEnc) mGS) tmIntShiftL
  m.weaken (fun p => by dsimp only; rw [sY_eq]) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma tmScY_cost (p : ℤ × ℕ) :
    let N := p.2 + (natEnc p.1.natAbs).length + 1
    tmScY.timeOf p ≤ 2 * 10 ^ 12 * N ^ 2 + 2 * 10 ^ 12 ∧
    tmScY.spaceOf p ≤ 3 * 10 ^ 6 * N + 3 * 10 ^ 6 := by
  rcases p with ⟨θ, B⟩
  set N := B + (natEnc θ.natAbs).length + 1
  have hN1 : 1 ≤ N := by omega
  have hNsq : N ≤ N ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left N hN1
  have hpb := sParams_bounds θ B
  have hpl := sParams_lens θ B
  have hGSL : (natEnc (sG θ B - sS θ B)).length ≤ N + 8 := le_trans (natEnc_length_sub_le _ _) hpl.2.1
  have hYL : (natEnc (θ * ((2 ^ (sG θ B - sS θ B) : ℕ) : ℤ)).natAbs).length ≤ 34 * N := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact le_trans (natEnc_length_mul_two_pow_le θ.natAbs (sG θ B - sS θ B)) (by omega)
  have hBL : (natEnc B).length ≤ N := le_trans (natEnc_length_le_self _) (by omega)
  have hInL : (pairBitEnc intBitEnc natEnc (θ, B)).length ≤ 10 * N + 10 := by
    simp only [pairBitEnc_length, intBitEnc_length]; omega
  dsimp only [tmScY, TM2Spec.weaken]
  have hPar : tmScParams.timeOf (θ, B) ≤ 2 * 10 ^ 10 * N ^ 2 + 2 * 10 ^ 10 ∧
      tmScParams.spaceOf (θ, B) ≤ 8 * 10 ^ 5 * N + 8 * 10 ^ 5 := tmScParams_cost (θ, B)
  have hp4 := tmP4_cost ((sS θ B, sG θ B), (sB' θ B, sK θ B)); dsimp only at hp4
  have hS := comp_ts_big (c₂ := 5000) (s₂ := 2000) (cT := 5 * 10 ^ 10) (cS := 9 * 10 ^ 5) tmScParams tmP4_1 (θ, B) hPar
    ⟨le_trans hp4.1.1 (le_trans (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hNsq) _)),
     le_trans hp4.1.2 (by omega)⟩
    (lin_le_2000 hNsq (by omega) (le_trans hpl.2.2.2.2 (by omega)) (by dsimp only; omega)).1
    (lin_le_2000 hNsq (by omega) (le_trans hpl.2.2.2.2 (by omega)) (by dsimp only; omega)).2.1 (by norm_num) (by norm_num)
  have hG := comp_ts_big (c₂ := 5000) (s₂ := 2000) (cT := 5 * 10 ^ 10) (cS := 9 * 10 ^ 5) tmScParams tmP4_2 (θ, B) hPar
    ⟨le_trans hp4.2.1.1 (le_trans (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hNsq) _)),
     le_trans hp4.2.1.2 (by omega)⟩
    (lin_le_2000 hNsq (by omega) (le_trans hpl.2.2.2.2 (by omega)) (by dsimp only; omega)).1
    (lin_le_2000 hNsq (by omega) (le_trans hpl.2.2.2.2 (by omega)) (by dsimp only; omega)).2.1 (by norm_num) (by norm_num)
  have hGSp := pair_ts_big (cT := 21 * 10 ^ 10) (cS := 19 * 10 ^ 5) _ _ (θ, B) hG hS
    (lin_le_2000 hNsq (by omega) (by dsimp only; omega) (by dsimp only; omega)).2.2.1
    (lin_le_2000 hNsq (by omega) (by dsimp only; omega) (by dsimp only; omega)).2.2.2 (by norm_num) (by norm_num)
  have hGS := comp_ts_big (c₂ := 500) (s₂ := 200) (cT := 43 * 10 ^ 10) (cS := 2 * 10 ^ 6) _ tmNatSub (θ, B) hGSp
    ⟨le_trans (tmNatSub_timeOf_le (sG θ B, sS θ B)) (le_trans (by dsimp only; omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hNsq) _)),
     le_trans (tmNatSub_spaceOf_le (sG θ B, sS θ B)) (by dsimp only; omega)⟩
    (lin_le_2000 hNsq (by omega) (by dsimp only; simp only [pairBitEnc_length]; omega) (by dsimp only; omega)).1
    (lin_le_2000 hNsq (by omega) (by dsimp only; simp only [pairBitEnc_length]; omega) (by dsimp only; omega)).2.1
    (by norm_num) (by norm_num)
  have hX : (TM2Spec.fst intBitEnc natEnc).timeOf (θ, B) ≤ 50 * N ^ 2 + 50 ∧
      (TM2Spec.fst intBitEnc natEnc).spaceOf (θ, B) ≤ 50 * N + 50 :=
    ⟨by rw [tm2Spec_fst_timeOf]; simp only [intBitEnc_length]; exact le_trans (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hNsq) _),
     by rw [tm2Spec_fst_spaceOf]; simp only [intBitEnc_length]; omega⟩
  have hXGS := pair_ts_big (cT := 9 * 10 ^ 11) (cS := 21 * 10 ^ 5) _ _ (θ, B) hX hGS
    (lin_le_2000 hNsq (by omega) (by dsimp only; rw [intBitEnc_length]; omega) (by dsimp only; omega)).2.2.1
    (lin_le_2000 hNsq (by omega) (by dsimp only; rw [intBitEnc_length]; omega) (by dsimp only; omega)).2.2.2 (by norm_num) (by norm_num)
  have hSh := tmIntShiftL_cost (θ, sG θ B - sS θ B); dsimp only at hSh
  have hShProd : (sG θ B - sS θ B + 1) * ((natEnc θ.natAbs).length + (sG θ B - sS θ B) + 1) ≤ 1600 * N ^ 2 := by
    have h1 : sG θ B - sS θ B + 1 ≤ 40 * N := by omega
    have h2 : (natEnc θ.natAbs).length + (sG θ B - sS θ B) + 1 ≤ 40 * N := by omega
    have h3 : (40 * N) * (40 * N) = 1600 * N ^ 2 := (fun n : ℕ => by ring) N
    rw [← h3]; exact Nat.mul_le_mul h1 h2
  have hSh2 : tmIntShiftL.timeOf (θ, sG θ B - sS θ B) ≤ 2 * 10 ^ 9 * N ^ 2 + 2 * 10 ^ 9 ∧
      tmIntShiftL.spaceOf (θ, sG θ B - sS θ B) ≤ 10 ^ 5 * N + 10 ^ 5 :=
    ⟨le_trans hSh.1 (Nat.add_le_add (le_trans (Nat.mul_le_mul_left _ hShProd)
      (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right (N ^ 2) (by norm_num))) (by norm_num)),
     le_trans hSh.2 (by omega)⟩
  have hLL := lin_le_2000 hNsq
    (a := (pairBitEnc intBitEnc natEnc (θ, B)).length)
    (b := (pairBitEnc intBitEnc natEnc (θ, sG θ B - sS θ B)).length)
    (c := (intBitEnc (θ * ((2 ^ (sG θ B - sS θ B) : ℕ) : ℤ))).length)
    (by omega)
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
    (by rw [intBitEnc_length]; omega)
  exact comp_ts_big (c₂ := 2 * 10 ^ 9) (s₂ := 10 ^ 5) (cT := 2 * 10 ^ 12) (cS := 3 * 10 ^ 6)
    _ tmIntShiftL (θ, B) hXGS hSh2 hLL.1 hLL.2.1 (by norm_num) (by norm_num)

attribute [irreducible] tmScY

noncomputable def tmScTayIn :
    TM2Spec (pairBitEnc intBitEnc natEnc) scTayEnc
      (fun p : ℤ × ℕ => ((sY p.1 p.2, sB' p.1 p.2), ((0, 0), (((2 ^ sB' p.1 p.2 : ℕ) : ℤ), (0, sK p.1 p.2))))) :=
  let mB' := TM2Spec.comp tmScParams tmP4_3
  let mK := TM2Spec.comp tmScParams tmP4_4
  let mPow := TM2Spec.comp (TM2Spec.comp mB' tmTwoPow) tmNatToInt
  let mZCS := TM2Spec.const (pairBitEnc intBitEnc natEnc) int2Enc (0, 0)
  let mZN := TM2Spec.const (pairBitEnc intBitEnc natEnc) natEnc 0
  TM2Spec.pair (TM2Spec.pair tmScY mB') (TM2Spec.pair mZCS (TM2Spec.pair mPow (TM2Spec.pair mZN mK)))

lemma tmScTayIn_cost (p : ℤ × ℕ) :
    let N := p.2 + (natEnc p.1.natAbs).length + 1
    tmScTayIn.timeOf p ≤ 2 * 10 ^ 13 * N ^ 2 + 2 * 10 ^ 13 ∧
    tmScTayIn.spaceOf p ≤ 10 ^ 7 * N + 10 ^ 7 := by
  rcases p with ⟨θ, B⟩
  set N := B + (natEnc θ.natAbs).length + 1
  have hN1 : 1 ≤ N := by omega
  have hNsq : N ≤ N ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left N hN1
  have hpb := sParams_bounds θ B
  have hpl := sParams_lens θ B
  have hBL : (natEnc B).length ≤ N := le_trans (natEnc_length_le_self _) (by omega)
  have h0L : (natEnc 0).length = 0 := natEnc_length_zero
  have hInL : (pairBitEnc intBitEnc natEnc (θ, B)).length ≤ 10 * N + 10 := by
    simp only [pairBitEnc_length, intBitEnc_length]; omega
  have hYL : (natEnc (sY θ B).natAbs).length ≤ 34 * N := by
    rw [sY_eq, Int.natAbs_mul, Int.natAbs_natCast]
    exact le_trans (natEnc_length_mul_two_pow_le θ.natAbs (sG θ B - sS θ B)) (by omega)
  have hPowL : (natEnc (2 ^ sB' θ B)).length ≤ 34 * N + 1 :=
    le_trans (natEnc_length_two_pow_le _) (by omega)
  have hLL1 : 6 * (pairBitEnc intBitEnc natEnc (θ, B)).length +
      4 * (pairBitEnc intBitEnc natEnc (sY θ B, sB' θ B)).length +
      4 * (pairBitEnc int2Enc (pairBitEnc intBitEnc nat2Enc) ((0, 0), (((2 ^ sB' θ B : ℕ) : ℤ), (0, sK θ B)))).length + 22 ≤
      2000 * N ^ 2 + 2000 := by
    have h0 : 6 * (pairBitEnc intBitEnc natEnc (θ, B)).length +
        4 * (pairBitEnc intBitEnc natEnc (sY θ B, sB' θ B)).length +
        4 * (pairBitEnc int2Enc (pairBitEnc intBitEnc nat2Enc) ((0, 0), (((2 ^ sB' θ B : ℕ) : ℤ), (0, sK θ B)))).length + 22 ≤
        2000 * N + 2000 := by
      simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length, Int.natAbs_zero, Int.natAbs_natCast, h0L]; omega
    exact le_trans h0 (Nat.add_le_add_right (Nat.mul_le_mul_left 2000 hNsq) _)
  have hLL2 : 3 * (pairBitEnc intBitEnc natEnc (θ, B)).length +
      3 * (pairBitEnc intBitEnc natEnc (sY θ B, sB' θ B)).length +
      2 * (pairBitEnc int2Enc (pairBitEnc intBitEnc nat2Enc) ((0, 0), (((2 ^ sB' θ B : ℕ) : ℤ), (0, sK θ B)))).length + 3 ≤
      1000 * N + 1000 := by
    simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length, Int.natAbs_zero, Int.natAbs_natCast, h0L]; omega
  dsimp only [tmScTayIn]
  have hPar : tmScParams.timeOf (θ, B) ≤ 2 * 10 ^ 10 * N ^ 2 + 2 * 10 ^ 10 ∧
      tmScParams.spaceOf (θ, B) ≤ 8 * 10 ^ 5 * N + 8 * 10 ^ 5 := tmScParams_cost (θ, B)
  have hp4 := tmP4_cost ((sS θ B, sG θ B), (sB' θ B, sK θ B)); dsimp only at hp4
  have hB' := comp_ts_big (c₂ := 5000) (s₂ := 2000) (cT := 5 * 10 ^ 10) (cS := 9 * 10 ^ 5) tmScParams tmP4_3 (θ, B) hPar
    ⟨le_trans hp4.2.2.1.1 (le_trans (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hNsq) _)),
     le_trans hp4.2.2.1.2 (by omega)⟩
    (lin_le_2000 hNsq (by omega) (le_trans hpl.2.2.2.2 (by omega)) (by dsimp only; omega)).1
    (lin_le_2000 hNsq (by omega) (le_trans hpl.2.2.2.2 (by omega)) (by dsimp only; omega)).2.1 (by norm_num) (by norm_num)
  have hK := comp_ts_big (c₂ := 5000) (s₂ := 2000) (cT := 5 * 10 ^ 10) (cS := 9 * 10 ^ 5) tmScParams tmP4_4 (θ, B) hPar
    ⟨le_trans hp4.2.2.2.1 (le_trans (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hNsq) _)),
     le_trans hp4.2.2.2.2 (by omega)⟩
    (lin_le_2000 hNsq (by omega) (le_trans hpl.2.2.2.2 (by omega)) (by dsimp only; omega)).1
    (lin_le_2000 hNsq (by omega) (le_trans hpl.2.2.2.2 (by omega)) (by dsimp only; omega)).2.1 (by norm_num) (by norm_num)
  have hY : tmScY.timeOf (θ, B) ≤ 2 * 10 ^ 12 * N ^ 2 + 2 * 10 ^ 12 ∧
      tmScY.spaceOf (θ, B) ≤ 3 * 10 ^ 6 * N + 3 * 10 ^ 6 := tmScY_cost (θ, B)
  have hYB' := pair_ts_big (cT := 5 * 10 ^ 12) (cS := 4 * 10 ^ 6) tmScY _ (θ, B) hY hB'
    (lin_le_2000 hNsq (by omega) (by dsimp only; rw [intBitEnc_length]; omega) (by dsimp only; omega)).2.2.1
    (lin_le_2000 hNsq (by omega) (by dsimp only; rw [intBitEnc_length]; omega) (by dsimp only; omega)).2.2.2 (by norm_num) (by norm_num)
  have hTP := tmTwoPow_cost (sB' θ B)
  have hTP2 : tmTwoPow.timeOf (sB' θ B) ≤ 2 * 10 ^ 9 * N ^ 2 + 2 * 10 ^ 9 ∧
      tmTwoPow.spaceOf (sB' θ B) ≤ 2 * 10 ^ 5 * N + 2 * 10 ^ 5 := by
    have hsq : (sB' θ B + 1) ^ 2 ≤ 1225 * N ^ 2 := by
      have h1 : sB' θ B + 1 ≤ 35 * N := by omega
      have := Nat.pow_le_pow_left h1 2; rwa [mul_pow] at this
    exact ⟨le_trans hTP.1 (Nat.add_le_add (le_trans (Nat.mul_le_mul_left _ hsq)
      (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right (N ^ 2) (by norm_num))) (by norm_num)),
     le_trans hTP.2 (by omega)⟩
  have hPowN := comp_ts_big (c₂ := 2 * 10 ^ 9) (s₂ := 2 * 10 ^ 5) (cT := 2 * 10 ^ 11) (cS := 12 * 10 ^ 5) _ tmTwoPow (θ, B) hB' hTP2
    (lin_le_2000 hNsq (by omega) (by dsimp only; omega) (by dsimp only; omega)).1
    (lin_le_2000 hNsq (by omega) (by dsimp only; omega) (by dsimp only; omega)).2.1 (by norm_num) (by norm_num)
  have hPow := comp_ts_big (c₂ := 2000) (s₂ := 1000) (cT := 5 * 10 ^ 11) (cS := 13 * 10 ^ 5) _ tmNatToInt (θ, B) hPowN
    ⟨le_trans (tmNatToInt_cost (2 ^ sB' θ B)).1 (le_trans (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hNsq) _)),
     le_trans (tmNatToInt_cost (2 ^ sB' θ B)).2 (by omega)⟩
    (lin_le_2000 hNsq (by omega) (by dsimp only; omega) (by dsimp only; rw [intBitEnc_length, Int.natAbs_natCast]; omega)).1
    (lin_le_2000 hNsq (by omega) (by dsimp only; omega) (by dsimp only; rw [intBitEnc_length, Int.natAbs_natCast]; omega)).2.1
    (by norm_num) (by norm_num)
  have hZCS : (TM2Spec.const (pairBitEnc intBitEnc natEnc) int2Enc (0, 0)).timeOf (θ, B) ≤ 100 * N ^ 2 + 100 ∧
      (TM2Spec.const (pairBitEnc intBitEnc natEnc) int2Enc (0, 0)).spaceOf (θ, B) ≤ 100 * N + 100 := by
    rw [tm2Spec_const_timeOf, tm2Spec_const_spaceOf]
    simp only [int2Enc, pairBitEnc_length, intBitEnc_length, Int.natAbs_zero, h0L]
    exact ⟨le_trans (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left 100 hNsq) _), by omega⟩
  have hZN : (TM2Spec.const (pairBitEnc intBitEnc natEnc) natEnc 0).timeOf (θ, B) ≤ 100 * N ^ 2 + 100 ∧
      (TM2Spec.const (pairBitEnc intBitEnc natEnc) natEnc 0).spaceOf (θ, B) ≤ 100 * N + 100 := by
    rw [tm2Spec_const_timeOf, tm2Spec_const_spaceOf]
    simp only [pairBitEnc_length, intBitEnc_length, h0L]
    exact ⟨le_trans (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left 100 hNsq) _), by omega⟩
  have hKR := pair_ts_big (cT := 2 * 10 ^ 11) (cS := 10 ^ 6) _ _ (θ, B) hZN hK
    (lin_le_2000 hNsq (by omega) (by rw [h0L]; omega) (by dsimp only; omega)).2.2.1
    (lin_le_2000 hNsq (by omega) (by rw [h0L]; omega) (by dsimp only; omega)).2.2.2 (by norm_num) (by norm_num)
  have hTKR := pair_ts_big (cT := 15 * 10 ^ 11) (cS := 25 * 10 ^ 5) _ _ (θ, B) hPow hKR
    (lin_le_2000 hNsq (by omega) (by dsimp only; rw [intBitEnc_length, Int.natAbs_natCast]; omega)
      (by dsimp only; simp only [pairBitEnc_length, h0L]; omega)).2.2.1
    (lin_le_2000 hNsq (by omega) (by dsimp only; rw [intBitEnc_length, Int.natAbs_natCast]; omega)
      (by dsimp only; simp only [pairBitEnc_length, h0L]; omega)).2.2.2 (by norm_num) (by norm_num)
  have hR := pair_ts_big (cT := 31 * 10 ^ 11) (cS := 3 * 10 ^ 6) _ _ (θ, B) hZCS hTKR
    (lin_le_2000 hNsq (by omega)
      (by simp only [int2Enc, pairBitEnc_length, intBitEnc_length, Int.natAbs_zero, h0L]; omega)
      (by dsimp only; simp only [pairBitEnc_length, intBitEnc_length, Int.natAbs_natCast, h0L]; omega)).2.2.1
    (lin_le_2000 hNsq (by omega)
      (by simp only [int2Enc, pairBitEnc_length, intBitEnc_length, Int.natAbs_zero, h0L]; omega)
      (by dsimp only; simp only [pairBitEnc_length, intBitEnc_length, Int.natAbs_natCast, h0L]; omega)).2.2.2
    (by norm_num) (by norm_num)
  exact pair_ts_big (cT := 2 * 10 ^ 13) (cS := 10 ^ 7) _ _ (θ, B) hYB' hR hLL1 hLL2 (by norm_num) (by norm_num)

attribute [irreducible] tmScTayIn

end PrimeDirichletTM2.TM2.ArithSubroutines.Transcendentals
