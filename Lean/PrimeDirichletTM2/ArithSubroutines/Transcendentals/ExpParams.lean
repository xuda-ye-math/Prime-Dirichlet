import PrimeDirichletTM2.ArithSubroutines.Transcendentals.ExpTaylorLoop

/-!
# Parameter & Input-Preparation Machines for `expFixed` (`Transcendentals.ExpParams`)

Provides `[irreducible]` parameter wrappers (`eM`, `eS`, `eG`, `eB'`, `eK`, `eY`, `eU0`, `eUs`)
and `[irreducible]` `FinTM2` sub-machines `tmExpParams`, `tmExpY`, `tmExpTayIn` with
quadratic time and linear space bounds in `N = B + expM x B + (natEnc x.natAbs).length + 1`.
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines

namespace PrimeDirichletTM2.TM2.ArithSubroutines.Transcendentals

set_option Elab.async false

/-! ## Section 1: Irreducible Parameter Wrappers & Bounds -/

def eM (x : ℤ) (B : ℕ) : ℕ := expM x B
def eS (x : ℤ) (B : ℕ) : ℕ := expS x B
def eG (x : ℤ) (B : ℕ) : ℕ := expG x B
def eB' (x : ℤ) (B : ℕ) : ℕ := expB' x B
def eK (x : ℤ) (B : ℕ) : ℕ := expK x B

lemma eM_eq (x : ℤ) (B : ℕ) : eM x B = x.natAbs / 2 ^ B + 1 := rfl
lemma eS_eq (x : ℤ) (B : ℕ) : eS x B = (natEnc (eM x B)).length + 1 := rfl
lemma eG_eq (x : ℤ) (B : ℕ) : eG x B = 7 * eM x B + 3 * eS x B + B + 24 := rfl
lemma eB'_eq (x : ℤ) (B : ℕ) : eB' x B = B + eG x B := rfl
lemma eK_eq (x : ℤ) (B : ℕ) : eK x B = eB' x B + 8 := rfl

lemma eM_spec (x : ℤ) (B : ℕ) : eM x B = expM x B := rfl
lemma eS_spec (x : ℤ) (B : ℕ) : eS x B = expS x B := rfl
lemma eG_spec (x : ℤ) (B : ℕ) : eG x B = expG x B := rfl
lemma eB'_spec (x : ℤ) (B : ℕ) : eB' x B = expB' x B := rfl
lemma eK_spec (x : ℤ) (B : ℕ) : eK x B = expK x B := rfl

attribute [irreducible] eM eS eG eB' eK

def eY (x : ℤ) (B : ℕ) : ℤ := x * ((2 ^ (eG x B - eS x B) : ℕ) : ℤ)
def eU0 (x : ℤ) (B : ℕ) : ℤ := expTaylorLoop (eY x B) (eB' x B) (eK x B) 0 ((2 ^ eB' x B : ℕ) : ℤ) 0
def eUs (x : ℤ) (B : ℕ) : ℤ := expSqLoop (eB' x B) (eS x B) (eU0 x B)

lemma eY_eq (x : ℤ) (B : ℕ) : eY x B = x * ((2 ^ (eG x B - eS x B) : ℕ) : ℤ) := rfl
lemma eU0_eq (x : ℤ) (B : ℕ) :
    eU0 x B = expTaylorLoop (eY x B) (eB' x B) (eK x B) 0 ((2 ^ eB' x B : ℕ) : ℤ) 0 := rfl
lemma eUs_eq (x : ℤ) (B : ℕ) : eUs x B = expSqLoop (eB' x B) (eS x B) (eU0 x B) := rfl

attribute [irreducible] eY eU0 eUs

lemma eParams_bounds (x : ℤ) (B : ℕ) :
    let N := B + expM x B + (natEnc x.natAbs).length + 1
    eM x B ≤ N ∧ eS x B ≤ 2 * N ∧ eG x B ≤ 38 * N ∧ eB' x B ≤ 39 * N ∧ eK x B ≤ 47 * N := by
  intro N
  have hM : eM x B = expM x B := eM_spec x B
  have hS : eS x B = (natEnc (eM x B)).length + 1 := eS_eq x B
  have hG : eG x B = 7 * eM x B + 3 * eS x B + B + 24 := eG_eq x B
  have hB' : eB' x B = B + eG x B := eB'_eq x B
  have hK : eK x B = eB' x B + 8 := eK_eq x B
  have hML : (natEnc (eM x B)).length ≤ eM x B := natEnc_length_le_self _
  omega

lemma eParams_lens (x : ℤ) (B : ℕ) :
    let N := B + expM x B + (natEnc x.natAbs).length + 1
    (natEnc (eS x B)).length ≤ N + 4 ∧ (natEnc (eG x B)).length ≤ N + 8 ∧
    (natEnc (eB' x B)).length ≤ N + 8 ∧ (natEnc (eK x B)).length ≤ N + 8 ∧
    (nat4Enc ((eS x B, eG x B), (eB' x B, eK x B))).length ≤ 20 * N + 80 := by
  intro N
  have hpb := eParams_bounds x B
  have hNlen := natEnc_length_le_self N
  have h38 : (natEnc 38).length ≤ 6 := by decide
  have h39 : (natEnc 39).length ≤ 6 := by decide
  have h47 : (natEnc 47).length ≤ 6 := by decide
  have hS : (natEnc (eS x B)).length ≤ N + 4 :=
    le_trans (natEnc_length_mono hpb.2.1) (le_trans (natEnc_length_two_mul_le N) (by omega))
  have hG : (natEnc (eG x B)).length ≤ N + 8 :=
    le_trans (natEnc_length_mono hpb.2.2.1) (le_trans (natEnc_length_mul_le 38 N) (by omega))
  have hB' : (natEnc (eB' x B)).length ≤ N + 8 :=
    le_trans (natEnc_length_mono hpb.2.2.2.1) (le_trans (natEnc_length_mul_le 39 N) (by omega))
  have hK : (natEnc (eK x B)).length ≤ N + 8 :=
    le_trans (natEnc_length_mono hpb.2.2.2.2) (le_trans (natEnc_length_mul_le 47 N) (by omega))
  refine ⟨hS, hG, hB', hK, ?_⟩
  simp only [nat4Enc, nat2Enc, pairBitEnc_length]; omega

/-! ## Section 2: `tmExpMS`, `tmExpG`, `tmExpParams` -/

private noncomputable def tmExpMS :
    TM2Spec (pairBitEnc intBitEnc natEnc) nat2Enc (fun p : ℤ × ℕ => (eM p.1 p.2, eS p.1 p.2)) :=
  let mAbs := TM2Spec.comp (TM2Spec.fst intBitEnc natEnc) tmIntNatAbs
  let mDiv := TM2Spec.comp (TM2Spec.pair mAbs (TM2Spec.snd intBitEnc natEnc)) tmNatShiftR
  let mM := TM2Spec.comp mDiv (tmAddConst 1)
  let mS := TM2Spec.comp (TM2Spec.comp mM tmNatBitLen) (tmAddConst 1)
  let m := TM2Spec.pair mM mS
  m.weaken (fun p => by rw [eM_eq, eS_eq, eM_eq]) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmExpMS_cost (p : ℤ × ℕ) :
    let N := p.2 + expM p.1 p.2 + (natEnc p.1.natAbs).length + 1
    tmExpMS.timeOf p ≤ 6 * 10 ^ 6 * N ^ 2 + 6 * 10 ^ 6 ∧
    tmExpMS.spaceOf p ≤ 3 * 10 ^ 4 * N + 3 * 10 ^ 4 := by
  rcases p with ⟨x, B⟩
  set N := B + expM x B + (natEnc x.natAbs).length + 1
  have hN1 : 1 ≤ N := by omega
  have hNsq : N ≤ N ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left N hN1
  have hBL : (natEnc B).length ≤ B := natEnc_length_le_self B
  have h1L : (natEnc 1).length ≤ 1 := by decide
  have hDivL : (natEnc (x.natAbs / 2 ^ B)).length ≤ (natEnc x.natAbs).length := natEnc_length_div_le _ _
  have hML : (natEnc (x.natAbs / 2 ^ B + 1)).length ≤ (natEnc x.natAbs).length + 1 :=
    le_trans (natEnc_length_succ_le _) (by omega)
  have hMLL : (natEnc (natEnc (x.natAbs / 2 ^ B + 1)).length).length ≤ (natEnc x.natAbs).length + 1 :=
    le_trans (natEnc_length_le_self _) hML
  have hSL : (natEnc ((natEnc (x.natAbs / 2 ^ B + 1)).length + 1)).length ≤ (natEnc x.natAbs).length + 2 :=
    le_trans (natEnc_length_succ_le _) (by omega)
  dsimp only [tmExpMS, TM2Spec.weaken]
  have hF : (TM2Spec.fst intBitEnc natEnc).timeOf (x, B) ≤ 50 * N + 50 ∧
      (TM2Spec.fst intBitEnc natEnc).spaceOf (x, B) ≤ 30 * N + 30 := by
    rw [tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf]; simp only [intBitEnc_length]; omega
  have hSn : (TM2Spec.snd intBitEnc natEnc).timeOf (x, B) ≤ 50 * N + 50 ∧
      (TM2Spec.snd intBitEnc natEnc).spaceOf (x, B) ≤ 30 * N + 30 := by
    rw [tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf]; simp only [intBitEnc_length]; omega
  have hAbs := comp_ts_big (c₂ := 50) (s₂ := 50) (cT := 3000) (cS := 1500) _ tmIntNatAbs (x, B) hF
    ⟨le_trans (tmIntNatAbs_cost x).1 (by omega), le_trans (tmIntNatAbs_cost x).2 (by omega)⟩
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hP := pair_ts_big (cT := 10 ^ 4) (cS := 3000) _ _ (x, B) hAbs hSn
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hPsq : (TM2Spec.pair _ _).timeOf (x, B) ≤ 10 ^ 4 * N ^ 2 + 10 ^ 4 ∧
      (TM2Spec.pair _ _).spaceOf (x, B) ≤ 3000 * N + 3000 :=
    ⟨le_trans hP.1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hNsq) _), hP.2⟩
  have hSR := tmNatShiftR_cost (x.natAbs, B)
  have hSRprod : ((natEnc x.natAbs).length + 1) * ((natEnc x.natAbs).length + (natEnc B).length + 1) ≤ N ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  have hSR2 : tmNatShiftR.timeOf (x.natAbs, B) ≤ 80000 * N ^ 2 + 80000 ∧
      tmNatShiftR.spaceOf (x.natAbs, B) ≤ 1000 * N + 1000 :=
    ⟨le_trans hSR.1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hSRprod) _),
     le_trans hSR.2 (by dsimp only; omega)⟩
  have hDiv := comp_ts_big (c₂ := 80000) (s₂ := 1000) (cT := 2 * 10 ^ 5) (cS := 5000) _ tmNatShiftR (x, B) hPsq hSR2
    (lin_le_2000 hNsq (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
      (by simp only [pairBitEnc_length]; omega) (by dsimp only; omega)).1
    (lin_le_2000 hNsq (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
      (by simp only [pairBitEnc_length]; omega) (by dsimp only; omega)).2.1 (by norm_num) (by norm_num)
  have hM := comp_ts_big (c₂ := 500) (s₂ := 200) (cT := 5 * 10 ^ 5) (cS := 7000) _ (tmAddConst 1) (x, B) hDiv
    ⟨le_trans (tmAddConst_cost 1 (x.natAbs / 2 ^ B)).1 (le_trans (by omega)
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ hNsq) _)),
     le_trans (tmAddConst_cost 1 (x.natAbs / 2 ^ B)).2 (by omega)⟩
    (lin_le_2000 hNsq (by simp only [pairBitEnc_length, intBitEnc_length]; omega) (by dsimp only; omega) (by dsimp only; omega)).1
    (lin_le_2000 hNsq (by simp only [pairBitEnc_length, intBitEnc_length]; omega) (by dsimp only; omega) (by dsimp only; omega)).2.1
    (by norm_num) (by norm_num)
  have hBLen := comp_ts_big (c₂ := 50) (s₂ := 50) (cT := 11 * 10 ^ 5) (cS := 9000) _ tmNatBitLen (x, B) hM
    ⟨le_trans (tmNatBitLen_timeOf_le _) (le_trans (by dsimp only; omega)
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ hNsq) _)),
     le_trans (tmNatBitLen_spaceOf_le _) (by dsimp only; omega)⟩
    (lin_le_2000 hNsq (by simp only [pairBitEnc_length, intBitEnc_length]; omega) (by dsimp only; omega) (by dsimp only; omega)).1
    (lin_le_2000 hNsq (by simp only [pairBitEnc_length, intBitEnc_length]; omega) (by dsimp only; omega) (by dsimp only; omega)).2.1
    (by norm_num) (by norm_num)
  have hS := comp_ts_big (c₂ := 500) (s₂ := 200) (cT := 23 * 10 ^ 5) (cS := 11000) _ (tmAddConst 1) (x, B) hBLen
    ⟨le_trans (tmAddConst_cost 1 _).1 (le_trans (by dsimp only; omega)
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ hNsq) _)),
     le_trans (tmAddConst_cost 1 _).2 (by dsimp only; omega)⟩
    (lin_le_2000 hNsq (by simp only [pairBitEnc_length, intBitEnc_length]; omega) (by dsimp only; omega) (by dsimp only; omega)).1
    (lin_le_2000 hNsq (by simp only [pairBitEnc_length, intBitEnc_length]; omega) (by dsimp only; omega) (by dsimp only; omega)).2.1
    (by norm_num) (by norm_num)
  have hLL := lin_le_2000 hNsq
    (a := (pairBitEnc intBitEnc natEnc (x, B)).length)
    (b := (natEnc (x.natAbs / 2 ^ B + 1)).length)
    (c := (natEnc ((natEnc (x.natAbs / 2 ^ B + 1)).length + 1)).length)
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega) (by omega) (by omega)
  exact pair_ts_big (cT := 6 * 10 ^ 6) (cS := 3 * 10 ^ 4) _ _ (x, B) hM hS hLL.2.2.1 hLL.2.2.2
    (by norm_num) (by norm_num)

attribute [irreducible] tmExpMS

private noncomputable def tmExpG :
    TM2Spec nat3Enc natEnc (fun q : ℕ × (ℕ × ℕ) => 7 * q.1 + 3 * q.2.1 + q.2.2 + 24) :=
  let m7M := TM2Spec.comp tmP3_1 (tmNatMulConst 7)
  let m3S := TM2Spec.comp tmP3_2 (tmNatMulConst 3)
  let m1 := TM2Spec.comp (TM2Spec.pair m7M m3S) tmNatAdd
  let m2 := TM2Spec.comp (TM2Spec.pair m1 tmP3_3) tmNatAdd
  let m := TM2Spec.comp m2 (tmAddConst 24)
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmExpG_cost (q : ℕ × (ℕ × ℕ)) :
    let L := (natEnc q.1).length + (natEnc q.2.1).length + (natEnc q.2.2).length + 1
    tmExpG.timeOf q ≤ 3 * 10 ^ 10 * L ^ 2 + 3 * 10 ^ 10 ∧
    tmExpG.spaceOf q ≤ 3 * 10 ^ 5 * L + 3 * 10 ^ 5 := by
  rcases q with ⟨M, ⟨s, B⟩⟩
  set L := (natEnc M).length + (natEnc s).length + (natEnc B).length + 1
  have hL1 : 1 ≤ L := by omega
  have hLsq : L ≤ L ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left L hL1
  have h7L : (natEnc 7).length ≤ 3 := by decide
  have h3L : (natEnc 3).length ≤ 2 := by decide
  have h24L : (natEnc 24).length ≤ 5 := by decide
  have h7ML : (natEnc (7 * M)).length ≤ L + 3 := le_trans (natEnc_length_mul_le 7 M) (by omega)
  have h3sL : (natEnc (3 * s)).length ≤ L + 2 := le_trans (natEnc_length_mul_le 3 s) (by omega)
  have h1L : (natEnc (7 * M + 3 * s)).length ≤ L + 4 := le_trans (natEnc_length_add_le _ _) (by omega)
  have h2L : (natEnc (7 * M + 3 * s + B)).length ≤ L + 5 := le_trans (natEnc_length_add_le _ _) (by omega)
  have h3L' : (natEnc (7 * M + 3 * s + B + 24)).length ≤ L + 10 := le_trans (natEnc_length_add_le _ _) (by omega)
  have hqL : (nat3Enc (M, (s, B))).length ≤ 10 * L + 10 := by
    simp only [nat3Enc, pairBitEnc_length]; omega
  dsimp only [tmExpG, TM2Spec.weaken]
  have hp3 := tmP3_cost (M, (s, B))
  have hp1 : tmP3_1.timeOf (M, (s, B)) ≤ 100 * L ^ 2 + 100 ∧ tmP3_1.spaceOf (M, (s, B)) ≤ 100 * L + 100 :=
    ⟨le_trans hp3.1.1 (le_trans (by dsimp only; omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hLsq) _)),
     le_trans hp3.1.2 (by dsimp only; omega)⟩
  have hp2 : tmP3_2.timeOf (M, (s, B)) ≤ 100 * L ^ 2 + 100 ∧ tmP3_2.spaceOf (M, (s, B)) ≤ 100 * L + 100 :=
    ⟨le_trans hp3.2.1.1 (le_trans (by dsimp only; omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hLsq) _)),
     le_trans hp3.2.1.2 (by dsimp only; omega)⟩
  have hp3' : tmP3_3.timeOf (M, (s, B)) ≤ 100 * L ^ 2 + 100 ∧ tmP3_3.spaceOf (M, (s, B)) ≤ 100 * L + 100 :=
    ⟨le_trans hp3.2.2.1 (le_trans (by dsimp only; omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hLsq) _)),
     le_trans hp3.2.2.2 (by dsimp only; omega)⟩
  have h7M := comp_ts_big (c₂ := 10 ^ 8) (s₂ := 8 * 10 ^ 4) (cT := 3 * 10 ^ 8) (cS := 9 * 10 ^ 4)
    tmP3_1 (tmNatMulConst 7) (M, (s, B)) hp1
    ⟨le_trans (tmNatMulConst_cost 7 M).1 (by
        have ha : (natEnc M).length + (natEnc 7).length + 1 ≤ 4 * L := by omega
        have hsq : ((natEnc M).length + (natEnc 7).length + 1) ^ 2 ≤ 16 * L ^ 2 := by
          have := Nat.pow_le_pow_left ha 2; rwa [mul_pow] at this
        exact Nat.add_le_add (le_trans (Nat.mul_le_mul_left _ hsq)
          (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right (L ^ 2) (by norm_num))) (by norm_num)),
     le_trans (tmNatMulConst_cost 7 M).2 (scale_lin_le (by omega : (natEnc M).length + (natEnc 7).length + 1 ≤ 4 * L) (by norm_num) (by norm_num))⟩
    (lin_le_2000 hLsq (le_trans hqL (by omega)) (by dsimp only; omega) (by dsimp only; omega)).1
    (lin_le_2000 hLsq (le_trans hqL (by omega)) (by dsimp only; omega) (by dsimp only; omega)).2.1 (by norm_num) (by norm_num)
  have h3S := comp_ts_big (c₂ := 10 ^ 8) (s₂ := 8 * 10 ^ 4) (cT := 3 * 10 ^ 8) (cS := 9 * 10 ^ 4)
    tmP3_2 (tmNatMulConst 3) (M, (s, B)) hp2
    ⟨le_trans (tmNatMulConst_cost 3 s).1 (by
        have ha : (natEnc s).length + (natEnc 3).length + 1 ≤ 4 * L := by omega
        have hsq : ((natEnc s).length + (natEnc 3).length + 1) ^ 2 ≤ 16 * L ^ 2 := by
          have := Nat.pow_le_pow_left ha 2; rwa [mul_pow] at this
        exact Nat.add_le_add (le_trans (Nat.mul_le_mul_left _ hsq)
          (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right (L ^ 2) (by norm_num))) (by norm_num)),
     le_trans (tmNatMulConst_cost 3 s).2 (scale_lin_le (by omega : (natEnc s).length + (natEnc 3).length + 1 ≤ 4 * L) (by norm_num) (by norm_num))⟩
    (lin_le_2000 hLsq (le_trans hqL (by omega)) (by dsimp only; omega) (by dsimp only; omega)).1
    (lin_le_2000 hLsq (le_trans hqL (by omega)) (by dsimp only; omega) (by dsimp only; omega)).2.1 (by norm_num) (by norm_num)
  have hP1 := pair_ts_big (cT := 13 * 10 ^ 8) (cS := 19 * 10 ^ 4) _ _ (M, (s, B)) h7M h3S
    (lin_le_2000 hLsq (le_trans hqL (by omega)) (by dsimp only; omega) (by dsimp only; omega)).2.2.1
    (lin_le_2000 hLsq (le_trans hqL (by omega)) (by dsimp only; omega) (by dsimp only; omega)).2.2.2 (by norm_num) (by norm_num)
  have hA1 := comp_ts_big (c₂ := 500) (s₂ := 200) (cT := 27 * 10 ^ 8) (cS := 20 * 10 ^ 4) _ tmNatAdd (M, (s, B)) hP1
    ⟨le_trans (tmNatAdd_timeOf_le (7 * M, 3 * s)) (le_trans (by dsimp only; omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hLsq) _)),
     le_trans (tmNatAdd_spaceOf_le (7 * M, 3 * s)) (by dsimp only; omega)⟩
    (lin_le_2000 hLsq (le_trans hqL (by omega)) (by dsimp only; simp only [pairBitEnc_length]; omega) (by dsimp only; omega)).1
    (lin_le_2000 hLsq (le_trans hqL (by omega)) (by dsimp only; simp only [pairBitEnc_length]; omega) (by dsimp only; omega)).2.1 (by norm_num) (by norm_num)
  have hP2 := pair_ts_big (cT := 55 * 10 ^ 8) (cS := 22 * 10 ^ 4) _ _ (M, (s, B)) hA1 hp3'
    (lin_le_2000 hLsq (le_trans hqL (by omega)) (by dsimp only; omega) (by dsimp only; omega)).2.2.1
    (lin_le_2000 hLsq (le_trans hqL (by omega)) (by dsimp only; omega) (by dsimp only; omega)).2.2.2 (by norm_num) (by norm_num)
  have hA2 := comp_ts_big (c₂ := 500) (s₂ := 200) (cT := 12 * 10 ^ 9) (cS := 24 * 10 ^ 4) _ tmNatAdd (M, (s, B)) hP2
    ⟨le_trans (tmNatAdd_timeOf_le (7 * M + 3 * s, B)) (le_trans (by dsimp only; omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hLsq) _)),
     le_trans (tmNatAdd_spaceOf_le (7 * M + 3 * s, B)) (by dsimp only; omega)⟩
    (lin_le_2000 hLsq (le_trans hqL (by omega)) (by dsimp only; simp only [pairBitEnc_length]; omega) (by dsimp only; omega)).1
    (lin_le_2000 hLsq (le_trans hqL (by omega)) (by dsimp only; simp only [pairBitEnc_length]; omega) (by dsimp only; omega)).2.1 (by norm_num) (by norm_num)
  exact comp_ts_big (c₂ := 2000) (s₂ := 500) (cT := 3 * 10 ^ 10) (cS := 3 * 10 ^ 5) _ (tmAddConst 24) (M, (s, B)) hA2
    ⟨le_trans (tmAddConst_cost 24 _).1 (le_trans (by dsimp only; omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hLsq) _)),
     le_trans (tmAddConst_cost 24 _).2 (by dsimp only; omega)⟩
    (lin_le_2000 hLsq (le_trans hqL (by omega)) (by dsimp only; omega) (by dsimp only; omega)).1
    (lin_le_2000 hLsq (le_trans hqL (by omega)) (by dsimp only; omega) (by dsimp only; omega)).2.1 (by norm_num) (by norm_num)

attribute [irreducible] tmExpG

private noncomputable def tmExpGOut :
    TM2Spec (pairBitEnc intBitEnc natEnc) natEnc (fun p : ℤ × ℕ => eG p.1 p.2) :=
  let mM := TM2Spec.comp tmExpMS (TM2Spec.fst natEnc natEnc)
  let mS := TM2Spec.comp tmExpMS (TM2Spec.snd natEnc natEnc)
  let mB := TM2Spec.snd intBitEnc natEnc
  let m := TM2Spec.comp (TM2Spec.pair mM (TM2Spec.pair mS mB)) tmExpG
  m.weaken (fun p => by dsimp only; rw [eG_eq]) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmExpGOut_cost (p : ℤ × ℕ) :
    let N := p.2 + expM p.1 p.2 + (natEnc p.1.natAbs).length + 1
    tmExpGOut.timeOf p ≤ 5 * 10 ^ 12 * N ^ 2 + 5 * 10 ^ 12 ∧
    tmExpGOut.spaceOf p ≤ 3 * 10 ^ 6 * N + 3 * 10 ^ 6 := by
  rcases p with ⟨x, B⟩
  set N := B + expM x B + (natEnc x.natAbs).length + 1
  have hN1 : 1 ≤ N := by omega
  have hNsq : N ≤ N ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left N hN1
  have hpb := eParams_bounds x B
  have hpl := eParams_lens x B
  have hML : (natEnc (eM x B)).length ≤ N := le_trans (natEnc_length_le_self _) hpb.1
  have hSL : (natEnc (eS x B)).length ≤ N + 4 := hpl.1
  have hBL : (natEnc B).length ≤ N := le_trans (natEnc_length_le_self _) (by omega)
  have hGL : (natEnc (7 * eM x B + 3 * eS x B + B + 24)).length ≤ N + 8 := by rw [← eG_eq]; exact hpl.2.1
  have hpL : (pairBitEnc intBitEnc natEnc (x, B)).length ≤ 10 * N + 10 := by
    simp only [pairBitEnc_length, intBitEnc_length]; omega
  dsimp only [tmExpGOut, TM2Spec.weaken]
  have hMS : tmExpMS.timeOf (x, B) ≤ 6 * 10 ^ 6 * N ^ 2 + 6 * 10 ^ 6 ∧
      tmExpMS.spaceOf (x, B) ≤ 3 * 10 ^ 4 * N + 3 * 10 ^ 4 := tmExpMS_cost (x, B)
  have hM := comp_ts_big (c₂ := 50) (s₂ := 50) (cT := 15 * 10 ^ 6) (cS := 4 * 10 ^ 4) _ _ (x, B) hMS
    ⟨by rw [tm2Spec_fst_timeOf]; exact le_trans (by dsimp only; omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hNsq) _),
     by rw [tm2Spec_fst_spaceOf]; dsimp only; omega⟩
    (lin_le_2000 hNsq (by omega) (by dsimp only; simp only [pairBitEnc_length]; omega) (by dsimp only; omega)).1
    (lin_le_2000 hNsq (by omega) (by dsimp only; simp only [pairBitEnc_length]; omega) (by dsimp only; omega)).2.1 (by norm_num) (by norm_num)
  have hS := comp_ts_big (c₂ := 50) (s₂ := 50) (cT := 15 * 10 ^ 6) (cS := 4 * 10 ^ 4) _ _ (x, B) hMS
    ⟨by rw [tm2Spec_snd_timeOf]; exact le_trans (by dsimp only; omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hNsq) _),
     by rw [tm2Spec_snd_spaceOf]; dsimp only; omega⟩
    (lin_le_2000 hNsq (by omega) (by dsimp only; simp only [pairBitEnc_length]; omega) (by dsimp only; omega)).1
    (lin_le_2000 hNsq (by omega) (by dsimp only; simp only [pairBitEnc_length]; omega) (by dsimp only; omega)).2.1 (by norm_num) (by norm_num)
  have hB : (TM2Spec.snd intBitEnc natEnc).timeOf (x, B) ≤ 50 * N ^ 2 + 50 ∧
      (TM2Spec.snd intBitEnc natEnc).spaceOf (x, B) ≤ 50 * N + 50 :=
    ⟨by rw [tm2Spec_snd_timeOf]; simp only [intBitEnc_length]; exact le_trans (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hNsq) _),
     by rw [tm2Spec_snd_spaceOf]; simp only [intBitEnc_length]; omega⟩
  have hSB := pair_ts_big (cT := 4 * 10 ^ 7) (cS := 5 * 10 ^ 4) _ _ (x, B) hS hB
    (lin_le_2000 hNsq (by omega) (by dsimp only; omega) (by dsimp only; omega)).2.2.1
    (lin_le_2000 hNsq (by omega) (by dsimp only; omega) (by dsimp only; omega)).2.2.2 (by norm_num) (by norm_num)
  have hMSB := pair_ts_big (cT := 12 * 10 ^ 7) (cS := 10 ^ 5) _ _ (x, B) hM hSB
    (lin_le_2000 hNsq (by omega) (by dsimp only; omega) (by dsimp only; simp only [pairBitEnc_length]; omega)).2.2.1
    (lin_le_2000 hNsq (by omega) (by dsimp only; omega) (by dsimp only; simp only [pairBitEnc_length]; omega)).2.2.2 (by norm_num) (by norm_num)
  have hGArg : (natEnc (eM x B)).length + (natEnc (eS x B)).length + (natEnc B).length + 1 ≤ 8 * N := by omega
  have hG0 := tmExpG_cost (eM x B, (eS x B, B)); dsimp only at hG0
  have hG2 : tmExpG.timeOf (eM x B, (eS x B, B)) ≤ 2 * 10 ^ 12 * N ^ 2 + 2 * 10 ^ 12 ∧
      tmExpG.spaceOf (eM x B, (eS x B, B)) ≤ 24 * 10 ^ 5 * N + 24 * 10 ^ 5 := by
    constructor
    · refine le_trans hG0.1 ?_
      have hsq : ((natEnc (eM x B)).length + (natEnc (eS x B)).length + (natEnc B).length + 1) ^ 2 ≤ 64 * N ^ 2 := by
        have := Nat.pow_le_pow_left hGArg 2; rwa [mul_pow] at this
      exact Nat.add_le_add (le_trans (Nat.mul_le_mul_left _ hsq)
        (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right (N ^ 2) (by norm_num))) (by norm_num)
    · exact le_trans hG0.2 (scale_lin_le hGArg (by norm_num) (by norm_num))
  exact comp_ts_big (c₂ := 2 * 10 ^ 12) (s₂ := 24 * 10 ^ 5) (cT := 5 * 10 ^ 12) (cS := 3 * 10 ^ 6)
    _ tmExpG (x, B) hMSB hG2
    (lin_le_2000 hNsq (by omega) (by dsimp only; simp only [nat3Enc, pairBitEnc_length]; omega) (by dsimp only; omega)).1
    (lin_le_2000 hNsq (by omega) (by dsimp only; simp only [nat3Enc, pairBitEnc_length]; omega) (by dsimp only; omega)).2.1 (by norm_num) (by norm_num)

attribute [irreducible] tmExpGOut

noncomputable def tmExpParams :
    TM2Spec (pairBitEnc intBitEnc natEnc) nat4Enc
      (fun p : ℤ × ℕ => ((eS p.1 p.2, eG p.1 p.2), (eB' p.1 p.2, eK p.1 p.2))) :=
  let mS := TM2Spec.comp tmExpMS (TM2Spec.snd natEnc natEnc)
  let mB := TM2Spec.snd intBitEnc natEnc
  let mB' := TM2Spec.comp (TM2Spec.pair mB tmExpGOut) tmNatAdd
  let mK := TM2Spec.comp mB' (tmAddConst 8)
  let m := TM2Spec.pair (TM2Spec.pair mS tmExpGOut) (TM2Spec.pair mB' mK)
  m.weaken (fun p => by dsimp only; simp only [eK_eq, eB'_eq]) m.timeOf m.spaceOf
    (fun _ => le_rfl) (fun _ => le_rfl)

lemma tmExpParams_cost (p : ℤ × ℕ) :
    let N := p.2 + expM p.1 p.2 + (natEnc p.1.natAbs).length + 1
    tmExpParams.timeOf p ≤ 4 * 10 ^ 14 * N ^ 2 + 4 * 10 ^ 14 ∧
    tmExpParams.spaceOf p ≤ 2 * 10 ^ 7 * N + 2 * 10 ^ 7 := by
  rcases p with ⟨x, B⟩
  set N := B + expM x B + (natEnc x.natAbs).length + 1
  have hN1 : 1 ≤ N := by omega
  have hNsq : N ≤ N ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left N hN1
  have hpb := eParams_bounds x B
  have hpl := eParams_lens x B
  have hML : (natEnc (eM x B)).length ≤ N := le_trans (natEnc_length_le_self _) hpb.1
  have hSL : (natEnc (eS x B)).length ≤ N + 4 := hpl.1
  have hBL : (natEnc B).length ≤ N := le_trans (natEnc_length_le_self _) (by omega)
  have hGL : (natEnc (eG x B)).length ≤ N + 8 := hpl.2.1
  have hB'L : (natEnc (B + eG x B)).length ≤ N + 8 := by rw [← eB'_eq]; exact hpl.2.2.1
  have hKL : (natEnc (B + eG x B + 8)).length ≤ N + 8 := by rw [← eB'_eq, ← eK_eq]; exact hpl.2.2.2.1
  have h8L : (natEnc 8).length ≤ 4 := by decide
  have hpL : (pairBitEnc intBitEnc natEnc (x, B)).length ≤ 10 * N + 10 := by
    simp only [pairBitEnc_length, intBitEnc_length]; omega
  dsimp only [tmExpParams, TM2Spec.weaken]
  have hMS : tmExpMS.timeOf (x, B) ≤ 6 * 10 ^ 6 * N ^ 2 + 6 * 10 ^ 6 ∧
      tmExpMS.spaceOf (x, B) ≤ 3 * 10 ^ 4 * N + 3 * 10 ^ 4 := tmExpMS_cost (x, B)
  have hS := comp_ts_big (c₂ := 50) (s₂ := 50) (cT := 15 * 10 ^ 6) (cS := 4 * 10 ^ 4) _ _ (x, B) hMS
    ⟨by rw [tm2Spec_snd_timeOf]; exact le_trans (by dsimp only; omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hNsq) _),
     by rw [tm2Spec_snd_spaceOf]; dsimp only; omega⟩
    (lin_le_2000 hNsq (by omega) (by dsimp only; simp only [pairBitEnc_length]; omega) (by dsimp only; omega)).1
    (lin_le_2000 hNsq (by omega) (by dsimp only; simp only [pairBitEnc_length]; omega) (by dsimp only; omega)).2.1 (by norm_num) (by norm_num)
  have hB : (TM2Spec.snd intBitEnc natEnc).timeOf (x, B) ≤ 50 * N ^ 2 + 50 ∧
      (TM2Spec.snd intBitEnc natEnc).spaceOf (x, B) ≤ 50 * N + 50 :=
    ⟨by rw [tm2Spec_snd_timeOf]; simp only [intBitEnc_length]; exact le_trans (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hNsq) _),
     by rw [tm2Spec_snd_spaceOf]; simp only [intBitEnc_length]; omega⟩
  have hG : tmExpGOut.timeOf (x, B) ≤ 5 * 10 ^ 12 * N ^ 2 + 5 * 10 ^ 12 ∧
      tmExpGOut.spaceOf (x, B) ≤ 3 * 10 ^ 6 * N + 3 * 10 ^ 6 := tmExpGOut_cost (x, B)
  have hBG := pair_ts_big (cT := 11 * 10 ^ 12) (cS := 31 * 10 ^ 5) _ tmExpGOut (x, B) hB hG
    (lin_le_2000 hNsq (by omega) (by dsimp only; omega) (by dsimp only; omega)).2.2.1
    (lin_le_2000 hNsq (by omega) (by dsimp only; omega) (by dsimp only; omega)).2.2.2 (by norm_num) (by norm_num)
  have hB' := comp_ts_big (c₂ := 2000) (s₂ := 500) (cT := 23 * 10 ^ 12) (cS := 32 * 10 ^ 5) _ tmNatAdd (x, B) hBG
    ⟨le_trans (tmNatAdd_timeOf_le (B, eG x B)) (le_trans (by dsimp only; omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hNsq) _)),
     le_trans (tmNatAdd_spaceOf_le (B, eG x B)) (by dsimp only; omega)⟩
    (lin_le_2000 hNsq (by omega) (by dsimp only; simp only [pairBitEnc_length]; omega) (by dsimp only; omega)).1
    (lin_le_2000 hNsq (by omega) (by dsimp only; simp only [pairBitEnc_length]; omega) (by dsimp only; omega)).2.1 (by norm_num) (by norm_num)
  have hK := comp_ts_big (c₂ := 10 ^ 4) (s₂ := 3000) (cT := 47 * 10 ^ 12) (cS := 33 * 10 ^ 5) _ (tmAddConst 8) (x, B) hB'
    ⟨le_trans (tmAddConst_cost 8 _).1 (le_trans (by dsimp only; omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hNsq) _)),
     le_trans (tmAddConst_cost 8 _).2 (by dsimp only; omega)⟩
    (lin_le_2000 hNsq (by omega) (by dsimp only; omega) (by dsimp only; omega)).1
    (lin_le_2000 hNsq (by omega) (by dsimp only; omega) (by dsimp only; omega)).2.1 (by norm_num) (by norm_num)
  have hSG := pair_ts_big (cT := 11 * 10 ^ 12) (cS := 32 * 10 ^ 5) _ tmExpGOut (x, B) hS hG
    (lin_le_2000 hNsq (by omega) (by dsimp only; omega) (by dsimp only; omega)).2.2.1
    (lin_le_2000 hNsq (by omega) (by dsimp only; omega) (by dsimp only; omega)).2.2.2 (by norm_num) (by norm_num)
  have hB'K := pair_ts_big (cT := 15 * 10 ^ 13) (cS := 7 * 10 ^ 6) _ _ (x, B) hB' hK
    (lin_le_2000 hNsq (by omega) (by dsimp only; omega) (by dsimp only; omega)).2.2.1
    (lin_le_2000 hNsq (by omega) (by dsimp only; omega) (by dsimp only; omega)).2.2.2 (by norm_num) (by norm_num)
  have hLL := lin_le_2000 hNsq
    (a := (pairBitEnc intBitEnc natEnc (x, B)).length)
    (b := (nat2Enc (eS x B, eG x B)).length)
    (c := (nat2Enc (B + eG x B, B + eG x B + 8)).length)
    (by omega) (by simp only [nat2Enc, pairBitEnc_length]; omega) (by simp only [nat2Enc, pairBitEnc_length]; omega)
  exact pair_ts_big (cT := 4 * 10 ^ 14) (cS := 2 * 10 ^ 7) _ _ (x, B) hSG hB'K hLL.2.2.1 hLL.2.2.2
    (by norm_num) (by norm_num)

attribute [irreducible] tmExpParams

/-! ## Section 3: `tmExpY` & `tmExpTayIn` -/

noncomputable def tmExpY :
    TM2Spec (pairBitEnc intBitEnc natEnc) intBitEnc (fun p : ℤ × ℕ => eY p.1 p.2) :=
  let mS := TM2Spec.comp tmExpParams tmP4_1
  let mG := TM2Spec.comp tmExpParams tmP4_2
  let mGS := TM2Spec.comp (TM2Spec.pair mG mS) tmNatSub
  let m := TM2Spec.comp (TM2Spec.pair (TM2Spec.fst intBitEnc natEnc) mGS) tmIntShiftL
  m.weaken (fun p => by dsimp only; rw [eY_eq]) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma tmExpY_cost (p : ℤ × ℕ) :
    let N := p.2 + expM p.1 p.2 + (natEnc p.1.natAbs).length + 1
    tmExpY.timeOf p ≤ 4 * 10 ^ 16 * N ^ 2 + 4 * 10 ^ 16 ∧
    tmExpY.spaceOf p ≤ 6 * 10 ^ 7 * N + 6 * 10 ^ 7 := by
  rcases p with ⟨x, B⟩
  set N := B + expM x B + (natEnc x.natAbs).length + 1
  have hN1 : 1 ≤ N := by omega
  have hNsq : N ≤ N ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left N hN1
  have hpb := eParams_bounds x B
  have hpl := eParams_lens x B
  have hGSL : (natEnc (eG x B - eS x B)).length ≤ N + 8 := le_trans (natEnc_length_sub_le _ _) hpl.2.1
  have hYL : (natEnc (x * ((2 ^ (eG x B - eS x B) : ℕ) : ℤ)).natAbs).length ≤ 39 * N := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact le_trans (natEnc_length_mul_two_pow_le x.natAbs (eG x B - eS x B)) (by omega)
  have hBL : (natEnc B).length ≤ N := le_trans (natEnc_length_le_self _) (by omega)
  have hpL : (pairBitEnc intBitEnc natEnc (x, B)).length ≤ 10 * N + 10 := by
    simp only [pairBitEnc_length, intBitEnc_length]; omega
  dsimp only [tmExpY, TM2Spec.weaken]
  have hPar : tmExpParams.timeOf (x, B) ≤ 4 * 10 ^ 14 * N ^ 2 + 4 * 10 ^ 14 ∧
      tmExpParams.spaceOf (x, B) ≤ 2 * 10 ^ 7 * N + 2 * 10 ^ 7 := tmExpParams_cost (x, B)
  have hp4 := tmP4_cost ((eS x B, eG x B), (eB' x B, eK x B)); dsimp only at hp4
  have hS := comp_ts_big (c₂ := 5000) (s₂ := 2000) (cT := 9 * 10 ^ 14) (cS := 21 * 10 ^ 6) tmExpParams tmP4_1 (x, B) hPar
    ⟨le_trans hp4.1.1 (le_trans (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hNsq) _)),
     le_trans hp4.1.2 (by omega)⟩
    (lin_le_2000 hNsq (by omega) (le_trans hpl.2.2.2.2 (by omega)) (by dsimp only; omega)).1
    (lin_le_2000 hNsq (by omega) (le_trans hpl.2.2.2.2 (by omega)) (by dsimp only; omega)).2.1 (by norm_num) (by norm_num)
  have hG := comp_ts_big (c₂ := 5000) (s₂ := 2000) (cT := 9 * 10 ^ 14) (cS := 21 * 10 ^ 6) tmExpParams tmP4_2 (x, B) hPar
    ⟨le_trans hp4.2.1.1 (le_trans (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hNsq) _)),
     le_trans hp4.2.1.2 (by omega)⟩
    (lin_le_2000 hNsq (by omega) (le_trans hpl.2.2.2.2 (by omega)) (by dsimp only; omega)).1
    (lin_le_2000 hNsq (by omega) (le_trans hpl.2.2.2.2 (by omega)) (by dsimp only; omega)).2.1 (by norm_num) (by norm_num)
  have hGSp := pair_ts_big (cT := 37 * 10 ^ 14) (cS := 43 * 10 ^ 6) _ _ (x, B) hG hS
    (lin_le_2000 hNsq (by omega) (by dsimp only; omega) (by dsimp only; omega)).2.2.1
    (lin_le_2000 hNsq (by omega) (by dsimp only; omega) (by dsimp only; omega)).2.2.2 (by norm_num) (by norm_num)
  have hGS := comp_ts_big (c₂ := 500) (s₂ := 200) (cT := 75 * 10 ^ 14) (cS := 44 * 10 ^ 6) _ tmNatSub (x, B) hGSp
    ⟨le_trans (tmNatSub_timeOf_le (eG x B, eS x B)) (le_trans (by dsimp only; omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hNsq) _)),
     le_trans (tmNatSub_spaceOf_le (eG x B, eS x B)) (by dsimp only; omega)⟩
    (lin_le_2000 hNsq (by omega) (by dsimp only; simp only [pairBitEnc_length]; omega) (by dsimp only; omega)).1
    (lin_le_2000 hNsq (by omega) (by dsimp only; simp only [pairBitEnc_length]; omega) (by dsimp only; omega)).2.1 (by norm_num) (by norm_num)
  have hX : (TM2Spec.fst intBitEnc natEnc).timeOf (x, B) ≤ 50 * N ^ 2 + 50 ∧
      (TM2Spec.fst intBitEnc natEnc).spaceOf (x, B) ≤ 50 * N + 50 :=
    ⟨by rw [tm2Spec_fst_timeOf]; simp only [intBitEnc_length]; exact le_trans (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hNsq) _),
     by rw [tm2Spec_fst_spaceOf]; simp only [intBitEnc_length]; omega⟩
  have hXGS := pair_ts_big (cT := 16 * 10 ^ 15) (cS := 45 * 10 ^ 6) _ _ (x, B) hX hGS
    (lin_le_2000 hNsq (by omega) (by dsimp only; rw [intBitEnc_length]; omega) (by dsimp only; omega)).2.2.1
    (lin_le_2000 hNsq (by omega) (by dsimp only; rw [intBitEnc_length]; omega) (by dsimp only; omega)).2.2.2 (by norm_num) (by norm_num)
  have hSh := tmIntShiftL_cost (x, eG x B - eS x B); dsimp only at hSh
  have hShProd : (eG x B - eS x B + 1) * ((natEnc x.natAbs).length + (eG x B - eS x B) + 1) ≤ 1600 * N ^ 2 := by
    have h1 : eG x B - eS x B + 1 ≤ 40 * N := by omega
    have h2 : (natEnc x.natAbs).length + (eG x B - eS x B) + 1 ≤ 40 * N := by omega
    have h3 : (40 * N) * (40 * N) = 1600 * N ^ 2 := (fun n : ℕ => by ring) N
    rw [← h3]; exact Nat.mul_le_mul h1 h2
  have hSh2 : tmIntShiftL.timeOf (x, eG x B - eS x B) ≤ 2 * 10 ^ 9 * N ^ 2 + 2 * 10 ^ 9 ∧
      tmIntShiftL.spaceOf (x, eG x B - eS x B) ≤ 10 ^ 5 * N + 10 ^ 5 :=
    ⟨le_trans hSh.1 (Nat.add_le_add (le_trans (Nat.mul_le_mul_left _ hShProd)
      (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right (N ^ 2) (by norm_num))) (by norm_num)),
     le_trans hSh.2 (by omega)⟩
  have hLL := lin_le_2000 hNsq
    (a := (pairBitEnc intBitEnc natEnc (x, B)).length)
    (b := (pairBitEnc intBitEnc natEnc (x, eG x B - eS x B)).length)
    (c := (intBitEnc (x * ((2 ^ (eG x B - eS x B) : ℕ) : ℤ))).length)
    (by omega)
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
    (by rw [intBitEnc_length]; omega)
  exact comp_ts_big (c₂ := 2 * 10 ^ 9) (s₂ := 10 ^ 5) (cT := 4 * 10 ^ 16) (cS := 6 * 10 ^ 7)
    _ tmIntShiftL (x, B) hXGS hSh2 hLL.1 hLL.2.1 (by norm_num) (by norm_num)

attribute [irreducible] tmExpY

noncomputable def tmExpTayIn :
    TM2Spec (pairBitEnc intBitEnc natEnc) expTayEnc
      (fun p : ℤ × ℕ => ((eY p.1 p.2, eB' p.1 p.2),
        ((0, ((2 ^ (eB' p.1 p.2) : ℕ) : ℤ)), (0, eK p.1 p.2)))) :=
  let mB' := TM2Spec.comp tmExpParams tmP4_3
  let mK := TM2Spec.comp tmExpParams tmP4_4
  let mTwo := TM2Spec.comp (TM2Spec.comp mB' tmTwoPow) tmNatToInt
  let mZ := TM2Spec.const (pairBitEnc intBitEnc natEnc) intBitEnc 0
  let mZN := TM2Spec.const (pairBitEnc intBitEnc natEnc) natEnc 0
  TM2Spec.pair (TM2Spec.pair tmExpY mB') (TM2Spec.pair (TM2Spec.pair mZ mTwo) (TM2Spec.pair mZN mK))

lemma tmExpTayIn_cost (p : ℤ × ℕ) :
    let N := p.2 + expM p.1 p.2 + (natEnc p.1.natAbs).length + 1
    tmExpTayIn.timeOf p ≤ 3 * 10 ^ 17 * N ^ 2 + 3 * 10 ^ 17 ∧
    tmExpTayIn.spaceOf p ≤ 2 * 10 ^ 8 * N + 2 * 10 ^ 8 := by
  rcases p with ⟨x, B⟩
  set N := B + expM x B + (natEnc x.natAbs).length + 1
  have hN1 : 1 ≤ N := by omega
  have hNsq : N ≤ N ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left N hN1
  have hpb := eParams_bounds x B
  have hpl := eParams_lens x B
  have hBL : (natEnc B).length ≤ N := le_trans (natEnc_length_le_self _) (by omega)
  have hpL : (pairBitEnc intBitEnc natEnc (x, B)).length ≤ 10 * N + 10 := by
    simp only [pairBitEnc_length, intBitEnc_length]; omega
  have hYL : (natEnc (eY x B).natAbs).length ≤ 39 * N := by
    rw [eY_eq, Int.natAbs_mul, Int.natAbs_natCast]
    exact le_trans (natEnc_length_mul_two_pow_le x.natAbs (eG x B - eS x B)) (by omega)
  have hPowL : (natEnc (2 ^ eB' x B)).length ≤ 39 * N + 1 :=
    le_trans (natEnc_length_two_pow_le _) (by omega)
  have h0L : (natEnc 0).length = 0 := natEnc_length_zero
  dsimp only [tmExpTayIn]
  have hPar : tmExpParams.timeOf (x, B) ≤ 4 * 10 ^ 14 * N ^ 2 + 4 * 10 ^ 14 ∧
      tmExpParams.spaceOf (x, B) ≤ 2 * 10 ^ 7 * N + 2 * 10 ^ 7 := tmExpParams_cost (x, B)
  have hp4 := tmP4_cost ((eS x B, eG x B), (eB' x B, eK x B)); dsimp only at hp4
  have hB' := comp_ts_big (c₂ := 5000) (s₂ := 2000) (cT := 9 * 10 ^ 14) (cS := 21 * 10 ^ 6) tmExpParams tmP4_3 (x, B) hPar
    ⟨le_trans hp4.2.2.1.1 (le_trans (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hNsq) _)),
     le_trans hp4.2.2.1.2 (by omega)⟩
    (lin_le_2000 hNsq (by omega) (le_trans hpl.2.2.2.2 (by omega)) (by dsimp only; omega)).1
    (lin_le_2000 hNsq (by omega) (le_trans hpl.2.2.2.2 (by omega)) (by dsimp only; omega)).2.1 (by norm_num) (by norm_num)
  have hK := comp_ts_big (c₂ := 5000) (s₂ := 2000) (cT := 9 * 10 ^ 14) (cS := 21 * 10 ^ 6) tmExpParams tmP4_4 (x, B) hPar
    ⟨le_trans hp4.2.2.2.1 (le_trans (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hNsq) _)),
     le_trans hp4.2.2.2.2 (by omega)⟩
    (lin_le_2000 hNsq (by omega) (le_trans hpl.2.2.2.2 (by omega)) (by dsimp only; omega)).1
    (lin_le_2000 hNsq (by omega) (le_trans hpl.2.2.2.2 (by omega)) (by dsimp only; omega)).2.1 (by norm_num) (by norm_num)
  have hPow0 := tmTwoPow_cost (eB' x B)
  have hPow2 : tmTwoPow.timeOf (eB' x B) ≤ 2 * 10 ^ 9 * N ^ 2 + 2 * 10 ^ 9 ∧
      tmTwoPow.spaceOf (eB' x B) ≤ 2 * 10 ^ 5 * N + 2 * 10 ^ 5 := by
    have ha : eB' x B + 1 ≤ 40 * N := by omega
    constructor
    · refine le_trans hPow0.1 ?_
      have hsq : (eB' x B + 1) ^ 2 ≤ 1600 * N ^ 2 := by
        have := Nat.pow_le_pow_left ha 2; rwa [mul_pow] at this
      exact Nat.add_le_add (le_trans (Nat.mul_le_mul_left _ hsq)
        (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right (N ^ 2) (by norm_num))) (by norm_num)
    · exact le_trans hPow0.2 (scale_lin_le ha (by norm_num) (by norm_num))
  have hTwoN := comp_ts_big (c₂ := 2 * 10 ^ 9) (s₂ := 2 * 10 ^ 5) (cT := 19 * 10 ^ 14) (cS := 22 * 10 ^ 6)
    _ tmTwoPow (x, B) hB' hPow2
    (lin_le_2000 hNsq (by omega) (by dsimp only; omega) (by dsimp only; omega)).1
    (lin_le_2000 hNsq (by omega) (by dsimp only; omega) (by dsimp only; omega)).2.1 (by norm_num) (by norm_num)
  have hTwo := comp_ts_big (c₂ := 200) (s₂ := 200) (cT := 39 * 10 ^ 14) (cS := 23 * 10 ^ 6)
    _ tmNatToInt (x, B) hTwoN
    ⟨le_trans (tmNatToInt_cost (2 ^ eB' x B)).1 (le_trans (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hNsq) _)),
     le_trans (tmNatToInt_cost (2 ^ eB' x B)).2 (by omega)⟩
    (lin_le_2000 hNsq (by omega) (by dsimp only; omega) (by dsimp only; rw [intBitEnc_length, Int.natAbs_natCast]; omega)).1
    (lin_le_2000 hNsq (by omega) (by dsimp only; omega) (by dsimp only; rw [intBitEnc_length, Int.natAbs_natCast]; omega)).2.1
    (by norm_num) (by norm_num)
  have hZ : (TM2Spec.const (pairBitEnc intBitEnc natEnc) intBitEnc 0).timeOf (x, B) ≤ 50 * N ^ 2 + 50 ∧
      (TM2Spec.const (pairBitEnc intBitEnc natEnc) intBitEnc 0).spaceOf (x, B) ≤ 50 * N + 50 := by
    rw [tm2Spec_const_timeOf, tm2Spec_const_spaceOf]; simp only [intBitEnc_length, Int.natAbs_zero, h0L]
    exact ⟨le_trans (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hNsq) _), by omega⟩
  have hZN : (TM2Spec.const (pairBitEnc intBitEnc natEnc) natEnc 0).timeOf (x, B) ≤ 50 * N ^ 2 + 50 ∧
      (TM2Spec.const (pairBitEnc intBitEnc natEnc) natEnc 0).spaceOf (x, B) ≤ 50 * N + 50 := by
    rw [tm2Spec_const_timeOf, tm2Spec_const_spaceOf]; simp only [h0L]
    exact ⟨le_trans (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hNsq) _), by omega⟩
  have hY : tmExpY.timeOf (x, B) ≤ 4 * 10 ^ 16 * N ^ 2 + 4 * 10 ^ 16 ∧
      tmExpY.spaceOf (x, B) ≤ 6 * 10 ^ 7 * N + 6 * 10 ^ 7 := tmExpY_cost (x, B)
  have hYB' := pair_ts_big (cT := 9 * 10 ^ 16) (cS := 85 * 10 ^ 6) tmExpY _ (x, B) hY hB'
    (lin_le_2000 hNsq (by omega) (by dsimp only; rw [intBitEnc_length]; omega) (by dsimp only; omega)).2.2.1
    (lin_le_2000 hNsq (by omega) (by dsimp only; rw [intBitEnc_length]; omega) (by dsimp only; omega)).2.2.2
    (by norm_num) (by norm_num)
  have hAT := pair_ts_big (cT := 8 * 10 ^ 15) (cS := 24 * 10 ^ 6) _ _ (x, B) hZ hTwo
    (lin_le_2000 hNsq (by omega) (by rw [intBitEnc_length, Int.natAbs_zero, h0L]; omega)
      (by dsimp only; rw [intBitEnc_length, Int.natAbs_natCast]; omega)).2.2.1
    (lin_le_2000 hNsq (by omega) (by rw [intBitEnc_length, Int.natAbs_zero, h0L]; omega)
      (by dsimp only; rw [intBitEnc_length, Int.natAbs_natCast]; omega)).2.2.2 (by norm_num) (by norm_num)
  have hKR := pair_ts_big (cT := 2 * 10 ^ 15) (cS := 22 * 10 ^ 6) _ _ (x, B) hZN hK
    (lin_le_2000 hNsq (by omega) (by rw [h0L]; omega) (by dsimp only; omega)).2.2.1
    (lin_le_2000 hNsq (by omega) (by rw [h0L]; omega) (by dsimp only; omega)).2.2.2 (by norm_num) (by norm_num)
  have hR := pair_ts_big (cT := 21 * 10 ^ 15) (cS := 47 * 10 ^ 6) _ _ (x, B) hAT hKR
    (lin_le_2000 hNsq (by omega)
      (by dsimp only; simp only [pairBitEnc_length, intBitEnc_length, Int.natAbs_zero, Int.natAbs_natCast, h0L]; omega)
      (by dsimp only; simp only [pairBitEnc_length, h0L]; omega)).2.2.1
    (lin_le_2000 hNsq (by omega)
      (by dsimp only; simp only [pairBitEnc_length, intBitEnc_length, Int.natAbs_zero, Int.natAbs_natCast, h0L]; omega)
      (by dsimp only; simp only [pairBitEnc_length, h0L]; omega)).2.2.2 (by norm_num) (by norm_num)
  have hLL := lin_le_2000 hNsq
    (a := (pairBitEnc intBitEnc natEnc (x, B)).length)
    (b := (pairBitEnc intBitEnc natEnc (eY x B, eB' x B)).length)
    (c := (pairBitEnc int2Enc nat2Enc ((0, ((2 ^ eB' x B : ℕ) : ℤ)), (0, eK x B))).length)
    (by omega)
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length, Int.natAbs_zero, Int.natAbs_natCast, h0L]; omega)
  exact pair_ts_big (cT := 3 * 10 ^ 17) (cS := 2 * 10 ^ 8) _ _ (x, B) hYB' hR
    hLL.2.2.1 hLL.2.2.2 (by norm_num) (by norm_num)

attribute [irreducible] tmExpTayIn

end PrimeDirichletTM2.TM2.ArithSubroutines.Transcendentals
