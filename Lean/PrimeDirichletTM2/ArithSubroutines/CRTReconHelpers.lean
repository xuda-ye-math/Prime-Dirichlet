import PrimeDirichletTM2.ArithSubroutines.CombinatorCosts
import PrimeDirichletTM2.ArithSubroutines.GcdAndModInv
import PrimeDirichletTM2.ArithSubroutines.IntRootAndLcm
import PrimeDirichletTM2.ArithSubroutines.PrimeListHelpers

/-!
# CRT Step Helpers (`CRTReconHelpers`)

Internal modular `FinTM2` step helpers for signed Garner-style CRT reconstruction
(used by `CRTPrimesAndRecon.lean`), plus reusable length-sum helpers `hl_comp_t/s`,
`hl_pair_t/s`, `hl_cond_t/s` that keep `omega` decoupled from large polynomial constants.
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines

namespace PrimeDirichletTM2.TM2.ArithSubroutines

set_option Elab.async false

lemma hl_comp_t {a b c W X : ℕ} (hW : W ≤ X)
    (ha : a ≤ 15 * W + 12) (hb : b ≤ 15 * W + 12) (hc : c ≤ 15 * W + 12) :
    4 * a + 4 * b + 4 * c + 18 ≤ 200 * X + 200 := by omega
lemma hl_comp_s {a b c W : ℕ}
    (ha : a ≤ 15 * W + 12) (hb : b ≤ 15 * W + 12) (hc : c ≤ 15 * W + 12) :
    2 * a + b + 2 * c + 1 ≤ 100 * W + 100 := by omega
lemma hl_pair_t {a b c W X : ℕ} (hW : W ≤ X)
    (ha : a ≤ 12 * W + 10) (hb : b ≤ 15 * W + 12) (hc : c ≤ 15 * W + 12) :
    6 * a + 4 * b + 4 * c + 22 ≤ 200 * X + 200 := by omega
lemma hl_pair_s {a b c W : ℕ}
    (ha : a ≤ 15 * W + 12) (hb : b ≤ 15 * W + 12) (hc : c ≤ 15 * W + 12) :
    3 * a + 3 * b + 2 * c + 3 ≤ 150 * W + 150 := by omega
lemma hl_cond_t {a b W X : ℕ} (hW : W ≤ X)
    (ha : a ≤ 15 * W + 12) (hb : b ≤ 20 * W + 16) :
    6 * a + 4 * b + 20 ≤ 200 * X + 200 := by omega
lemma hl_cond_s {a b W : ℕ}
    (ha : a ≤ 15 * W + 12) (hb : b ≤ 20 * W + 16) :
    3 * a + 2 * b + 1 ≤ 150 * W + 150 := by omega

abbrev crtStateEnc : (List ℕ × List ℕ) × (ℕ × ℕ) → List Bool :=
  pairBitEnc (pairBitEnc natListBitEnc natListBitEnc) nat2Enc

def crtDiff (s : (List ℕ × List ℕ) × (ℕ × ℕ)) : ℕ :=
  let q := s.1.1.headD 0
  let r := s.1.2.headD 0
  let x := s.2.2
  (r % q + q - x % q) % q

def crtK (s : (List ℕ × List ℕ) × (ℕ × ℕ)) : ℕ :=
  let q := s.1.1.headD 0
  (crtDiff s * modInv (s.2.1 % q) q) % q

lemma modInv_len_le (a q : ℕ) : (natEnc (modInv a q)).length ≤ (natEnc q).length := by
  by_cases hq : q ≤ 1
  · have : modInv a q = 0 := by unfold modInv; simp [hq]
    rw [this, natEnc_length_zero]; exact Nat.zero_le _
  · exact natEnc_length_mono (le_of_lt (modInv_lt (by omega : 2 ≤ q)))

lemma crtK_len_le (s : (List ℕ × List ℕ) × (ℕ × ℕ)) :
    (natEnc (crtK s)).length ≤ (natEnc (s.1.1.headD 0)).length := by
  dsimp only [crtK]
  set q := s.1.1.headD 0
  by_cases hq : q ≤ 1
  · have hinv : modInv (s.2.1 % q) q = 0 := by unfold modInv; simp [hq]
    rw [hinv, mul_zero, Nat.zero_mod, natEnc_length_zero]; exact Nat.zero_le _
  · exact natEnc_length_mono (le_of_lt (Nat.mod_lt _ (by omega)))

private noncomputable def tmCrtUnpack :
    TM2Spec crtStateEnc nat4Enc (fun s => ((s.1.1.headD 0, s.1.2.headD 0), (s.2.1, s.2.2))) :=
  let mL := TM2Spec.fst (pairBitEnc natListBitEnc natListBitEnc) nat2Enc
  let mR := TM2Spec.snd (pairBitEnc natListBitEnc natListBitEnc) nat2Enc
  let mQ := TM2Spec.comp (TM2Spec.comp mL (TM2Spec.fst natListBitEnc natListBitEnc)) tmNatListHeadD
  let mRet := TM2Spec.comp (TM2Spec.comp mL (TM2Spec.snd natListBitEnc natListBitEnc)) tmNatListHeadD
  TM2Spec.pair (TM2Spec.pair mQ mRet) mR

private lemma tmCrtUnpack_cost (s : (List ℕ × List ℕ) × (ℕ × ℕ)) :
    tmCrtUnpack.timeOf s ≤
      2 * 10 ^ 4 * ((natListBitEnc s.1.1).length + (natListBitEnc s.1.2).length +
        (natEnc s.2.1).length + (natEnc s.2.2).length + 1) + 2 * 10 ^ 4 ∧
    tmCrtUnpack.spaceOf s ≤
      4 * 10 ^ 3 * ((natListBitEnc s.1.1).length + (natListBitEnc s.1.2).length +
        (natEnc s.2.1).length + (natEnc s.2.2).length + 1) + 4 * 10 ^ 3 := by
  dsimp only [tmCrtUnpack]
  set W := (natListBitEnc s.1.1).length + (natListBitEnc s.1.2).length +
    (natEnc s.2.1).length + (natEnc s.2.2).length + 1
  have h1W : (natListBitEnc s.1.1).length ≤ W := by omega
  have h2W : (natListBitEnc s.1.2).length ≤ W := by omega
  have hMW : (natEnc s.2.1).length ≤ W := by omega
  have hXW : (natEnc s.2.2).length ≤ W := by omega
  have hqW : (natEnc (s.1.1.headD 0)).length ≤ W := le_trans (natEnc_headD_le_list s.1.1) h1W
  have hrW : (natEnc (s.1.2.headD 0)).length ≤ W := le_trans (natEnc_headD_le_list s.1.2) h2W
  have hLL : (pairBitEnc natListBitEnc natListBitEnc s.1).length ≤ 3 * W + 2 := by
    rw [pairBitEnc_length]; omega
  have hRL : (pairBitEnc natEnc natEnc s.2).length ≤ 3 * W + 2 := by rw [pairBitEnc_length]; omega
  have hsL : (pairBitEnc (pairBitEnc natListBitEnc natListBitEnc) nat2Enc s).length ≤ 9 * W + 8 := by
    rw [pairBitEnc_length]; dsimp only [nat2Enc]; omega
  have hL : (TM2Spec.fst (pairBitEnc natListBitEnc natListBitEnc) nat2Enc).timeOf s ≤ 40 * W + 40 ∧
      (TM2Spec.fst (pairBitEnc natListBitEnc natListBitEnc) nat2Enc).spaceOf s ≤ 30 * W + 30 :=
    ⟨by rw [tm2Spec_fst_timeOf]; dsimp only [nat2Enc]; omega,
     by rw [tm2Spec_fst_spaceOf]; dsimp only [nat2Enc]; omega⟩
  have hR : (TM2Spec.snd (pairBitEnc natListBitEnc natListBitEnc) nat2Enc).timeOf s ≤ 40 * W + 40 ∧
      (TM2Spec.snd (pairBitEnc natListBitEnc natListBitEnc) nat2Enc).spaceOf s ≤ 30 * W + 30 :=
    ⟨by rw [tm2Spec_snd_timeOf]; dsimp only [nat2Enc]; omega,
     by rw [tm2Spec_snd_spaceOf]; dsimp only [nat2Enc]; omega⟩
  have hQs := comp_ts_poly _ (TM2Spec.fst natListBitEnc natListBitEnc) s hL
    ⟨by rw [tm2Spec_fst_timeOf]; omega, by rw [tm2Spec_fst_spaceOf]; omega⟩
    (c₂ := 20) (s₂ := 20) (cT := 400) (cS := 200) (by omega) (by omega) (by norm_num) (by norm_num)
  have hRs := comp_ts_poly _ (TM2Spec.snd natListBitEnc natListBitEnc) s hL
    ⟨by rw [tm2Spec_snd_timeOf]; omega, by rw [tm2Spec_snd_spaceOf]; omega⟩
    (c₂ := 20) (s₂ := 20) (cT := 400) (cS := 200) (by omega) (by omega) (by norm_num) (by norm_num)
  have hQ := comp_ts_poly _ tmNatListHeadD s hQs
    ⟨le_trans (tmNatListHeadD_cost _).1 (by omega), le_trans (tmNatListHeadD_cost _).2 (by omega)⟩
    (c₂ := 300) (s₂ := 100) (cT := 1800) (cS := 500) (by omega) (by omega) (by norm_num) (by norm_num)
  have hRet := comp_ts_poly _ tmNatListHeadD s hRs
    ⟨le_trans (tmNatListHeadD_cost _).1 (by omega), le_trans (tmNatListHeadD_cost _).2 (by omega)⟩
    (c₂ := 300) (s₂ := 100) (cT := 1800) (cS := 500) (by omega) (by omega) (by norm_num) (by norm_num)
  have hQR := pair_ts_poly _ _ s hQ hRet (cT := 8000) (cS := 1500)
    (by omega) (by omega) (by norm_num) (by norm_num)
  exact pair_ts_poly _ _ s hQR hR (cT := 2 * 10 ^ 4) (cS := 4 * 10 ^ 3)
    (by simp only [pairBitEnc_length]; omega)
    (by simp only [pairBitEnc_length]; omega) (by norm_num) (by norm_num)

attribute [irreducible] tmCrtUnpack

private noncomputable def tmCrtDiff3 :
    TM2Spec nat3Enc natEnc (fun p : ℕ × (ℕ × ℕ) => (p.2.1 % p.1 + p.1 - p.2.2 % p.1) % p.1) :=
  let mRQ := TM2Spec.comp (TM2Spec.pair tmP3_2 tmP3_1) tmNatMod
  let mXQ := TM2Spec.comp (TM2Spec.pair tmP3_3 tmP3_1) tmNatMod
  let mAdd := TM2Spec.comp (TM2Spec.pair mRQ tmP3_1) tmNatAdd
  let mSub := TM2Spec.comp (TM2Spec.pair mAdd mXQ) tmNatSub
  TM2Spec.comp (TM2Spec.pair mSub tmP3_1) tmNatMod

private lemma tmCrtDiff3_cost (p : ℕ × (ℕ × ℕ)) :
    tmCrtDiff3.timeOf p ≤
      2 * 10 ^ 12 * ((natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1) ^ 2 +
        2 * 10 ^ 12 ∧
    tmCrtDiff3.spaceOf p ≤
      5 * 10 ^ 5 * ((natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1) +
        5 * 10 ^ 5 := by
  dsimp only [tmCrtDiff3]
  set W := (natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1
  have hW1 : 1 ≤ W := by omega
  have hWsq : W ≤ W ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left W hW1
  have h1W : (natEnc p.1).length ≤ W := by omega
  have h2W : (natEnc p.2.1).length ≤ W := by omega
  have h3W : (natEnc p.2.2).length ≤ W := by omega
  have hpL : (nat3Enc p).length ≤ 4 * W + 4 := by rw [nat3Enc_len]; omega
  have hrqL : (natEnc (p.2.1 % p.1)).length ≤ W := le_trans (natEnc_length_mod_le _ _) h2W
  have hxqL : (natEnc (p.2.2 % p.1)).length ≤ W := le_trans (natEnc_length_mod_le _ _) h3W
  have haddL : (natEnc (p.2.1 % p.1 + p.1)).length ≤ W + 1 := by
    have := natEnc_length_add_le (p.2.1 % p.1) p.1; omega
  have hsubL : (natEnc (p.2.1 % p.1 + p.1 - p.2.2 % p.1)).length ≤ W + 1 :=
    le_trans (natEnc_length_sub_le _ _) haddL
  have hfinL : (natEnc ((p.2.1 % p.1 + p.1 - p.2.2 % p.1) % p.1)).length ≤ W + 1 :=
    le_trans (natEnc_length_mod_le _ _) hsubL
  have hP3c := tmP3_cost p; dsimp only at hP3c
  have hP1 : tmP3_1.timeOf p ≤ 80 * W ^ 2 + 80 ∧ tmP3_1.spaceOf p ≤ 40 * W + 40 :=
    ⟨le_trans hP3c.1.1 (by omega), le_trans hP3c.1.2 (by omega)⟩
  have hP2 : tmP3_2.timeOf p ≤ 80 * W ^ 2 + 80 ∧ tmP3_2.spaceOf p ≤ 40 * W + 40 :=
    ⟨le_trans hP3c.2.1.1 (by omega), le_trans hP3c.2.1.2 (by omega)⟩
  have hP3 : tmP3_3.timeOf p ≤ 80 * W ^ 2 + 80 ∧ tmP3_3.spaceOf p ≤ 40 * W + 40 :=
    ⟨le_trans hP3c.2.2.1 (by omega), le_trans hP3c.2.2.2 (by omega)⟩
  have hModB : ∀ a b : ℕ, (natEnc a).length ≤ W + 1 → (natEnc b).length ≤ W →
      tmNatMod.timeOf (a, b) ≤ 5 * 10 ^ 9 * W ^ 2 + 5 * 10 ^ 9 ∧
      tmNatMod.spaceOf (a, b) ≤ 10 ^ 5 * W + 10 ^ 5 := by
    intro a b ha hb
    have h1 := tmNatMod_timeOf_le (a, b); have h2 := tmNatMod_spaceOf_le (a, b)
    dsimp only at h1 h2
    have hle : (natEnc a).length + (natEnc b).length + 1 ≤ 4 * W := by omega
    have hsq : ((natEnc a).length + (natEnc b).length + 1) ^ 2 ≤ 16 * W ^ 2 := by
      have h0 := Nat.pow_le_pow_left hle 2; have heq : (4 * W) ^ 2 = 16 * W ^ 2 := by ring
      rwa [heq] at h0
    refine ⟨le_trans h1 ?_, le_trans h2 ?_⟩
    · refine Nat.add_le_add (le_trans (Nat.mul_le_mul_left _ hsq) ?_) (by norm_num)
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right (W ^ 2) (by norm_num)
    · refine Nat.add_le_add (le_trans (Nat.mul_le_mul_left _ hle) ?_) (by norm_num)
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right W (by norm_num)
  have hRQP := pair_ts_poly _ _ p hP2 hP1 (cT := 600) (cS := 300) (by omega) (by omega) (by norm_num) (by norm_num)
  have hRQ := comp_ts_poly _ tmNatMod p hRQP (hModB _ _ (by omega) h1W) (cT := 11 * 10 ^ 9) (cS := 11 * 10 ^ 4)
    (by rw [nat2Enc_len]; dsimp only; omega) (by rw [nat2Enc_len]; dsimp only; omega) (by norm_num) (by norm_num)
  have hXQP := pair_ts_poly _ _ p hP3 hP1 (cT := 600) (cS := 300) (by omega) (by omega) (by norm_num) (by norm_num)
  have hXQ := comp_ts_poly _ tmNatMod p hXQP (hModB _ _ (by omega) h1W) (cT := 11 * 10 ^ 9) (cS := 11 * 10 ^ 4)
    (by rw [nat2Enc_len]; dsimp only; omega) (by rw [nat2Enc_len]; dsimp only; omega) (by norm_num) (by norm_num)
  have hAddP := pair_ts_poly _ _ p hRQ hP1 (cT := 25 * 10 ^ 9) (cS := 12 * 10 ^ 4)
    (by dsimp only; omega) (by dsimp only; omega) (by norm_num) (by norm_num)
  have hAdd := comp_ts_poly _ tmNatAdd p hAddP
    ⟨le_trans (tmNatAdd_timeOf_le _) (by dsimp only; omega),
     le_trans (tmNatAdd_spaceOf_le _) (by dsimp only; omega)⟩
    (c₂ := 50) (s₂ := 50) (cT := 60 * 10 ^ 9) (cS := 13 * 10 ^ 4)
    (by rw [nat2Enc_len]; dsimp only; omega) (by rw [nat2Enc_len]; dsimp only; omega) (by norm_num) (by norm_num)
  have hSubP := pair_ts_poly _ _ p hAdd hXQ (cT := 150 * 10 ^ 9) (cS := 25 * 10 ^ 4)
    (by dsimp only; omega) (by dsimp only; omega) (by norm_num) (by norm_num)
  have hSub := comp_ts_poly _ tmNatSub p hSubP
    ⟨le_trans (tmNatSub_timeOf_le _) (by dsimp only; omega),
     le_trans (tmNatSub_spaceOf_le _) (by dsimp only; omega)⟩
    (c₂ := 50) (s₂ := 50) (cT := 350 * 10 ^ 9) (cS := 26 * 10 ^ 4)
    (by rw [nat2Enc_len]; dsimp only; omega) (by rw [nat2Enc_len]; dsimp only; omega) (by norm_num) (by norm_num)
  have hFinP := pair_ts_poly _ _ p hSub hP1 (cT := 750 * 10 ^ 9) (cS := 28 * 10 ^ 4)
    (by dsimp only; omega) (by dsimp only; omega) (by norm_num) (by norm_num)
  exact comp_ts_poly _ tmNatMod p hFinP (hModB _ _ hsubL h1W) (cT := 2 * 10 ^ 12) (cS := 5 * 10 ^ 5)
    (by rw [nat2Enc_len]; dsimp only; omega) (by rw [nat2Enc_len]; dsimp only; omega) (by norm_num) (by norm_num)

attribute [irreducible] tmCrtDiff3

private noncomputable def tmCrtInv2 : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => modInv (p.1 % p.2) p.2) :=
  TM2Spec.comp (TM2Spec.pair tmNatMod (TM2Spec.snd natEnc natEnc)) tmModInv

private lemma tmCrtInv2_cost (p : ℕ × ℕ) :
    tmCrtInv2.timeOf p ≤ 7 * 10 ^ 20 * ((natEnc p.1).length + (natEnc p.2).length + 1) ^ 3 + 7 * 10 ^ 20 ∧
    tmCrtInv2.spaceOf p ≤ 7 * 10 ^ 7 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 7 * 10 ^ 7 := by
  dsimp only [tmCrtInv2]
  set W := (natEnc p.1).length + (natEnc p.2).length + 1
  have hW1 : 1 ≤ W := by omega
  have hWsq : W ≤ W ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left W hW1
  have hW23 : W ^ 2 ≤ W ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right (W ^ 2) hW1
  have hW3 : W ≤ W ^ 3 := le_trans hWsq hW23
  have h1W : (natEnc p.1).length ≤ W := by omega
  have h2W : (natEnc p.2).length ≤ W := by omega
  have hpL : (nat2Enc p).length ≤ 12 * W + 10 := by rw [nat2Enc_len]; omega
  have hpL15 : (nat2Enc p).length ≤ 15 * W + 12 := by omega
  have hmqL : (natEnc (p.1 % p.2)).length ≤ 15 * W + 12 := le_trans (natEnc_length_mod_le _ _) (by omega)
  have hmqW : (natEnc (p.1 % p.2)).length ≤ W := le_trans (natEnc_length_mod_le _ _) h1W
  have h2W' : (natEnc p.2).length ≤ 15 * W + 12 := by omega
  have hp2L : (nat2Enc (p.1 % p.2, p.2)).length ≤ 15 * W + 12 := by rw [nat2Enc_len]; dsimp only; omega
  have hinvL : (natEnc (modInv (p.1 % p.2) p.2)).length ≤ 15 * W + 12 :=
    le_trans (modInv_len_le _ _) (by omega)
  have hleInv : (natEnc (p.1 % p.2)).length + (natEnc p.2).length + 1 ≤ 3 * W := by omega
  have hMod : tmNatMod.timeOf p ≤ 3 * 10 ^ 8 * W ^ 3 + 3 * 10 ^ 8 ∧
      tmNatMod.spaceOf p ≤ 4 * 10 ^ 4 * W + 4 * 10 ^ 4 :=
    ⟨le_trans (tmNatMod_timeOf_le p) (Nat.add_le_add (Nat.mul_le_mul (by norm_num) hW23) (by norm_num)),
     le_trans (tmNatMod_spaceOf_le p) (Nat.add_le_add (Nat.mul_le_mul_right W (by norm_num)) (by norm_num))⟩
  have hSnd : (TM2Spec.snd natEnc natEnc).timeOf p ≤ 20 * W ^ 3 + 20 ∧
      (TM2Spec.snd natEnc natEnc).spaceOf p ≤ 20 * W + 20 :=
    ⟨by rw [tm2Spec_snd_timeOf]; dsimp only [nat2Enc] at hpL; omega,
     by rw [tm2Spec_snd_spaceOf]; dsimp only [nat2Enc] at hpL; omega⟩
  have hP := pair_ts_poly _ _ p hMod hSnd (cT := 7 * 10 ^ 8) (cS := 5 * 10 ^ 4)
    (hl_pair_t hW3 hpL hmqL h2W') (hl_pair_s hpL15 hmqL h2W') (by norm_num) (by norm_num)
  have hInv : tmModInv.timeOf (p.1 % p.2, p.2) ≤ 3 * 10 ^ 20 * W ^ 3 + 3 * 10 ^ 20 ∧
      tmModInv.spaceOf (p.1 % p.2, p.2) ≤ 6 * 10 ^ 7 * W + 6 * 10 ^ 7 := by
    have hcube : ((natEnc (p.1 % p.2)).length + (natEnc p.2).length + 1) ^ 3 ≤ 27 * W ^ 3 := by
      have h0 := Nat.pow_le_pow_left hleInv 3; have heq : (3 * W) ^ 3 = 27 * W ^ 3 := by ring
      rwa [heq] at h0
    have h1 := tmModInv_timeOf_le (p.1 % p.2, p.2); have h2 := tmModInv_spaceOf_le (p.1 % p.2, p.2)
    dsimp only at h1 h2
    refine ⟨le_trans h1 ?_, le_trans h2 ?_⟩
    · refine Nat.add_le_add (le_trans (Nat.mul_le_mul_left _ hcube) ?_) (by norm_num)
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right (W ^ 3) (by norm_num)
    · refine Nat.add_le_add (le_trans (Nat.mul_le_mul_left _ hleInv) ?_) (by norm_num)
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right W (by norm_num)
  exact comp_ts_poly _ tmModInv p hP hInv (cT := 7 * 10 ^ 20) (cS := 7 * 10 ^ 7)
    (hl_comp_t hW3 hpL15 hp2L hinvL) (hl_comp_s hpL15 hp2L hinvL) (by norm_num) (by norm_num)

attribute [irreducible] tmCrtInv2

private def crtK4ProdFn (p : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ :=
  ((p.1.2 % p.1.1 + p.1.1 - p.2.2 % p.1.1) % p.1.1) * modInv (p.2.1 % p.1.1) p.1.1

private noncomputable def tmCrtK4Prod : TM2Spec nat4Enc natEnc crtK4ProdFn :=
  let mDiff := TM2Spec.comp (TM2Spec.pair tmP4_1 (TM2Spec.pair tmP4_2 tmP4_4)) tmCrtDiff3
  let mInv := TM2Spec.comp (TM2Spec.pair tmP4_3 tmP4_1) tmCrtInv2
  let m := TM2Spec.comp (TM2Spec.pair mDiff mInv) tmSchoolMul
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmCrtK4Prod_cost (p : (ℕ × ℕ) × (ℕ × ℕ)) :
    tmCrtK4Prod.timeOf p ≤
      7 * 10 ^ 21 * ((natEnc p.1.1).length + (natEnc p.1.2).length +
        (natEnc p.2.1).length + (natEnc p.2.2).length + 1) ^ 3 + 7 * 10 ^ 21 ∧
    tmCrtK4Prod.spaceOf p ≤
      10 ^ 8 * ((natEnc p.1.1).length + (natEnc p.1.2).length +
        (natEnc p.2.1).length + (natEnc p.2.2).length + 1) + 10 ^ 8 := by
  dsimp only [tmCrtK4Prod, TM2Spec.weaken]
  set W := (natEnc p.1.1).length + (natEnc p.1.2).length +
    (natEnc p.2.1).length + (natEnc p.2.2).length + 1
  have hW1 : 1 ≤ W := by omega
  have hWsq : W ≤ W ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left W hW1
  have hW23 : W ^ 2 ≤ W ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right (W ^ 2) hW1
  have hW3 : W ≤ W ^ 3 := le_trans hWsq hW23
  have h1W : (natEnc p.1.1).length ≤ W := by omega
  have h2W : (natEnc p.1.2).length ≤ W := by omega
  have h3W : (natEnc p.2.1).length ≤ W := by omega
  have h4W : (natEnc p.2.2).length ≤ W := by omega
  have hpL : (nat4Enc p).length ≤ 7 * W + 10 := by rw [nat4Enc_len]; omega
  set d := (p.1.2 % p.1.1 + p.1.1 - p.2.2 % p.1.1) % p.1.1
  set v := modInv (p.2.1 % p.1.1) p.1.1
  have hdL : (natEnc d).length ≤ W + 1 := by
    dsimp only [d]
    have h1 := natEnc_length_mod_le (p.1.2 % p.1.1 + p.1.1 - p.2.2 % p.1.1) p.1.1
    have h2 := natEnc_length_sub_le (p.1.2 % p.1.1 + p.1.1) (p.2.2 % p.1.1)
    have h3 := natEnc_length_add_le (p.1.2 % p.1.1) p.1.1
    have h4 := natEnc_length_mod_le p.1.2 p.1.1; omega
  have hvL : (natEnc v).length ≤ W := le_trans (modInv_len_le _ _) h1W
  have hdvL : (natEnc (d * v)).length ≤ 2 * W + 1 := by
    have := natEnc_length_mul_le d v; omega
  have hpL12 : (nat4Enc p).length ≤ 12 * W + 10 := by omega
  have hpL15 : (nat4Enc p).length ≤ 15 * W + 12 := by omega
  have h1W15 : (natEnc p.1.1).length ≤ 15 * W + 12 := by omega
  have hdL15 : (natEnc d).length ≤ 15 * W + 12 := by omega
  have hvL15 : (natEnc v).length ≤ 15 * W + 12 := by omega
  have hdvL15 : (natEnc (d * v)).length ≤ 15 * W + 12 := by omega
  have h24L15 : (nat2Enc (p.1.2, p.2.2)).length ≤ 15 * W + 12 := by rw [nat2Enc_len]; dsimp only; omega
  have h124L15 : (nat3Enc (p.1.1, (p.1.2, p.2.2))).length ≤ 15 * W + 12 := by rw [nat3Enc_len]; dsimp only; omega
  have h31L15 : (nat2Enc (p.2.1, p.1.1)).length ≤ 15 * W + 12 := by rw [nat2Enc_len]; dsimp only; omega
  have hdvpL15 : (nat2Enc (d, v)).length ≤ 15 * W + 12 := by rw [nat2Enc_len]; dsimp only; omega
  have hleDiff : (natEnc p.1.1).length + (natEnc p.1.2).length + (natEnc p.2.2).length + 1 ≤ W := by omega
  have hleInv : (natEnc p.2.1).length + (natEnc p.1.1).length + 1 ≤ W := by omega
  have hleMul : (natEnc d).length + (natEnc v).length + 1 ≤ 4 * W := by omega
  have hP4c := tmP4_cost p; dsimp only at hP4c
  have hP1 : tmP4_1.timeOf p ≤ 120 * W ^ 3 + 120 ∧ tmP4_1.spaceOf p ≤ 60 * W + 60 :=
    ⟨le_trans hP4c.1.1 (by omega), le_trans hP4c.1.2 (by omega)⟩
  have hP2 : tmP4_2.timeOf p ≤ 120 * W ^ 3 + 120 ∧ tmP4_2.spaceOf p ≤ 60 * W + 60 :=
    ⟨le_trans hP4c.2.1.1 (by omega), le_trans hP4c.2.1.2 (by omega)⟩
  have hP3 : tmP4_3.timeOf p ≤ 120 * W ^ 3 + 120 ∧ tmP4_3.spaceOf p ≤ 60 * W + 60 :=
    ⟨le_trans hP4c.2.2.1.1 (by omega), le_trans hP4c.2.2.1.2 (by omega)⟩
  have hP4 : tmP4_4.timeOf p ≤ 120 * W ^ 3 + 120 ∧ tmP4_4.spaceOf p ≤ 60 * W + 60 :=
    ⟨le_trans hP4c.2.2.2.1 (by omega), le_trans hP4c.2.2.2.2 (by omega)⟩
  have h24 := pair_ts_poly _ _ p hP2 hP4 (cT := 800) (cS := 400) (by omega) (by omega) (by norm_num) (by norm_num)
  have h124 := pair_ts_poly _ _ p hP1 h24 (cT := 2500) (cS := 800)
    (hl_pair_t hW3 hpL12 h1W15 h24L15) (hl_pair_s hpL15 h1W15 h24L15) (by norm_num) (by norm_num)
  have h31 := pair_ts_poly _ _ p hP3 hP1 (cT := 800) (cS := 400) (by omega) (by omega) (by norm_num) (by norm_num)
  have hMulC : tmSchoolMul.timeOf (d, v) ≤ 10 ^ 8 * W ^ 3 + 10 ^ 8 ∧
      tmSchoolMul.spaceOf (d, v) ≤ 10 ^ 5 * W + 10 ^ 5 := by
    have hsq : ((natEnc d).length + (natEnc v).length + 1) ^ 2 ≤ 16 * W ^ 3 := by
      have h0 := Nat.pow_le_pow_left hleMul 2; have heq : (4 * W) ^ 2 = 16 * W ^ 2 := by ring
      exact le_trans (by rwa [heq] at h0) (Nat.mul_le_mul_left 16 hW23)
    have h1 := tmSchoolMul_timeOf_le (d, v); have h2 := tmSchoolMul_spaceOf_le (d, v)
    dsimp only at h1 h2
    refine ⟨le_trans h1 ?_, le_trans h2 ?_⟩
    · refine Nat.add_le_add (le_trans (Nat.mul_le_mul_left _ hsq) ?_) (by norm_num)
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right (W ^ 3) (by norm_num)
    · refine Nat.add_le_add (le_trans (Nat.mul_le_mul_left _ hleMul) ?_) (by norm_num)
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right W (by norm_num)
  have hDiffRaw := tmCrtDiff3_cost (p.1.1, (p.1.2, p.2.2))
  have hDiffC : tmCrtDiff3.timeOf (p.1.1, (p.1.2, p.2.2)) ≤ 2 * 10 ^ 12 * W ^ 3 + 2 * 10 ^ 12 ∧
      tmCrtDiff3.spaceOf (p.1.1, (p.1.2, p.2.2)) ≤ 5 * 10 ^ 5 * W + 5 * 10 ^ 5 :=
    ⟨le_trans hDiffRaw.1 (Nat.add_le_add (Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_left hleDiff 2) hW23)) le_rfl),
     le_trans hDiffRaw.2 (Nat.add_le_add (Nat.mul_le_mul_left _ hleDiff) le_rfl)⟩
  have hDiff := comp_ts_poly _ tmCrtDiff3 p h124 hDiffC (cT := 5 * 10 ^ 12) (cS := 6 * 10 ^ 5)
    (hl_comp_t hW3 hpL15 h124L15 hdL15) (hl_comp_s hpL15 h124L15 hdL15) (by norm_num) (by norm_num)
  have hInvRaw := tmCrtInv2_cost (p.2.1, p.1.1)
  have hInvC : tmCrtInv2.timeOf (p.2.1, p.1.1) ≤ 7 * 10 ^ 20 * W ^ 3 + 7 * 10 ^ 20 ∧
      tmCrtInv2.spaceOf (p.2.1, p.1.1) ≤ 7 * 10 ^ 7 * W + 7 * 10 ^ 7 :=
    ⟨le_trans hInvRaw.1 (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hleInv 3)) le_rfl),
     le_trans hInvRaw.2 (Nat.add_le_add (Nat.mul_le_mul_left _ hleInv) le_rfl)⟩
  have hInv := comp_ts_poly _ tmCrtInv2 p h31 hInvC (cT := 15 * 10 ^ 20) (cS := 8 * 10 ^ 7)
    (hl_comp_t hW3 hpL15 h31L15 hvL15) (hl_comp_s hpL15 h31L15 hvL15) (by norm_num) (by norm_num)
  have hProdP := pair_ts_poly _ _ p hDiff hInv (cT := 31 * 10 ^ 20) (cS := 9 * 10 ^ 7)
    (hl_pair_t hW3 hpL12 hdL15 hvL15) (hl_pair_s hpL15 hdL15 hvL15) (by norm_num) (by norm_num)
  exact comp_ts_poly _ tmSchoolMul p hProdP hMulC (cT := 7 * 10 ^ 21) (cS := 10 ^ 8)
    (hl_comp_t hW3 hpL15 hdvpL15 hdvL15) (hl_comp_s hpL15 hdvpL15 hdvL15) (by norm_num) (by norm_num)

attribute [irreducible] tmCrtK4Prod

private def crtK4Fn (p : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ := crtK4ProdFn p % p.1.1

private noncomputable def tmCrtK4 : TM2Spec nat4Enc natEnc crtK4Fn :=
  let m := TM2Spec.comp (TM2Spec.pair tmCrtK4Prod tmP4_1) tmNatMod
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmCrtK4_cost (p : (ℕ × ℕ) × (ℕ × ℕ)) :
    tmCrtK4.timeOf p ≤
      4 * 10 ^ 22 * ((natEnc p.1.1).length + (natEnc p.1.2).length +
        (natEnc p.2.1).length + (natEnc p.2.2).length + 1) ^ 3 + 4 * 10 ^ 22 ∧
    tmCrtK4.spaceOf p ≤
      2 * 10 ^ 8 * ((natEnc p.1.1).length + (natEnc p.1.2).length +
        (natEnc p.2.1).length + (natEnc p.2.2).length + 1) + 2 * 10 ^ 8 := by
  dsimp only [tmCrtK4, TM2Spec.weaken]
  set W := (natEnc p.1.1).length + (natEnc p.1.2).length +
    (natEnc p.2.1).length + (natEnc p.2.2).length + 1
  have hW1 : 1 ≤ W := by omega
  have hWsq : W ≤ W ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left W hW1
  have hW23 : W ^ 2 ≤ W ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right (W ^ 2) hW1
  have hW3 : W ≤ W ^ 3 := le_trans hWsq hW23
  have h1W : (natEnc p.1.1).length ≤ W := by omega
  have h2W : (natEnc p.1.2).length ≤ W := by omega
  have hpL : (nat4Enc p).length ≤ 7 * W + 10 := by rw [nat4Enc_len]; omega
  have hdL : (natEnc ((p.1.2 % p.1.1 + p.1.1 - p.2.2 % p.1.1) % p.1.1)).length ≤ W + 1 := by
    have h1 := natEnc_length_mod_le (p.1.2 % p.1.1 + p.1.1 - p.2.2 % p.1.1) p.1.1
    have h2 := natEnc_length_sub_le (p.1.2 % p.1.1 + p.1.1) (p.2.2 % p.1.1)
    have h3 := natEnc_length_add_le (p.1.2 % p.1.1) p.1.1
    have h4 := natEnc_length_mod_le p.1.2 p.1.1; omega
  have hprodL : (natEnc (crtK4ProdFn p)).length ≤ 2 * W + 1 := by
    dsimp only [crtK4ProdFn]
    have h1 := natEnc_length_mul_le ((p.1.2 % p.1.1 + p.1.1 - p.2.2 % p.1.1) % p.1.1)
      (modInv (p.2.1 % p.1.1) p.1.1)
    have h2 := modInv_len_le (p.2.1 % p.1.1) p.1.1; omega
  have hfinL : (natEnc (crtK4ProdFn p % p.1.1)).length ≤ 2 * W + 1 :=
    le_trans (natEnc_length_mod_le _ _) hprodL
  have hpL12 : (nat4Enc p).length ≤ 12 * W + 10 := by omega
  have hpL15 : (nat4Enc p).length ≤ 15 * W + 12 := by omega
  have h1W15 : (natEnc p.1.1).length ≤ 15 * W + 12 := by omega
  have hprodL15 : (natEnc (crtK4ProdFn p)).length ≤ 15 * W + 12 := by omega
  have hfinL15 : (natEnc (crtK4ProdFn p % p.1.1)).length ≤ 15 * W + 12 := by omega
  have hfinpL15 : (nat2Enc (crtK4ProdFn p, p.1.1)).length ≤ 15 * W + 12 := by
    rw [nat2Enc_len]; dsimp only; omega
  have hleMod : (natEnc (crtK4ProdFn p)).length + (natEnc p.1.1).length + 1 ≤ 5 * W := by omega
  have hP4c := tmP4_cost p; dsimp only at hP4c
  have hP1 : tmP4_1.timeOf p ≤ 120 * W ^ 3 + 120 ∧ tmP4_1.spaceOf p ≤ 60 * W + 60 :=
    ⟨le_trans hP4c.1.1 (by omega), le_trans hP4c.1.2 (by omega)⟩
  have hModC : tmNatMod.timeOf (crtK4ProdFn p, p.1.1) ≤ 10 ^ 10 * W ^ 3 + 10 ^ 10 ∧
      tmNatMod.spaceOf (crtK4ProdFn p, p.1.1) ≤ 2 * 10 ^ 5 * W + 2 * 10 ^ 5 := by
    have hsq : ((natEnc (crtK4ProdFn p)).length + (natEnc p.1.1).length + 1) ^ 2 ≤ 25 * W ^ 3 := by
      have h0 := Nat.pow_le_pow_left hleMod 2; have heq : (5 * W) ^ 2 = 25 * W ^ 2 := by ring
      exact le_trans (by rwa [heq] at h0) (Nat.mul_le_mul_left 25 hW23)
    have h1 := tmNatMod_timeOf_le (crtK4ProdFn p, p.1.1); have h2 := tmNatMod_spaceOf_le (crtK4ProdFn p, p.1.1)
    dsimp only at h1 h2
    refine ⟨le_trans h1 ?_, le_trans h2 ?_⟩
    · refine Nat.add_le_add (le_trans (Nat.mul_le_mul_left _ hsq) ?_) (by norm_num)
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right (W ^ 3) (by norm_num)
    · refine Nat.add_le_add (le_trans (Nat.mul_le_mul_left _ hleMod) ?_) (by norm_num)
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right W (by norm_num)
  have hFinP := pair_ts_poly tmCrtK4Prod tmP4_1 p (tmCrtK4Prod_cost p) hP1
    (cT := 15 * 10 ^ 21) (cS := 15 * 10 ^ 7)
    (hl_pair_t hW3 hpL12 hprodL15 h1W15) (hl_pair_s hpL15 hprodL15 h1W15) (by norm_num) (by norm_num)
  exact comp_ts_poly _ tmNatMod p hFinP hModC (cT := 4 * 10 ^ 22) (cS := 2 * 10 ^ 8)
    (hl_comp_t hW3 hpL15 hfinpL15 hfinL15) (hl_comp_s hpL15 hfinpL15 hfinL15) (by norm_num) (by norm_num)

attribute [irreducible] tmCrtK4

noncomputable def tmCrtK : TM2Spec crtStateEnc natEnc crtK :=
  let m := TM2Spec.comp tmCrtUnpack tmCrtK4
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma tmCrtK_cost (s : (List ℕ × List ℕ) × (ℕ × ℕ)) :
    tmCrtK.timeOf s ≤
      9 * 10 ^ 22 * ((natListBitEnc s.1.1).length + (natListBitEnc s.1.2).length +
        (natEnc s.2.1).length + (natEnc s.2.2).length + 1) ^ 3 + 9 * 10 ^ 22 ∧
    tmCrtK.spaceOf s ≤
      3 * 10 ^ 8 * ((natListBitEnc s.1.1).length + (natListBitEnc s.1.2).length +
        (natEnc s.2.1).length + (natEnc s.2.2).length + 1) + 3 * 10 ^ 8 := by
  dsimp only [tmCrtK, TM2Spec.weaken]
  set W := (natListBitEnc s.1.1).length + (natListBitEnc s.1.2).length +
    (natEnc s.2.1).length + (natEnc s.2.2).length + 1
  have hW1 : 1 ≤ W := by omega
  have hWsq : W ≤ W ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left W hW1
  have hW23 : W ^ 2 ≤ W ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right (W ^ 2) hW1
  have hW3 : W ≤ W ^ 3 := le_trans hWsq hW23
  have h1W : (natListBitEnc s.1.1).length ≤ W := by omega
  have h2W : (natListBitEnc s.1.2).length ≤ W := by omega
  have hMW : (natEnc s.2.1).length ≤ W := by omega
  have hXW : (natEnc s.2.2).length ≤ W := by omega
  have hqW : (natEnc (s.1.1.headD 0)).length ≤ W := le_trans (natEnc_headD_le_list s.1.1) h1W
  have hrW : (natEnc (s.1.2.headD 0)).length ≤ W := le_trans (natEnc_headD_le_list s.1.2) h2W
  have hKL : (natEnc (crtK4Fn ((s.1.1.headD 0, s.1.2.headD 0), (s.2.1, s.2.2)))).length ≤ 15 * W + 12 := by
    have := crtK_len_le s; exact le_trans this (by omega)
  have hsL : (crtStateEnc s).length ≤ 15 * W + 12 := by
    simp only [crtStateEnc, pairBitEnc_length]; omega
  have huL : (nat4Enc ((s.1.1.headD 0, s.1.2.headD 0), (s.2.1, s.2.2))).length ≤ 15 * W + 12 := by
    rw [nat4Enc_len]; dsimp only; omega
  have hWle : (natEnc (s.1.1.headD 0)).length + (natEnc (s.1.2.headD 0)).length +
      (natEnc s.2.1).length + (natEnc s.2.2).length + 1 ≤ W := by
    have hq0 := natEnc_headD_le_list s.1.1; have hr0 := natEnc_headD_le_list s.1.2; omega
  have hUnp : tmCrtUnpack.timeOf s ≤ 2 * 10 ^ 4 * W ^ 3 + 2 * 10 ^ 4 ∧
      tmCrtUnpack.spaceOf s ≤ 4 * 10 ^ 3 * W + 4 * 10 ^ 3 :=
    ⟨le_trans (tmCrtUnpack_cost s).1 (Nat.add_le_add (Nat.mul_le_mul_left _ hW3) le_rfl),
     (tmCrtUnpack_cost s).2⟩
  have hK4Raw := tmCrtK4_cost ((s.1.1.headD 0, s.1.2.headD 0), (s.2.1, s.2.2))
  have hK4 : tmCrtK4.timeOf ((s.1.1.headD 0, s.1.2.headD 0), (s.2.1, s.2.2)) ≤ 4 * 10 ^ 22 * W ^ 3 + 4 * 10 ^ 22 ∧
      tmCrtK4.spaceOf ((s.1.1.headD 0, s.1.2.headD 0), (s.2.1, s.2.2)) ≤ 2 * 10 ^ 8 * W + 2 * 10 ^ 8 :=
    ⟨le_trans hK4Raw.1 (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hWle 3)) le_rfl),
     le_trans hK4Raw.2 (Nat.add_le_add (Nat.mul_le_mul_left _ hWle) le_rfl)⟩
  exact comp_ts_poly tmCrtUnpack tmCrtK4 s hUnp hK4 (cT := 9 * 10 ^ 22) (cS := 3 * 10 ^ 8)
    (hl_comp_t hW3 hsL huL hKL) (hl_comp_s hsL huL hKL) (by norm_num) (by norm_num)

attribute [irreducible] tmCrtK

private noncomputable def tmCrtStepTails :
    TM2Spec crtStateEnc (pairBitEnc natListBitEnc natListBitEnc) (fun s => (s.1.1.tail, s.1.2.tail)) :=
  let mL := TM2Spec.fst (pairBitEnc natListBitEnc natListBitEnc) nat2Enc
  let mQs := TM2Spec.comp mL (TM2Spec.fst natListBitEnc natListBitEnc)
  let mRs := TM2Spec.comp mL (TM2Spec.snd natListBitEnc natListBitEnc)
  TM2Spec.pair (TM2Spec.comp mQs tmNatListTail) (TM2Spec.comp mRs tmNatListTail)

private lemma tmCrtStepTails_cost (s : (List ℕ × List ℕ) × (ℕ × ℕ)) :
    tmCrtStepTails.timeOf s ≤
      10 ^ 4 * ((natListBitEnc s.1.1).length + (natListBitEnc s.1.2).length +
        (natEnc s.2.1).length + (natEnc s.2.2).length + 1) + 10 ^ 4 ∧
    tmCrtStepTails.spaceOf s ≤
      2 * 10 ^ 3 * ((natListBitEnc s.1.1).length + (natListBitEnc s.1.2).length +
        (natEnc s.2.1).length + (natEnc s.2.2).length + 1) + 2 * 10 ^ 3 := by
  dsimp only [tmCrtStepTails]
  set W := (natListBitEnc s.1.1).length + (natListBitEnc s.1.2).length +
    (natEnc s.2.1).length + (natEnc s.2.2).length + 1
  have h1W : (natListBitEnc s.1.1).length ≤ W := by omega
  have h2W : (natListBitEnc s.1.2).length ≤ W := by omega
  have hMW : (natEnc s.2.1).length ≤ W := by omega
  have hXW : (natEnc s.2.2).length ≤ W := by omega
  have hqtW : (natListBitEnc s.1.1.tail).length ≤ W := le_trans (natListBitEnc_tail_le s.1.1) h1W
  have hrtW : (natListBitEnc s.1.2.tail).length ≤ W := le_trans (natListBitEnc_tail_le s.1.2) h2W
  have hLL : (pairBitEnc natListBitEnc natListBitEnc s.1).length ≤ 3 * W + 2 := by
    rw [pairBitEnc_length]; omega
  have hRL : (pairBitEnc natEnc natEnc s.2).length ≤ 3 * W + 2 := by rw [pairBitEnc_length]; omega
  have hsL : (pairBitEnc (pairBitEnc natListBitEnc natListBitEnc) nat2Enc s).length ≤ 9 * W + 8 := by
    rw [pairBitEnc_length]; dsimp only [nat2Enc]; omega
  have hL : (TM2Spec.fst (pairBitEnc natListBitEnc natListBitEnc) nat2Enc).timeOf s ≤ 40 * W + 40 ∧
      (TM2Spec.fst (pairBitEnc natListBitEnc natListBitEnc) nat2Enc).spaceOf s ≤ 30 * W + 30 :=
    ⟨by rw [tm2Spec_fst_timeOf]; dsimp only [nat2Enc]; omega,
     by rw [tm2Spec_fst_spaceOf]; dsimp only [nat2Enc]; omega⟩
  have hQs := comp_ts_poly _ (TM2Spec.fst natListBitEnc natListBitEnc) s hL
    ⟨by rw [tm2Spec_fst_timeOf]; omega, by rw [tm2Spec_fst_spaceOf]; omega⟩
    (c₂ := 20) (s₂ := 20) (cT := 400) (cS := 200) (by omega) (by omega) (by norm_num) (by norm_num)
  have hRs := comp_ts_poly _ (TM2Spec.snd natListBitEnc natListBitEnc) s hL
    ⟨by rw [tm2Spec_snd_timeOf]; omega, by rw [tm2Spec_snd_spaceOf]; omega⟩
    (c₂ := 20) (s₂ := 20) (cT := 400) (cS := 200) (by omega) (by omega) (by norm_num) (by norm_num)
  have hQTl := comp_ts_poly _ tmNatListTail s hQs
    ⟨le_trans (tmNatListTail_cost _).1 (by omega), le_trans (tmNatListTail_cost _).2 (by omega)⟩
    (c₂ := 300) (s₂ := 100) (cT := 1800) (cS := 500) (by omega) (by omega) (by norm_num) (by norm_num)
  have hRTl := comp_ts_poly _ tmNatListTail s hRs
    ⟨le_trans (tmNatListTail_cost _).1 (by omega), le_trans (tmNatListTail_cost _).2 (by omega)⟩
    (c₂ := 300) (s₂ := 100) (cT := 1800) (cS := 500) (by omega) (by omega) (by norm_num) (by norm_num)
  exact pair_ts_poly _ _ s hQTl hRTl (cT := 10 ^ 4) (cS := 2 * 10 ^ 3)
    (by dsimp only [crtStateEnc]; omega) (by dsimp only [crtStateEnc]; omega) (by norm_num) (by norm_num)

attribute [irreducible] tmCrtStepTails

private noncomputable def tmCrtStepMX :
    TM2Spec crtStateEnc nat2Enc (fun s => (s.2.1 * s.1.1.headD 0, s.2.2 + crtK s * s.2.1)) :=
  let mL := TM2Spec.fst (pairBitEnc natListBitEnc natListBitEnc) nat2Enc
  let mR := TM2Spec.snd (pairBitEnc natListBitEnc natListBitEnc) nat2Enc
  let mQ := TM2Spec.comp (TM2Spec.comp mL (TM2Spec.fst natListBitEnc natListBitEnc)) tmNatListHeadD
  let mM := TM2Spec.comp mR (TM2Spec.fst natEnc natEnc)
  let mX := TM2Spec.comp mR (TM2Spec.snd natEnc natEnc)
  let mM' := TM2Spec.comp (TM2Spec.pair mM mQ) tmSchoolMul
  let mKM := TM2Spec.comp (TM2Spec.pair tmCrtK mM) tmSchoolMul
  let mX' := TM2Spec.comp (TM2Spec.pair mX mKM) tmNatAdd
  TM2Spec.pair mM' mX'

private lemma tmCrtStepMX_cost (s : (List ℕ × List ℕ) × (ℕ × ℕ)) :
    tmCrtStepMX.timeOf s ≤
      5 * 10 ^ 24 * ((natListBitEnc s.1.1).length + (natListBitEnc s.1.2).length +
        (natEnc s.2.1).length + (natEnc s.2.2).length + 1) ^ 3 + 5 * 10 ^ 24 ∧
    tmCrtStepMX.spaceOf s ≤
      6 * 10 ^ 8 * ((natListBitEnc s.1.1).length + (natListBitEnc s.1.2).length +
        (natEnc s.2.1).length + (natEnc s.2.2).length + 1) + 6 * 10 ^ 8 := by
  dsimp only [tmCrtStepMX]
  set W := (natListBitEnc s.1.1).length + (natListBitEnc s.1.2).length +
    (natEnc s.2.1).length + (natEnc s.2.2).length + 1
  have hW1 : 1 ≤ W := by omega
  have hWsq : W ≤ W ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left W hW1
  have hW23 : W ^ 2 ≤ W ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right (W ^ 2) hW1
  have hW3 : W ≤ W ^ 3 := le_trans hWsq hW23
  have h1W : (natListBitEnc s.1.1).length ≤ W := by omega
  have h2W : (natListBitEnc s.1.2).length ≤ W := by omega
  have hMW : (natEnc s.2.1).length ≤ W := by omega
  have hXW : (natEnc s.2.2).length ≤ W := by omega
  have hqW : (natEnc (s.1.1.headD 0)).length ≤ W := le_trans (natEnc_headD_le_list s.1.1) h1W
  have hKL : (natEnc (crtK s)).length ≤ W := le_trans (crtK_len_le s) hqW
  have hM'L : (natEnc (s.2.1 * s.1.1.headD 0)).length ≤ 2 * W := by
    have := natEnc_length_mul_le s.2.1 (s.1.1.headD 0); omega
  have hKML : (natEnc (crtK s * s.2.1)).length ≤ 2 * W := by
    have := natEnc_length_mul_le (crtK s) s.2.1; omega
  have hX'L : (natEnc (s.2.2 + crtK s * s.2.1)).length ≤ 3 * W + 1 := by
    have := natEnc_length_add_le s.2.2 (crtK s * s.2.1); omega
  have hLL : (pairBitEnc natListBitEnc natListBitEnc s.1).length ≤ 3 * W + 2 := by
    rw [pairBitEnc_length]; omega
  have hRL : (pairBitEnc natEnc natEnc s.2).length ≤ 3 * W + 2 := by rw [pairBitEnc_length]; omega
  have hsL : (pairBitEnc (pairBitEnc natListBitEnc natListBitEnc) nat2Enc s).length ≤ 9 * W + 8 := by
    rw [pairBitEnc_length]; dsimp only [nat2Enc]; omega
  have hsL12 : (crtStateEnc s).length ≤ 12 * W + 10 := by dsimp only [crtStateEnc]; omega
  have hsL15 : (crtStateEnc s).length ≤ 15 * W + 12 := by omega
  have hKL15 : (natEnc (crtK s)).length ≤ 15 * W + 12 := by omega
  have hMW15 : (natEnc s.2.1).length ≤ 15 * W + 12 := by omega
  have hXW15 : (natEnc s.2.2).length ≤ 15 * W + 12 := by omega
  have hM'L15 : (natEnc (s.2.1 * s.1.1.headD 0)).length ≤ 15 * W + 12 := by omega
  have hKML15 : (natEnc (crtK s * s.2.1)).length ≤ 15 * W + 12 := by omega
  have hX'L15 : (natEnc (s.2.2 + crtK s * s.2.1)).length ≤ 15 * W + 12 := by omega
  have hKMP_L : (nat2Enc (crtK s, s.2.1)).length ≤ 15 * W + 12 := by rw [nat2Enc_len]; dsimp only; omega
  have hX'P_L : (nat2Enc (s.2.2, crtK s * s.2.1)).length ≤ 15 * W + 12 := by rw [nat2Enc_len]; dsimp only; omega
  have hAddX : tmNatAdd.timeOf (s.2.2, crtK s * s.2.1) ≤ 50 * W ^ 3 + 50 ∧
      tmNatAdd.spaceOf (s.2.2, crtK s * s.2.1) ≤ 50 * W + 50 :=
    ⟨le_trans (tmNatAdd_timeOf_le _) (by dsimp only; omega),
     le_trans (tmNatAdd_spaceOf_le _) (by dsimp only; omega)⟩
  have hL : (TM2Spec.fst (pairBitEnc natListBitEnc natListBitEnc) nat2Enc).timeOf s ≤ 40 * W ^ 3 + 40 ∧
      (TM2Spec.fst (pairBitEnc natListBitEnc natListBitEnc) nat2Enc).spaceOf s ≤ 30 * W + 30 :=
    ⟨by rw [tm2Spec_fst_timeOf]; dsimp only [nat2Enc] at hRL ⊢; omega,
     by rw [tm2Spec_fst_spaceOf]; dsimp only [nat2Enc] at hRL ⊢; omega⟩
  have hR : (TM2Spec.snd (pairBitEnc natListBitEnc natListBitEnc) nat2Enc).timeOf s ≤ 40 * W ^ 3 + 40 ∧
      (TM2Spec.snd (pairBitEnc natListBitEnc natListBitEnc) nat2Enc).spaceOf s ≤ 30 * W + 30 :=
    ⟨by rw [tm2Spec_snd_timeOf]; dsimp only [nat2Enc] at hRL ⊢; omega,
     by rw [tm2Spec_snd_spaceOf]; dsimp only [nat2Enc] at hRL ⊢; omega⟩
  have hQs := comp_ts_poly _ (TM2Spec.fst natListBitEnc natListBitEnc) s hL
    ⟨by rw [tm2Spec_fst_timeOf]; omega, by rw [tm2Spec_fst_spaceOf]; omega⟩
    (c₂ := 20) (s₂ := 20) (cT := 400) (cS := 200) (by omega) (by omega) (by norm_num) (by norm_num)
  have hQ := comp_ts_poly _ tmNatListHeadD s hQs
    ⟨le_trans (tmNatListHeadD_cost _).1 (by omega), le_trans (tmNatListHeadD_cost _).2 (by omega)⟩
    (c₂ := 300) (s₂ := 100) (cT := 1800) (cS := 500) (by omega) (by omega) (by norm_num) (by norm_num)
  have hM := comp_ts_poly _ (TM2Spec.fst natEnc natEnc) s hR
    ⟨by rw [tm2Spec_fst_timeOf]; omega, by rw [tm2Spec_fst_spaceOf]; omega⟩
    (c₂ := 20) (s₂ := 20) (cT := 400) (cS := 200) (by omega) (by omega) (by norm_num) (by norm_num)
  have hX := comp_ts_poly _ (TM2Spec.snd natEnc natEnc) s hR
    ⟨by rw [tm2Spec_snd_timeOf]; omega, by rw [tm2Spec_snd_spaceOf]; omega⟩
    (c₂ := 20) (s₂ := 20) (cT := 400) (cS := 200) (by omega) (by omega) (by norm_num) (by norm_num)
  have hMulB : ∀ a b : ℕ, (natEnc a).length ≤ W → (natEnc b).length ≤ W →
      tmSchoolMul.timeOf (a, b) ≤ 2 * 10 ^ 7 * W ^ 3 + 2 * 10 ^ 7 ∧
      tmSchoolMul.spaceOf (a, b) ≤ 50000 * W + 50000 := by
    intro a b ha hb
    have h1 := tmSchoolMul_timeOf_le (a, b); have h2 := tmSchoolMul_spaceOf_le (a, b)
    dsimp only at h1 h2
    have hle : (natEnc a).length + (natEnc b).length + 1 ≤ 3 * W := by omega
    have hsq : ((natEnc a).length + (natEnc b).length + 1) ^ 2 ≤ 9 * W ^ 3 := by
      have h0 := Nat.pow_le_pow_left hle 2; have heq : (3 * W) ^ 2 = 9 * W ^ 2 := by ring
      exact le_trans (by rwa [heq] at h0) (Nat.mul_le_mul_left 9 hW23)
    refine ⟨le_trans h1 ?_, le_trans h2 ?_⟩
    · refine Nat.add_le_add (le_trans (Nat.mul_le_mul_left _ hsq) ?_) (by norm_num)
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right (W ^ 3) (by norm_num)
    · refine Nat.add_le_add (le_trans (Nat.mul_le_mul_left _ hle) ?_) (by norm_num)
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right W (by norm_num)
  have hM'P := pair_ts_poly _ _ s hM hQ (cT := 5000) (cS := 900) (by omega) (by omega) (by norm_num) (by norm_num)
  have hM' := comp_ts_poly _ tmSchoolMul s hM'P (hMulB _ _ hMW hqW) (cT := 5 * 10 ^ 7) (cS := 60000)
    (by rw [nat2Enc_len]; dsimp only; omega) (by rw [nat2Enc_len]; dsimp only; omega) (by norm_num) (by norm_num)
  have hKMP := pair_ts_poly tmCrtK _ s (tmCrtK_cost s) hM (cT := 2 * 10 ^ 23) (cS := 4 * 10 ^ 8)
    (hl_pair_t hW3 hsL12 hKL15 hMW15) (hl_pair_s hsL15 hKL15 hMW15) (by norm_num) (by norm_num)
  have hKM := comp_ts_poly _ tmSchoolMul s hKMP (hMulB _ _ hKL hMW) (cT := 5 * 10 ^ 23) (cS := 45 * 10 ^ 7)
    (hl_comp_t hW3 hsL15 hKMP_L hKML15) (hl_comp_s hsL15 hKMP_L hKML15) (by norm_num) (by norm_num)
  have hX'P := pair_ts_poly _ _ s hX hKM (cT := 11 * 10 ^ 23) (cS := 5 * 10 ^ 8)
    (hl_pair_t hW3 hsL12 hXW15 hKML15) (hl_pair_s hsL15 hXW15 hKML15) (by norm_num) (by norm_num)
  have hX' := comp_ts_poly _ tmNatAdd s hX'P hAddX (cT := 23 * 10 ^ 23) (cS := 55 * 10 ^ 7)
    (hl_comp_t hW3 hsL15 hX'P_L hX'L15) (hl_comp_s hsL15 hX'P_L hX'L15) (by norm_num) (by norm_num)
  exact pair_ts_poly _ _ s hM' hX' (cT := 5 * 10 ^ 24) (cS := 6 * 10 ^ 8)
    (hl_pair_t hW3 hsL12 hM'L15 hX'L15) (hl_pair_s hsL15 hM'L15 hX'L15) (by norm_num) (by norm_num)

attribute [irreducible] tmCrtStepMX

noncomputable def tmCrtStepNext :
    TM2Spec crtStateEnc (sumBitEnc crtStateEnc nat2Enc)
      (fun s => .inl ((s.1.1.tail, s.1.2.tail), (s.2.1 * s.1.1.headD 0, s.2.2 + crtK s * s.2.1))) :=
  TM2Spec.comp (TM2Spec.pair tmCrtStepTails tmCrtStepMX) (tmInl crtStateEnc nat2Enc)

lemma tmCrtStepNext_cost (s : (List ℕ × List ℕ) × (ℕ × ℕ)) :
    tmCrtStepNext.timeOf s ≤
      3 * 10 ^ 25 * ((natListBitEnc s.1.1).length + (natListBitEnc s.1.2).length +
        (natEnc s.2.1).length + (natEnc s.2.2).length + 1) ^ 3 + 3 * 10 ^ 25 ∧
    tmCrtStepNext.spaceOf s ≤
      8 * 10 ^ 8 * ((natListBitEnc s.1.1).length + (natListBitEnc s.1.2).length +
        (natEnc s.2.1).length + (natEnc s.2.2).length + 1) + 8 * 10 ^ 8 := by
  dsimp only [tmCrtStepNext]
  set W := (natListBitEnc s.1.1).length + (natListBitEnc s.1.2).length +
    (natEnc s.2.1).length + (natEnc s.2.2).length + 1
  have hW1 : 1 ≤ W := by omega
  have hWsq : W ≤ W ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left W hW1
  have hW23 : W ^ 2 ≤ W ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right (W ^ 2) hW1
  have hW3 : W ≤ W ^ 3 := le_trans hWsq hW23
  have h1W : (natListBitEnc s.1.1).length ≤ W := by omega
  have h2W : (natListBitEnc s.1.2).length ≤ W := by omega
  have hMW : (natEnc s.2.1).length ≤ W := by omega
  have hXW : (natEnc s.2.2).length ≤ W := by omega
  have hqW : (natEnc (s.1.1.headD 0)).length ≤ W := le_trans (natEnc_headD_le_list s.1.1) h1W
  have hqtW : (natListBitEnc s.1.1.tail).length ≤ W := le_trans (natListBitEnc_tail_le s.1.1) h1W
  have hrtW : (natListBitEnc s.1.2.tail).length ≤ W := le_trans (natListBitEnc_tail_le s.1.2) h2W
  have hKL : (natEnc (crtK s)).length ≤ W := le_trans (crtK_len_le s) hqW
  have hM'L : (natEnc (s.2.1 * s.1.1.headD 0)).length ≤ 2 * W := by
    have := natEnc_length_mul_le s.2.1 (s.1.1.headD 0); omega
  have hX'L : (natEnc (s.2.2 + crtK s * s.2.1)).length ≤ 3 * W + 1 := by
    have := natEnc_length_add_le s.2.2 (crtK s * s.2.1)
    have := natEnc_length_mul_le (crtK s) s.2.1; omega
  have hsL : (crtStateEnc s).length ≤ 9 * W + 8 := by
    simp only [crtStateEnc, pairBitEnc_length]; omega
  have hsL12 : (crtStateEnc s).length ≤ 12 * W + 10 := by omega
  have hsL15 : (crtStateEnc s).length ≤ 15 * W + 12 := by omega
  have hTlL15 : (pairBitEnc natListBitEnc natListBitEnc (s.1.1.tail, s.1.2.tail)).length ≤ 15 * W + 12 := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hMXL15 : (nat2Enc (s.2.1 * s.1.1.headD 0, s.2.2 + crtK s * s.2.1)).length ≤ 15 * W + 12 := by
    rw [nat2Enc_len]; dsimp only; omega
  have hNxL : (crtStateEnc ((s.1.1.tail, s.1.2.tail), (s.2.1 * s.1.1.headD 0, s.2.2 + crtK s * s.2.1))).length ≤
      14 * W + 11 := by
    simp only [crtStateEnc, pairBitEnc_length]; omega
  have hNxL15 : (crtStateEnc ((s.1.1.tail, s.1.2.tail), (s.2.1 * s.1.1.headD 0, s.2.2 + crtK s * s.2.1))).length ≤
      15 * W + 12 := by omega
  have hInlL15 : (sumBitEnc crtStateEnc nat2Enc
      (.inl ((s.1.1.tail, s.1.2.tail), (s.2.1 * s.1.1.headD 0, s.2.2 + crtK s * s.2.1)))).length ≤
      15 * W + 12 := by rw [sumBitEnc_inl_len]; omega
  have hInlC : (tmInl crtStateEnc nat2Enc).timeOf
      ((s.1.1.tail, s.1.2.tail), (s.2.1 * s.1.1.headD 0, s.2.2 + crtK s * s.2.1)) ≤ 100 * W ^ 3 + 100 ∧
      (tmInl crtStateEnc nat2Enc).spaceOf
      ((s.1.1.tail, s.1.2.tail), (s.2.1 * s.1.1.headD 0, s.2.2 + crtK s * s.2.1)) ≤ 100 * W + 100 :=
    ⟨le_trans (tmInl_timeOf_le _ _ _) (by omega), le_trans (tmInl_spaceOf_le _ _ _) (by omega)⟩
  have hTails : tmCrtStepTails.timeOf s ≤ 10 ^ 4 * W ^ 3 + 10 ^ 4 ∧
      tmCrtStepTails.spaceOf s ≤ 2 * 10 ^ 3 * W + 2 * 10 ^ 3 :=
    ⟨le_trans (tmCrtStepTails_cost s).1 (Nat.add_le_add (Nat.mul_le_mul_left _ hW3) le_rfl),
     (tmCrtStepTails_cost s).2⟩
  have hStateP := pair_ts_poly tmCrtStepTails tmCrtStepMX s hTails (tmCrtStepMX_cost s)
    (cT := 11 * 10 ^ 24) (cS := 7 * 10 ^ 8)
    (hl_pair_t hW3 hsL12 hTlL15 hMXL15) (hl_pair_s hsL15 hTlL15 hMXL15) (by norm_num) (by norm_num)
  exact comp_ts_poly _ (tmInl crtStateEnc nat2Enc) s hStateP hInlC (cT := 3 * 10 ^ 25) (cS := 8 * 10 ^ 8)
    (hl_comp_t hW3 hsL15 hNxL15 hInlL15) (hl_comp_s hsL15 hNxL15 hInlL15) (by norm_num) (by norm_num)

attribute [irreducible] tmCrtStepNext

end PrimeDirichletTM2.TM2.ArithSubroutines
