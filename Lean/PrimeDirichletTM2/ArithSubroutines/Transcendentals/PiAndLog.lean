import PrimeDirichletTM2.ArithSubroutines.Transcendentals.PiAndLogCore

/-!
# Certified Fixed-Point `π`, `log 2`, `log (3/2)`, and `log m` on `FinTM2` (`Transcendentals.PiAndLog`)

Re-exports all analytic specs (`PiAndLogSpec`) and constant-series machines (`PiAndLogCore`:
`tmFixedConstSeries`, `tmLog2Fixed`, `tmLogThreeHalvesFixed`, `tmPiFixed`) and adds
`[irreducible]` `tmLogSmallFixed` (`log m` for `m ≥ 1` in `O((B + |m| + 1)^3)` time and
`O(B + |m| + 1)` space).
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines

namespace PrimeDirichletTM2.TM2.ArithSubroutines.Transcendentals

set_option Elab.async false

private def lsL (m : ℕ) : ℕ := (natEnc m).length
private def lsB0 (m B : ℕ) : ℕ := B + lsL m
private def lsB' (m B : ℕ) : ℕ := 2 * lsB0 m B + 20
private def lsK (m B : ℕ) : ℕ := lsB0 m B + 10
private def lsG (m B : ℕ) : ℕ := B + 2 * lsL m + 20
private def lsNum (m : ℕ) : ℕ := m - 2 ^ (lsL m - 1)
private def lsDen (m : ℕ) : ℕ := m + 2 ^ (lsL m - 1)

private lemma lsB'_eq (m B : ℕ) : lsB' m B = 2 * (B + (natEnc m).length) + 20 := rfl
private lemma lsK_eq (m B : ℕ) : lsK m B = B + (natEnc m).length + 10 := rfl

attribute [irreducible] lsB' lsK

private noncomputable def tmLogSmallParams :
    TM2Spec nat2Enc nat4Enc
      (fun p : ℕ × ℕ => ((lsL p.1 - 1, lsB' p.1 p.2), (lsK p.1 p.2, lsG p.1 p.2))) :=
  let mL := TM2Spec.comp (TM2Spec.fst natEnc natEnc) tmNatBitLen
  let mE := TM2Spec.comp mL (tmSubConst 1)
  let mB0 := TM2Spec.comp (TM2Spec.pair (TM2Spec.snd natEnc natEnc) mL) tmNatAdd
  let mB' := TM2Spec.comp (TM2Spec.comp mB0 tmNatShiftL1) (tmAddConst 20)
  let mK := TM2Spec.comp mB0 (tmAddConst 10)
  let mG := TM2Spec.comp
    (TM2Spec.comp (TM2Spec.pair (TM2Spec.snd natEnc natEnc) (TM2Spec.comp mL tmNatShiftL1)) tmNatAdd)
    (tmAddConst 20)
  let m := TM2Spec.pair (TM2Spec.pair mE mB') (TM2Spec.pair mK mG)
  m.weaken (fun p => by dsimp only [lsL, lsG]; rw [lsB'_eq, lsK_eq]) m.timeOf m.spaceOf
    (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmLogSmallParams_cost (p : ℕ × ℕ) :
    let N := p.2 + (natEnc p.1).length + 1
    tmLogSmallParams.timeOf p ≤ 2 * 10 ^ 6 * N + 2 * 10 ^ 6 ∧
    tmLogSmallParams.spaceOf p ≤ 10 ^ 5 * N + 10 ^ 5 := by
  rcases p with ⟨m, B⟩
  dsimp only [tmLogSmallParams, TM2Spec.weaken]
  have h1L : (natEnc 1).length ≤ 1 := by decide
  have h10L : (natEnc 10).length ≤ 4 := by decide
  have h20L : (natEnc 20).length ≤ 5 := by decide
  have hBL : (natEnc B).length ≤ B := natEnc_length_le_self B
  have hLL : (natEnc (natEnc m).length).length ≤ (natEnc m).length := natEnc_length_le_self _
  have hEL : (natEnc ((natEnc m).length - 1)).length ≤ (natEnc m).length :=
    le_trans (natEnc_length_sub_le _ _) hLL
  have hB0L : (natEnc (B + (natEnc m).length)).length ≤ B + (natEnc m).length + 1 :=
    le_trans (natEnc_length_le_self _) (by omega)
  have h2B0L : (natEnc (2 * (B + (natEnc m).length))).length ≤ B + (natEnc m).length + 2 :=
    le_trans (natEnc_length_two_mul_le _) (by omega)
  have hB'L : (natEnc (2 * (B + (natEnc m).length) + 20)).length ≤ B + (natEnc m).length + 8 := by
    have := natEnc_length_add_le (2 * (B + (natEnc m).length)) 20; omega
  have hKL : (natEnc (B + (natEnc m).length + 10)).length ≤ B + (natEnc m).length + 6 := by
    have := natEnc_length_add_le (B + (natEnc m).length) 10; omega
  have h2LL : (natEnc (2 * (natEnc m).length)).length ≤ (natEnc m).length + 1 :=
    le_trans (natEnc_length_two_mul_le _) (by omega)
  have hB2LL : (natEnc (B + 2 * (natEnc m).length)).length ≤ 2 * (B + (natEnc m).length + 1) + 2 := by
    have := natEnc_length_add_le B (2 * (natEnc m).length); omega
  have hGL : (natEnc (B + 2 * (natEnc m).length + 20)).length ≤ 2 * (B + (natEnc m).length + 1) + 8 := by
    have := natEnc_length_add_le (B + 2 * (natEnc m).length) 20; omega
  have hpL : (pairBitEnc natEnc natEnc (m, B)).length ≤ 3 * (B + (natEnc m).length + 1) + 2 := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hFst : (TM2Spec.fst natEnc natEnc).timeOf (m, B) ≤ 20 * (B + (natEnc m).length + 1) + 20 ∧
      (TM2Spec.fst natEnc natEnc).spaceOf (m, B) ≤ 20 * (B + (natEnc m).length + 1) + 20 :=
    ⟨by rw [tm2Spec_fst_timeOf]; dsimp only; omega, by rw [tm2Spec_fst_spaceOf]; dsimp only; omega⟩
  have hSnd : (TM2Spec.snd natEnc natEnc).timeOf (m, B) ≤ 20 * (B + (natEnc m).length + 1) + 20 ∧
      (TM2Spec.snd natEnc natEnc).spaceOf (m, B) ≤ 20 * (B + (natEnc m).length + 1) + 20 :=
    ⟨by rw [tm2Spec_snd_timeOf]; dsimp only; omega, by rw [tm2Spec_snd_spaceOf]; dsimp only; omega⟩
  have hL := comp_ts_big (c₂ := 30) (s₂ := 30) (cT := 3000) (cS := 1500) _ tmNatBitLen (m, B) hFst
    ⟨le_trans (tmNatBitLen_timeOf_le m) (by omega), le_trans (tmNatBitLen_spaceOf_le m) (by omega)⟩
    (by dsimp only; omega) (by dsimp only; omega) (by norm_num) (by norm_num)
  have hE := comp_ts_big (c₂ := 500) (s₂ := 200) (cT := 10 ^ 4) (cS := 3000) _ (tmSubConst 1) (m, B) hL
    ⟨le_trans (tmSubConst_cost 1 (natEnc m).length).1 (by omega),
     le_trans (tmSubConst_cost 1 (natEnc m).length).2 (by omega)⟩
    (by dsimp only; omega) (by dsimp only; omega) (by norm_num) (by norm_num)
  have hB0P := pair_ts_big (cT := 10 ^ 4) (cS := 3000) _ _ (m, B) hSnd hL
    (by dsimp only; omega) (by dsimp only; omega) (by norm_num) (by norm_num)
  have hB0 := comp_ts_big (c₂ := 100) (s₂ := 100) (cT := 25000) (cS := 5000) _ tmNatAdd (m, B) hB0P
    ⟨le_trans (tmNatAdd_timeOf_le (B, (natEnc m).length)) (by dsimp only; omega),
     le_trans (tmNatAdd_spaceOf_le (B, (natEnc m).length)) (by dsimp only; omega)⟩
    (by simp only [pairBitEnc_length]; omega)
    (by simp only [pairBitEnc_length]; omega) (by norm_num) (by norm_num)
  have h2B0 := comp_ts_big (c₂ := 100) (s₂ := 100) (cT := 6 * 10 ^ 4) (cS := 7000) _ tmNatShiftL1 (m, B) hB0
    ⟨le_trans (tmNatShiftL1_timeOf_le (B + (natEnc m).length)) (by omega),
     le_trans (tmNatShiftL1_spaceOf_le (B + (natEnc m).length)) (by omega)⟩
    (by dsimp only; omega) (by dsimp only; omega) (by norm_num) (by norm_num)
  have hB' := comp_ts_big (c₂ := 1000) (s₂ := 500) (cT := 15 * 10 ^ 4) (cS := 10 ^ 4) _ (tmAddConst 20) (m, B) h2B0
    ⟨le_trans (tmAddConst_cost 20 (2 * (B + (natEnc m).length))).1 (by omega),
     le_trans (tmAddConst_cost 20 (2 * (B + (natEnc m).length))).2 (by omega)⟩
    (by dsimp only; omega) (by dsimp only; omega) (by norm_num) (by norm_num)
  have hK := comp_ts_big (c₂ := 1000) (s₂ := 500) (cT := 6 * 10 ^ 4) (cS := 8000) _ (tmAddConst 10) (m, B) hB0
    ⟨le_trans (tmAddConst_cost 10 (B + (natEnc m).length)).1 (by omega),
     le_trans (tmAddConst_cost 10 (B + (natEnc m).length)).2 (by omega)⟩
    (by dsimp only; omega) (by dsimp only; omega) (by norm_num) (by norm_num)
  have h2L := comp_ts_big (c₂ := 100) (s₂ := 100) (cT := 10 ^ 4) (cS := 3000) _ tmNatShiftL1 (m, B) hL
    ⟨le_trans (tmNatShiftL1_timeOf_le (natEnc m).length) (by omega),
     le_trans (tmNatShiftL1_spaceOf_le (natEnc m).length) (by omega)⟩
    (by dsimp only; omega) (by dsimp only; omega) (by norm_num) (by norm_num)
  have hB2LP := pair_ts_big (cT := 25000) (cS := 5000) _ _ (m, B) hSnd h2L
    (by dsimp only; omega) (by dsimp only; omega) (by norm_num) (by norm_num)
  have hB2L := comp_ts_big (c₂ := 100) (s₂ := 100) (cT := 6 * 10 ^ 4) (cS := 7000) _ tmNatAdd (m, B) hB2LP
    ⟨le_trans (tmNatAdd_timeOf_le (B, 2 * (natEnc m).length)) (by dsimp only; omega),
     le_trans (tmNatAdd_spaceOf_le (B, 2 * (natEnc m).length)) (by dsimp only; omega)⟩
    (by simp only [pairBitEnc_length]; omega)
    (by simp only [pairBitEnc_length]; omega) (by norm_num) (by norm_num)
  have hG := comp_ts_big (c₂ := 1000) (s₂ := 500) (cT := 15 * 10 ^ 4) (cS := 10 ^ 4) _ (tmAddConst 20) (m, B) hB2L
    ⟨le_trans (tmAddConst_cost 20 (B + 2 * (natEnc m).length)).1 (by omega),
     le_trans (tmAddConst_cost 20 (B + 2 * (natEnc m).length)).2 (by omega)⟩
    (by dsimp only; omega) (by dsimp only; omega) (by norm_num) (by norm_num)
  have hEB' := pair_ts_big (cT := 35 * 10 ^ 4) (cS := 2 * 10 ^ 4) _ _ (m, B) hE hB'
    (by dsimp only; omega) (by dsimp only; omega) (by norm_num) (by norm_num)
  have hKG := pair_ts_big (cT := 45 * 10 ^ 4) (cS := 2 * 10 ^ 4) _ _ (m, B) hK hG
    (by dsimp only; omega) (by dsimp only; omega) (by norm_num) (by norm_num)
  exact pair_ts_big (cT := 2 * 10 ^ 6) (cS := 10 ^ 5) _ _ (m, B) hEB' hKG
    (by simp only [pairBitEnc_length]; omega)
    (by simp only [pairBitEnc_length]; omega) (by norm_num) (by norm_num)

attribute [irreducible] tmLogSmallParams

private lemma ls_len_bounds (m B : ℕ) :
    let N := B + (natEnc m).length + 1
    (natEnc (lsL m - 1)).length ≤ N ∧
    (natEnc (lsB' m B)).length ≤ N + 8 ∧
    (natEnc (lsK m B)).length ≤ N + 6 ∧
    (natEnc (lsG m B)).length ≤ 2 * N + 8 ∧
    (natEnc (2 ^ (lsL m - 1))).length ≤ N ∧
    (natEnc (lsNum m)).length ≤ N ∧
    (natEnc (lsDen m)).length ≤ 2 * N ∧
    (natEnc (2 ^ lsB' m B)).length ≤ 2 * N + 20 := by
  intro N
  have h10L : (natEnc 10).length ≤ 4 := by decide
  have h20L : (natEnc 20).length ≤ 5 := by decide
  have hBL : (natEnc B).length ≤ B := natEnc_length_le_self B
  have hEL : (natEnc (lsL m - 1)).length ≤ N := by
    dsimp only [lsL, N]; exact le_trans (natEnc_length_sub_le _ _) (le_trans (natEnc_length_le_self _) (by omega))
  have hB'L : (natEnc (lsB' m B)).length ≤ N + 8 := by
    rw [lsB'_eq]; dsimp only [N]
    have := natEnc_length_add_le (2 * (B + (natEnc m).length)) 20
    have := natEnc_length_two_mul_le (B + (natEnc m).length)
    have := natEnc_length_le_self (B + (natEnc m).length); omega
  have hKL : (natEnc (lsK m B)).length ≤ N + 6 := by
    rw [lsK_eq]; dsimp only [N]
    have := natEnc_length_add_le (B + (natEnc m).length) 10
    have := natEnc_length_le_self (B + (natEnc m).length); omega
  have hGL : (natEnc (lsG m B)).length ≤ 2 * N + 8 := by
    dsimp only [lsG, lsL, N]
    have := natEnc_length_add_le (B + 2 * (natEnc m).length) 20
    have := natEnc_length_add_le B (2 * (natEnc m).length)
    have := natEnc_length_two_mul_le (natEnc m).length
    have := natEnc_length_le_self (natEnc m).length; omega
  have hp2L : (natEnc (2 ^ (lsL m - 1))).length ≤ N := by
    dsimp only [lsL, N]; exact le_trans (natEnc_length_two_pow_le _) (by omega)
  have hnumL : (natEnc (lsNum m)).length ≤ N := by
    dsimp only [lsNum, lsL, N]; exact le_trans (natEnc_length_sub_le _ _) (by omega)
  have hdenL : (natEnc (lsDen m)).length ≤ 2 * N := by
    dsimp only [lsDen, lsL, N]; have := natEnc_length_add_le m (2 ^ ((natEnc m).length - 1))
    have := natEnc_length_two_pow_le ((natEnc m).length - 1); omega
  have h2B'L : (natEnc (2 ^ lsB' m B)).length ≤ 2 * N + 20 := by
    rw [lsB'_eq]; dsimp only [N]; exact le_trans (natEnc_length_two_pow_le _) (by omega)
  exact ⟨hEL, hB'L, hKL, hGL, hp2L, hnumL, hdenL, h2B'L⟩

private noncomputable def tmLogSmallNumDen :
    TM2Spec nat2Enc nat2Enc (fun p : ℕ × ℕ => (lsNum p.1, lsDen p.1)) :=
  let mM := TM2Spec.fst natEnc natEnc
  let mP2 := TM2Spec.comp (TM2Spec.comp tmLogSmallParams tmP4_1) tmTwoPow
  let mMP2 := TM2Spec.pair mM mP2
  let m := TM2Spec.pair (TM2Spec.comp mMP2 tmNatSub) (TM2Spec.comp mMP2 tmNatAdd)
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmLogSmallNumDen_cost (p : ℕ × ℕ) :
    let N := p.2 + (natEnc p.1).length + 1
    tmLogSmallNumDen.timeOf p ≤ 35 * 10 ^ 7 * N ^ 3 + 35 * 10 ^ 7 ∧
    tmLogSmallNumDen.spaceOf p ≤ 2 * 10 ^ 6 * N + 2 * 10 ^ 6 := by
  rcases p with ⟨m, B⟩
  dsimp only [tmLogSmallNumDen, TM2Spec.weaken]
  have hN1 : 1 ≤ B + (natEnc m).length + 1 := by omega
  have hNsq : B + (natEnc m).length + 1 ≤ (B + (natEnc m).length + 1) ^ 2 := by
    rw [sq]; exact Nat.le_mul_of_pos_left _ hN1
  have hNcu : (B + (natEnc m).length + 1) ^ 2 ≤ (B + (natEnc m).length + 1) ^ 3 := by
    rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hN1
  have hN_cu : B + (natEnc m).length + 1 ≤ (B + (natEnc m).length + 1) ^ 3 := le_trans hNsq hNcu
  have hb := ls_len_bounds m B; dsimp only at hb
  rcases hb with ⟨hEL, hB'L, hKL, hGL, hp2L, hnumL, hdenL, _⟩
  have hBL : (natEnc B).length ≤ B := natEnc_length_le_self B
  have hpL : (nat2Enc (m, B)).length ≤ 3 * (B + (natEnc m).length + 1) + 2 := by
    rw [nat2Enc_len]; dsimp only; omega
  have hpL' : (pairBitEnc natEnc natEnc (m, B)).length ≤ 3 * (B + (natEnc m).length + 1) + 2 := hpL
  have hParL : (nat4Enc ((lsL m - 1, lsB' m B), (lsK m B, lsG m B))).length ≤
      16 * (B + (natEnc m).length + 1) + 60 := by rw [nat4Enc_len]; dsimp only; omega
  have hL_p4_t : 4 * (nat2Enc (m, B)).length + 4 * (nat4Enc ((lsL m - 1, lsB' m B), (lsK m B, lsG m B))).length +
      4 * (natEnc (lsL m - 1)).length + 18 ≤ 2000 * (B + (natEnc m).length + 1) ^ 3 + 2000 := by omega
  have hL_p4_s : 2 * (nat2Enc (m, B)).length + (nat4Enc ((lsL m - 1, lsB' m B), (lsK m B, lsG m B))).length +
      2 * (natEnc (lsL m - 1)).length + 1 ≤ 1000 * (B + (natEnc m).length + 1) + 1000 := by omega
  have hL_p2_t : 4 * (nat2Enc (m, B)).length + 4 * (natEnc (lsL m - 1)).length +
      4 * (natEnc (2 ^ (lsL m - 1))).length + 18 ≤ 2000 * (B + (natEnc m).length + 1) ^ 3 + 2000 := by omega
  have hL_p2_s : 2 * (nat2Enc (m, B)).length + (natEnc (lsL m - 1)).length +
      2 * (natEnc (2 ^ (lsL m - 1))).length + 1 ≤ 1000 * (B + (natEnc m).length + 1) + 1000 := by omega
  have hL_mp_t : 6 * (pairBitEnc natEnc natEnc (m, B)).length + 4 * (natEnc m).length +
      4 * (natEnc (2 ^ (lsL m - 1))).length + 22 ≤ 2000 * (B + (natEnc m).length + 1) ^ 3 + 2000 := by omega
  have hL_mp_s : 3 * (pairBitEnc natEnc natEnc (m, B)).length + 3 * (natEnc m).length +
      2 * (natEnc (2 ^ (lsL m - 1))).length + 3 ≤ 1000 * (B + (natEnc m).length + 1) + 1000 := by omega
  have hL_sub_t : 4 * (pairBitEnc natEnc natEnc (m, B)).length + 4 * (pairBitEnc natEnc natEnc (m, 2 ^ (lsL m - 1))).length +
      4 * (natEnc (m - 2 ^ (lsL m - 1))).length + 18 ≤ 2000 * (B + (natEnc m).length + 1) ^ 3 + 2000 := by
    simp only [pairBitEnc_length]; dsimp only [lsNum] at hnumL ⊢; omega
  have hL_sub_s : 2 * (pairBitEnc natEnc natEnc (m, B)).length + (pairBitEnc natEnc natEnc (m, 2 ^ (lsL m - 1))).length +
      2 * (natEnc (m - 2 ^ (lsL m - 1))).length + 1 ≤ 1000 * (B + (natEnc m).length + 1) + 1000 := by
    simp only [pairBitEnc_length]; dsimp only [lsNum] at hnumL ⊢; omega
  have hL_add_t : 4 * (pairBitEnc natEnc natEnc (m, B)).length + 4 * (pairBitEnc natEnc natEnc (m, 2 ^ (lsL m - 1))).length +
      4 * (natEnc (m + 2 ^ (lsL m - 1))).length + 18 ≤ 2000 * (B + (natEnc m).length + 1) ^ 3 + 2000 := by
    simp only [pairBitEnc_length]; dsimp only [lsDen] at hdenL ⊢; omega
  have hL_add_s : 2 * (pairBitEnc natEnc natEnc (m, B)).length + (pairBitEnc natEnc natEnc (m, 2 ^ (lsL m - 1))).length +
      2 * (natEnc (m + 2 ^ (lsL m - 1))).length + 1 ≤ 1000 * (B + (natEnc m).length + 1) + 1000 := by
    simp only [pairBitEnc_length]; dsimp only [lsDen] at hdenL ⊢; omega
  have hL_nd_t : 6 * (pairBitEnc natEnc natEnc (m, B)).length + 4 * (natEnc (m - 2 ^ (lsL m - 1))).length +
      4 * (natEnc (m + 2 ^ (lsL m - 1))).length + 22 ≤ 2000 * (B + (natEnc m).length + 1) ^ 3 + 2000 := by
    dsimp only [lsNum, lsDen] at hnumL hdenL ⊢; omega
  have hL_nd_s : 3 * (pairBitEnc natEnc natEnc (m, B)).length + 3 * (natEnc (m - 2 ^ (lsL m - 1))).length +
      2 * (natEnc (m + 2 ^ (lsL m - 1))).length + 3 ≤ 1000 * (B + (natEnc m).length + 1) + 1000 := by
    dsimp only [lsNum, lsDen] at hnumL hdenL ⊢; omega
  have hPar : tmLogSmallParams.timeOf (m, B) ≤ 2 * 10 ^ 6 * (B + (natEnc m).length + 1) ^ 3 + 2 * 10 ^ 6 ∧
      tmLogSmallParams.spaceOf (m, B) ≤ 10 ^ 5 * (B + (natEnc m).length + 1) + 10 ^ 5 :=
    ⟨le_trans (tmLogSmallParams_cost (m, B)).1 (Nat.add_le_add (Nat.mul_le_mul_left _ hN_cu) le_rfl),
     (tmLogSmallParams_cost (m, B)).2⟩
  have hP4c := tmP4_cost ((lsL m - 1, lsB' m B), (lsK m B, lsG m B)); dsimp only at hP4c
  have hE := comp_ts_big (c₂ := 1500) (s₂ := 800) (cT := 5 * 10 ^ 6) (cS := 2 * 10 ^ 5) _ tmP4_1 (m, B) hPar
    ⟨le_trans hP4c.1.1 (by omega), le_trans hP4c.1.2 (by omega)⟩
    hL_p4_t hL_p4_s (by norm_num) (by norm_num)
  have hE_le : lsL m - 1 + 1 ≤ 1 * (B + (natEnc m).length + 1) := by dsimp only [lsL]; omega
  have hP2C : tmTwoPow.timeOf (lsL m - 1) ≤ 3 * 10 ^ 6 * (B + (natEnc m).length + 1) ^ 3 + 3 * 10 ^ 6 ∧
      tmTwoPow.spaceOf (lsL m - 1) ≤ 10 ^ 5 * (B + (natEnc m).length + 1) + 10 ^ 5 :=
    ⟨le_trans (tmTwoPow_cost _).1 (scale_sq_to_cube_le hN1 hE_le (by norm_num) (by norm_num)),
     le_trans (tmTwoPow_cost _).2 (scale_lin_le hE_le (by norm_num) (by norm_num))⟩
  have hP2 := comp_ts_big (cT := 17 * 10 ^ 6) (cS := 35 * 10 ^ 4) _ tmTwoPow (m, B) hE hP2C
    hL_p2_t hL_p2_s (by norm_num) (by norm_num)
  have hM : (TM2Spec.fst natEnc natEnc).timeOf (m, B) ≤ 20 * (B + (natEnc m).length + 1) ^ 3 + 20 ∧
      (TM2Spec.fst natEnc natEnc).spaceOf (m, B) ≤ 20 * (B + (natEnc m).length + 1) + 20 :=
    ⟨by rw [tm2Spec_fst_timeOf]; dsimp only; omega, by rw [tm2Spec_fst_spaceOf]; dsimp only; omega⟩
  have hMP2 := pair_ts_big (cT := 35 * 10 ^ 6) (cS := 4 * 10 ^ 5) _ _ (m, B) hM hP2
    hL_mp_t hL_mp_s (by norm_num) (by norm_num)
  have hNum := comp_ts_big (c₂ := 100) (s₂ := 100) (cT := 75 * 10 ^ 6) (cS := 5 * 10 ^ 5) _ tmNatSub (m, B) hMP2
    ⟨le_trans (tmNatSub_timeOf_le _) (by dsimp only; omega),
     le_trans (tmNatSub_spaceOf_le _) (by dsimp only; omega)⟩
    hL_sub_t hL_sub_s (by norm_num) (by norm_num)
  have hDen := comp_ts_big (c₂ := 100) (s₂ := 100) (cT := 75 * 10 ^ 6) (cS := 5 * 10 ^ 5) _ tmNatAdd (m, B) hMP2
    ⟨le_trans (tmNatAdd_timeOf_le _) (by dsimp only; omega),
     le_trans (tmNatAdd_spaceOf_le _) (by dsimp only; omega)⟩
    hL_add_t hL_add_s (by norm_num) (by norm_num)
  exact pair_ts_big (cT := 35 * 10 ^ 7) (cS := 2 * 10 ^ 6) _ _ (m, B) hNum hDen
    hL_nd_t hL_nd_s (by norm_num) (by norm_num)

attribute [irreducible] tmLogSmallNumDen

private noncomputable def tmLogSmallRemL :
    TM2Spec nat2Enc nat3Enc
      (fun p : ℕ × ℕ => (lsNum p.1 * lsNum p.1, (lsDen p.1 * lsDen p.1, 2))) :=
  let mNum := TM2Spec.comp tmLogSmallNumDen (TM2Spec.fst natEnc natEnc)
  let mDen := TM2Spec.comp tmLogSmallNumDen (TM2Spec.snd natEnc natEnc)
  let mNum2 := TM2Spec.comp (TM2Spec.pair mNum mNum) tmSchoolMul
  let mDen2 := TM2Spec.comp (TM2Spec.pair mDen mDen) tmSchoolMul
  let m := TM2Spec.pair mNum2 (TM2Spec.pair mDen2 (TM2Spec.const nat2Enc natEnc 2))
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma lin_le_2000 {a b c N N3 : ℕ} (hN : N ≤ N3)
    (ha : a ≤ 100 * N + 100) (hb : b ≤ 100 * N + 100) (hc : c ≤ 100 * N + 100) :
    (4 * a + 4 * b + 4 * c + 18 ≤ 2000 * N3 + 2000) ∧
    (2 * a + b + 2 * c + 1 ≤ 1000 * N + 1000) ∧
    (6 * a + 4 * b + 4 * c + 22 ≤ 2000 * N3 + 2000) ∧
    (3 * a + 3 * b + 2 * c + 3 ≤ 1000 * N + 1000) := by omega

private lemma tmLogSmallRemL_cost (p : ℕ × ℕ) :
    let N := p.2 + (natEnc p.1).length + 1
    tmLogSmallRemL.timeOf p ≤ 55 * 10 ^ 9 * N ^ 3 + 55 * 10 ^ 9 ∧
    tmLogSmallRemL.spaceOf p ≤ 16 * 10 ^ 6 * N + 16 * 10 ^ 6 := by
  rcases p with ⟨m, B⟩
  dsimp only [tmLogSmallRemL, TM2Spec.weaken]
  have hN1 : 1 ≤ B + (natEnc m).length + 1 := by omega
  have hNsq : B + (natEnc m).length + 1 ≤ (B + (natEnc m).length + 1) ^ 2 := by
    rw [sq]; exact Nat.le_mul_of_pos_left _ hN1
  have hNcu : (B + (natEnc m).length + 1) ^ 2 ≤ (B + (natEnc m).length + 1) ^ 3 := by
    rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hN1
  have hN_cu : B + (natEnc m).length + 1 ≤ (B + (natEnc m).length + 1) ^ 3 := le_trans hNsq hNcu
  have hb := ls_len_bounds m B; dsimp only at hb
  rcases hb with ⟨_, _, _, _, _, hnumL, hdenL, _⟩
  have h2L : (natEnc 2).length ≤ 2 := by decide
  have hBL : (natEnc B).length ≤ B := natEnc_length_le_self B
  have hpL0 : (nat2Enc (m, B)).length ≤ 3 * (B + (natEnc m).length + 1) + 2 := by
    rw [nat2Enc_len]; dsimp only; omega
  have hpL : (nat2Enc (m, B)).length ≤ 100 * (B + (natEnc m).length + 1) + 100 := by omega
  have hndL : (nat2Enc (lsNum m, lsDen m)).length ≤ 100 * (B + (natEnc m).length + 1) + 100 := by
    rw [nat2Enc_len]; dsimp only; omega
  have hnum100 : (natEnc (lsNum m)).length ≤ 100 * (B + (natEnc m).length + 1) + 100 := by omega
  have hden100 : (natEnc (lsDen m)).length ≤ 100 * (B + (natEnc m).length + 1) + 100 := by omega
  have h2_100 : (natEnc 2).length ≤ 100 * (B + (natEnc m).length + 1) + 100 := by omega
  have hnum2L : (natEnc (lsNum m * lsNum m)).length ≤ 2 * (B + (natEnc m).length + 1) := by
    have := natEnc_length_mul_le (lsNum m) (lsNum m); omega
  have hden2L : (natEnc (lsDen m * lsDen m)).length ≤ 4 * (B + (natEnc m).length + 1) := by
    have := natEnc_length_mul_le (lsDen m) (lsDen m); omega
  have hnum2_100 : (natEnc (lsNum m * lsNum m)).length ≤ 100 * (B + (natEnc m).length + 1) + 100 := by omega
  have hden2_100 : (natEnc (lsDen m * lsDen m)).length ≤ 100 * (B + (natEnc m).length + 1) + 100 := by omega
  have hnn_100 : (pairBitEnc natEnc natEnc (lsNum m, lsNum m)).length ≤ 100 * (B + (natEnc m).length + 1) + 100 := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hdd_100 : (pairBitEnc natEnc natEnc (lsDen m, lsDen m)).length ≤ 100 * (B + (natEnc m).length + 1) + 100 := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hd22_100 : (pairBitEnc natEnc natEnc (lsDen m * lsDen m, 2)).length ≤
      100 * (B + (natEnc m).length + 1) + 100 := by rw [pairBitEnc_length]; dsimp only; omega
  have hL_c2 : (TM2Spec.const nat2Enc natEnc 2).timeOf (m, B) ≤ 100 * (B + (natEnc m).length + 1) ^ 3 + 100 ∧
      (TM2Spec.const nat2Enc natEnc 2).spaceOf (m, B) ≤ 100 * (B + (natEnc m).length + 1) + 100 :=
    ⟨by rw [tm2Spec_const_timeOf]; omega, by rw [tm2Spec_const_spaceOf]; omega⟩
  have hFstND : (TM2Spec.fst natEnc natEnc).timeOf (lsNum m, lsDen m) ≤
        100 * (B + (natEnc m).length + 1) ^ 3 + 100 ∧
      (TM2Spec.fst natEnc natEnc).spaceOf (lsNum m, lsDen m) ≤
        100 * (B + (natEnc m).length + 1) + 100 :=
    ⟨by rw [tm2Spec_fst_timeOf]; dsimp only; omega, by rw [tm2Spec_fst_spaceOf]; dsimp only; omega⟩
  have hSndND : (TM2Spec.snd natEnc natEnc).timeOf (lsNum m, lsDen m) ≤
        100 * (B + (natEnc m).length + 1) ^ 3 + 100 ∧
      (TM2Spec.snd natEnc natEnc).spaceOf (lsNum m, lsDen m) ≤
        100 * (B + (natEnc m).length + 1) + 100 :=
    ⟨by rw [tm2Spec_snd_timeOf]; dsimp only; omega, by rw [tm2Spec_snd_spaceOf]; dsimp only; omega⟩
  have hMulNumC : tmSchoolMul.timeOf (lsNum m, lsNum m) ≤ 10 ^ 8 * (B + (natEnc m).length + 1) ^ 3 + 10 ^ 8 ∧
      tmSchoolMul.spaceOf (lsNum m, lsNum m) ≤ 10 ^ 5 * (B + (natEnc m).length + 1) + 10 ^ 5 :=
    ⟨le_trans (tmSchoolMul_timeOf_le _)
        (scale_sq_to_cube_le hN1 (K := 3) (by dsimp only; omega) (by norm_num) (by norm_num)),
     le_trans (tmSchoolMul_spaceOf_le _)
        (scale_lin_le (K := 3) (by dsimp only; omega) (by norm_num) (by norm_num))⟩
  have hMulDenC : tmSchoolMul.timeOf (lsDen m, lsDen m) ≤ 10 ^ 8 * (B + (natEnc m).length + 1) ^ 3 + 10 ^ 8 ∧
      tmSchoolMul.spaceOf (lsDen m, lsDen m) ≤ 10 ^ 5 * (B + (natEnc m).length + 1) + 10 ^ 5 :=
    ⟨le_trans (tmSchoolMul_timeOf_le _)
        (scale_sq_to_cube_le hN1 (K := 5) (by dsimp only; omega) (by norm_num) (by norm_num)),
     le_trans (tmSchoolMul_spaceOf_le _)
        (scale_lin_le (K := 5) (by dsimp only; omega) (by norm_num) (by norm_num))⟩
  have hNum := comp_ts_big (cT := 8 * 10 ^ 8) (cS := 3 * 10 ^ 6)
    tmLogSmallNumDen (TM2Spec.fst natEnc natEnc) (m, B) (tmLogSmallNumDen_cost (m, B)) hFstND
    (lin_le_2000 hN_cu hpL hndL hnum100).1 (lin_le_2000 hN_cu hpL hndL hnum100).2.1 (by norm_num) (by norm_num)
  have hDen := comp_ts_big (cT := 8 * 10 ^ 8) (cS := 3 * 10 ^ 6)
    tmLogSmallNumDen (TM2Spec.snd natEnc natEnc) (m, B) (tmLogSmallNumDen_cost (m, B)) hSndND
    (lin_le_2000 hN_cu hpL hndL hden100).1 (lin_le_2000 hN_cu hpL hndL hden100).2.1 (by norm_num) (by norm_num)
  have hNumP := pair_ts_big (cT := 35 * 10 ^ 8) (cS := 7 * 10 ^ 6) _ _ (m, B) hNum hNum
    (lin_le_2000 hN_cu hpL hnum100 hnum100).2.2.1 (lin_le_2000 hN_cu hpL hnum100 hnum100).2.2.2 (by norm_num) (by norm_num)
  have hNum2 := comp_ts_big (cT := 8 * 10 ^ 9) (cS := 75 * 10 ^ 5) _ tmSchoolMul (m, B) hNumP hMulNumC
    (lin_le_2000 hN_cu hpL hnn_100 hnum2_100).1 (lin_le_2000 hN_cu hpL hnn_100 hnum2_100).2.1 (by norm_num) (by norm_num)
  have hDenP := pair_ts_big (cT := 35 * 10 ^ 8) (cS := 7 * 10 ^ 6) _ _ (m, B) hDen hDen
    (lin_le_2000 hN_cu hpL hden100 hden100).2.2.1 (lin_le_2000 hN_cu hpL hden100 hden100).2.2.2 (by norm_num) (by norm_num)
  have hDen2 := comp_ts_big (cT := 8 * 10 ^ 9) (cS := 75 * 10 ^ 5) _ tmSchoolMul (m, B) hDenP hMulDenC
    (lin_le_2000 hN_cu hpL hdd_100 hden2_100).1 (lin_le_2000 hN_cu hpL hdd_100 hden2_100).2.1 (by norm_num) (by norm_num)
  have hD2_2 := pair_ts_big (cT := 17 * 10 ^ 9) (cS := 8 * 10 ^ 6) _ _ (m, B) hDen2 hL_c2
    (lin_le_2000 hN_cu hpL hden2_100 h2_100).2.2.1 (lin_le_2000 hN_cu hpL hden2_100 h2_100).2.2.2 (by norm_num) (by norm_num)
  exact pair_ts_big (cT := 55 * 10 ^ 9) (cS := 16 * 10 ^ 6) _ _ (m, B) hNum2 hD2_2
    (lin_le_2000 hN_cu hpL hnum2_100 hd22_100).2.2.1 (lin_le_2000 hN_cu hpL hnum2_100 hd22_100).2.2.2 (by norm_num) (by norm_num)

attribute [irreducible] tmLogSmallRemL

private noncomputable def tmLogSmall2B'Num :
    TM2Spec nat2Enc natEnc
      (fun p : ℕ × ℕ => 2 ^ lsB' p.1 p.2 * lsNum p.1) :=
  let mNum := TM2Spec.comp tmLogSmallNumDen (TM2Spec.fst natEnc natEnc)
  let mB' := TM2Spec.comp tmLogSmallParams tmP4_2
  let m := TM2Spec.comp (TM2Spec.pair (TM2Spec.comp mB' tmTwoPow) mNum) tmSchoolMul
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmLogSmall2B'Num_cost (p : ℕ × ℕ) :
    let N := p.2 + (natEnc p.1).length + 1
    tmLogSmall2B'Num.timeOf p ≤ 3 * 10 ^ 10 * N ^ 3 + 3 * 10 ^ 10 ∧
    tmLogSmall2B'Num.spaceOf p ≤ 75 * 10 ^ 5 * N + 75 * 10 ^ 5 := by
  rcases p with ⟨m, B⟩
  dsimp only [tmLogSmall2B'Num, TM2Spec.weaken]
  have hN1 : 1 ≤ B + (natEnc m).length + 1 := by omega
  have hNsq : B + (natEnc m).length + 1 ≤ (B + (natEnc m).length + 1) ^ 2 := by
    rw [sq]; exact Nat.le_mul_of_pos_left _ hN1
  have hNcu : (B + (natEnc m).length + 1) ^ 2 ≤ (B + (natEnc m).length + 1) ^ 3 := by
    rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hN1
  have hN_cu : B + (natEnc m).length + 1 ≤ (B + (natEnc m).length + 1) ^ 3 := le_trans hNsq hNcu
  have hb := ls_len_bounds m B; dsimp only at hb
  rcases hb with ⟨hEL, hB'L, hKL, hGL, _, hnumL, hdenL, h2B'L⟩
  have hBL : (natEnc B).length ≤ B := natEnc_length_le_self B
  have hpL : (nat2Enc (m, B)).length ≤ 100 * (B + (natEnc m).length + 1) + 100 := by
    rw [nat2Enc_len]; dsimp only; omega
  have hParL : (nat4Enc ((lsL m - 1, lsB' m B), (lsK m B, lsG m B))).length ≤
      100 * (B + (natEnc m).length + 1) + 100 := by rw [nat4Enc_len]; dsimp only; omega
  have hndL : (nat2Enc (lsNum m, lsDen m)).length ≤ 100 * (B + (natEnc m).length + 1) + 100 := by
    rw [nat2Enc_len]; dsimp only; omega
  have hnum100 : (natEnc (lsNum m)).length ≤ 100 * (B + (natEnc m).length + 1) + 100 := by omega
  have hB'100 : (natEnc (lsB' m B)).length ≤ 100 * (B + (natEnc m).length + 1) + 100 := by omega
  have h2B'100 : (natEnc (2 ^ lsB' m B)).length ≤ 100 * (B + (natEnc m).length + 1) + 100 := by omega
  have hprod_100 : (natEnc (2 ^ lsB' m B * lsNum m)).length ≤ 100 * (B + (natEnc m).length + 1) + 100 := by
    have := natEnc_length_mul_le (2 ^ lsB' m B) (lsNum m); omega
  have h2bn_100 : (pairBitEnc natEnc natEnc (2 ^ lsB' m B, lsNum m)).length ≤ 100 * (B + (natEnc m).length + 1) + 100 := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hB'le : lsB' m B + 1 ≤ 24 * (B + (natEnc m).length + 1) := by rw [lsB'_eq]; omega
  have hP4c := tmP4_cost ((lsL m - 1, lsB' m B), (lsK m B, lsG m B)); dsimp only at hP4c
  have hP4_2C : tmP4_2.timeOf ((lsL m - 1, lsB' m B), (lsK m B, lsG m B)) ≤
        1500 * (B + (natEnc m).length + 1) ^ 3 + 1500 ∧
      tmP4_2.spaceOf ((lsL m - 1, lsB' m B), (lsK m B, lsG m B)) ≤
        800 * (B + (natEnc m).length + 1) + 800 :=
    ⟨le_trans hP4c.2.1.1 (by omega), le_trans hP4c.2.1.2 (by omega)⟩
  have hFstND : (TM2Spec.fst natEnc natEnc).timeOf (lsNum m, lsDen m) ≤
        100 * (B + (natEnc m).length + 1) ^ 3 + 100 ∧
      (TM2Spec.fst natEnc natEnc).spaceOf (lsNum m, lsDen m) ≤
        100 * (B + (natEnc m).length + 1) + 100 :=
    ⟨by rw [tm2Spec_fst_timeOf]; dsimp only; omega, by rw [tm2Spec_fst_spaceOf]; dsimp only; omega⟩
  have h2B'C : tmTwoPow.timeOf (lsB' m B) ≤ 2 * 10 ^ 9 * (B + (natEnc m).length + 1) ^ 3 + 2 * 10 ^ 9 ∧
      tmTwoPow.spaceOf (lsB' m B) ≤ 2 * 10 ^ 6 * (B + (natEnc m).length + 1) + 2 * 10 ^ 6 :=
    ⟨le_trans (tmTwoPow_cost _).1 (scale_sq_to_cube_le hN1 hB'le (by norm_num) (by norm_num)),
     le_trans (tmTwoPow_cost _).2 (scale_lin_le hB'le (by norm_num) (by norm_num))⟩
  have hMulProdC : tmSchoolMul.timeOf (2 ^ lsB' m B, lsNum m) ≤ 2 * 10 ^ 9 * (B + (natEnc m).length + 1) ^ 3 + 2 * 10 ^ 9 ∧
      tmSchoolMul.spaceOf (2 ^ lsB' m B, lsNum m) ≤ 4 * 10 ^ 5 * (B + (natEnc m).length + 1) + 4 * 10 ^ 5 :=
    ⟨le_trans (tmSchoolMul_timeOf_le _)
        (scale_sq_to_cube_le hN1 (K := 24) (by dsimp only; omega) (by norm_num) (by norm_num)),
     le_trans (tmSchoolMul_spaceOf_le _)
        (scale_lin_le (K := 24) (by dsimp only; omega) (by norm_num) (by norm_num))⟩
  have hPar : tmLogSmallParams.timeOf (m, B) ≤ 2 * 10 ^ 6 * (B + (natEnc m).length + 1) ^ 3 + 2 * 10 ^ 6 ∧
      tmLogSmallParams.spaceOf (m, B) ≤ 10 ^ 5 * (B + (natEnc m).length + 1) + 10 ^ 5 :=
    ⟨le_trans (tmLogSmallParams_cost (m, B)).1 (Nat.add_le_add (Nat.mul_le_mul_left _ hN_cu) le_rfl),
     (tmLogSmallParams_cost (m, B)).2⟩
  have hNum := comp_ts_big (cT := 8 * 10 ^ 8) (cS := 3 * 10 ^ 6)
    tmLogSmallNumDen (TM2Spec.fst natEnc natEnc) (m, B) (tmLogSmallNumDen_cost (m, B)) hFstND
    (lin_le_2000 hN_cu hpL hndL hnum100).1 (lin_le_2000 hN_cu hpL hndL hnum100).2.1 (by norm_num) (by norm_num)
  have hB' := comp_ts_big (cT := 5 * 10 ^ 6) (cS := 2 * 10 ^ 5) _ tmP4_2 (m, B) hPar hP4_2C
    (lin_le_2000 hN_cu hpL hParL hB'100).1 (lin_le_2000 hN_cu hpL hParL hB'100).2.1 (by norm_num) (by norm_num)
  have h2B' := comp_ts_big (cT := 5 * 10 ^ 9) (cS := 3 * 10 ^ 6) _ tmTwoPow (m, B) hB' h2B'C
    (lin_le_2000 hN_cu hpL hB'100 h2B'100).1 (lin_le_2000 hN_cu hpL hB'100 h2B'100).2.1 (by norm_num) (by norm_num)
  have hProdP := pair_ts_big (cT := 12 * 10 ^ 9) (cS := 7 * 10 ^ 6) _ _ (m, B) h2B' hNum
    (lin_le_2000 hN_cu hpL h2B'100 hnum100).2.2.1 (lin_le_2000 hN_cu hpL h2B'100 hnum100).2.2.2 (by norm_num) (by norm_num)
  exact comp_ts_big (cT := 3 * 10 ^ 10) (cS := 75 * 10 ^ 5) _ tmSchoolMul (m, B) hProdP hMulProdC
    (lin_le_2000 hN_cu hpL h2bn_100 hprod_100).1 (lin_le_2000 hN_cu hpL h2bn_100 hprod_100).2.1 (by norm_num) (by norm_num)

attribute [irreducible] tmLogSmall2B'Num

private noncomputable def tmLogSmallPow0 :
    TM2Spec nat2Enc natEnc
      (fun p : ℕ × ℕ => 2 ^ lsB' p.1 p.2 * lsNum p.1 / lsDen p.1) :=
  let mDen := TM2Spec.comp tmLogSmallNumDen (TM2Spec.snd natEnc natEnc)
  let m := TM2Spec.comp (TM2Spec.pair tmLogSmall2B'Num mDen) tmNatDiv
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmLogSmallPow0_cost (p : ℕ × ℕ) :
    let N := p.2 + (natEnc p.1).length + 1
    tmLogSmallPow0.timeOf p ≤ 12 * 10 ^ 11 * N ^ 3 + 12 * 10 ^ 11 ∧
    tmLogSmallPow0.spaceOf p ≤ 13 * 10 ^ 6 * N + 13 * 10 ^ 6 := by
  rcases p with ⟨m, B⟩
  dsimp only [tmLogSmallPow0, TM2Spec.weaken]
  have hN1 : 1 ≤ B + (natEnc m).length + 1 := by omega
  have hNsq : B + (natEnc m).length + 1 ≤ (B + (natEnc m).length + 1) ^ 2 := by
    rw [sq]; exact Nat.le_mul_of_pos_left _ hN1
  have hNcu : (B + (natEnc m).length + 1) ^ 2 ≤ (B + (natEnc m).length + 1) ^ 3 := by
    rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hN1
  have hN_cu : B + (natEnc m).length + 1 ≤ (B + (natEnc m).length + 1) ^ 3 := le_trans hNsq hNcu
  have hb := ls_len_bounds m B; dsimp only at hb
  rcases hb with ⟨_, _, _, _, _, hnumL, hdenL, h2B'L⟩
  have hBL : (natEnc B).length ≤ B := natEnc_length_le_self B
  have hpL : (nat2Enc (m, B)).length ≤ 100 * (B + (natEnc m).length + 1) + 100 := by
    rw [nat2Enc_len]; dsimp only; omega
  have hndL : (nat2Enc (lsNum m, lsDen m)).length ≤ 100 * (B + (natEnc m).length + 1) + 100 := by
    rw [nat2Enc_len]; dsimp only; omega
  have hden100 : (natEnc (lsDen m)).length ≤ 100 * (B + (natEnc m).length + 1) + 100 := by omega
  have hprodL : (natEnc (2 ^ lsB' m B * lsNum m)).length ≤ 3 * (B + (natEnc m).length + 1) + 20 := by
    have := natEnc_length_mul_le (2 ^ lsB' m B) (lsNum m); omega
  have hprod_100 : (natEnc (2 ^ lsB' m B * lsNum m)).length ≤ 100 * (B + (natEnc m).length + 1) + 100 := by omega
  have hpow0_100 : (natEnc (2 ^ lsB' m B * lsNum m / lsDen m)).length ≤ 100 * (B + (natEnc m).length + 1) + 100 :=
    le_trans (natEnc_length_div_le _ _) hprod_100
  have hpd_100 : (pairBitEnc natEnc natEnc (2 ^ lsB' m B * lsNum m, lsDen m)).length ≤
      100 * (B + (natEnc m).length + 1) + 100 := by rw [pairBitEnc_length]; dsimp only; omega
  have hSndND : (TM2Spec.snd natEnc natEnc).timeOf (lsNum m, lsDen m) ≤
        100 * (B + (natEnc m).length + 1) ^ 3 + 100 ∧
      (TM2Spec.snd natEnc natEnc).spaceOf (lsNum m, lsDen m) ≤
        100 * (B + (natEnc m).length + 1) + 100 :=
    ⟨by rw [tm2Spec_snd_timeOf]; dsimp only; omega, by rw [tm2Spec_snd_spaceOf]; dsimp only; omega⟩
  have hDivC : tmNatDiv.timeOf (2 ^ lsB' m B * lsNum m, lsDen m) ≤ 5 * 10 ^ 11 * (B + (natEnc m).length + 1) ^ 3 + 5 * 10 ^ 11 ∧
      tmNatDiv.spaceOf (2 ^ lsB' m B * lsNum m, lsDen m) ≤ 10 ^ 6 * (B + (natEnc m).length + 1) + 10 ^ 6 :=
    ⟨le_trans (tmNatDiv_timeOf_le _)
        (scale_sq_to_cube_le hN1 (K := 26) (by dsimp only; omega) (by norm_num) (by norm_num)),
     le_trans (tmNatDiv_spaceOf_le _)
        (scale_lin_le (K := 26) (by dsimp only; omega) (by norm_num) (by norm_num))⟩
  have hDen := comp_ts_big (cT := 8 * 10 ^ 8) (cS := 3 * 10 ^ 6)
    tmLogSmallNumDen (TM2Spec.snd natEnc natEnc) (m, B) (tmLogSmallNumDen_cost (m, B)) hSndND
    (lin_le_2000 hN_cu hpL hndL hden100).1 (lin_le_2000 hN_cu hpL hndL hden100).2.1 (by norm_num) (by norm_num)
  have hDivP := pair_ts_big (cT := 7 * 10 ^ 10) (cS := 11 * 10 ^ 6) tmLogSmall2B'Num _ (m, B)
    (tmLogSmall2B'Num_cost (m, B)) hDen
    (lin_le_2000 hN_cu hpL hprod_100 hden100).2.2.1 (lin_le_2000 hN_cu hpL hprod_100 hden100).2.2.2 (by norm_num) (by norm_num)
  exact comp_ts_big (cT := 12 * 10 ^ 11) (cS := 13 * 10 ^ 6) _ tmNatDiv (m, B) hDivP hDivC
    (lin_le_2000 hN_cu hpL hpd_100 hpow0_100).1 (lin_le_2000 hN_cu hpL hpd_100 hpow0_100).2.1 (by norm_num) (by norm_num)

attribute [irreducible] tmLogSmallPow0

private noncomputable def tmLogSmallRemR :
    TM2Spec nat2Enc nat3Enc
      (fun p : ℕ × ℕ => (2 ^ lsB' p.1 p.2 * lsNum p.1 / lsDen p.1, (1, lsK p.1 p.2))) :=
  let mK := TM2Spec.comp tmLogSmallParams tmP4_3
  let m := TM2Spec.pair tmLogSmallPow0 (TM2Spec.pair (TM2Spec.const nat2Enc natEnc 1) mK)
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmLogSmallRemR_cost (p : ℕ × ℕ) :
    let N := p.2 + (natEnc p.1).length + 1
    tmLogSmallRemR.timeOf p ≤ 25 * 10 ^ 11 * N ^ 3 + 25 * 10 ^ 11 ∧
    tmLogSmallRemR.spaceOf p ≤ 14 * 10 ^ 6 * N + 14 * 10 ^ 6 := by
  rcases p with ⟨m, B⟩
  dsimp only [tmLogSmallRemR, TM2Spec.weaken]
  have hN1 : 1 ≤ B + (natEnc m).length + 1 := by omega
  have hNsq : B + (natEnc m).length + 1 ≤ (B + (natEnc m).length + 1) ^ 2 := by
    rw [sq]; exact Nat.le_mul_of_pos_left _ hN1
  have hNcu : (B + (natEnc m).length + 1) ^ 2 ≤ (B + (natEnc m).length + 1) ^ 3 := by
    rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hN1
  have hN_cu : B + (natEnc m).length + 1 ≤ (B + (natEnc m).length + 1) ^ 3 := le_trans hNsq hNcu
  have hb := ls_len_bounds m B; dsimp only at hb
  rcases hb with ⟨hEL, hB'L, hKL, hGL, _, hnumL, _, h2B'L⟩
  have h1L : (natEnc 1).length ≤ 1 := by decide
  have hBL : (natEnc B).length ≤ B := natEnc_length_le_self B
  have hpL0 : (nat2Enc (m, B)).length ≤ 3 * (B + (natEnc m).length + 1) + 2 := by
    rw [nat2Enc_len]; dsimp only; omega
  have hpL : (nat2Enc (m, B)).length ≤ 100 * (B + (natEnc m).length + 1) + 100 := by omega
  have hParL : (nat4Enc ((lsL m - 1, lsB' m B), (lsK m B, lsG m B))).length ≤
      100 * (B + (natEnc m).length + 1) + 100 := by rw [nat4Enc_len]; dsimp only; omega
  have hK100 : (natEnc (lsK m B)).length ≤ 100 * (B + (natEnc m).length + 1) + 100 := by omega
  have h1_100 : (natEnc 1).length ≤ 100 * (B + (natEnc m).length + 1) + 100 := by omega
  have hpow0_100 : (natEnc (2 ^ lsB' m B * lsNum m / lsDen m)).length ≤ 100 * (B + (natEnc m).length + 1) + 100 := by
    have := natEnc_length_div_le (2 ^ lsB' m B * lsNum m) (lsDen m)
    have := natEnc_length_mul_le (2 ^ lsB' m B) (lsNum m); omega
  have h1k_100 : (pairBitEnc natEnc natEnc (1, lsK m B)).length ≤
      100 * (B + (natEnc m).length + 1) + 100 := by rw [pairBitEnc_length]; dsimp only; omega
  have hL_c1 : (TM2Spec.const nat2Enc natEnc 1).timeOf (m, B) ≤ 100 * (B + (natEnc m).length + 1) ^ 3 + 100 ∧
      (TM2Spec.const nat2Enc natEnc 1).spaceOf (m, B) ≤ 100 * (B + (natEnc m).length + 1) + 100 :=
    ⟨by rw [tm2Spec_const_timeOf]; omega, by rw [tm2Spec_const_spaceOf]; omega⟩
  have hP4c := tmP4_cost ((lsL m - 1, lsB' m B), (lsK m B, lsG m B)); dsimp only at hP4c
  have hP4_3C : tmP4_3.timeOf ((lsL m - 1, lsB' m B), (lsK m B, lsG m B)) ≤
        1500 * (B + (natEnc m).length + 1) ^ 3 + 1500 ∧
      tmP4_3.spaceOf ((lsL m - 1, lsB' m B), (lsK m B, lsG m B)) ≤
        800 * (B + (natEnc m).length + 1) + 800 :=
    ⟨le_trans hP4c.2.2.1.1 (by omega), le_trans hP4c.2.2.1.2 (by omega)⟩
  have hPar : tmLogSmallParams.timeOf (m, B) ≤ 2 * 10 ^ 6 * (B + (natEnc m).length + 1) ^ 3 + 2 * 10 ^ 6 ∧
      tmLogSmallParams.spaceOf (m, B) ≤ 10 ^ 5 * (B + (natEnc m).length + 1) + 10 ^ 5 :=
    ⟨le_trans (tmLogSmallParams_cost (m, B)).1 (Nat.add_le_add (Nat.mul_le_mul_left _ hN_cu) le_rfl),
     (tmLogSmallParams_cost (m, B)).2⟩
  have hK := comp_ts_big (cT := 5 * 10 ^ 6) (cS := 2 * 10 ^ 5) _ tmP4_3 (m, B) hPar hP4_3C
    (lin_le_2000 hN_cu hpL hParL hK100).1 (lin_le_2000 hN_cu hpL hParL hK100).2.1 (by norm_num) (by norm_num)
  have h1K := pair_ts_big (cT := 15 * 10 ^ 6) (cS := 3 * 10 ^ 5) _ _ (m, B) hL_c1 hK
    (lin_le_2000 hN_cu hpL h1_100 hK100).2.2.1 (lin_le_2000 hN_cu hpL h1_100 hK100).2.2.2 (by norm_num) (by norm_num)
  exact pair_ts_big (cT := 25 * 10 ^ 11) (cS := 14 * 10 ^ 6) tmLogSmallPow0 _ (m, B)
    (tmLogSmallPow0_cost (m, B)) h1K
    (lin_le_2000 hN_cu hpL hpow0_100 h1k_100).2.2.1 (lin_le_2000 hN_cu hpL hpow0_100 h1k_100).2.2.2
    (by norm_num) (by norm_num)

attribute [irreducible] tmLogSmallRemR

private noncomputable def tmLogSmallRemIn :
    TM2Spec nat2Enc ratGeomInEnc
      (fun p : ℕ × ℕ =>
        ((lsNum p.1 * lsNum p.1, (lsDen p.1 * lsDen p.1, 2)),
         (2 ^ lsB' p.1 p.2 * lsNum p.1 / lsDen p.1, (1, lsK p.1 p.2)))) :=
  TM2Spec.pair tmLogSmallRemL tmLogSmallRemR

private lemma tmLogSmallRemIn_cost (p : ℕ × ℕ) :
    let N := p.2 + (natEnc p.1).length + 1
    tmLogSmallRemIn.timeOf p ≤ 10 ^ 13 * N ^ 3 + 10 ^ 13 ∧
    tmLogSmallRemIn.spaceOf p ≤ 4 * 10 ^ 7 * N + 4 * 10 ^ 7 := by
  rcases p with ⟨m, B⟩
  dsimp only [tmLogSmallRemIn]
  have hN1 : 1 ≤ B + (natEnc m).length + 1 := by omega
  have hNsq : B + (natEnc m).length + 1 ≤ (B + (natEnc m).length + 1) ^ 2 := by
    rw [sq]; exact Nat.le_mul_of_pos_left _ hN1
  have hNcu : (B + (natEnc m).length + 1) ^ 2 ≤ (B + (natEnc m).length + 1) ^ 3 := by
    rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hN1
  have hN_cu : B + (natEnc m).length + 1 ≤ (B + (natEnc m).length + 1) ^ 3 := le_trans hNsq hNcu
  have hb := ls_len_bounds m B; dsimp only at hb
  rcases hb with ⟨_, _, hKL, _, _, hnumL, hdenL, h2B'L⟩
  have h1L : (natEnc 1).length ≤ 1 := by decide
  have h2L : (natEnc 2).length ≤ 2 := by decide
  have hBL : (natEnc B).length ≤ B := natEnc_length_le_self B
  have hpL : (nat2Enc (m, B)).length ≤ 100 * (B + (natEnc m).length + 1) + 100 := by
    rw [nat2Enc_len]; dsimp only; omega
  have hnum2L : (natEnc (lsNum m * lsNum m)).length ≤ 2 * (B + (natEnc m).length + 1) := by
    have := natEnc_length_mul_le (lsNum m) (lsNum m); omega
  have hden2L : (natEnc (lsDen m * lsDen m)).length ≤ 4 * (B + (natEnc m).length + 1) := by
    have := natEnc_length_mul_le (lsDen m) (lsDen m); omega
  have hpow0L : (natEnc (2 ^ lsB' m B * lsNum m / lsDen m)).length ≤ 3 * (B + (natEnc m).length + 1) + 20 :=
    le_trans (natEnc_length_div_le _ _) (by have := natEnc_length_mul_le (2 ^ lsB' m B) (lsNum m); omega)
  have hl3_100 : (nat3Enc (lsNum m * lsNum m, (lsDen m * lsDen m, 2))).length ≤
      100 * (B + (natEnc m).length + 1) + 100 := by simp only [nat3Enc_len]; omega
  have hr3_100 : (nat3Enc (2 ^ lsB' m B * lsNum m / lsDen m, (1, lsK m B))).length ≤
      100 * (B + (natEnc m).length + 1) + 100 := by simp only [nat3Enc_len]; omega
  exact pair_ts_big (cT := 10 ^ 13) (cS := 4 * 10 ^ 7) tmLogSmallRemL tmLogSmallRemR (m, B)
    (tmLogSmallRemL_cost (m, B)) (tmLogSmallRemR_cost (m, B))
    (lin_le_2000 hN_cu hpL hl3_100 hr3_100).2.2.1 (lin_le_2000 hN_cu hpL hl3_100 hr3_100).2.2.2
    (by norm_num) (by norm_num)

attribute [irreducible] tmLogSmallRemIn

private noncomputable def tmLogSmallTerm1 :
    TM2Spec nat2Enc natEnc
      (fun p : ℕ × ℕ => (lsL p.1 - 1) * (2 * fixedConstSeries 1 9 2 3 1 (lsB' p.1 p.2) (lsK p.1 p.2))) :=
  let mE := TM2Spec.comp tmLogSmallParams tmP4_1
  let mB'K := TM2Spec.pair (TM2Spec.comp tmLogSmallParams tmP4_2) (TM2Spec.comp tmLogSmallParams tmP4_3)
  let mRawLog2 := TM2Spec.comp (TM2Spec.comp mB'K (tmFixedConstSeries 1 9 2 3 1)) tmNatShiftL1
  let m := TM2Spec.comp (TM2Spec.pair mE mRawLog2) tmSchoolMul
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmLogSmallTerm1_cost (p : ℕ × ℕ) :
    let N := p.2 + (natEnc p.1).length + 1
    tmLogSmallTerm1.timeOf p ≤ 5 * 10 ^ 23 * N ^ 3 + 5 * 10 ^ 23 ∧
    tmLogSmallTerm1.spaceOf p ≤ 9 * 10 ^ 9 * N + 9 * 10 ^ 9 := by
  rcases p with ⟨m, B⟩
  dsimp only [tmLogSmallTerm1, TM2Spec.weaken]
  have hN1 : 1 ≤ B + (natEnc m).length + 1 := by omega
  have hNsq : B + (natEnc m).length + 1 ≤ (B + (natEnc m).length + 1) ^ 2 := by
    rw [sq]; exact Nat.le_mul_of_pos_left _ hN1
  have hNcu : (B + (natEnc m).length + 1) ^ 2 ≤ (B + (natEnc m).length + 1) ^ 3 := by
    rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hN1
  have hN_cu : B + (natEnc m).length + 1 ≤ (B + (natEnc m).length + 1) ^ 3 := le_trans hNsq hNcu
  have hb := ls_len_bounds m B; dsimp only at hb
  rcases hb with ⟨hEL, hB'L, hKL, hGL, _, _, _, _⟩
  have hC15 : (natEnc 1).length + (natEnc 9).length + (natEnc 2).length +
      (natEnc 3).length + (natEnc 1).length + 1 ≤ 15 := by decide
  have hBL : (natEnc B).length ≤ B := natEnc_length_le_self B
  have hpL : (nat2Enc (m, B)).length ≤ 3 * (B + (natEnc m).length + 1) + 2 := by
    rw [nat2Enc_len]; dsimp only; omega
  have hParL : (nat4Enc ((lsL m - 1, lsB' m B), (lsK m B, lsG m B))).length ≤
      16 * (B + (natEnc m).length + 1) + 60 := by rw [nat4Enc_len]; dsimp only; omega
  have hB'KL : (pairBitEnc natEnc natEnc (lsB' m B, lsK m B)).length ≤ 4 * (B + (natEnc m).length + 1) + 25 := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hS2L : (natEnc (fixedConstSeries 1 9 2 3 1 (lsB' m B) (lsK m B))).length ≤
      4 * (B + (natEnc m).length + 1) + 30 := by
    rw [lsB'_eq, lsK_eq]; have := fixedConstSeries_len_le 1 9 2 3 1 (B + (natEnc m).length); omega
  have h2S2L : (natEnc (2 * fixedConstSeries 1 9 2 3 1 (lsB' m B) (lsK m B))).length ≤
      4 * (B + (natEnc m).length + 1) + 31 := le_trans (natEnc_length_two_mul_le _) (by omega)
  have hT1L : (natEnc ((lsL m - 1) * (2 * fixedConstSeries 1 9 2 3 1 (lsB' m B) (lsK m B)))).length ≤
      5 * (B + (natEnc m).length + 1) + 31 := by
    have := natEnc_length_mul_le (lsL m - 1) (2 * fixedConstSeries 1 9 2 3 1 (lsB' m B) (lsK m B)); omega
  have hL_fcs_t : 4 * (nat2Enc (m, B)).length + 4 * (pairBitEnc natEnc natEnc (lsB' m B, lsK m B)).length +
      4 * (natEnc (fixedConstSeries 1 9 2 3 1 (lsB' m B) (lsK m B))).length + 18 ≤
      2000 * (B + (natEnc m).length + 1) ^ 3 + 2000 := by omega
  have hL_fcs_s : 2 * (nat2Enc (m, B)).length + (pairBitEnc natEnc natEnc (lsB' m B, lsK m B)).length +
      2 * (natEnc (fixedConstSeries 1 9 2 3 1 (lsB' m B) (lsK m B))).length + 1 ≤
      1000 * (B + (natEnc m).length + 1) + 1000 := by omega
  have hL_sh1_t : 4 * (nat2Enc (m, B)).length +
      4 * (natEnc (fixedConstSeries 1 9 2 3 1 (lsB' m B) (lsK m B))).length +
      4 * (natEnc (2 * fixedConstSeries 1 9 2 3 1 (lsB' m B) (lsK m B))).length + 18 ≤
      2000 * (B + (natEnc m).length + 1) ^ 3 + 2000 := by omega
  have hL_sh1_s : 2 * (nat2Enc (m, B)).length +
      (natEnc (fixedConstSeries 1 9 2 3 1 (lsB' m B) (lsK m B))).length +
      2 * (natEnc (2 * fixedConstSeries 1 9 2 3 1 (lsB' m B) (lsK m B))).length + 1 ≤
      1000 * (B + (natEnc m).length + 1) + 1000 := by omega
  have hL_t1p_t : 6 * (nat2Enc (m, B)).length + 4 * (natEnc (lsL m - 1)).length +
      4 * (natEnc (2 * fixedConstSeries 1 9 2 3 1 (lsB' m B) (lsK m B))).length + 22 ≤
      2000 * (B + (natEnc m).length + 1) ^ 3 + 2000 := by omega
  have hL_t1p_s : 3 * (nat2Enc (m, B)).length + 3 * (natEnc (lsL m - 1)).length +
      2 * (natEnc (2 * fixedConstSeries 1 9 2 3 1 (lsB' m B) (lsK m B))).length + 3 ≤
      1000 * (B + (natEnc m).length + 1) + 1000 := by omega
  have hL_t1_t : 4 * (nat2Enc (m, B)).length +
      4 * (pairBitEnc natEnc natEnc (lsL m - 1, 2 * fixedConstSeries 1 9 2 3 1 (lsB' m B) (lsK m B))).length +
      4 * (natEnc ((lsL m - 1) * (2 * fixedConstSeries 1 9 2 3 1 (lsB' m B) (lsK m B)))).length + 18 ≤
      2000 * (B + (natEnc m).length + 1) ^ 3 + 2000 := by simp only [pairBitEnc_length]; omega
  have hL_t1_s : 2 * (nat2Enc (m, B)).length +
      (pairBitEnc natEnc natEnc (lsL m - 1, 2 * fixedConstSeries 1 9 2 3 1 (lsB' m B) (lsK m B))).length +
      2 * (natEnc ((lsL m - 1) * (2 * fixedConstSeries 1 9 2 3 1 (lsB' m B) (lsK m B)))).length + 1 ≤
      1000 * (B + (natEnc m).length + 1) + 1000 := by simp only [pairBitEnc_length]; omega
  have hFCS_M : lsB' m B + lsK m B + ((natEnc 1).length + (natEnc 9).length + (natEnc 2).length +
      (natEnc 3).length + (natEnc 1).length + 1) + 2 ≤ 50 * (B + (natEnc m).length + 1) := by
    rw [lsB'_eq, lsK_eq]; omega
  have hSh1C : tmNatShiftL1.timeOf (fixedConstSeries 1 9 2 3 1 (lsB' m B) (lsK m B)) ≤
        500 * (B + (natEnc m).length + 1) ^ 3 + 500 ∧
      tmNatShiftL1.spaceOf (fixedConstSeries 1 9 2 3 1 (lsB' m B) (lsK m B)) ≤
        500 * (B + (natEnc m).length + 1) + 500 :=
    ⟨le_trans (tmNatShiftL1_timeOf_le _) (by omega), le_trans (tmNatShiftL1_spaceOf_le _) (by omega)⟩
  have hMulC : tmSchoolMul.timeOf (lsL m - 1, 2 * fixedConstSeries 1 9 2 3 1 (lsB' m B) (lsK m B)) ≤
        3 * 10 ^ 9 * (B + (natEnc m).length + 1) ^ 3 + 3 * 10 ^ 9 ∧
      tmSchoolMul.spaceOf (lsL m - 1, 2 * fixedConstSeries 1 9 2 3 1 (lsB' m B) (lsK m B)) ≤
        6 * 10 ^ 5 * (B + (natEnc m).length + 1) + 6 * 10 ^ 5 :=
    ⟨le_trans (tmSchoolMul_timeOf_le _)
        (scale_sq_to_cube_le hN1 (K := 37) (by dsimp only; omega) (by norm_num) (by norm_num)),
     le_trans (tmSchoolMul_spaceOf_le _)
        (scale_lin_le (K := 37) (by dsimp only; omega) (by norm_num) (by norm_num))⟩
  have hPar : tmLogSmallParams.timeOf (m, B) ≤ 2 * 10 ^ 6 * (B + (natEnc m).length + 1) ^ 3 + 2 * 10 ^ 6 ∧
      tmLogSmallParams.spaceOf (m, B) ≤ 10 ^ 5 * (B + (natEnc m).length + 1) + 10 ^ 5 :=
    ⟨le_trans (tmLogSmallParams_cost (m, B)).1 (Nat.add_le_add (Nat.mul_le_mul_left _ hN_cu) le_rfl),
     (tmLogSmallParams_cost (m, B)).2⟩
  have hP4c := tmP4_cost ((lsL m - 1, lsB' m B), (lsK m B, lsG m B)); dsimp only at hP4c
  have hE := comp_ts_big (c₂ := 1500) (s₂ := 800) (cT := 5 * 10 ^ 6) (cS := 2 * 10 ^ 5) _ tmP4_1 (m, B) hPar
    ⟨le_trans hP4c.1.1 (by omega), le_trans hP4c.1.2 (by omega)⟩
    (by dsimp only; omega) (by dsimp only; omega) (by norm_num) (by norm_num)
  have hB' := comp_ts_big (c₂ := 1500) (s₂ := 800) (cT := 5 * 10 ^ 6) (cS := 2 * 10 ^ 5) _ tmP4_2 (m, B) hPar
    ⟨le_trans hP4c.2.1.1 (by omega), le_trans hP4c.2.1.2 (by omega)⟩
    (by dsimp only; omega) (by dsimp only; omega) (by norm_num) (by norm_num)
  have hK := comp_ts_big (c₂ := 1500) (s₂ := 800) (cT := 5 * 10 ^ 6) (cS := 2 * 10 ^ 5) _ tmP4_3 (m, B) hPar
    ⟨le_trans hP4c.2.2.1.1 (by omega), le_trans hP4c.2.2.1.2 (by omega)⟩
    (by dsimp only; omega) (by dsimp only; omega) (by norm_num) (by norm_num)
  have hB'K := pair_ts_big (cT := 25 * 10 ^ 6) (cS := 5 * 10 ^ 5) _ _ (m, B) hB' hK
    (by dsimp only; omega) (by dsimp only; omega) (by norm_num) (by norm_num)
  have hFCS : (tmFixedConstSeries 1 9 2 3 1).timeOf (lsB' m B, lsK m B) ≤
        2 * 10 ^ 22 * (B + (natEnc m).length + 1) ^ 3 + 2 * 10 ^ 22 ∧
      (tmFixedConstSeries 1 9 2 3 1).spaceOf (lsB' m B, lsK m B) ≤
        6 * 10 ^ 9 * (B + (natEnc m).length + 1) + 6 * 10 ^ 9 :=
    ⟨le_trans (tmFixedConstSeries_cost 1 9 2 3 1 _).1 (scale_cube_le hFCS_M (by norm_num) (by norm_num)),
     le_trans (tmFixedConstSeries_cost 1 9 2 3 1 _).2 (scale_lin_le hFCS_M (by norm_num) (by norm_num))⟩
  have hS2m := comp_ts_big (cT := 5 * 10 ^ 22) (cS := 7 * 10 ^ 9) _ (tmFixedConstSeries 1 9 2 3 1) (m, B) hB'K hFCS
    hL_fcs_t hL_fcs_s (by norm_num) (by norm_num)
  have hRawL2 := comp_ts_big (cT := 11 * 10 ^ 22) (cS := 75 * 10 ^ 8) _ tmNatShiftL1 (m, B) hS2m hSh1C
    hL_sh1_t hL_sh1_s (by norm_num) (by norm_num)
  have hT1P := pair_ts_big (cT := 23 * 10 ^ 22) (cS := 8 * 10 ^ 9) _ _ (m, B) hE hRawL2
    hL_t1p_t hL_t1p_s (by norm_num) (by norm_num)
  exact comp_ts_big (cT := 5 * 10 ^ 23) (cS := 9 * 10 ^ 9) _ tmSchoolMul (m, B) hT1P hMulC
    hL_t1_t hL_t1_s (by norm_num) (by norm_num)

attribute [irreducible] tmLogSmallTerm1

private noncomputable def tmLogSmallRawRem :
    TM2Spec nat2Enc natEnc
      (fun p : ℕ × ℕ =>
        2 * ratGeomSum (lsNum p.1 * lsNum p.1) (lsDen p.1 * lsDen p.1) 2
          (2 ^ lsB' p.1 p.2 * lsNum p.1 / lsDen p.1) 1 (lsK p.1 p.2)) :=
  let m := TM2Spec.comp (TM2Spec.comp tmLogSmallRemIn tmRatGeomSum) tmNatShiftL1
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmLogSmallRawRem_cost (p : ℕ × ℕ) :
    let N := p.2 + (natEnc p.1).length + 1
    tmLogSmallRawRem.timeOf p ≤ 2 * 10 ^ 21 * N ^ 3 + 2 * 10 ^ 21 ∧
    tmLogSmallRawRem.spaceOf p ≤ 5 * 10 ^ 9 * N + 5 * 10 ^ 9 := by
  rcases p with ⟨m, B⟩
  dsimp only [tmLogSmallRawRem, TM2Spec.weaken]
  have hN1 : 1 ≤ B + (natEnc m).length + 1 := by omega
  have hNsq : B + (natEnc m).length + 1 ≤ (B + (natEnc m).length + 1) ^ 2 := by
    rw [sq]; exact Nat.le_mul_of_pos_left _ hN1
  have hNcu : (B + (natEnc m).length + 1) ^ 2 ≤ (B + (natEnc m).length + 1) ^ 3 := by
    rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hN1
  have hN_cu : B + (natEnc m).length + 1 ≤ (B + (natEnc m).length + 1) ^ 3 := le_trans hNsq hNcu
  have hb := ls_len_bounds m B; dsimp only at hb
  rcases hb with ⟨_, _, hKL, _, _, hnumL, hdenL, h2B'L⟩
  have h1L : (natEnc 1).length ≤ 1 := by decide
  have h2L : (natEnc 2).length ≤ 2 := by decide
  have hBL : (natEnc B).length ≤ B := natEnc_length_le_self B
  have hpL : (nat2Enc (m, B)).length ≤ 3 * (B + (natEnc m).length + 1) + 2 := by
    rw [nat2Enc_len]; dsimp only; omega
  have hnum2L : (natEnc (lsNum m * lsNum m)).length ≤ 2 * (B + (natEnc m).length + 1) := by
    have := natEnc_length_mul_le (lsNum m) (lsNum m); omega
  have hden2L : (natEnc (lsDen m * lsDen m)).length ≤ 4 * (B + (natEnc m).length + 1) := by
    have := natEnc_length_mul_le (lsDen m) (lsDen m); omega
  have hpow0L : (natEnc (2 ^ lsB' m B * lsNum m / lsDen m)).length ≤ 3 * (B + (natEnc m).length + 1) + 20 :=
    le_trans (natEnc_length_div_le _ _) (by have := natEnc_length_mul_le (2 ^ lsB' m B) (lsNum m); omega)
  set SR := ratGeomSum (lsNum m * lsNum m) (lsDen m * lsDen m) 2
    (2 ^ lsB' m B * lsNum m / lsDen m) 1 (lsK m B)
  have hSRL : (natEnc SR).length ≤ 4 * (B + (natEnc m).length + 1) + 30 := by
    have h1 := natEnc_length_mono (ratGeomSum_le_mul (lsNum m * lsNum m) (lsDen m * lsDen m) 2
      (2 ^ lsB' m B * lsNum m / lsDen m) 1 (lsK m B))
    have h2 := natEnc_length_mul_le (lsK m B) (2 ^ lsB' m B * lsNum m / lsDen m)
    dsimp only [SR] at h1 ⊢; omega
  have h2SRL : (natEnc (2 * SR)).length ≤ 4 * (B + (natEnc m).length + 1) + 31 :=
    le_trans (natEnc_length_two_mul_le SR) (by omega)
  have hRemInL : (ratGeomInEnc ((lsNum m * lsNum m, (lsDen m * lsDen m, 2)),
      (2 ^ lsB' m B * lsNum m / lsDen m, (1, lsK m B)))).length ≤
      50 * (B + (natEnc m).length + 1) + 100 := by
    simp only [ratGeomInEnc, pairBitEnc_length]; omega
  have hL_rg_t : 4 * (nat2Enc (m, B)).length +
      4 * (ratGeomInEnc ((lsNum m * lsNum m, (lsDen m * lsDen m, 2)),
        (2 ^ lsB' m B * lsNum m / lsDen m, (1, lsK m B)))).length +
      4 * (natEnc SR).length + 18 ≤ 2000 * (B + (natEnc m).length + 1) ^ 3 + 2000 := by omega
  have hL_rg_s : 2 * (nat2Enc (m, B)).length +
      (ratGeomInEnc ((lsNum m * lsNum m, (lsDen m * lsDen m, 2)),
        (2 ^ lsB' m B * lsNum m / lsDen m, (1, lsK m B)))).length +
      2 * (natEnc SR).length + 1 ≤ 1000 * (B + (natEnc m).length + 1) + 1000 := by omega
  have hL_sh2_t : 4 * (nat2Enc (m, B)).length + 4 * (natEnc SR).length +
      4 * (natEnc (2 * SR)).length + 18 ≤ 2000 * (B + (natEnc m).length + 1) ^ 3 + 2000 := by omega
  have hL_sh2_s : 2 * (nat2Enc (m, B)).length + (natEnc SR).length +
      2 * (natEnc (2 * SR)).length + 1 ≤ 1000 * (B + (natEnc m).length + 1) + 1000 := by omega
  have hSh2C : tmNatShiftL1.timeOf SR ≤ 500 * (B + (natEnc m).length + 1) ^ 3 + 500 ∧
      tmNatShiftL1.spaceOf SR ≤ 500 * (B + (natEnc m).length + 1) + 500 :=
    ⟨le_trans (tmNatShiftL1_timeOf_le SR) (by omega), le_trans (tmNatShiftL1_spaceOf_le SR) (by omega)⟩
  have hWrg : (natEnc (lsNum m * lsNum m)).length + (natEnc (lsDen m * lsDen m)).length +
      (natEnc 2).length + (natEnc (2 ^ lsB' m B * lsNum m / lsDen m)).length +
      (natEnc 1).length + (natEnc (lsK m B)).length + 1 ≤ 40 * (B + (natEnc m).length + 1) := by omega
  have hK1N : lsK m B + 1 ≤ 12 * (B + (natEnc m).length + 1) := by rw [lsK_eq]; omega
  have hRG_raw := tmRatGeomSum_cost ((lsNum m * lsNum m, (lsDen m * lsDen m, 2)),
    (2 ^ lsB' m B * lsNum m / lsDen m, (1, lsK m B)))
  dsimp only at hRG_raw
  have hRG : tmRatGeomSum.timeOf ((lsNum m * lsNum m, (lsDen m * lsDen m, 2)),
        (2 ^ lsB' m B * lsNum m / lsDen m, (1, lsK m B))) ≤
        3 * 10 ^ 20 * (B + (natEnc m).length + 1) ^ 3 + 3 * 10 ^ 20 ∧
      tmRatGeomSum.spaceOf ((lsNum m * lsNum m, (lsDen m * lsDen m, 2)),
        (2 ^ lsB' m B * lsNum m / lsDen m, (1, lsK m B))) ≤
        3 * 10 ^ 9 * (B + (natEnc m).length + 1) + 3 * 10 ^ 9 := by
    have hKM : (lsK m B + 1) * ((natEnc (lsNum m * lsNum m)).length + (natEnc (lsDen m * lsDen m)).length +
        (natEnc 2).length + (natEnc (2 ^ lsB' m B * lsNum m / lsDen m)).length +
        (natEnc 1).length + (natEnc (lsK m B)).length + 1) ^ 2 ≤
        2 * 10 ^ 4 * (B + (natEnc m).length + 1) ^ 3 := by
      have hsq := Nat.pow_le_pow_left hWrg 2; rw [mul_pow] at hsq
      have h1 := Nat.mul_le_mul hK1N hsq
      have hre : 12 * (B + (natEnc m).length + 1) * (40 ^ 2 * (B + (natEnc m).length + 1) ^ 2) =
          (12 * 40 ^ 2) * (B + (natEnc m).length + 1) ^ 3 := by ring
      rw [hre] at h1; exact le_trans h1 (Nat.mul_le_mul_right _ (by norm_num))
    refine ⟨le_trans hRG_raw.1 ?_, le_trans hRG_raw.2 (scale_lin_le hWrg (by norm_num) (by norm_num))⟩
    have h1 : 10 ^ 16 * ((lsK m B + 1) * ((natEnc (lsNum m * lsNum m)).length +
        (natEnc (lsDen m * lsDen m)).length + (natEnc 2).length +
        (natEnc (2 ^ lsB' m B * lsNum m / lsDen m)).length +
        (natEnc 1).length + (natEnc (lsK m B)).length + 1) ^ 2) ≤
        2 * 10 ^ 20 * (B + (natEnc m).length + 1) ^ 3 := by
      refine le_trans (Nat.mul_le_mul_left (10 ^ 16) hKM) ?_
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by norm_num)
    have h2 : 10 ^ 16 * (lsK m B + 1) ≤ 10 ^ 20 * (B + (natEnc m).length + 1) ^ 3 := by
      refine le_trans (Nat.mul_le_mul_left (10 ^ 16) (le_trans hK1N (Nat.mul_le_mul_left 12 hN_cu))) ?_
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by norm_num)
    have hre : 2 * 10 ^ 20 * (B + (natEnc m).length + 1) ^ 3 +
        10 ^ 20 * (B + (natEnc m).length + 1) ^ 3 =
        3 * 10 ^ 20 * (B + (natEnc m).length + 1) ^ 3 :=
      (fun a x => by ring) (10 ^ 20) ((B + (natEnc m).length + 1) ^ 3)
    exact le_trans (Nat.add_le_add (Nat.add_le_add h1 h2) (show 10 ^ 16 ≤ 3 * 10 ^ 20 by norm_num))
      (by rw [hre])
  have hSRm := comp_ts_big (cT := 7 * 10 ^ 20) (cS := 4 * 10 ^ 9)
    tmLogSmallRemIn tmRatGeomSum (m, B) (tmLogSmallRemIn_cost (m, B)) hRG
    hL_rg_t hL_rg_s (by norm_num) (by norm_num)
  exact comp_ts_big (cT := 2 * 10 ^ 21) (cS := 5 * 10 ^ 9) _ tmNatShiftL1 (m, B) hSRm hSh2C
    hL_sh2_t hL_sh2_s (by norm_num) (by norm_num)

attribute [irreducible] tmLogSmallRawRem

private noncomputable def tmLogSmallRaw :
    TM2Spec nat2Enc intBitEnc
      (fun p : ℕ × ℕ =>
        (((lsL p.1 - 1) * (2 * fixedConstSeries 1 9 2 3 1 (lsB' p.1 p.2) (lsK p.1 p.2)) +
          2 * ratGeomSum (lsNum p.1 * lsNum p.1) (lsDen p.1 * lsDen p.1) 2
            (2 ^ lsB' p.1 p.2 * lsNum p.1 / lsDen p.1) 1 (lsK p.1 p.2) : ℕ) : ℤ)) :=
  let m := TM2Spec.comp (TM2Spec.comp (TM2Spec.pair tmLogSmallTerm1 tmLogSmallRawRem) tmNatAdd) tmNatToInt
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmLogSmallRaw_cost (p : ℕ × ℕ) :
    let N := p.2 + (natEnc p.1).length + 1
    tmLogSmallRaw.timeOf p ≤ 10 ^ 25 * N ^ 3 + 10 ^ 25 ∧
    tmLogSmallRaw.spaceOf p ≤ 2 * 10 ^ 10 * N + 2 * 10 ^ 10 := by
  rcases p with ⟨m, B⟩
  dsimp only [tmLogSmallRaw, TM2Spec.weaken]
  have hN1 : 1 ≤ B + (natEnc m).length + 1 := by omega
  have hNsq : B + (natEnc m).length + 1 ≤ (B + (natEnc m).length + 1) ^ 2 := by
    rw [sq]; exact Nat.le_mul_of_pos_left _ hN1
  have hNcu : (B + (natEnc m).length + 1) ^ 2 ≤ (B + (natEnc m).length + 1) ^ 3 := by
    rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hN1
  have hN_cu : B + (natEnc m).length + 1 ≤ (B + (natEnc m).length + 1) ^ 3 := le_trans hNsq hNcu
  have hb := ls_len_bounds m B; dsimp only at hb
  rcases hb with ⟨hEL, _, hKL, _, _, hnumL, _, h2B'L⟩
  have hBL : (natEnc B).length ≤ B := natEnc_length_le_self B
  have hpL : (nat2Enc (m, B)).length ≤ 3 * (B + (natEnc m).length + 1) + 2 := by
    rw [nat2Enc_len]; dsimp only; omega
  set S2 := fixedConstSeries 1 9 2 3 1 (lsB' m B) (lsK m B)
  set SR := ratGeomSum (lsNum m * lsNum m) (lsDen m * lsDen m) 2
    (2 ^ lsB' m B * lsNum m / lsDen m) 1 (lsK m B)
  have hS2L : (natEnc S2).length ≤ 4 * (B + (natEnc m).length + 1) + 30 := by
    dsimp only [S2]; rw [lsB'_eq, lsK_eq]
    have := fixedConstSeries_len_le 1 9 2 3 1 (B + (natEnc m).length); omega
  have h2S2L : (natEnc (2 * S2)).length ≤ 4 * (B + (natEnc m).length + 1) + 31 :=
    le_trans (natEnc_length_two_mul_le S2) (by omega)
  have hT1L : (natEnc ((lsL m - 1) * (2 * S2))).length ≤ 5 * (B + (natEnc m).length + 1) + 31 := by
    have := natEnc_length_mul_le (lsL m - 1) (2 * S2); omega
  have hpow0L : (natEnc (2 ^ lsB' m B * lsNum m / lsDen m)).length ≤ 3 * (B + (natEnc m).length + 1) + 20 :=
    le_trans (natEnc_length_div_le _ _) (by have := natEnc_length_mul_le (2 ^ lsB' m B) (lsNum m); omega)
  have hSRL : (natEnc SR).length ≤ 4 * (B + (natEnc m).length + 1) + 30 := by
    have h1 := natEnc_length_mono (ratGeomSum_le_mul (lsNum m * lsNum m) (lsDen m * lsDen m) 2
      (2 ^ lsB' m B * lsNum m / lsDen m) 1 (lsK m B))
    have h2 := natEnc_length_mul_le (lsK m B) (2 ^ lsB' m B * lsNum m / lsDen m)
    dsimp only [SR] at h1 ⊢; omega
  have h2SRL : (natEnc (2 * SR)).length ≤ 4 * (B + (natEnc m).length + 1) + 31 :=
    le_trans (natEnc_length_two_mul_le SR) (by omega)
  have hSumL : (natEnc ((lsL m - 1) * (2 * S2) + 2 * SR)).length ≤ 5 * (B + (natEnc m).length + 1) + 32 := by
    have := natEnc_length_add_le ((lsL m - 1) * (2 * S2)) (2 * SR); omega
  have hIntL : (intBitEnc (((lsL m - 1) * (2 * S2) + 2 * SR : ℕ) : ℤ)).length ≤
      5 * (B + (natEnc m).length + 1) + 33 := by rw [intBitEnc_length, Int.natAbs_natCast]; omega
  have hL_addp_t : 6 * (nat2Enc (m, B)).length + 4 * (natEnc ((lsL m - 1) * (2 * S2))).length +
      4 * (natEnc (2 * SR)).length + 22 ≤ 2000 * (B + (natEnc m).length + 1) ^ 3 + 2000 := by omega
  have hL_addp_s : 3 * (nat2Enc (m, B)).length + 3 * (natEnc ((lsL m - 1) * (2 * S2))).length +
      2 * (natEnc (2 * SR)).length + 3 ≤ 1000 * (B + (natEnc m).length + 1) + 1000 := by omega
  have hL_add_t : 4 * (nat2Enc (m, B)).length + 4 * (pairBitEnc natEnc natEnc ((lsL m - 1) * (2 * S2), 2 * SR)).length +
      4 * (natEnc ((lsL m - 1) * (2 * S2) + 2 * SR)).length + 18 ≤
      2000 * (B + (natEnc m).length + 1) ^ 3 + 2000 := by simp only [pairBitEnc_length]; omega
  have hL_add_s : 2 * (nat2Enc (m, B)).length + (pairBitEnc natEnc natEnc ((lsL m - 1) * (2 * S2), 2 * SR)).length +
      2 * (natEnc ((lsL m - 1) * (2 * S2) + 2 * SR)).length + 1 ≤
      1000 * (B + (natEnc m).length + 1) + 1000 := by simp only [pairBitEnc_length]; omega
  have hL_toi_t : 4 * (nat2Enc (m, B)).length + 4 * (natEnc ((lsL m - 1) * (2 * S2) + 2 * SR)).length +
      4 * (intBitEnc (((lsL m - 1) * (2 * S2) + 2 * SR : ℕ) : ℤ)).length + 18 ≤
      2000 * (B + (natEnc m).length + 1) ^ 3 + 2000 := by omega
  have hL_toi_s : 2 * (nat2Enc (m, B)).length + (natEnc ((lsL m - 1) * (2 * S2) + 2 * SR)).length +
      2 * (intBitEnc (((lsL m - 1) * (2 * S2) + 2 * SR : ℕ) : ℤ)).length + 1 ≤
      1000 * (B + (natEnc m).length + 1) + 1000 := by omega
  have hAddC : tmNatAdd.timeOf ((lsL m - 1) * (2 * S2), 2 * SR) ≤ 500 * (B + (natEnc m).length + 1) ^ 3 + 500 ∧
      tmNatAdd.spaceOf ((lsL m - 1) * (2 * S2), 2 * SR) ≤ 500 * (B + (natEnc m).length + 1) + 500 :=
    ⟨le_trans (tmNatAdd_timeOf_le _) (by dsimp only; omega),
     le_trans (tmNatAdd_spaceOf_le _) (by dsimp only; omega)⟩
  have hToIC : tmNatToInt.timeOf ((lsL m - 1) * (2 * S2) + 2 * SR) ≤ 500 * (B + (natEnc m).length + 1) ^ 3 + 500 ∧
      tmNatToInt.spaceOf ((lsL m - 1) * (2 * S2) + 2 * SR) ≤ 500 * (B + (natEnc m).length + 1) + 500 :=
    ⟨le_trans (tmNatToInt_timeOf_le _) (by omega), le_trans (tmNatToInt_spaceOf_le _) (by omega)⟩
  have hAddP := pair_ts_big (cT := 11 * 10 ^ 23) (cS := 15 * 10 ^ 9) tmLogSmallTerm1 tmLogSmallRawRem (m, B)
    (tmLogSmallTerm1_cost (m, B)) (tmLogSmallRawRem_cost (m, B))
    hL_addp_t hL_addp_s (by norm_num) (by norm_num)
  have hAdd := comp_ts_big (cT := 23 * 10 ^ 23) (cS := 16 * 10 ^ 9) _ tmNatAdd (m, B) hAddP hAddC
    hL_add_t hL_add_s (by norm_num) (by norm_num)
  exact comp_ts_big (cT := 10 ^ 25) (cS := 2 * 10 ^ 10) _ tmNatToInt (m, B) hAdd hToIC
    hL_toi_t hL_toi_s (by norm_num) (by norm_num)

attribute [irreducible] tmLogSmallRaw

/-- `FinTM2` realization of `logSmallFixed` in `O((B + |m| + 1)^3)` time and `O(B + |m| + 1)` space. -/
noncomputable def tmLogSmallFixed :
    TM2Spec nat2Enc intBitEnc (fun p : ℕ × ℕ => logSmallFixed p.1 p.2) :=
  let m := TM2Spec.comp (TM2Spec.pair tmLogSmallRaw (TM2Spec.comp tmLogSmallParams tmP4_4)) tmRoundHalfUp
  m.weaken (fun p => by
    unfold logSmallFixed
    dsimp only [lsL, lsG, lsNum, lsDen]
    rw [lsB'_eq, lsK_eq]) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

theorem tmLogSmallFixed_cost (p : ℕ × ℕ) :
    let N := p.2 + (natEnc p.1).length + 1
    tmLogSmallFixed.timeOf p ≤ 5 * 10 ^ 25 * N ^ 3 + 5 * 10 ^ 25 ∧
    tmLogSmallFixed.spaceOf p ≤ 3 * 10 ^ 10 * N + 3 * 10 ^ 10 := by
  rcases p with ⟨m, B⟩
  dsimp only [tmLogSmallFixed, TM2Spec.weaken]
  have hN1 : 1 ≤ B + (natEnc m).length + 1 := by omega
  have hNsq : B + (natEnc m).length + 1 ≤ (B + (natEnc m).length + 1) ^ 2 := by
    rw [sq]; exact Nat.le_mul_of_pos_left _ hN1
  have hNcu : (B + (natEnc m).length + 1) ^ 2 ≤ (B + (natEnc m).length + 1) ^ 3 := by
    rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hN1
  have hN_cu : B + (natEnc m).length + 1 ≤ (B + (natEnc m).length + 1) ^ 3 := le_trans hNsq hNcu
  have hb := ls_len_bounds m B; dsimp only at hb
  rcases hb with ⟨hEL, hB'L, hKL, hGL, _, hnumL, _, h2B'L⟩
  have h1L : (natEnc 1).length = 1 := by decide
  have hBL : (natEnc B).length ≤ B := natEnc_length_le_self B
  have hpL : (nat2Enc (m, B)).length ≤ 3 * (B + (natEnc m).length + 1) + 2 := by
    rw [nat2Enc_len]; dsimp only; omega
  have hParL : (nat4Enc ((lsL m - 1, lsB' m B), (lsK m B, lsG m B))).length ≤
      16 * (B + (natEnc m).length + 1) + 60 := by rw [nat4Enc_len]; dsimp only; omega
  set raw : ℤ := (((lsL m - 1) * (2 * fixedConstSeries 1 9 2 3 1 (lsB' m B) (lsK m B)) +
    2 * ratGeomSum (lsNum m * lsNum m) (lsDen m * lsDen m) 2
      (2 ^ lsB' m B * lsNum m / lsDen m) 1 (lsK m B) : ℕ) : ℤ)
  have hrawAbsL : (natEnc raw.natAbs).length ≤ 5 * (B + (natEnc m).length + 1) + 32 := by
    dsimp only [raw]; rw [Int.natAbs_natCast]
    have hS2 : (natEnc (fixedConstSeries 1 9 2 3 1 (lsB' m B) (lsK m B))).length ≤
        4 * (B + (natEnc m).length + 1) + 30 := by
      rw [lsB'_eq, lsK_eq]; have := fixedConstSeries_len_le 1 9 2 3 1 (B + (natEnc m).length); omega
    have h2S2 := natEnc_length_two_mul_le (fixedConstSeries 1 9 2 3 1 (lsB' m B) (lsK m B))
    have hT1 := natEnc_length_mul_le (lsL m - 1) (2 * fixedConstSeries 1 9 2 3 1 (lsB' m B) (lsK m B))
    have hpow0 : (natEnc (2 ^ lsB' m B * lsNum m / lsDen m)).length ≤ 3 * (B + (natEnc m).length + 1) + 20 :=
      le_trans (natEnc_length_div_le _ _) (by have := natEnc_length_mul_le (2 ^ lsB' m B) (lsNum m); omega)
    have hSR1 := natEnc_length_mono (ratGeomSum_le_mul (lsNum m * lsNum m) (lsDen m * lsDen m) 2
      (2 ^ lsB' m B * lsNum m / lsDen m) 1 (lsK m B))
    have hSR2 := natEnc_length_mul_le (lsK m B) (2 ^ lsB' m B * lsNum m / lsDen m)
    have h2SR := natEnc_length_two_mul_le (ratGeomSum (lsNum m * lsNum m) (lsDen m * lsDen m) 2
      (2 ^ lsB' m B * lsNum m / lsDen m) 1 (lsK m B))
    have hAdd := natEnc_length_add_le
      ((lsL m - 1) * (2 * fixedConstSeries 1 9 2 3 1 (lsB' m B) (lsK m B)))
      (2 * ratGeomSum (lsNum m * lsNum m) (lsDen m * lsDen m) 2
        (2 ^ lsB' m B * lsNum m / lsDen m) 1 (lsK m B))
    omega
  have hrawL : (intBitEnc raw).length ≤ 5 * (B + (natEnc m).length + 1) + 33 := by
    rw [intBitEnc_length]; omega
  have hPL : (pairBitEnc intBitEnc natEnc (raw, lsG m B)).length ≤
      14 * (B + (natEnc m).length + 1) + 80 := by rw [pairBitEnc_length]; dsimp only; omega
  have hOutL : (intBitEnc (roundHalfUp raw (lsG m B))).length ≤ 6 * (B + (natEnc m).length + 1) + 40 := by
    rw [intBitEnc_length]
    have h1 := natEnc_length_mono (roundHalfUp_natAbs_le raw (lsG m B))
    have h2 := natEnc_length_add_le raw.natAbs 1; omega
  have hLgT : 4 * (nat2Enc (m, B)).length + 4 * (nat4Enc ((lsL m - 1, lsB' m B), (lsK m B, lsG m B))).length +
      4 * (natEnc (lsG m B)).length + 18 ≤ 2000 * (B + (natEnc m).length + 1) ^ 3 + 2000 := by omega
  have hLgS : 2 * (nat2Enc (m, B)).length + (nat4Enc ((lsL m - 1, lsB' m B), (lsK m B, lsG m B))).length +
      2 * (natEnc (lsG m B)).length + 1 ≤ 1000 * (B + (natEnc m).length + 1) + 1000 := by omega
  have hLpT : 6 * (nat2Enc (m, B)).length + 4 * (intBitEnc raw).length +
      4 * (natEnc (lsG m B)).length + 22 ≤ 2000 * (B + (natEnc m).length + 1) ^ 3 + 2000 := by omega
  have hLpS : 3 * (nat2Enc (m, B)).length + 3 * (intBitEnc raw).length +
      2 * (natEnc (lsG m B)).length + 3 ≤ 1000 * (B + (natEnc m).length + 1) + 1000 := by omega
  have hLrT : 4 * (nat2Enc (m, B)).length + 4 * (pairBitEnc intBitEnc natEnc (raw, lsG m B)).length +
      4 * (intBitEnc (roundHalfUp raw (lsG m B))).length + 18 ≤
      2000 * (B + (natEnc m).length + 1) ^ 3 + 2000 := by omega
  have hLrS : 2 * (nat2Enc (m, B)).length + (pairBitEnc intBitEnc natEnc (raw, lsG m B)).length +
      2 * (intBitEnc (roundHalfUp raw (lsG m B))).length + 1 ≤
      1000 * (B + (natEnc m).length + 1) + 1000 := by omega
  have hPar : tmLogSmallParams.timeOf (m, B) ≤ 2 * 10 ^ 6 * (B + (natEnc m).length + 1) ^ 3 + 2 * 10 ^ 6 ∧
      tmLogSmallParams.spaceOf (m, B) ≤ 10 ^ 5 * (B + (natEnc m).length + 1) + 10 ^ 5 :=
    ⟨le_trans (tmLogSmallParams_cost (m, B)).1 (Nat.add_le_add (Nat.mul_le_mul_left _ hN_cu) le_rfl),
     (tmLogSmallParams_cost (m, B)).2⟩
  have hP4c := tmP4_cost ((lsL m - 1, lsB' m B), (lsK m B, lsG m B)); dsimp only at hP4c
  have hG := comp_ts_big (c₂ := 1500) (s₂ := 800) (cT := 5 * 10 ^ 6) (cS := 2 * 10 ^ 5) _ tmP4_4 (m, B) hPar
    ⟨le_trans hP4c.2.2.2.1 (by omega), le_trans hP4c.2.2.2.2 (by omega)⟩
    hLgT hLgS (by norm_num) (by norm_num)
  have hRHL : (natEnc raw.natAbs).length + lsG m B + 1 ≤ 60 * (B + (natEnc m).length + 1) := by
    dsimp only [lsG, lsL]; omega
  have hRH : tmRoundHalfUp.timeOf (raw, lsG m B) ≤ 10 ^ 16 * (B + (natEnc m).length + 1) ^ 3 + 10 ^ 16 ∧
      tmRoundHalfUp.spaceOf (raw, lsG m B) ≤ 4 * 10 ^ 8 * (B + (natEnc m).length + 1) + 4 * 10 ^ 8 :=
    ⟨le_trans (tmRoundHalfUp_cost _).1 (scale_sq_to_cube_le hN1 hRHL (by norm_num) (by norm_num)),
     le_trans (tmRoundHalfUp_cost _).2 (scale_lin_le hRHL (by norm_num) (by norm_num))⟩
  have hPair := pair_ts_big (cT := 21 * 10 ^ 24) (cS := 21 * 10 ^ 9) tmLogSmallRaw _ (m, B)
    (tmLogSmallRaw_cost (m, B)) hG hLpT hLpS (by norm_num) (by norm_num)
  exact comp_ts_big (cT := 5 * 10 ^ 25) (cS := 3 * 10 ^ 10) _ tmRoundHalfUp (m, B) hPair hRH
    hLrT hLrS (by norm_num) (by norm_num)

attribute [irreducible] tmLogSmallFixed

end PrimeDirichletTM2.TM2.ArithSubroutines.Transcendentals
