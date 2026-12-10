import PrimeDirichletTM2.ArithSubroutines.Transcendentals.ComplexLogIn

/-!
# Complex Logarithm on the Shifted Circle (`z_3(φ) = 3/2 + exp(i φ)`)

Exports the `FinTM2` machine `tmComplexLogCircleFixed` computing `(Re, Im)` of
the principal branch `Complex.log (3/2 + exp(I * (φ / 2^B)))` to certified
additive error `≤ 2^(-B)` (`complexLogCircleFixed_re_spec`,
`complexLogCircleFixed_im_spec`) in `O((B + |φ| + 1)^4)` time and
`O(B + |φ| + 1)` space (`tmComplexLogCircleFixed_cost`).
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines

namespace PrimeDirichletTM2.TM2.ArithSubroutines.Transcendentals

set_option Elab.async false

private lemma prod_add_eq (a b : ℤ) : (a, b).1 + (a, b).2 = a + b := rfl
private lemma prod_round_eq (a : ℤ) (b : ℕ) : roundHalfUp (a, b).1 (a, b).2 = roundHalfUp a b := rfl

private noncomputable def tmClReRaw1 :
    TM2Spec (pairBitEnc intBitEnc natEnc) intBitEnc
      (fun p : ℤ × ℕ => (clogLoop p.1 (clogG p.2) (clogB' p.2) (clogK p.2) 0 0 ((2 * 2 ^ clogB' p.2) / 3) 1).1) :=
  TM2Spec.comp tmClRaw (TM2Spec.fst intBitEnc intBitEnc)

private lemma tmClReRaw1_cost (p : ℤ × ℕ) :
    let N := p.2 + (natEnc p.1.natAbs).length + 1
    tmClReRaw1.timeOf p ≤ 5 * 10 ^ 44 * N ^ 4 + 5 * 10 ^ 44 ∧
    tmClReRaw1.spaceOf p ≤ 51 * 10 ^ 15 * N + 51 * 10 ^ 15 := by
  rcases p with ⟨φ, B⟩; set N := B + (natEnc φ.natAbs).length + 1
  have hNp := clog_nat_le_pow4 (show 1 ≤ N by omega)
  have hBL := natEnc_length_le_self B
  set raw := clogLoop φ (clogG B) (clogB' B) (clogK B) 0 0 ((2 * 2 ^ clogB' B) / 3) 1
  have hrawL : (natEnc raw.1.natAbs).length ≤ 46 * N + 4 ∧ (natEnc raw.2.natAbs).length ≤ 46 * N + 4 := clRaw_lens φ B
  have hFst : (TM2Spec.fst intBitEnc intBitEnc).timeOf raw ≤ 1000 * N ^ 4 + 1000 ∧
      (TM2Spec.fst intBitEnc intBitEnc).spaceOf raw ≤ 500 * N + 500 := by
    rw [tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf]; simp only [intBitEnc_length]
    exact ⟨le_trans (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left 1000 hNp.1) 1000), by omega⟩
  have hLT : 4 * (pairBitEnc intBitEnc natEnc (φ, B)).length + 4 * (int2Enc raw).length +
      4 * (intBitEnc raw.1).length + 18 ≤ 2000 * N ^ 4 + 2000 :=
    le_trans (by simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2000 hNp.1) 2000)
  have hLS : 2 * (pairBitEnc intBitEnc natEnc (φ, B)).length + (int2Enc raw).length +
      2 * (intBitEnc raw.1).length + 1 ≤ 1000 * N + 1000 := by
    simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega
  dsimp only [tmClReRaw1]
  exact comp_ts_big (c₂ := 1000) (s₂ := 500) (cT := 5 * 10 ^ 44) (cS := 51 * 10 ^ 15)
    tmClRaw (TM2Spec.fst intBitEnc intBitEnc) (φ, B) (tmClRaw_cost (φ, B)) hFst hLT hLS (by norm_num) (by norm_num)

attribute [irreducible] tmClReRaw1

private noncomputable def tmClReSum :
    TM2Spec (pairBitEnc intBitEnc natEnc) intBitEnc
      (fun p : ℤ × ℕ => logThreeHalvesFixed (clogB' p.2) +
        (clogLoop p.1 (clogG p.2) (clogB' p.2) (clogK p.2) 0 0 ((2 * 2 ^ clogB' p.2) / 3) 1).1) :=
  let m := TM2Spec.comp (TM2Spec.pair tmClLog32 tmClReRaw1) tmIntAdd
  m.weaken (fun _ => prod_add_eq _ _) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmClReSum_cost (p : ℤ × ℕ) :
    let N := p.2 + (natEnc p.1.natAbs).length + 1
    tmClReSum.timeOf p ≤ 23 * 10 ^ 44 * N ^ 4 + 23 * 10 ^ 44 ∧
    tmClReSum.spaceOf p ≤ 6 * 10 ^ 16 * N + 6 * 10 ^ 16 := by
  rcases p with ⟨φ, B⟩; set N := B + (natEnc φ.natAbs).length + 1
  have hNp := clog_nat_le_pow4 (show 1 ≤ N by omega)
  have hBL := natEnc_length_le_self B
  set raw := clogLoop φ (clogG B) (clogB' B) (clogK B) 0 0 ((2 * 2 ^ clogB' B) / 3) 1
  have hrawL : (natEnc raw.1.natAbs).length ≤ 46 * N + 4 ∧ (natEnc raw.2.natAbs).length ≤ 46 * N + 4 := clRaw_lens φ B
  have hl32L : (natEnc (logThreeHalvesFixed (clogB' B)).natAbs).length ≤ 22 * N + 2 :=
    le_trans (logThreeHalvesFixed_len_le _) (by dsimp only [clogB', clogG]; omega)
  have hsumL : (natEnc (logThreeHalvesFixed (clogB' B) + raw.1).natAbs).length ≤ 46 * N + 5 :=
    le_trans (natEnc_length_intAdd_le _ _) (by omega)
  have hLL2 := lin_le_2000 hNp.1 (a := (pairBitEnc intBitEnc natEnc (φ, B)).length)
    (b := (intBitEnc (logThreeHalvesFixed (clogB' B))).length) (c := (intBitEnc raw.1).length)
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
    (by rw [intBitEnc_length]; omega) (by rw [intBitEnc_length]; omega)
  have hLL3 := lin_le_2000 hNp.1 (a := (pairBitEnc intBitEnc natEnc (φ, B)).length)
    (b := (int2Enc (logThreeHalvesFixed (clogB' B), raw.1)).length)
    (c := (intBitEnc (logThreeHalvesFixed (clogB' B) + raw.1)).length)
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by rw [intBitEnc_length]; omega)
  have hAdd0 := tmIntAdd_cost (logThreeHalvesFixed (clogB' B), raw.1); dsimp only at hAdd0
  have hAdd : tmIntAdd.timeOf (logThreeHalvesFixed (clogB' B), raw.1) ≤ 10 ^ 7 * N ^ 4 + 10 ^ 7 ∧
      tmIntAdd.spaceOf (logThreeHalvesFixed (clogB' B), raw.1) ≤ 10 ^ 5 * N + 10 ^ 5 :=
    ⟨le_trans hAdd0.1 (le_trans (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hNp.1) _)),
     le_trans hAdd0.2 (by omega)⟩
  have hSumP := pair_ts_big (cT := 11 * 10 ^ 44) (cS := 55 * 10 ^ 15)
    tmClLog32 tmClReRaw1 (φ, B) (tmClLog32_cost (φ, B)) (tmClReRaw1_cost (φ, B))
    hLL2.2.2.1 hLL2.2.2.2 (by norm_num) (by norm_num)
  dsimp only [tmClReSum, TM2Spec.weaken]
  have hL1 : 4 * (pairBitEnc intBitEnc natEnc (φ, B)).length +
      4 * (int2Enc (logThreeHalvesFixed (clogB' B), raw.1)).length +
      4 * (intBitEnc ((logThreeHalvesFixed (clogB' B), raw.1).1 + (logThreeHalvesFixed (clogB' B), raw.1).2)).length + 18 ≤
      2000 * N ^ 4 + 2000 := by rw [prod_add_eq]; exact hLL3.1
  have hL2 : 2 * (pairBitEnc intBitEnc natEnc (φ, B)).length +
      (int2Enc (logThreeHalvesFixed (clogB' B), raw.1)).length +
      2 * (intBitEnc ((logThreeHalvesFixed (clogB' B), raw.1).1 + (logThreeHalvesFixed (clogB' B), raw.1).2)).length + 1 ≤
      1000 * N + 1000 := by rw [prod_add_eq]; exact hLL3.2.1
  exact comp_ts_big (c₂ := 10 ^ 7) (s₂ := 10 ^ 5) (cT := 23 * 10 ^ 44) (cS := 6 * 10 ^ 16)
    (TM2Spec.pair tmClLog32 tmClReRaw1) tmIntAdd (φ, B) hSumP hAdd hL1 hL2 (by norm_num) (by norm_num)

attribute [irreducible] tmClReSum

private noncomputable def tmClReOut :
    TM2Spec (pairBitEnc intBitEnc natEnc) intBitEnc
      (fun p : ℤ × ℕ => roundHalfUp (logThreeHalvesFixed (clogB' p.2) +
        (clogLoop p.1 (clogG p.2) (clogB' p.2) (clogK p.2) 0 0 ((2 * 2 ^ clogB' p.2) / 3) 1).1) (clogG p.2)) :=
  let m := TM2Spec.comp (TM2Spec.pair tmClReSum tmClG) tmRoundHalfUp
  m.weaken (fun _ => prod_round_eq _ _) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmClReOut_cost (p : ℤ × ℕ) :
    let N := p.2 + (natEnc p.1.natAbs).length + 1
    tmClReOut.timeOf p ≤ 11 * 10 ^ 45 * N ^ 4 + 11 * 10 ^ 45 ∧
    tmClReOut.spaceOf p ≤ 8 * 10 ^ 16 * N + 8 * 10 ^ 16 := by
  rcases p with ⟨φ, B⟩; set N := B + (natEnc φ.natAbs).length + 1
  have hNp := clog_nat_le_pow4 (show 1 ≤ N by omega)
  have hBL := natEnc_length_le_self B
  have hGL : (natEnc (clogG B)).length ≤ N + 7 := le_trans (clogG_len_le B) (by omega)
  have hGle : clogG B ≤ 21 * N := by dsimp only [clogG]; omega
  set raw := clogLoop φ (clogG B) (clogB' B) (clogK B) 0 0 ((2 * 2 ^ clogB' B) / 3) 1
  have hrawL : (natEnc raw.1.natAbs).length ≤ 46 * N + 4 ∧ (natEnc raw.2.natAbs).length ≤ 46 * N + 4 := clRaw_lens φ B
  have hl32L : (natEnc (logThreeHalvesFixed (clogB' B)).natAbs).length ≤ 22 * N + 2 :=
    le_trans (logThreeHalvesFixed_len_le _) (by dsimp only [clogB', clogG]; omega)
  have hsumL : (natEnc (logThreeHalvesFixed (clogB' B) + raw.1).natAbs).length ≤ 46 * N + 5 :=
    le_trans (natEnc_length_intAdd_le _ _) (by omega)
  have houtL : (natEnc (roundHalfUp (logThreeHalvesFixed (clogB' B) + raw.1) (clogG B)).natAbs).length ≤ 46 * N + 6 :=
    le_trans (natEnc_length_mono (roundHalfUp_natAbs_le _ _)) (le_trans (natEnc_length_succ_le _) (by omega))
  have hLL4 := lin_le_2000 hNp.1 (a := (pairBitEnc intBitEnc natEnc (φ, B)).length)
    (b := (intBitEnc (logThreeHalvesFixed (clogB' B) + raw.1)).length) (c := (natEnc (clogG B)).length)
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega) (by rw [intBitEnc_length]; omega) (by omega)
  have hLT5 : 4 * (pairBitEnc intBitEnc natEnc (φ, B)).length +
      4 * (pairBitEnc intBitEnc natEnc (logThreeHalvesFixed (clogB' B) + raw.1, clogG B)).length +
      4 * (intBitEnc (roundHalfUp (logThreeHalvesFixed (clogB' B) + raw.1) (clogG B))).length + 18 ≤
      2000 * N ^ 4 + 2000 :=
    le_trans (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2000 hNp.1) 2000)
  have hLS5 : 2 * (pairBitEnc intBitEnc natEnc (φ, B)).length +
      (pairBitEnc intBitEnc natEnc (logThreeHalvesFixed (clogB' B) + raw.1, clogG B)).length +
      2 * (intBitEnc (roundHalfUp (logThreeHalvesFixed (clogB' B) + raw.1) (clogG B))).length + 1 ≤
      1000 * N + 1000 := by simp only [pairBitEnc_length, intBitEnc_length]; omega
  have hRW : (natEnc (logThreeHalvesFixed (clogB' B) + raw.1).natAbs).length + clogG B + 1 ≤ 73 * N := by omega
  have hRsq : ((natEnc (logThreeHalvesFixed (clogB' B) + raw.1).natAbs).length + clogG B + 1) ^ 2 ≤ 5329 * N ^ 4 := by
    have h1 := Nat.pow_le_pow_left hRW 2
    have h2 : (73 * N) ^ 2 = 5329 * N ^ 2 := (fun n : ℕ => by ring) N
    rw [h2] at h1; exact le_trans h1 (Nat.mul_le_mul_left 5329 hNp.2.1)
  have hR0 := tmRoundHalfUp_cost (logThreeHalvesFixed (clogB' B) + raw.1, clogG B); dsimp only at hR0
  have hR : tmRoundHalfUp.timeOf (logThreeHalvesFixed (clogB' B) + raw.1, clogG B) ≤ 10 ^ 12 * N ^ 4 + 10 ^ 12 ∧
      tmRoundHalfUp.spaceOf (logThreeHalvesFixed (clogB' B) + raw.1, clogG B) ≤ 2 * 10 ^ 6 * N + 2 * 10 ^ 6 :=
    ⟨le_trans hR0.1 (Nat.add_le_add (le_trans (Nat.mul_le_mul_left _ hRsq)
        (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by norm_num))) (by norm_num)),
     le_trans hR0.2 (scale_lin_le hRW (by norm_num) (by norm_num))⟩
  have hG4 : tmClG.timeOf (φ, B) ≤ 5000 * N ^ 4 + 5000 ∧ tmClG.spaceOf (φ, B) ≤ 2000 * N + 2000 :=
    ⟨le_trans (tmClG_cost (φ, B)).1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hNp.1) _), (tmClG_cost (φ, B)).2⟩
  have hRndP := pair_ts_big (cT := 5 * 10 ^ 45) (cS := 7 * 10 ^ 16)
    tmClReSum tmClG (φ, B) (tmClReSum_cost (φ, B)) hG4 hLL4.2.2.1 hLL4.2.2.2 (by norm_num) (by norm_num)
  dsimp only [tmClReOut, TM2Spec.weaken]
  have hT5' : 4 * (pairBitEnc intBitEnc natEnc (φ, B)).length +
      4 * (pairBitEnc intBitEnc natEnc (logThreeHalvesFixed (clogB' B) + raw.1, clogG B)).length +
      4 * (intBitEnc (roundHalfUp (logThreeHalvesFixed (clogB' B) + raw.1, clogG B).1
        (logThreeHalvesFixed (clogB' B) + raw.1, clogG B).2)).length + 18 ≤ 2000 * N ^ 4 + 2000 := by
    rw [prod_round_eq]; exact hLT5
  have hS5' : 2 * (pairBitEnc intBitEnc natEnc (φ, B)).length +
      (pairBitEnc intBitEnc natEnc (logThreeHalvesFixed (clogB' B) + raw.1, clogG B)).length +
      2 * (intBitEnc (roundHalfUp (logThreeHalvesFixed (clogB' B) + raw.1, clogG B).1
        (logThreeHalvesFixed (clogB' B) + raw.1, clogG B).2)).length + 1 ≤ 1000 * N + 1000 := by
    rw [prod_round_eq]; exact hLS5
  exact comp_ts_big (c₂ := 10 ^ 12) (s₂ := 2 * 10 ^ 6) (cT := 11 * 10 ^ 45) (cS := 8 * 10 ^ 16)
    (TM2Spec.pair tmClReSum tmClG) tmRoundHalfUp (φ, B) hRndP hR hT5' hS5' (by norm_num) (by norm_num)

attribute [irreducible] tmClReOut

private noncomputable def tmClImRaw2 :
    TM2Spec (pairBitEnc intBitEnc natEnc) intBitEnc
      (fun p : ℤ × ℕ => (clogLoop p.1 (clogG p.2) (clogB' p.2) (clogK p.2) 0 0 ((2 * 2 ^ clogB' p.2) / 3) 1).2) :=
  TM2Spec.comp tmClRaw (TM2Spec.snd intBitEnc intBitEnc)

private lemma tmClImRaw2_cost (p : ℤ × ℕ) :
    let N := p.2 + (natEnc p.1.natAbs).length + 1
    tmClImRaw2.timeOf p ≤ 5 * 10 ^ 44 * N ^ 4 + 5 * 10 ^ 44 ∧
    tmClImRaw2.spaceOf p ≤ 51 * 10 ^ 15 * N + 51 * 10 ^ 15 := by
  rcases p with ⟨φ, B⟩; set N := B + (natEnc φ.natAbs).length + 1
  have hNp := clog_nat_le_pow4 (show 1 ≤ N by omega)
  have hBL := natEnc_length_le_self B
  set raw := clogLoop φ (clogG B) (clogB' B) (clogK B) 0 0 ((2 * 2 ^ clogB' B) / 3) 1
  have hrawL : (natEnc raw.1.natAbs).length ≤ 46 * N + 4 ∧ (natEnc raw.2.natAbs).length ≤ 46 * N + 4 := clRaw_lens φ B
  have hSnd : (TM2Spec.snd intBitEnc intBitEnc).timeOf raw ≤ 1000 * N ^ 4 + 1000 ∧
      (TM2Spec.snd intBitEnc intBitEnc).spaceOf raw ≤ 500 * N + 500 := by
    rw [tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf]; simp only [intBitEnc_length]
    exact ⟨le_trans (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left 1000 hNp.1) 1000), by omega⟩
  have hLT : 4 * (pairBitEnc intBitEnc natEnc (φ, B)).length + 4 * (int2Enc raw).length +
      4 * (intBitEnc raw.2).length + 18 ≤ 2000 * N ^ 4 + 2000 :=
    le_trans (by simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2000 hNp.1) 2000)
  have hLS : 2 * (pairBitEnc intBitEnc natEnc (φ, B)).length + (int2Enc raw).length +
      2 * (intBitEnc raw.2).length + 1 ≤ 1000 * N + 1000 := by
    simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega
  dsimp only [tmClImRaw2]
  exact comp_ts_big (c₂ := 1000) (s₂ := 500) (cT := 5 * 10 ^ 44) (cS := 51 * 10 ^ 15)
    tmClRaw (TM2Spec.snd intBitEnc intBitEnc) (φ, B) (tmClRaw_cost (φ, B)) hSnd hLT hLS (by norm_num) (by norm_num)

attribute [irreducible] tmClImRaw2

private noncomputable def tmClImOut :
    TM2Spec (pairBitEnc intBitEnc natEnc) intBitEnc
      (fun p : ℤ × ℕ => roundHalfUp
        (clogLoop p.1 (clogG p.2) (clogB' p.2) (clogK p.2) 0 0 ((2 * 2 ^ clogB' p.2) / 3) 1).2 (clogG p.2)) :=
  let m := TM2Spec.comp (TM2Spec.pair tmClImRaw2 tmClG) tmRoundHalfUp
  m.weaken (fun _ => prod_round_eq _ _) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmClImOut_cost (p : ℤ × ℕ) :
    let N := p.2 + (natEnc p.1.natAbs).length + 1
    tmClImOut.timeOf p ≤ 3 * 10 ^ 45 * N ^ 4 + 3 * 10 ^ 45 ∧
    tmClImOut.spaceOf p ≤ 7 * 10 ^ 16 * N + 7 * 10 ^ 16 := by
  rcases p with ⟨φ, B⟩; set N := B + (natEnc φ.natAbs).length + 1
  have hNp := clog_nat_le_pow4 (show 1 ≤ N by omega)
  have hBL := natEnc_length_le_self B
  have hGL : (natEnc (clogG B)).length ≤ N + 7 := le_trans (clogG_len_le B) (by omega)
  have hGle : clogG B ≤ 21 * N := by dsimp only [clogG]; omega
  set raw := clogLoop φ (clogG B) (clogB' B) (clogK B) 0 0 ((2 * 2 ^ clogB' B) / 3) 1
  have hrawL : (natEnc raw.1.natAbs).length ≤ 46 * N + 4 ∧ (natEnc raw.2.natAbs).length ≤ 46 * N + 4 := clRaw_lens φ B
  have houtL : (natEnc (roundHalfUp raw.2 (clogG B)).natAbs).length ≤ 46 * N + 5 :=
    le_trans (natEnc_length_mono (roundHalfUp_natAbs_le _ _)) (le_trans (natEnc_length_succ_le _) (by omega))
  have hLL2 := lin_le_2000 hNp.1 (a := (pairBitEnc intBitEnc natEnc (φ, B)).length)
    (b := (intBitEnc raw.2).length) (c := (natEnc (clogG B)).length)
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega) (by rw [intBitEnc_length]; omega) (by omega)
  have hLT3 : 4 * (pairBitEnc intBitEnc natEnc (φ, B)).length +
      4 * (pairBitEnc intBitEnc natEnc (raw.2, clogG B)).length +
      4 * (intBitEnc (roundHalfUp raw.2 (clogG B))).length + 18 ≤ 2000 * N ^ 4 + 2000 :=
    le_trans (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2000 hNp.1) 2000)
  have hLS3 : 2 * (pairBitEnc intBitEnc natEnc (φ, B)).length +
      (pairBitEnc intBitEnc natEnc (raw.2, clogG B)).length +
      2 * (intBitEnc (roundHalfUp raw.2 (clogG B))).length + 1 ≤ 1000 * N + 1000 := by
    simp only [pairBitEnc_length, intBitEnc_length]; omega
  have hRW : (natEnc raw.2.natAbs).length + clogG B + 1 ≤ 72 * N := by omega
  have hRsq : ((natEnc raw.2.natAbs).length + clogG B + 1) ^ 2 ≤ 5184 * N ^ 4 := by
    have h1 := Nat.pow_le_pow_left hRW 2
    have h2 : (72 * N) ^ 2 = 5184 * N ^ 2 := (fun n : ℕ => by ring) N
    rw [h2] at h1; exact le_trans h1 (Nat.mul_le_mul_left 5184 hNp.2.1)
  have hR0 := tmRoundHalfUp_cost (raw.2, clogG B); dsimp only at hR0
  have hR : tmRoundHalfUp.timeOf (raw.2, clogG B) ≤ 10 ^ 12 * N ^ 4 + 10 ^ 12 ∧
      tmRoundHalfUp.spaceOf (raw.2, clogG B) ≤ 2 * 10 ^ 6 * N + 2 * 10 ^ 6 :=
    ⟨le_trans hR0.1 (Nat.add_le_add (le_trans (Nat.mul_le_mul_left _ hRsq)
        (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by norm_num))) (by norm_num)),
     le_trans hR0.2 (scale_lin_le hRW (by norm_num) (by norm_num))⟩
  have hG4 : tmClG.timeOf (φ, B) ≤ 5000 * N ^ 4 + 5000 ∧ tmClG.spaceOf (φ, B) ≤ 2000 * N + 2000 :=
    ⟨le_trans (tmClG_cost (φ, B)).1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hNp.1) _), (tmClG_cost (φ, B)).2⟩
  have hRndP := pair_ts_big (cT := 11 * 10 ^ 44) (cS := 6 * 10 ^ 16)
    tmClImRaw2 tmClG (φ, B) (tmClImRaw2_cost (φ, B)) hG4 hLL2.2.2.1 hLL2.2.2.2 (by norm_num) (by norm_num)
  dsimp only [tmClImOut, TM2Spec.weaken]
  have hT3' : 4 * (pairBitEnc intBitEnc natEnc (φ, B)).length +
      4 * (pairBitEnc intBitEnc natEnc (raw.2, clogG B)).length +
      4 * (intBitEnc (roundHalfUp (raw.2, clogG B).1 (raw.2, clogG B).2)).length + 18 ≤ 2000 * N ^ 4 + 2000 := by
    rw [prod_round_eq]; exact hLT3
  have hS3' : 2 * (pairBitEnc intBitEnc natEnc (φ, B)).length +
      (pairBitEnc intBitEnc natEnc (raw.2, clogG B)).length +
      2 * (intBitEnc (roundHalfUp (raw.2, clogG B).1 (raw.2, clogG B).2)).length + 1 ≤ 1000 * N + 1000 := by
    rw [prod_round_eq]; exact hLS3
  exact comp_ts_big (c₂ := 10 ^ 12) (s₂ := 2 * 10 ^ 6) (cT := 3 * 10 ^ 45) (cS := 7 * 10 ^ 16)
    (TM2Spec.pair tmClImRaw2 tmClG) tmRoundHalfUp (φ, B) hRndP hR hT3' hS3' (by norm_num) (by norm_num)

attribute [irreducible] tmClImOut

/-- `FinTM2` machine computing `(Re, Im)` of principal `Complex.log (3/2 + exp (I * (φ / 2^B)))`
to certified additive error `≤ 2^(-B)` (`complexLogCircleFixed_re_spec`, `complexLogCircleFixed_im_spec`). -/
noncomputable def tmComplexLogCircleFixed :
    TM2Spec (pairBitEnc intBitEnc natEnc) int2Enc (fun p : ℤ × ℕ => complexLogCircleFixed p.1 p.2) :=
  let m := TM2Spec.pair tmClReOut tmClImOut
  m.weaken (fun p => by unfold complexLogCircleFixed; dsimp only)
    m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

theorem tmComplexLogCircleFixed_cost (p : ℤ × ℕ) :
    let N := p.2 + (natEnc p.1.natAbs).length + 1
    tmComplexLogCircleFixed.timeOf p ≤ 3 * 10 ^ 46 * N ^ 4 + 3 * 10 ^ 46 ∧
    tmComplexLogCircleFixed.spaceOf p ≤ 2 * 10 ^ 17 * N + 2 * 10 ^ 17 := by
  rcases p with ⟨φ, B⟩; set N := B + (natEnc φ.natAbs).length + 1
  have hNp := clog_nat_le_pow4 (show 1 ≤ N by omega)
  have hBL := natEnc_length_le_self B
  set raw := clogLoop φ (clogG B) (clogB' B) (clogK B) 0 0 ((2 * 2 ^ clogB' B) / 3) 1
  have hrawL : (natEnc raw.1.natAbs).length ≤ 46 * N + 4 ∧ (natEnc raw.2.natAbs).length ≤ 46 * N + 4 := clRaw_lens φ B
  have hl32L : (natEnc (logThreeHalvesFixed (clogB' B)).natAbs).length ≤ 22 * N + 2 :=
    le_trans (logThreeHalvesFixed_len_le _) (by dsimp only [clogB', clogG]; omega)
  have hsumL : (natEnc (logThreeHalvesFixed (clogB' B) + raw.1).natAbs).length ≤ 46 * N + 5 :=
    le_trans (natEnc_length_intAdd_le _ _) (by omega)
  have hReL : (natEnc (roundHalfUp (logThreeHalvesFixed (clogB' B) + raw.1) (clogG B)).natAbs).length ≤ 46 * N + 6 :=
    le_trans (natEnc_length_mono (roundHalfUp_natAbs_le _ _)) (le_trans (natEnc_length_succ_le _) (by omega))
  have hImL : (natEnc (roundHalfUp raw.2 (clogG B)).natAbs).length ≤ 46 * N + 5 :=
    le_trans (natEnc_length_mono (roundHalfUp_natAbs_le _ _)) (le_trans (natEnc_length_succ_le _) (by omega))
  have hLL := lin_le_2000 hNp.1 (a := (pairBitEnc intBitEnc natEnc (φ, B)).length)
    (b := (intBitEnc (roundHalfUp (logThreeHalvesFixed (clogB' B) + raw.1) (clogG B))).length)
    (c := (intBitEnc (roundHalfUp raw.2 (clogG B))).length)
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
    (by rw [intBitEnc_length]; omega) (by rw [intBitEnc_length]; omega)
  dsimp only [tmComplexLogCircleFixed, TM2Spec.weaken]
  exact pair_ts_big (cT := 3 * 10 ^ 46) (cS := 2 * 10 ^ 17) tmClReOut tmClImOut (φ, B)
    (tmClReOut_cost (φ, B)) (tmClImOut_cost (φ, B)) hLL.2.2.1 hLL.2.2.2 (by norm_num) (by norm_num)

attribute [irreducible] tmComplexLogCircleFixed

end PrimeDirichletTM2.TM2.ArithSubroutines.Transcendentals
