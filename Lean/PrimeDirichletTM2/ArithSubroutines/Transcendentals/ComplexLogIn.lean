import PrimeDirichletTM2.ArithSubroutines.Transcendentals.ComplexLogLoop
import PrimeDirichletTM2.ArithSubroutines.Transcendentals.PiAndLog

/-!
# Input Assembly & Raw-Sum Machines for `complexLogCircleFixed` (`Transcendentals.ComplexLogIn`)

Provides `[irreducible]` parameter/input machines (`tmClG`, `tmClB'`, `tmClK`, `tmClP1`, `tmClIn`),
the raw series machine `tmClRaw` (`O(N^4)` time, `O(N)` space), and `tmClLog32` (`O(N^3)` time, `O(N)` space).
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines

namespace PrimeDirichletTM2.TM2.ArithSubroutines.Transcendentals

set_option Elab.async false

lemma clog_nat_le_pow4 {N : ℕ} (hN1 : 1 ≤ N) : N ≤ N ^ 4 ∧ N ^ 2 ≤ N ^ 4 ∧ N ^ 3 ≤ N ^ 4 := by
  have h2 : N ≤ N ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left N hN1
  have h3 : N ^ 2 ≤ N ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right (N ^ 2) hN1
  have h4 : N ^ 3 ≤ N ^ 4 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right (N ^ 3) hN1
  exact ⟨le_trans (le_trans h2 h3) h4, le_trans h3 h4, h4⟩

lemma natEnc_20_le6 : (natEnc 20).length ≤ 6 :=
  le_trans (natEnc_length_mono (show 20 ≤ 2 ^ 5 by norm_num)) (natEnc_length_two_pow_le 5)

lemma clogG_len_le (B : ℕ) : (natEnc (clogG B)).length ≤ B + 8 := by
  have hBL := natEnc_length_le_self B; have h20 := natEnc_20_le6
  exact le_trans (natEnc_length_add_le B 20) (by omega)

lemma clogB'_len_le (B : ℕ) : (natEnc (clogB' B)).length ≤ B + 9 := by
  have hBL := natEnc_length_le_self B; have hGL := clogG_len_le B
  exact le_trans (natEnc_length_add_le B (clogG B)) (by omega)

lemma clogK_len_le (B : ℕ) : (natEnc (clogK B)).length ≤ B + 9 := by
  have hBL := natEnc_length_le_self B; have h20 := natEnc_20_le6
  have h2BL := natEnc_length_two_mul_le B
  exact le_trans (natEnc_length_add_le (2 * B) 20) (by omega)

lemma logThreeHalvesFixed_len_le (B' : ℕ) :
    (natEnc (logThreeHalvesFixed B').natAbs).length ≤ B' + 2 := by
  have hspec := logThreeHalvesFixed_spec B'
  have h2p : (0 : ℝ) < (2 : ℝ) ^ B' := by positivity
  have hlog : |Real.log (3 / 2)| ≤ 1 := by
    have hlo : (0 : ℝ) ≤ Real.log (3 / 2) := Real.log_nonneg (by norm_num)
    have hhi : Real.log (3 / 2) ≤ 1 := le_trans (Real.log_le_sub_one_of_pos (by norm_num)) (by norm_num)
    rw [abs_of_nonneg hlo]; exact hhi
  have htri : |(logThreeHalvesFixed B' : ℝ) / (2 : ℝ) ^ B'| ≤ 2 := by
    have h1 := abs_add_le ((logThreeHalvesFixed B' : ℝ) / (2 : ℝ) ^ B' - Real.log (3 / 2)) (Real.log (3 / 2))
    rw [sub_add_cancel] at h1
    have h2 : (2 : ℝ) ^ (-(B' : ℤ)) ≤ 1 := by
      rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    linarith
  rw [abs_div, abs_of_pos h2p, div_le_iff₀ h2p] at htri
  have hnat : ((logThreeHalvesFixed B').natAbs : ℝ) ≤ ((2 ^ (B' + 1) : ℕ) : ℝ) := by
    rw [int_natAbs_cast_real]; push_cast; rw [pow_succ']; linarith
  have hcap : (logThreeHalvesFixed B').natAbs ≤ 2 ^ (B' + 1) := by exact_mod_cast hnat
  exact le_trans (natEnc_length_mono hcap) (natEnc_length_two_pow_le _)

lemma clRaw_lens (φ : ℤ) (B : ℕ) :
    let N := B + (natEnc φ.natAbs).length + 1
    let raw := clogLoop φ (clogG B) (clogB' B) (clogK B) 0 0 ((2 * 2 ^ clogB' B) / 3) 1
    (natEnc raw.1.natAbs).length ≤ 46 * N + 4 ∧ (natEnc raw.2.natAbs).length ≤ 46 * N + 4 := by
  intro N raw
  have hp1L : (natEnc ((2 * 2 ^ clogB' B) / 3)).length ≤ 22 * N + 1 :=
    le_trans (natEnc_length_mono (show (2 * 2 ^ clogB' B) / 3 ≤ 2 ^ clogB' B by omega))
      (le_trans (natEnc_length_two_pow_le _) (by dsimp only [clogB', clogG]; omega))
  have hK : clogK B ≤ 22 * N := by dsimp only [clogK]; omega
  have hlen := clogLoop_len_le φ (clogG B) (clogB' B) (clogK B) 0 0 ((2 * 2 ^ clogB' B) / 3) 1
  simp only [Int.natAbs_zero, natEnc_length_zero] at hlen
  exact ⟨le_trans hlen.1 (by omega), le_trans hlen.2 (by omega)⟩

noncomputable def tmClG :
    TM2Spec (pairBitEnc intBitEnc natEnc) natEnc (fun p : ℤ × ℕ => clogG p.2) :=
  let m := TM2Spec.comp (TM2Spec.snd intBitEnc natEnc) (tmAddConst 20)
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma tmClG_cost (p : ℤ × ℕ) :
    let N := p.2 + (natEnc p.1.natAbs).length + 1
    tmClG.timeOf p ≤ 5000 * N + 5000 ∧ tmClG.spaceOf p ≤ 2000 * N + 2000 := by
  rcases p with ⟨φ, B⟩; set N := B + (natEnc φ.natAbs).length + 1
  have hBL := natEnc_length_le_self B; have h20 := natEnc_20_le6
  have hGL : (natEnc (B + 20)).length ≤ N + 7 := le_trans (natEnc_length_add_le B 20) (by omega)
  dsimp only [tmClG, TM2Spec.weaken]
  exact comp_ts_big (c₁ := 100) (s₁ := 50) (c₂ := 1000) (s₂ := 400) (cT := 5000) (cS := 2000)
    (TM2Spec.snd intBitEnc natEnc) (tmAddConst 20) (φ, B)
    ⟨by rw [tm2Spec_snd_timeOf]; simp only [intBitEnc_length]; omega,
     by rw [tm2Spec_snd_spaceOf]; simp only [intBitEnc_length]; omega⟩
    ⟨le_trans (tmAddConst_cost 20 B).1 (by omega), le_trans (tmAddConst_cost 20 B).2 (by omega)⟩
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)

attribute [irreducible] tmClG

noncomputable def tmClB' :
    TM2Spec (pairBitEnc intBitEnc natEnc) natEnc (fun p : ℤ × ℕ => clogB' p.2) :=
  let m := TM2Spec.comp (TM2Spec.pair (TM2Spec.snd intBitEnc natEnc) tmClG) tmNatAdd
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma tmClB'_cost (p : ℤ × ℕ) :
    let N := p.2 + (natEnc p.1.natAbs).length + 1
    tmClB'.timeOf p ≤ 3 * 10 ^ 4 * N + 3 * 10 ^ 4 ∧ tmClB'.spaceOf p ≤ 5000 * N + 5000 := by
  rcases p with ⟨φ, B⟩; set N := B + (natEnc φ.natAbs).length + 1
  have hBL := natEnc_length_le_self B; have h20 := natEnc_20_le6
  have hGL : (natEnc (clogG B)).length ≤ N + 7 := le_trans (natEnc_length_add_le B 20) (by omega)
  have hB'L : (natEnc (B + clogG B)).length ≤ N + 8 := le_trans (natEnc_length_add_le B (clogG B)) (by omega)
  have hP := pair_ts_big (c₁ := 100) (s₁ := 50) (cT := 13 * 10 ^ 3) (cS := 3200)
    (TM2Spec.snd intBitEnc natEnc) tmClG (φ, B)
    ⟨by rw [tm2Spec_snd_timeOf]; simp only [intBitEnc_length]; omega,
     by rw [tm2Spec_snd_spaceOf]; simp only [intBitEnc_length]; omega⟩
    (tmClG_cost (φ, B))
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  dsimp only [tmClB', TM2Spec.weaken]
  exact comp_ts_big (c₂ := 500) (s₂ := 200) (cT := 3 * 10 ^ 4) (cS := 5000)
    (TM2Spec.pair (TM2Spec.snd intBitEnc natEnc) tmClG) tmNatAdd (φ, B) hP
    ⟨le_trans (tmNatAdd_timeOf_le (B, clogG B)) (by dsimp only; omega),
     le_trans (tmNatAdd_spaceOf_le (B, clogG B)) (by dsimp only; omega)⟩
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)

attribute [irreducible] tmClB'

private noncomputable def tmCl2B :
    TM2Spec (pairBitEnc intBitEnc natEnc) natEnc (fun p : ℤ × ℕ => 2 * p.2) :=
  TM2Spec.comp (TM2Spec.snd intBitEnc natEnc) tmNatShiftL1

private lemma tmCl2B_cost (p : ℤ × ℕ) :
    let N := p.2 + (natEnc p.1.natAbs).length + 1
    tmCl2B.timeOf p ≤ 3000 * N + 3000 ∧ tmCl2B.spaceOf p ≤ 1500 * N + 1500 := by
  rcases p with ⟨φ, B⟩; set N := B + (natEnc φ.natAbs).length + 1
  have hBL := natEnc_length_le_self B
  have h2BL : (natEnc (2 * B)).length ≤ N + 1 := le_trans (natEnc_length_two_mul_le B) (by omega)
  dsimp only [tmCl2B]
  exact comp_ts_big (c₁ := 100) (s₁ := 50) (c₂ := 100) (s₂ := 50) (cT := 3000) (cS := 1500)
    (TM2Spec.snd intBitEnc natEnc) tmNatShiftL1 (φ, B)
    ⟨by rw [tm2Spec_snd_timeOf]; simp only [intBitEnc_length]; omega,
     by rw [tm2Spec_snd_spaceOf]; simp only [intBitEnc_length]; omega⟩
    ⟨le_trans (tmNatShiftL1_timeOf_le B) (by omega), le_trans (tmNatShiftL1_spaceOf_le B) (by omega)⟩
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)

attribute [irreducible] tmCl2B

private noncomputable def tmClK :
    TM2Spec (pairBitEnc intBitEnc natEnc) natEnc (fun p : ℤ × ℕ => clogK p.2) :=
  let m := TM2Spec.comp tmCl2B (tmAddConst 20)
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmClK_cost (p : ℤ × ℕ) :
    let N := p.2 + (natEnc p.1.natAbs).length + 1
    tmClK.timeOf p ≤ 10 ^ 4 * N + 10 ^ 4 ∧ tmClK.spaceOf p ≤ 4000 * N + 4000 := by
  rcases p with ⟨φ, B⟩; set N := B + (natEnc φ.natAbs).length + 1
  have hBL := natEnc_length_le_self B; have h20 := natEnc_20_le6
  have h2BL : (natEnc (2 * B)).length ≤ N + 1 := le_trans (natEnc_length_two_mul_le B) (by omega)
  have hKL : (natEnc (2 * B + 20)).length ≤ N + 8 := le_trans (natEnc_length_add_le (2 * B) 20) (by omega)
  dsimp only [tmClK, TM2Spec.weaken]
  exact comp_ts_big (c₂ := 1000) (s₂ := 400) (cT := 10 ^ 4) (cS := 4000)
    tmCl2B (tmAddConst 20) (φ, B) (tmCl2B_cost (φ, B))
    ⟨le_trans (tmAddConst_cost 20 (2 * B)).1 (by omega), le_trans (tmAddConst_cost 20 (2 * B)).2 (by omega)⟩
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)

attribute [irreducible] tmClK

private noncomputable def tmClTwoPow :
    TM2Spec (pairBitEnc intBitEnc natEnc) natEnc (fun p : ℤ × ℕ => 2 ^ clogB' p.2) :=
  TM2Spec.comp tmClB' tmTwoPow

private lemma tmClTwoPow_cost (p : ℤ × ℕ) :
    let N := p.2 + (natEnc p.1.natAbs).length + 1
    tmClTwoPow.timeOf p ≤ 15 * 10 ^ 8 * N ^ 4 + 15 * 10 ^ 8 ∧ tmClTwoPow.spaceOf p ≤ 3 * 10 ^ 5 * N + 3 * 10 ^ 5 := by
  rcases p with ⟨φ, B⟩; set N := B + (natEnc φ.natAbs).length + 1
  have hNp := clog_nat_le_pow4 (show 1 ≤ N by omega)
  have hBL := natEnc_length_le_self B; have h20 := natEnc_20_le6
  have hB'le : clogB' B ≤ 22 * N := by dsimp only [clogB', clogG]; omega
  have hB'L : (natEnc (clogB' B)).length ≤ N + 8 := le_trans (clogB'_len_le B) (by omega)
  have h2pL : (natEnc (2 ^ clogB' B)).length ≤ 22 * N + 1 := le_trans (natEnc_length_two_pow_le _) (by omega)
  have hLL := lin_le_2000 hNp.1 (a := (pairBitEnc intBitEnc natEnc (φ, B)).length)
    (b := (natEnc (clogB' B)).length) (c := (natEnc (2 ^ clogB' B)).length)
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega) (by omega) (by omega)
  have hB'4 : tmClB'.timeOf (φ, B) ≤ 3 * 10 ^ 4 * N ^ 4 + 3 * 10 ^ 4 ∧
      tmClB'.spaceOf (φ, B) ≤ 5000 * N + 5000 :=
    ⟨le_trans (tmClB'_cost (φ, B)).1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hNp.1) _), (tmClB'_cost (φ, B)).2⟩
  have hTPW : clogB' B + 1 ≤ 23 * N := by omega
  have hTPsq : (clogB' B + 1) ^ 2 ≤ 529 * N ^ 4 := by
    have h1 := Nat.pow_le_pow_left hTPW 2
    have h2 : (23 * N) ^ 2 = 529 * N ^ 2 := (fun n : ℕ => by ring) N
    rw [h2] at h1; exact le_trans h1 (Nat.mul_le_mul_left 529 hNp.2.1)
  have hTP0 := tmTwoPow_cost (clogB' B)
  have hTP : tmTwoPow.timeOf (clogB' B) ≤ 6 * 10 ^ 8 * N ^ 4 + 6 * 10 ^ 8 ∧
      tmTwoPow.spaceOf (clogB' B) ≤ 2 * 10 ^ 5 * N + 2 * 10 ^ 5 :=
    ⟨le_trans hTP0.1 (Nat.add_le_add (le_trans (Nat.mul_le_mul_left _ hTPsq)
        (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by norm_num))) (by norm_num)),
     le_trans hTP0.2 (scale_lin_le hTPW (by norm_num) (by norm_num))⟩
  dsimp only [tmClTwoPow]
  exact comp_ts_big (c₂ := 6 * 10 ^ 8) (s₂ := 2 * 10 ^ 5) (cT := 15 * 10 ^ 8) (cS := 3 * 10 ^ 5)
    tmClB' tmTwoPow (φ, B) hB'4 hTP hLL.1 hLL.2.1 (by norm_num) (by norm_num)

attribute [irreducible] tmClTwoPow

private noncomputable def tmCl2TwoPow :
    TM2Spec (pairBitEnc intBitEnc natEnc) natEnc (fun p : ℤ × ℕ => 2 * 2 ^ clogB' p.2) :=
  TM2Spec.comp tmClTwoPow tmNatShiftL1

private lemma tmCl2TwoPow_cost (p : ℤ × ℕ) :
    let N := p.2 + (natEnc p.1.natAbs).length + 1
    tmCl2TwoPow.timeOf p ≤ 4 * 10 ^ 9 * N ^ 4 + 4 * 10 ^ 9 ∧ tmCl2TwoPow.spaceOf p ≤ 4 * 10 ^ 5 * N + 4 * 10 ^ 5 := by
  rcases p with ⟨φ, B⟩; set N := B + (natEnc φ.natAbs).length + 1
  have hNp := clog_nat_le_pow4 (show 1 ≤ N by omega)
  have hBL := natEnc_length_le_self B
  have h2pL : (natEnc (2 ^ clogB' B)).length ≤ 22 * N + 1 :=
    le_trans (natEnc_length_two_pow_le _) (by dsimp only [clogB', clogG]; omega)
  have h22pL : (natEnc (2 * 2 ^ clogB' B)).length ≤ 22 * N + 2 := le_trans (natEnc_length_two_mul_le _) (by omega)
  have hLL := lin_le_2000 hNp.1 (a := (pairBitEnc intBitEnc natEnc (φ, B)).length)
    (b := (natEnc (2 ^ clogB' B)).length) (c := (natEnc (2 * 2 ^ clogB' B)).length)
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega) (by omega) (by omega)
  have hSh : tmNatShiftL1.timeOf (2 ^ clogB' B) ≤ 200 * N ^ 4 + 200 ∧
      tmNatShiftL1.spaceOf (2 ^ clogB' B) ≤ 200 * N + 200 :=
    ⟨le_trans (tmNatShiftL1_timeOf_le _) (le_trans (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left 200 hNp.1) 200)),
     le_trans (tmNatShiftL1_spaceOf_le _) (by omega)⟩
  dsimp only [tmCl2TwoPow]
  exact comp_ts_big (c₂ := 200) (s₂ := 200) (cT := 4 * 10 ^ 9) (cS := 4 * 10 ^ 5)
    tmClTwoPow tmNatShiftL1 (φ, B) (tmClTwoPow_cost (φ, B)) hSh hLL.1 hLL.2.1 (by norm_num) (by norm_num)

attribute [irreducible] tmCl2TwoPow

private noncomputable def tmClP1 :
    TM2Spec (pairBitEnc intBitEnc natEnc) natEnc (fun p : ℤ × ℕ => (2 * 2 ^ clogB' p.2) / 3) :=
  let m := TM2Spec.comp tmCl2TwoPow (tmNatDivConst 3)
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmClP1_cost (p : ℤ × ℕ) :
    let N := p.2 + (natEnc p.1.natAbs).length + 1
    tmClP1.timeOf p ≤ 3 * 10 ^ 12 * N ^ 4 + 3 * 10 ^ 12 ∧ tmClP1.spaceOf p ≤ 2 * 10 ^ 6 * N + 2 * 10 ^ 6 := by
  rcases p with ⟨φ, B⟩; set N := B + (natEnc φ.natAbs).length + 1
  have hNp := clog_nat_le_pow4 (show 1 ≤ N by omega)
  have hBL := natEnc_length_le_self B; have h3L : (natEnc 3).length ≤ 3 := natEnc_length_le_self 3
  have h2pL : (natEnc (2 ^ clogB' B)).length ≤ 22 * N + 1 :=
    le_trans (natEnc_length_two_pow_le _) (by dsimp only [clogB', clogG]; omega)
  have h22pL : (natEnc (2 * 2 ^ clogB' B)).length ≤ 22 * N + 2 := le_trans (natEnc_length_two_mul_le _) (by omega)
  have hp1L : (natEnc ((2 * 2 ^ clogB' B) / 3)).length ≤ 22 * N + 1 :=
    le_trans (natEnc_length_mono (show (2 * 2 ^ clogB' B) / 3 ≤ 2 ^ clogB' B by omega)) h2pL
  have hLL := lin_le_2000 hNp.1 (a := (pairBitEnc intBitEnc natEnc (φ, B)).length)
    (b := (natEnc (2 * 2 ^ clogB' B)).length) (c := (natEnc ((2 * 2 ^ clogB' B) / 3)).length)
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega) (by omega) (by omega)
  have hDW : (natEnc (2 * 2 ^ clogB' B)).length + (natEnc 3).length + 1 ≤ 28 * N := by omega
  have hDsq : ((natEnc (2 * 2 ^ clogB' B)).length + (natEnc 3).length + 1) ^ 2 ≤ 784 * N ^ 4 := by
    have h1 := Nat.pow_le_pow_left hDW 2
    have h2 : (28 * N) ^ 2 = 784 * N ^ 2 := (fun n : ℕ => by ring) N
    rw [h2] at h1; exact le_trans h1 (Nat.mul_le_mul_left 784 hNp.2.1)
  have hD0 := tmNatDivConst_cost 3 (2 * 2 ^ clogB' B)
  have hD : (tmNatDivConst 3).timeOf (2 * 2 ^ clogB' B) ≤ 10 ^ 12 * N ^ 4 + 10 ^ 12 ∧
      (tmNatDivConst 3).spaceOf (2 * 2 ^ clogB' B) ≤ 15 * 10 ^ 5 * N + 15 * 10 ^ 5 :=
    ⟨le_trans hD0.1 (Nat.add_le_add (le_trans (Nat.mul_le_mul_left _ hDsq)
        (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by norm_num))) (by norm_num)),
     le_trans hD0.2 (scale_lin_le hDW (by norm_num) (by norm_num))⟩
  dsimp only [tmClP1, TM2Spec.weaken]
  exact comp_ts_big (c₂ := 10 ^ 12) (s₂ := 15 * 10 ^ 5) (cT := 3 * 10 ^ 12) (cS := 2 * 10 ^ 6)
    tmCl2TwoPow (tmNatDivConst 3) (φ, B) (tmCl2TwoPow_cost (φ, B)) hD hLL.1 hLL.2.1 (by norm_num) (by norm_num)

attribute [irreducible] tmClP1

private noncomputable def tmClInLeft :
    TM2Spec (pairBitEnc intBitEnc natEnc) (pairBitEnc intBitEnc nat2Enc)
      (fun p : ℤ × ℕ => (p.1, (clogG p.2, clogB' p.2))) :=
  TM2Spec.pair (TM2Spec.fst intBitEnc natEnc) (TM2Spec.pair tmClG tmClB')

private lemma tmClInLeft_cost (p : ℤ × ℕ) :
    let N := p.2 + (natEnc p.1.natAbs).length + 1
    tmClInLeft.timeOf p ≤ 2 * 10 ^ 5 * N ^ 4 + 2 * 10 ^ 5 ∧ tmClInLeft.spaceOf p ≤ 2 * 10 ^ 4 * N + 2 * 10 ^ 4 := by
  rcases p with ⟨φ, B⟩; set N := B + (natEnc φ.natAbs).length + 1
  have hNp := clog_nat_le_pow4 (show 1 ≤ N by omega)
  have hBL := natEnc_length_le_self B; have h20 := natEnc_20_le6
  have hGL : (natEnc (clogG B)).length ≤ N + 7 := le_trans (natEnc_length_add_le B 20) (by omega)
  have hB'L : (natEnc (clogB' B)).length ≤ N + 8 := le_trans (natEnc_length_add_le B (clogG B)) (by omega)
  have hGB := pair_ts_big (cT := 8 * 10 ^ 4) (cS := 9000) tmClG tmClB' (φ, B) (tmClG_cost (φ, B)) (tmClB'_cost (φ, B))
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  dsimp only [tmClInLeft]
  have h0 := pair_ts_big (c₁ := 100) (s₁ := 50) (cT := 2 * 10 ^ 5) (cS := 2 * 10 ^ 4)
    (TM2Spec.fst intBitEnc natEnc) (TM2Spec.pair tmClG tmClB') (φ, B)
    ⟨by rw [tm2Spec_fst_timeOf]; simp only [intBitEnc_length]; omega,
     by rw [tm2Spec_fst_spaceOf]; simp only [intBitEnc_length]; omega⟩ hGB
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  exact ⟨le_trans h0.1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hNp.1) _), h0.2⟩

attribute [irreducible] tmClInLeft

private noncomputable def tmClIn1K :
    TM2Spec (pairBitEnc intBitEnc natEnc) nat2Enc (fun p : ℤ × ℕ => (1, clogK p.2)) :=
  TM2Spec.pair (TM2Spec.const (pairBitEnc intBitEnc natEnc) natEnc 1) tmClK

private lemma tmClIn1K_cost (p : ℤ × ℕ) :
    let N := p.2 + (natEnc p.1.natAbs).length + 1
    tmClIn1K.timeOf p ≤ 3 * 10 ^ 4 * N ^ 4 + 3 * 10 ^ 4 ∧ tmClIn1K.spaceOf p ≤ 6000 * N + 6000 := by
  rcases p with ⟨φ, B⟩; set N := B + (natEnc φ.natAbs).length + 1
  have hNp := clog_nat_le_pow4 (show 1 ≤ N by omega)
  have hBL := natEnc_length_le_self B; have h20 := natEnc_20_le6; have h1L := natEnc_length_one
  have hKL : (natEnc (clogK B)).length ≤ N + 8 := le_trans (clogK_len_le B) (by omega)
  dsimp only [tmClIn1K]
  have h0 := pair_ts_big (c₁ := 100) (s₁ := 50) (cT := 3 * 10 ^ 4) (cS := 6000)
    (TM2Spec.const (pairBitEnc intBitEnc natEnc) natEnc 1) tmClK (φ, B)
    ⟨by rw [tm2Spec_const_timeOf]; simp only [pairBitEnc_length, intBitEnc_length]; omega,
     by rw [tm2Spec_const_spaceOf]; simp only [pairBitEnc_length, intBitEnc_length]; omega⟩
    (tmClK_cost (φ, B))
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
  exact ⟨le_trans h0.1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hNp.1) _), h0.2⟩

attribute [irreducible] tmClIn1K

private noncomputable def tmClInRight :
    TM2Spec (pairBitEnc intBitEnc natEnc) (pairBitEnc int2Enc (pairBitEnc natEnc nat2Enc))
      (fun p : ℤ × ℕ => (((0 : ℤ), (0 : ℤ)), ((2 * 2 ^ clogB' p.2) / 3, (1, clogK p.2)))) :=
  TM2Spec.pair (TM2Spec.const (pairBitEnc intBitEnc natEnc) int2Enc (0, 0)) (TM2Spec.pair tmClP1 tmClIn1K)

private lemma tmClInRight_cost (p : ℤ × ℕ) :
    let N := p.2 + (natEnc p.1.natAbs).length + 1
    tmClInRight.timeOf p ≤ 15 * 10 ^ 12 * N ^ 4 + 15 * 10 ^ 12 ∧ tmClInRight.spaceOf p ≤ 3 * 10 ^ 6 * N + 3 * 10 ^ 6 := by
  rcases p with ⟨φ, B⟩; set N := B + (natEnc φ.natAbs).length + 1
  have hNp := clog_nat_le_pow4 (show 1 ≤ N by omega)
  have hBL := natEnc_length_le_self B; have h20 := natEnc_20_le6; have h1L := natEnc_length_one
  have h0L : (int2Enc ((0 : ℤ), (0 : ℤ))).length = 5 := by
    simp only [int2Enc, pairBitEnc_length, intBitEnc_length, Int.natAbs_zero, natEnc_length_zero]
  have hKL : (natEnc (clogK B)).length ≤ N + 8 := le_trans (clogK_len_le B) (by omega)
  have hp1L : (natEnc ((2 * 2 ^ clogB' B) / 3)).length ≤ 22 * N + 1 :=
    le_trans (natEnc_length_mono (show (2 * 2 ^ clogB' B) / 3 ≤ 2 ^ clogB' B by omega))
      (le_trans (natEnc_length_two_pow_le _) (by dsimp only [clogB', clogG]; omega))
  have hLL1 := lin_le_2000 hNp.1 (a := (pairBitEnc intBitEnc natEnc (φ, B)).length)
    (b := (natEnc ((2 * 2 ^ clogB' B) / 3)).length) (c := (nat2Enc (1, clogK B)).length)
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega) (by omega) (by simp only [nat2Enc, pairBitEnc_length]; omega)
  have hTail := pair_ts_big (cT := 7 * 10 ^ 12) (cS := 25 * 10 ^ 5)
    tmClP1 tmClIn1K (φ, B) (tmClP1_cost (φ, B)) (tmClIn1K_cost (φ, B)) hLL1.2.2.1 hLL1.2.2.2 (by norm_num) (by norm_num)
  have hC0 : (TM2Spec.const (pairBitEnc intBitEnc natEnc) int2Enc (0, 0)).timeOf (φ, B) ≤ 100 * N ^ 4 + 100 ∧
      (TM2Spec.const (pairBitEnc intBitEnc natEnc) int2Enc (0, 0)).spaceOf (φ, B) ≤ 100 * N + 100 := by
    rw [tm2Spec_const_timeOf, tm2Spec_const_spaceOf]
    exact ⟨le_trans (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
             (Nat.add_le_add_right (Nat.mul_le_mul_left 100 hNp.1) 100),
           by simp only [pairBitEnc_length, intBitEnc_length, Int.natAbs_zero, natEnc_length_zero]; omega⟩
  have hLL2 := lin_le_2000 hNp.1 (a := (pairBitEnc intBitEnc natEnc (φ, B)).length)
    (b := (int2Enc ((0 : ℤ), (0 : ℤ))).length)
    (c := (pairBitEnc natEnc nat2Enc ((2 * 2 ^ clogB' B) / 3, (1, clogK B))).length)
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega) (by omega) (by simp only [nat2Enc, pairBitEnc_length]; omega)
  dsimp only [tmClInRight]
  exact pair_ts_big (cT := 15 * 10 ^ 12) (cS := 3 * 10 ^ 6)
    (TM2Spec.const (pairBitEnc intBitEnc natEnc) int2Enc (0, 0)) (TM2Spec.pair tmClP1 tmClIn1K)
    (φ, B) hC0 hTail hLL2.2.2.1 hLL2.2.2.2 (by norm_num) (by norm_num)

attribute [irreducible] tmClInRight

private noncomputable def tmClIn :
    TM2Spec (pairBitEnc intBitEnc natEnc) clogEnc
      (fun p : ℤ × ℕ => ((p.1, (clogG p.2, clogB' p.2)), (((0 : ℤ), (0 : ℤ)), ((2 * 2 ^ clogB' p.2) / 3, (1, clogK p.2))))) :=
  TM2Spec.pair tmClInLeft tmClInRight

private lemma tmClIn_cost (p : ℤ × ℕ) :
    let N := p.2 + (natEnc p.1.natAbs).length + 1
    tmClIn.timeOf p ≤ 4 * 10 ^ 13 * N ^ 4 + 4 * 10 ^ 13 ∧ tmClIn.spaceOf p ≤ 4 * 10 ^ 6 * N + 4 * 10 ^ 6 := by
  rcases p with ⟨φ, B⟩; set N := B + (natEnc φ.natAbs).length + 1
  have hNp := clog_nat_le_pow4 (show 1 ≤ N by omega)
  have hBL := natEnc_length_le_self B; have h20 := natEnc_20_le6; have h1L := natEnc_length_one
  have h0L : (int2Enc ((0 : ℤ), (0 : ℤ))).length = 5 := by
    simp only [int2Enc, pairBitEnc_length, intBitEnc_length, Int.natAbs_zero, natEnc_length_zero]
  have hGL : (natEnc (clogG B)).length ≤ N + 7 := le_trans (natEnc_length_add_le B 20) (by omega)
  have hB'L : (natEnc (clogB' B)).length ≤ N + 8 := le_trans (natEnc_length_add_le B (clogG B)) (by omega)
  have hKL : (natEnc (clogK B)).length ≤ N + 8 := le_trans (clogK_len_le B) (by omega)
  have hp1L : (natEnc ((2 * 2 ^ clogB' B) / 3)).length ≤ 22 * N + 1 :=
    le_trans (natEnc_length_mono (show (2 * 2 ^ clogB' B) / 3 ≤ 2 ^ clogB' B by omega))
      (le_trans (natEnc_length_two_pow_le _) (by dsimp only [clogB', clogG]; omega))
  have hLL := lin_le_2000 hNp.1 (a := (pairBitEnc intBitEnc natEnc (φ, B)).length)
    (b := (pairBitEnc intBitEnc nat2Enc (φ, (clogG B, clogB' B))).length)
    (c := (pairBitEnc int2Enc (pairBitEnc natEnc nat2Enc) (((0 : ℤ), (0 : ℤ)), ((2 * 2 ^ clogB' B) / 3, (1, clogK B)))).length)
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [nat2Enc, pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length, Int.natAbs_zero, natEnc_length_zero]; omega)
  dsimp only [tmClIn]
  exact pair_ts_big (cT := 4 * 10 ^ 13) (cS := 4 * 10 ^ 6) tmClInLeft tmClInRight (φ, B)
    (tmClInLeft_cost (φ, B)) (tmClInRight_cost (φ, B)) hLL.2.2.1 hLL.2.2.2 (by norm_num) (by norm_num)

attribute [irreducible] tmClIn

noncomputable def tmClRaw :
    TM2Spec (pairBitEnc intBitEnc natEnc) int2Enc
      (fun p : ℤ × ℕ => clogLoop p.1 (clogG p.2) (clogB' p.2) (clogK p.2) 0 0 ((2 * 2 ^ clogB' p.2) / 3) 1) :=
  TM2Spec.comp tmClIn tmClogLoop

lemma tmClRaw_cost (p : ℤ × ℕ) :
    let N := p.2 + (natEnc p.1.natAbs).length + 1
    tmClRaw.timeOf p ≤ 2 * 10 ^ 44 * N ^ 4 + 2 * 10 ^ 44 ∧ tmClRaw.spaceOf p ≤ 5 * 10 ^ 16 * N + 5 * 10 ^ 16 := by
  rcases p with ⟨φ, B⟩; set N := B + (natEnc φ.natAbs).length + 1
  have hNp := clog_nat_le_pow4 (show 1 ≤ N by omega)
  have hBL := natEnc_length_le_self B; have h20 := natEnc_20_le6; have h1L := natEnc_length_one
  have h0L : (int2Enc ((0 : ℤ), (0 : ℤ))).length = 5 := by
    simp only [int2Enc, pairBitEnc_length, intBitEnc_length, Int.natAbs_zero, natEnc_length_zero]
  have hGL : (natEnc (clogG B)).length ≤ N + 7 := le_trans (natEnc_length_add_le B 20) (by omega)
  have hB'L : (natEnc (clogB' B)).length ≤ N + 8 := le_trans (natEnc_length_add_le B (clogG B)) (by omega)
  have hKL : (natEnc (clogK B)).length ≤ N + 8 := le_trans (clogK_len_le B) (by omega)
  have hp1L : (natEnc ((2 * 2 ^ clogB' B) / 3)).length ≤ 22 * N + 1 :=
    le_trans (natEnc_length_mono (show (2 * 2 ^ clogB' B) / 3 ≤ 2 ^ clogB' B by omega))
      (le_trans (natEnc_length_two_pow_le _) (by dsimp only [clogB', clogG]; omega))
  set s0 : ClogS := ((φ, (clogG B, clogB' B)), (((0 : ℤ), (0 : ℤ)), ((2 * 2 ^ clogB' B) / 3, (1, clogK B))))
  have hs0L : (clogEnc s0).length ≤ 60 * N + 90 := by
    dsimp only [s0, clogEnc, int2Enc, nat2Enc]
    simp only [pairBitEnc_length, intBitEnc_length, Int.natAbs_zero, natEnc_length_zero]; omega
  have hrawL := clRaw_lens φ B
  have hOutL : (int2Enc (clogLoop φ (clogG B) (clogB' B) (clogK B) 0 0 ((2 * 2 ^ clogB' B) / 3) 1)).length ≤ 140 * N + 20 := by
    simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega
  have hB0 : clogBase s0 ≤ 100 * N := by
    have hg_eq : clogG B = B + 20 := rfl
    have hB'_eq : clogB' B = 2 * B + 20 := by dsimp only [clogB', clogG]; omega
    have hK_eq : clogK B = 2 * B + 20 := rfl
    dsimp only [clogBase, s0]
    rw [Int.natAbs_zero, natEnc_length_zero, natEnc_length_one]; omega
  have hrem_eq : s0.2.2.2.2 = clogK B := rfl
  have hK1 : s0.2.2.2.2 + 1 ≤ 23 * N := by rw [hrem_eq]; dsimp only [clogK]; omega
  have hKB3 : (s0.2.2.2.2 + 1) * clogBase s0 ^ 3 ≤ 23 * 10 ^ 6 * N ^ 4 := by
    have h1 := Nat.pow_le_pow_left hB0 3
    have h2 : (100 * N) ^ 3 = 10 ^ 6 * N ^ 3 := (fun n : ℕ => by ring) N
    rw [h2] at h1
    have h3 := Nat.mul_le_mul hK1 h1
    have h4 : (23 * N) * (10 ^ 6 * N ^ 3) = 23 * 10 ^ 6 * N ^ 4 := (fun n : ℕ => by ring) N
    rwa [h4] at h3
  have hLoop0 := tmClogLoop_cost s0
  have hLoop : tmClogLoop.timeOf s0 ≤ 6 * 10 ^ 43 * N ^ 4 + 6 * 10 ^ 43 ∧
      tmClogLoop.spaceOf s0 ≤ 41 * 10 ^ 15 * N + 41 * 10 ^ 15 := by
    constructor
    · refine le_trans hLoop0.1 ?_
      have ha : 2 * 10 ^ 36 * ((s0.2.2.2.2 + 1) * clogBase s0 ^ 3) ≤ 5 * 10 ^ 43 * N ^ 4 := by
        have h := Nat.mul_le_mul_left (2 * 10 ^ 36) hKB3
        have heq : 2 * 10 ^ 36 * (23 * 10 ^ 6 * N ^ 4) = 46 * 10 ^ 42 * N ^ 4 := (fun n : ℕ => by ring) (N ^ 4)
        rw [heq] at h; exact le_trans h (Nat.mul_le_mul_right (N ^ 4) (by norm_num))
      have hb : 2 * 10 ^ 36 * (s0.2.2.2.2 + 1) ≤ 10 ^ 43 * N ^ 4 := by
        have h := Nat.mul_le_mul_left (2 * 10 ^ 36) (le_trans hK1 (Nat.mul_le_mul_left 23 hNp.1))
        have heq : 2 * 10 ^ 36 * (23 * N ^ 4) = 46 * 10 ^ 36 * N ^ 4 := (fun n : ℕ => by ring) (N ^ 4)
        rw [heq] at h; exact le_trans h (Nat.mul_le_mul_right (N ^ 4) (by norm_num))
      have hsum : 5 * 10 ^ 43 * N ^ 4 + 10 ^ 43 * N ^ 4 = 6 * 10 ^ 43 * N ^ 4 := (fun n : ℕ => by ring) (N ^ 4)
      exact le_trans (Nat.add_le_add ha hb) (by rw [hsum]; exact Nat.le_add_right _ _)
    · refine le_trans hLoop0.2 ?_
      have ha : 4 * 10 ^ 14 * clogBase s0 ≤ 41 * 10 ^ 15 * N := by
        have h := Nat.mul_le_mul_left (4 * 10 ^ 14) hB0
        have heq : 4 * 10 ^ 14 * (100 * N) = 40 * 10 ^ 15 * N := (fun n : ℕ => by ring) N
        rw [heq] at h; exact le_trans h (Nat.mul_le_mul_right N (by norm_num))
      exact Nat.add_le_add ha (by norm_num)
  have hInL : (pairBitEnc intBitEnc natEnc (φ, B)).length ≤ 3 * N + 4 := by
    simp only [pairBitEnc_length, intBitEnc_length]; omega
  have hLT : 4 * (pairBitEnc intBitEnc natEnc (φ, B)).length + 4 * (clogEnc s0).length +
      4 * (int2Enc (clogLoop φ (clogG B) (clogB' B) (clogK B) 0 0 ((2 * 2 ^ clogB' B) / 3) 1)).length + 18 ≤
      2000 * N ^ 4 + 2000 :=
    le_trans (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left 2000 hNp.1) 2000)
  have hLS : 2 * (pairBitEnc intBitEnc natEnc (φ, B)).length + (clogEnc s0).length +
      2 * (int2Enc (clogLoop φ (clogG B) (clogB' B) (clogK B) 0 0 ((2 * 2 ^ clogB' B) / 3) 1)).length + 1 ≤
      1000 * N + 1000 := by omega
  dsimp only [tmClRaw]
  exact comp_ts_big (c₂ := 6 * 10 ^ 43) (s₂ := 41 * 10 ^ 15) (cT := 2 * 10 ^ 44) (cS := 5 * 10 ^ 16)
    tmClIn tmClogLoop (φ, B) (tmClIn_cost (φ, B)) hLoop hLT hLS (by norm_num) (by norm_num)

attribute [irreducible] tmClRaw

noncomputable def tmClLog32 :
    TM2Spec (pairBitEnc intBitEnc natEnc) intBitEnc (fun p : ℤ × ℕ => logThreeHalvesFixed (clogB' p.2)) :=
  TM2Spec.comp tmClB' tmLogThreeHalvesFixed

lemma tmClLog32_cost (p : ℤ × ℕ) :
    let N := p.2 + (natEnc p.1.natAbs).length + 1
    tmClLog32.timeOf p ≤ 5 * 10 ^ 29 * N ^ 4 + 5 * 10 ^ 29 ∧ tmClLog32.spaceOf p ≤ 10 ^ 12 * N + 10 ^ 12 := by
  rcases p with ⟨φ, B⟩; set N := B + (natEnc φ.natAbs).length + 1
  have hNp := clog_nat_le_pow4 (show 1 ≤ N by omega)
  have hBL := natEnc_length_le_self B; have h20 := natEnc_20_le6
  have hB'L : (natEnc (clogB' B)).length ≤ N + 8 := le_trans (clogB'_len_le B) (by omega)
  have hl32L : (natEnc (logThreeHalvesFixed (clogB' B)).natAbs).length ≤ 22 * N + 2 :=
    le_trans (logThreeHalvesFixed_len_le _) (by dsimp only [clogB', clogG]; omega)
  have hLL := lin_le_2000 hNp.1 (a := (pairBitEnc intBitEnc natEnc (φ, B)).length)
    (b := (natEnc (clogB' B)).length) (c := (intBitEnc (logThreeHalvesFixed (clogB' B))).length)
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega) (by omega) (by rw [intBitEnc_length]; omega)
  have hB'4 : tmClB'.timeOf (φ, B) ≤ 3 * 10 ^ 4 * N ^ 4 + 3 * 10 ^ 4 ∧
      tmClB'.spaceOf (φ, B) ≤ 5000 * N + 5000 :=
    ⟨le_trans (tmClB'_cost (φ, B)).1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hNp.1) _), (tmClB'_cost (φ, B)).2⟩
  have hW : clogB' B + 1 ≤ 23 * N := by dsimp only [clogB', clogG]; omega
  have hWcu : (clogB' B + 1) ^ 3 ≤ 12167 * N ^ 4 := by
    have h1 := Nat.pow_le_pow_left hW 3
    have h2 : (23 * N) ^ 3 = 12167 * N ^ 3 := (fun n : ℕ => by ring) N
    rw [h2] at h1; exact le_trans h1 (Nat.mul_le_mul_left 12167 hNp.2.2)
  have hL0 := tmLogThreeHalvesFixed_cost (clogB' B)
  have hL : tmLogThreeHalvesFixed.timeOf (clogB' B) ≤ 2 * 10 ^ 29 * N ^ 4 + 2 * 10 ^ 29 ∧
      tmLogThreeHalvesFixed.spaceOf (clogB' B) ≤ 8 * 10 ^ 11 * N + 8 * 10 ^ 11 :=
    ⟨le_trans hL0.1 (Nat.add_le_add (le_trans (Nat.mul_le_mul_left _ hWcu)
        (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by norm_num))) (by norm_num)),
     le_trans hL0.2 (scale_lin_le hW (by norm_num) (by norm_num))⟩
  dsimp only [tmClLog32]
  exact comp_ts_big (c₂ := 2 * 10 ^ 29) (s₂ := 8 * 10 ^ 11) (cT := 5 * 10 ^ 29) (cS := 10 ^ 12)
    tmClB' tmLogThreeHalvesFixed (φ, B) hB'4 hL hLL.1 hLL.2.1 (by norm_num) (by norm_num)

attribute [irreducible] tmClLog32

end PrimeDirichletTM2.TM2.ArithSubroutines.Transcendentals
