import PrimeDirichletTM2.ArithSubroutines.Transcendentals.SinCosParams

/-!
# `FinTM2` Fixed-Point Exponential, Sine, and Cosine (`Transcendentals.ExpSinCos`)

Re-exports `expFixed` / `tmExpFixed` (`expFixed_spec`, `tmExpFixed_cost`) and `sinCosFixed`
(`sinCosFixed_cos_spec`, `sinCosFixed_sin_spec`), and provides `[irreducible]` `tmSinCosFixed`
with cubic time `O(N^3)` and linear space `O(N)` where `N = B + (natEnc θ.natAbs).length + 1`.
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines

namespace PrimeDirichletTM2.TM2.ArithSubroutines.Transcendentals

set_option Elab.async false

/-! ## Section 1: Value Bounds for Taylor Output & Double-Angle Loop -/

private lemma sc_y_natAbs_le (θ : ℤ) (B : ℕ) : (sY θ B).natAbs ≤ 2 ^ sB' θ B := by
  rw [sY_eq, sG_spec, sS_spec, sB'_spec]
  have hred := (sc_reduced_bound θ B).1
  have h2p : (0 : ℝ) < (2 : ℝ) ^ scB' θ B := by positivity
  rw [abs_div, abs_of_pos h2p, div_le_iff₀ h2p] at hred
  have hle : ((θ * ((2 ^ (scG θ B - scS θ B) : ℕ) : ℤ)).natAbs : ℝ) ≤ ((2 ^ scB' θ B : ℕ) : ℝ) := by
    rw [int_natAbs_cast_real]; push_cast at hred ⊢; linarith
  exact_mod_cast hle

private lemma sc_dbl_cap (θ : ℤ) (B : ℕ) :
    ∀ j ≤ sS θ B,
      (sinCosDoubleLoop (sB' θ B) j (sP0 θ B)).1.natAbs ≤ 2 ^ (sB' θ B + 1) ∧
      (sinCosDoubleLoop (sB' θ B) j (sP0 θ B)).2.natAbs ≤ 2 ^ (sB' θ B + 1) := by
  intro j hj
  have hinv := (sinCosDoubleLoop_inv θ B j (by rwa [← sS_spec])).2
  have hp0_eq : sP0 θ B = sinCosTaylorLoop (θ * ((2 ^ (scG θ B - scS θ B) : ℕ) : ℤ)) (scB' θ B) (scK θ B)
      0 0 ((2 ^ scB' θ B : ℕ) : ℤ) 0 := by
    rw [sP0_eq, sY_eq, sG_spec, sS_spec, sB'_spec, sK_spec]
  rw [sB'_spec, hp0_eq]; exact hinv

private lemma sP0_len_le (θ : ℤ) (B : ℕ) :
    let N := B + (natEnc θ.natAbs).length + 1
    (natEnc (sP0 θ B).1.natAbs).length ≤ 34 * N + 2 ∧
    (natEnc (sP0 θ B).2.natAbs).length ≤ 34 * N + 2 := by
  intro N
  have hpb := sParams_bounds θ B
  have hcap := sc_dbl_cap θ B 0 (Nat.zero_le _)
  exact ⟨le_trans (natEnc_length_mono hcap.1) (le_trans (natEnc_length_two_pow_le _) (by clear hcap; omega)),
         le_trans (natEnc_length_mono hcap.2) (le_trans (natEnc_length_two_pow_le _) (by clear hcap; omega))⟩

private lemma sPs_len_le (θ : ℤ) (B : ℕ) :
    let N := B + (natEnc θ.natAbs).length + 1
    (natEnc (sPs θ B).1.natAbs).length ≤ 34 * N + 2 ∧
    (natEnc (sPs θ B).2.natAbs).length ≤ 34 * N + 2 := by
  intro N
  have hpb := sParams_bounds θ B
  have hcap := sc_dbl_cap θ B (sS θ B) le_rfl
  rw [sPs_eq]
  exact ⟨le_trans (natEnc_length_mono hcap.1) (le_trans (natEnc_length_two_pow_le _) (by clear hcap; omega)),
         le_trans (natEnc_length_mono hcap.2) (le_trans (natEnc_length_two_pow_le _) (by clear hcap; omega))⟩

/-! ## Section 2: `tmScP0`, `tmScDblIn`, `tmScPs` -/

private noncomputable def tmScP0 :
    TM2Spec (pairBitEnc intBitEnc natEnc) int2Enc (fun p : ℤ × ℕ => sP0 p.1 p.2) :=
  let m := TM2Spec.comp tmScTayIn tmSinCosTaylorLoop
  m.weaken (fun p => by dsimp only; rw [sP0_eq]) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmScP0_cost (p : ℤ × ℕ) :
    let N := p.2 + (natEnc p.1.natAbs).length + 1
    tmScP0.timeOf p ≤ 3 * 10 ^ 23 * N ^ 3 + 3 * 10 ^ 23 ∧
    tmScP0.spaceOf p ≤ 2 * 10 ^ 10 * N + 2 * 10 ^ 10 := by
  rcases p with ⟨θ, B⟩
  set N := B + (natEnc θ.natAbs).length + 1
  have hN1 : 1 ≤ N := by omega
  have hNsq : N ≤ N ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left N hN1
  have hNcu : N ^ 2 ≤ N ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right (N ^ 2) hN1
  have hN_cu : N ≤ N ^ 3 := le_trans hNsq hNcu
  have hpb := sParams_bounds θ B
  have hpl := sParams_lens θ B
  have hBL : (natEnc B).length ≤ N := le_trans (natEnc_length_le_self _) (by omega)
  have h0L : (natEnc 0).length = 0 := natEnc_length_zero
  have hYL : (natEnc (sY θ B).natAbs).length ≤ 34 * N := by
    rw [sY_eq, Int.natAbs_mul, Int.natAbs_natCast]
    exact le_trans (natEnc_length_mul_two_pow_le θ.natAbs (sG θ B - sS θ B)) (by omega)
  have hPowL : (natEnc (2 ^ sB' θ B)).length ≤ 34 * N + 1 :=
    le_trans (natEnc_length_two_pow_le _) (by omega)
  have hp0L := sP0_len_le θ B
  have hW : (natEnc (sY θ B).natAbs).length + (natEnc (sB' θ B)).length +
      (natEnc (0 : ℤ).natAbs).length + (natEnc (0 : ℤ).natAbs).length +
      (natEnc ((2 ^ sB' θ B : ℕ) : ℤ).natAbs).length + (natEnc 0).length + sK θ B + 8 ≤ 130 * N := by
    rw [Int.natAbs_zero, Int.natAbs_natCast, h0L]; omega
  have hK1 : sK θ B + 1 ≤ 43 * N := by omega
  have hLL1 : 4 * (pairBitEnc intBitEnc natEnc (θ, B)).length +
      4 * (scTayEnc ((sY θ B, sB' θ B), ((0, 0), (((2 ^ sB' θ B : ℕ) : ℤ), (0, sK θ B))))).length +
      4 * (int2Enc (sP0 θ B)).length + 18 ≤ 2000 * N ^ 3 + 2000 := by
    have h0 : 4 * (pairBitEnc intBitEnc natEnc (θ, B)).length +
        4 * (scTayEnc ((sY θ B, sB' θ B), ((0, 0), (((2 ^ sB' θ B : ℕ) : ℤ), (0, sK θ B))))).length +
        4 * (int2Enc (sP0 θ B)).length + 18 ≤ 2000 * N + 2000 := by
      simp only [scTayEnc, int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length,
        Int.natAbs_zero, Int.natAbs_natCast, h0L]; omega
    exact le_trans h0 (Nat.add_le_add_right (Nat.mul_le_mul_left 2000 hN_cu) _)
  have hLL2 : 2 * (pairBitEnc intBitEnc natEnc (θ, B)).length +
      (scTayEnc ((sY θ B, sB' θ B), ((0, 0), (((2 ^ sB' θ B : ℕ) : ℤ), (0, sK θ B))))).length +
      2 * (int2Enc (sP0 θ B)).length + 1 ≤ 1000 * N + 1000 := by
    simp only [scTayEnc, int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length,
      Int.natAbs_zero, Int.natAbs_natCast, h0L]; omega
  dsimp only [tmScP0, TM2Spec.weaken]
  have hIn0 : tmScTayIn.timeOf (θ, B) ≤ 2 * 10 ^ 13 * N ^ 2 + 2 * 10 ^ 13 ∧
      tmScTayIn.spaceOf (θ, B) ≤ 10 ^ 7 * N + 10 ^ 7 := tmScTayIn_cost (θ, B)
  have hIn : tmScTayIn.timeOf (θ, B) ≤ 2 * 10 ^ 13 * N ^ 3 + 2 * 10 ^ 13 ∧
      tmScTayIn.spaceOf (θ, B) ≤ 10 ^ 7 * N + 10 ^ 7 :=
    ⟨le_trans hIn0.1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hNcu) _), hIn0.2⟩
  have hLoop0 := tmSinCosTaylorLoop_cost ((sY θ B, sB' θ B), ((0, 0), (((2 ^ sB' θ B : ℕ) : ℤ), (0, sK θ B))))
    (sc_y_natAbs_le θ B) hW (by rw [← sP0_eq]; omega)
  have hLoop : tmSinCosTaylorLoop.timeOf ((sY θ B, sB' θ B), ((0, 0), (((2 ^ sB' θ B : ℕ) : ℤ), (0, sK θ B)))) ≤
      10 ^ 23 * N ^ 3 + 10 ^ 23 ∧
      tmSinCosTaylorLoop.spaceOf ((sY θ B, sB' θ B), ((0, 0), (((2 ^ sB' θ B : ℕ) : ℤ), (0, sK θ B)))) ≤
      15 * 10 ^ 9 * N + 15 * 10 ^ 9 := by
    constructor
    · refine le_trans hLoop0.1 ?_
      have hKW2 : (sK θ B + 1) * (130 * N) ^ 2 ≤ 73 * 10 ^ 4 * N ^ 3 := by
        have h1 : (43 * N) * (130 * N) ^ 2 = (43 * 130 ^ 2) * N ^ 3 := (fun n : ℕ => by ring) N
        exact le_trans (Nat.mul_le_mul_right _ hK1) (by rw [h1]; exact Nat.mul_le_mul_right _ (by norm_num))
      have h1 : 8 * 10 ^ 16 * ((sK θ B + 1) * (130 * N) ^ 2) ≤ 6 * 10 ^ 22 * N ^ 3 := by
        refine le_trans (Nat.mul_le_mul_left _ hKW2) ?_
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right (N ^ 3) (by norm_num)
      have h2 : 8 * 10 ^ 16 * (sK θ B + 1) ≤ 4 * 10 ^ 18 * N ^ 3 := by
        refine le_trans (Nat.mul_le_mul_left _ (le_trans hK1 (Nat.mul_le_mul_left 43 hN_cu))) ?_
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right (N ^ 3) (by norm_num)
      have h3 : 10 ^ 6 * (130 * N) ≤ 130 * 10 ^ 6 * N ^ 3 := by
        refine le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 130 hN_cu)) ?_
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right (N ^ 3) (by norm_num)
      have hsum : 6 * 10 ^ 22 * N ^ 3 + 4 * 10 ^ 18 * N ^ 3 + 130 * 10 ^ 6 * N ^ 3 + 10 ^ 6 ≤
          10 ^ 23 * N ^ 3 + 10 ^ 23 := by
        have h12 : 6 * 10 ^ 22 * N ^ 3 + 4 * 10 ^ 18 * N ^ 3 + 130 * 10 ^ 6 * N ^ 3 =
            (6 * 10 ^ 22 + 4 * 10 ^ 18 + 130 * 10 ^ 6) * N ^ 3 :=
          (fun a b c d => by ring) (6 * 10 ^ 22) (4 * 10 ^ 18) (130 * 10 ^ 6) (N ^ 3)
        rw [h12]; exact Nat.add_le_add (Nat.mul_le_mul_right _ (by norm_num)) (by norm_num)
      exact le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add h1 h2) h3) _) hsum
    · refine le_trans hLoop0.2 ?_
      have h1 : 10 ^ 8 * (130 * N) = 13 * 10 ^ 9 * N := (fun a n => by ring) (10 ^ 8) N
      rw [h1]; exact Nat.add_le_add (Nat.mul_le_mul_right N (by norm_num)) (by norm_num)
  exact comp_ts_big (c₂ := 10 ^ 23) (s₂ := 15 * 10 ^ 9) (cT := 3 * 10 ^ 23) (cS := 2 * 10 ^ 10)
    tmScTayIn tmSinCosTaylorLoop (θ, B) hIn hLoop
    (by dsimp only; rw [← sP0_eq]; exact hLL1)
    (by dsimp only; rw [← sP0_eq]; exact hLL2) (by norm_num) (by norm_num)

attribute [irreducible] tmScP0

private noncomputable def tmScDblIn :
    TM2Spec (pairBitEnc intBitEnc natEnc) scDblEnc (fun p : ℤ × ℕ => (sB' p.1 p.2, (sP0 p.1 p.2, sS p.1 p.2))) :=
  let mB' := TM2Spec.comp tmScParams tmP4_3
  let mS := TM2Spec.comp tmScParams tmP4_1
  TM2Spec.pair mB' (TM2Spec.pair tmScP0 mS)

private lemma tmScDblIn_cost (p : ℤ × ℕ) :
    let N := p.2 + (natEnc p.1.natAbs).length + 1
    tmScDblIn.timeOf p ≤ 2 * 10 ^ 24 * N ^ 3 + 2 * 10 ^ 24 ∧
    tmScDblIn.spaceOf p ≤ 3 * 10 ^ 10 * N + 3 * 10 ^ 10 := by
  rcases p with ⟨θ, B⟩
  set N := B + (natEnc θ.natAbs).length + 1
  have hN1 : 1 ≤ N := by omega
  have hNsq : N ≤ N ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left N hN1
  have hNcu : N ^ 2 ≤ N ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right (N ^ 2) hN1
  have hN_cu : N ≤ N ^ 3 := le_trans hNsq hNcu
  have hpl := sParams_lens θ B
  have hBL : (natEnc B).length ≤ N := le_trans (natEnc_length_le_self _) (by omega)
  have hp0L := sP0_len_le θ B
  have hLB' := lin_le_2000 hN_cu
    (a := (pairBitEnc intBitEnc natEnc (θ, B)).length)
    (b := (nat4Enc ((sS θ B, sG θ B), (sB' θ B, sK θ B))).length)
    (c := (natEnc (sB' θ B)).length)
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
    (le_trans hpl.2.2.2.2 (by omega)) (by omega)
  have hLS := lin_le_2000 hN_cu
    (a := (pairBitEnc intBitEnc natEnc (θ, B)).length)
    (b := (nat4Enc ((sS θ B, sG θ B), (sB' θ B, sK θ B))).length)
    (c := (natEnc (sS θ B)).length)
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
    (le_trans hpl.2.2.2.2 (by omega)) (by omega)
  have hLP1_1 : 6 * (pairBitEnc intBitEnc natEnc (θ, B)).length +
      4 * (int2Enc (sP0 θ B)).length + 4 * (natEnc (sS θ B)).length + 22 ≤ 2000 * N ^ 3 + 2000 := by
    have h0 : 6 * (pairBitEnc intBitEnc natEnc (θ, B)).length +
        4 * (int2Enc (sP0 θ B)).length + 4 * (natEnc (sS θ B)).length + 22 ≤ 2000 * N + 2000 := by
      simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega
    exact le_trans h0 (Nat.add_le_add_right (Nat.mul_le_mul_left 2000 hN_cu) _)
  have hLP1_2 : 3 * (pairBitEnc intBitEnc natEnc (θ, B)).length +
      3 * (int2Enc (sP0 θ B)).length + 2 * (natEnc (sS θ B)).length + 3 ≤ 1000 * N + 1000 := by
    simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega
  have hLL1 : 6 * (pairBitEnc intBitEnc natEnc (θ, B)).length +
      4 * (natEnc (sB' θ B)).length + 4 * (pairBitEnc int2Enc natEnc (sP0 θ B, sS θ B)).length + 22 ≤
      2000 * N ^ 3 + 2000 := by
    have h0 : 6 * (pairBitEnc intBitEnc natEnc (θ, B)).length +
        4 * (natEnc (sB' θ B)).length + 4 * (pairBitEnc int2Enc natEnc (sP0 θ B, sS θ B)).length + 22 ≤
        2000 * N + 2000 := by
      simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega
    exact le_trans h0 (Nat.add_le_add_right (Nat.mul_le_mul_left 2000 hN_cu) _)
  have hLL2 : 3 * (pairBitEnc intBitEnc natEnc (θ, B)).length +
      3 * (natEnc (sB' θ B)).length + 2 * (pairBitEnc int2Enc natEnc (sP0 θ B, sS θ B)).length + 3 ≤
      1000 * N + 1000 := by
    simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega
  have hp4 := tmP4_cost ((sS θ B, sG θ B), (sB' θ B, sK θ B)); dsimp only at hp4
  have hp4B' : tmP4_3.timeOf ((sS θ B, sG θ B), (sB' θ B, sK θ B)) ≤ 5000 * N ^ 3 + 5000 ∧
      tmP4_3.spaceOf ((sS θ B, sG θ B), (sB' θ B, sK θ B)) ≤ 2000 * N + 2000 :=
    ⟨le_trans hp4.2.2.1.1 (le_trans (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hN_cu) _)),
     le_trans hp4.2.2.1.2 (by omega)⟩
  have hp4S : tmP4_1.timeOf ((sS θ B, sG θ B), (sB' θ B, sK θ B)) ≤ 5000 * N ^ 3 + 5000 ∧
      tmP4_1.spaceOf ((sS θ B, sG θ B), (sB' θ B, sK θ B)) ≤ 2000 * N + 2000 :=
    ⟨le_trans hp4.1.1 (le_trans (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hN_cu) _)),
     le_trans hp4.1.2 (by omega)⟩
  dsimp only [tmScDblIn]
  have hPar0 : tmScParams.timeOf (θ, B) ≤ 2 * 10 ^ 10 * N ^ 2 + 2 * 10 ^ 10 ∧
      tmScParams.spaceOf (θ, B) ≤ 8 * 10 ^ 5 * N + 8 * 10 ^ 5 := tmScParams_cost (θ, B)
  have hPar : tmScParams.timeOf (θ, B) ≤ 2 * 10 ^ 10 * N ^ 3 + 2 * 10 ^ 10 ∧
      tmScParams.spaceOf (θ, B) ≤ 8 * 10 ^ 5 * N + 8 * 10 ^ 5 :=
    ⟨le_trans hPar0.1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hNcu) _), hPar0.2⟩
  have hB' := comp_ts_big (c₂ := 5000) (s₂ := 2000) (cT := 5 * 10 ^ 10) (cS := 9 * 10 ^ 5)
    tmScParams tmP4_3 (θ, B) hPar hp4B' hLB'.1 hLB'.2.1 (by norm_num) (by norm_num)
  have hS := comp_ts_big (c₂ := 5000) (s₂ := 2000) (cT := 5 * 10 ^ 10) (cS := 9 * 10 ^ 5)
    tmScParams tmP4_1 (θ, B) hPar hp4S hLS.1 hLS.2.1 (by norm_num) (by norm_num)
  have hP0 : tmScP0.timeOf (θ, B) ≤ 3 * 10 ^ 23 * N ^ 3 + 3 * 10 ^ 23 ∧
      tmScP0.spaceOf (θ, B) ≤ 2 * 10 ^ 10 * N + 2 * 10 ^ 10 := tmScP0_cost (θ, B)
  have hP1 := pair_ts_big (cT := 7 * 10 ^ 23) (cS := 21 * 10 ^ 9)
    tmScP0 _ (θ, B) hP0 hS hLP1_1 hLP1_2 (by norm_num) (by norm_num)
  exact pair_ts_big (cT := 2 * 10 ^ 24) (cS := 3 * 10 ^ 10)
    _ _ (θ, B) hB' hP1 hLL1 hLL2 (by norm_num) (by norm_num)

attribute [irreducible] tmScDblIn

private noncomputable def tmScPs :
    TM2Spec (pairBitEnc intBitEnc natEnc) int2Enc (fun p : ℤ × ℕ => sPs p.1 p.2) :=
  let m := TM2Spec.comp tmScDblIn tmSinCosDoubleLoop
  m.weaken (fun p => by dsimp only; rw [sPs_eq]) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmScPs_cost (p : ℤ × ℕ) :
    let N := p.2 + (natEnc p.1.natAbs).length + 1
    tmScPs.timeOf p ≤ 5 * 10 ^ 24 * N ^ 3 + 5 * 10 ^ 24 ∧
    tmScPs.spaceOf p ≤ 4 * 10 ^ 10 * N + 4 * 10 ^ 10 := by
  rcases p with ⟨θ, B⟩
  set N := B + (natEnc θ.natAbs).length + 1
  have hN1 : 1 ≤ N := by omega
  have hNsq : N ≤ N ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left N hN1
  have hNcu : N ^ 2 ≤ N ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right (N ^ 2) hN1
  have hN_cu : N ≤ N ^ 3 := le_trans hNsq hNcu
  have hpb := sParams_bounds θ B
  have hpl := sParams_lens θ B
  have hBL : (natEnc B).length ≤ N := le_trans (natEnc_length_le_self _) (by omega)
  have hp0L := sP0_len_le θ B
  have hpsL := sPs_len_le θ B
  have hW : 4 * sB' θ B + (natEnc (sP0 θ B).1.natAbs).length + (natEnc (sP0 θ B).2.natAbs).length + sS θ B + 8 ≤
      220 * N := by omega
  have hs1 : sS θ B + 1 ≤ 3 * N := by omega
  have hLL1 : 4 * (pairBitEnc intBitEnc natEnc (θ, B)).length +
      4 * (scDblEnc (sB' θ B, (sP0 θ B, sS θ B))).length +
      4 * (int2Enc (sPs θ B)).length + 18 ≤ 2000 * N ^ 3 + 2000 := by
    have h0 : 4 * (pairBitEnc intBitEnc natEnc (θ, B)).length +
        4 * (scDblEnc (sB' θ B, (sP0 θ B, sS θ B))).length +
        4 * (int2Enc (sPs θ B)).length + 18 ≤ 2000 * N + 2000 := by
      simp only [scDblEnc, int2Enc, pairBitEnc_length, intBitEnc_length]; omega
    exact le_trans h0 (Nat.add_le_add_right (Nat.mul_le_mul_left 2000 hN_cu) _)
  have hLL2 : 2 * (pairBitEnc intBitEnc natEnc (θ, B)).length +
      (scDblEnc (sB' θ B, (sP0 θ B, sS θ B))).length +
      2 * (int2Enc (sPs θ B)).length + 1 ≤ 1000 * N + 1000 := by
    simp only [scDblEnc, int2Enc, pairBitEnc_length, intBitEnc_length]; omega
  dsimp only [tmScPs, TM2Spec.weaken]
  have hIn : tmScDblIn.timeOf (θ, B) ≤ 2 * 10 ^ 24 * N ^ 3 + 2 * 10 ^ 24 ∧
      tmScDblIn.spaceOf (θ, B) ≤ 3 * 10 ^ 10 * N + 3 * 10 ^ 10 := tmScDblIn_cost (θ, B)
  have hDbl0 := tmSinCosDoubleLoop_cost (sB' θ B, (sP0 θ B, sS θ B)) (sc_dbl_cap θ B) hW
  have hDbl : tmSinCosDoubleLoop.timeOf (sB' θ B, (sP0 θ B, sS θ B)) ≤ 10 ^ 20 * N ^ 3 + 10 ^ 20 ∧
      tmSinCosDoubleLoop.spaceOf (sB' θ B, (sP0 θ B, sS θ B)) ≤ 10 ^ 9 * N + 10 ^ 9 := by
    constructor
    · refine le_trans hDbl0.1 ?_
      have hSW2 : (sS θ B + 1) * (220 * N) ^ 2 ≤ 2 * 10 ^ 5 * N ^ 3 := by
        have h1 : (3 * N) * (220 * N) ^ 2 = (3 * 220 ^ 2) * N ^ 3 := (fun n : ℕ => by ring) N
        exact le_trans (Nat.mul_le_mul_right _ hs1) (by rw [h1]; exact Nat.mul_le_mul_right _ (by norm_num))
      have h1 : 2 * 10 ^ 13 * ((sS θ B + 1) * (220 * N) ^ 2) ≤ 4 * 10 ^ 18 * N ^ 3 := by
        refine le_trans (Nat.mul_le_mul_left _ hSW2) ?_
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right (N ^ 3) (by norm_num)
      have h2 : 2 * 10 ^ 13 * (sS θ B + 1) ≤ 6 * 10 ^ 13 * N ^ 3 := by
        refine le_trans (Nat.mul_le_mul_left _ (le_trans hs1 (Nat.mul_le_mul_left 3 hN_cu))) ?_
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right (N ^ 3) (by norm_num)
      have h3 : 10 ^ 6 * (220 * N) ≤ 220 * 10 ^ 6 * N ^ 3 := by
        refine le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 220 hN_cu)) ?_
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right (N ^ 3) (by norm_num)
      have hsum : 4 * 10 ^ 18 * N ^ 3 + 6 * 10 ^ 13 * N ^ 3 + 220 * 10 ^ 6 * N ^ 3 + 10 ^ 6 ≤
          10 ^ 20 * N ^ 3 + 10 ^ 20 := by
        have h12 : 4 * 10 ^ 18 * N ^ 3 + 6 * 10 ^ 13 * N ^ 3 + 220 * 10 ^ 6 * N ^ 3 =
            (4 * 10 ^ 18 + 6 * 10 ^ 13 + 220 * 10 ^ 6) * N ^ 3 :=
          (fun a b c d => by ring) (4 * 10 ^ 18) (6 * 10 ^ 13) (220 * 10 ^ 6) (N ^ 3)
        rw [h12]; exact Nat.add_le_add (Nat.mul_le_mul_right _ (by norm_num)) (by norm_num)
      exact le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add h1 h2) h3) _) hsum
    · refine le_trans hDbl0.2 ?_
      have h1 : 3 * 10 ^ 6 * (220 * N) = 660 * 10 ^ 6 * N := (fun a n => by ring) (10 ^ 6) N
      rw [h1]; exact Nat.add_le_add (Nat.mul_le_mul_right N (by norm_num)) (by norm_num)
  exact comp_ts_big (c₂ := 10 ^ 20) (s₂ := 10 ^ 9) (cT := 5 * 10 ^ 24) (cS := 4 * 10 ^ 10)
    tmScDblIn tmSinCosDoubleLoop (θ, B) hIn hDbl
    (by dsimp only; rw [← sPs_eq]; exact hLL1)
    (by dsimp only; rw [← sPs_eq]; exact hLL2) (by norm_num) (by norm_num)

attribute [irreducible] tmScPs

/-! ## Section 3: Final `tmSinCosFixed` & Polynomial Cost Theorem -/

private noncomputable def tmScCosOut :
    TM2Spec (pairBitEnc intBitEnc natEnc) intBitEnc (fun p : ℤ × ℕ => roundHalfUp (sPs p.1 p.2).1 (sG p.1 p.2)) :=
  let mC := TM2Spec.comp tmScPs (TM2Spec.fst intBitEnc intBitEnc)
  let mG := TM2Spec.comp tmScParams tmP4_2
  TM2Spec.comp (TM2Spec.pair mC mG) tmRoundHalfUp

private noncomputable def tmScSinOut :
    TM2Spec (pairBitEnc intBitEnc natEnc) intBitEnc (fun p : ℤ × ℕ => roundHalfUp (sPs p.1 p.2).2 (sG p.1 p.2)) :=
  let mS := TM2Spec.comp tmScPs (TM2Spec.snd intBitEnc intBitEnc)
  let mG := TM2Spec.comp tmScParams tmP4_2
  TM2Spec.comp (TM2Spec.pair mS mG) tmRoundHalfUp

private lemma tmScOut_cost (p : ℤ × ℕ) :
    let N := p.2 + (natEnc p.1.natAbs).length + 1
    (tmScCosOut.timeOf p ≤ 5 * 10 ^ 25 * N ^ 3 + 5 * 10 ^ 25 ∧
     tmScCosOut.spaceOf p ≤ 6 * 10 ^ 10 * N + 6 * 10 ^ 10) ∧
    (tmScSinOut.timeOf p ≤ 5 * 10 ^ 25 * N ^ 3 + 5 * 10 ^ 25 ∧
     tmScSinOut.spaceOf p ≤ 6 * 10 ^ 10 * N + 6 * 10 ^ 10) := by
  rcases p with ⟨θ, B⟩
  set N := B + (natEnc θ.natAbs).length + 1
  have hN1 : 1 ≤ N := by omega
  have hNsq : N ≤ N ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left N hN1
  have hNcu : N ^ 2 ≤ N ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right (N ^ 2) hN1
  have hN_cu : N ≤ N ^ 3 := le_trans hNsq hNcu
  have hpb := sParams_bounds θ B
  have hpl := sParams_lens θ B
  have hBL : (natEnc B).length ≤ N := le_trans (natEnc_length_le_self _) (by omega)
  have hpsL := sPs_len_le θ B
  have hCosOutL : (natEnc (roundHalfUp (sPs θ B).1 (sG θ B)).natAbs).length ≤ 36 * N + 4 := by
    have h1 := natEnc_length_mono (roundHalfUp_natAbs_le (sPs θ B).1 (sG θ B))
    have h2 := natEnc_length_succ_le (sPs θ B).1.natAbs; omega
  have hSinOutL : (natEnc (roundHalfUp (sPs θ B).2 (sG θ B)).natAbs).length ≤ 36 * N + 4 := by
    have h1 := natEnc_length_mono (roundHalfUp_natAbs_le (sPs θ B).2 (sG θ B))
    have h2 := natEnc_length_succ_le (sPs θ B).2.natAbs; omega
  have hRArg1 : (natEnc (sPs θ B).1.natAbs).length + sG θ B + 1 ≤ 75 * N := by omega
  have hRArg2 : (natEnc (sPs θ B).2.natAbs).length + sG θ B + 1 ≤ 75 * N := by omega
  have hPsL_enc : (int2Enc (sPs θ B)).length ≤ 110 * N + 20 := by
    simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega
  have hLG := lin_le_2000 hN_cu
    (a := (pairBitEnc intBitEnc natEnc (θ, B)).length)
    (b := (nat4Enc ((sS θ B, sG θ B), (sB' θ B, sK θ B))).length)
    (c := (natEnc (sG θ B)).length)
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
    (le_trans hpl.2.2.2.2 (by omega)) (by omega)
  have hPs : tmScPs.timeOf (θ, B) ≤ 5 * 10 ^ 24 * N ^ 3 + 5 * 10 ^ 24 ∧
      tmScPs.spaceOf (θ, B) ≤ 4 * 10 ^ 10 * N + 4 * 10 ^ 10 := tmScPs_cost (θ, B)
  have hPar0 : tmScParams.timeOf (θ, B) ≤ 2 * 10 ^ 10 * N ^ 2 + 2 * 10 ^ 10 ∧
      tmScParams.spaceOf (θ, B) ≤ 8 * 10 ^ 5 * N + 8 * 10 ^ 5 := tmScParams_cost (θ, B)
  have hPar : tmScParams.timeOf (θ, B) ≤ 2 * 10 ^ 10 * N ^ 3 + 2 * 10 ^ 10 ∧
      tmScParams.spaceOf (θ, B) ≤ 8 * 10 ^ 5 * N + 8 * 10 ^ 5 :=
    ⟨le_trans hPar0.1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hNcu) _), hPar0.2⟩
  have hp4 := tmP4_cost ((sS θ B, sG θ B), (sB' θ B, sK θ B)); dsimp only at hp4
  have hp4G : tmP4_2.timeOf ((sS θ B, sG θ B), (sB' θ B, sK θ B)) ≤ 5000 * N ^ 3 + 5000 ∧
      tmP4_2.spaceOf ((sS θ B, sG θ B), (sB' θ B, sK θ B)) ≤ 2000 * N + 2000 :=
    ⟨le_trans hp4.2.1.1 (le_trans (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hN_cu) _)),
     le_trans hp4.2.1.2 (by omega)⟩
  have hG := comp_ts_big (c₂ := 5000) (s₂ := 2000) (cT := 5 * 10 ^ 10) (cS := 9 * 10 ^ 5)
    tmScParams tmP4_2 (θ, B) hPar hp4G hLG.1 hLG.2.1 (by norm_num) (by norm_num)
  constructor
  · dsimp only [tmScCosOut]
    have hC := comp_ts_big (c₂ := 2000) (s₂ := 1000) (cT := 11 * 10 ^ 24) (cS := 45 * 10 ^ 9)
      tmScPs (TM2Spec.fst intBitEnc intBitEnc) (θ, B) hPs
      ⟨by rw [tm2Spec_fst_timeOf]; simp only [intBitEnc_length]; exact le_trans (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left 2000 hN_cu) _),
       by rw [tm2Spec_fst_spaceOf]; simp only [intBitEnc_length]; omega⟩
      (by have h0 : 4 * (pairBitEnc intBitEnc natEnc (θ, B)).length + 4 * (int2Enc (sPs θ B)).length +
            4 * (intBitEnc (sPs θ B).1).length + 18 ≤ 2000 * N + 2000 := by
            simp only [pairBitEnc_length, intBitEnc_length]; omega
          exact le_trans h0 (Nat.add_le_add_right (Nat.mul_le_mul_left 2000 hN_cu) _))
      (by simp only [pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
    have hP := pair_ts_big (cT := 23 * 10 ^ 24) (cS := 5 * 10 ^ 10) _ _ (θ, B) hC hG
      (lin_le_2000 hN_cu (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
        (by dsimp only; rw [intBitEnc_length]; omega) (by dsimp only; omega)).2.2.1
      (lin_le_2000 hN_cu (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
        (by dsimp only; rw [intBitEnc_length]; omega) (by dsimp only; omega)).2.2.2 (by norm_num) (by norm_num)
    have hR0 := tmRoundHalfUp_cost ((sPs θ B).1, sG θ B); dsimp only at hR0
    have hR : tmRoundHalfUp.timeOf ((sPs θ B).1, sG θ B) ≤ 10 ^ 12 * N ^ 3 + 10 ^ 12 ∧
        tmRoundHalfUp.spaceOf ((sPs θ B).1, sG θ B) ≤ 2 * 10 ^ 6 * N + 2 * 10 ^ 6 :=
      ⟨le_trans hR0.1 (scale_sq_to_cube_le hN1 hRArg1 (by norm_num) (by norm_num)),
       le_trans hR0.2 (scale_lin_le hRArg1 (by norm_num) (by norm_num))⟩
    exact comp_ts_big (c₂ := 10 ^ 12) (s₂ := 2 * 10 ^ 6) (cT := 5 * 10 ^ 25) (cS := 6 * 10 ^ 10)
      _ tmRoundHalfUp (θ, B) hP hR
      (lin_le_2000 hN_cu (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
        (by dsimp only; simp only [pairBitEnc_length, intBitEnc_length]; omega)
        (by dsimp only; rw [intBitEnc_length]; omega)).1
      (lin_le_2000 hN_cu (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
        (by dsimp only; simp only [pairBitEnc_length, intBitEnc_length]; omega)
        (by dsimp only; rw [intBitEnc_length]; omega)).2.1 (by norm_num) (by norm_num)
  · dsimp only [tmScSinOut]
    have hS := comp_ts_big (c₂ := 2000) (s₂ := 1000) (cT := 11 * 10 ^ 24) (cS := 45 * 10 ^ 9)
      tmScPs (TM2Spec.snd intBitEnc intBitEnc) (θ, B) hPs
      ⟨by rw [tm2Spec_snd_timeOf]; simp only [intBitEnc_length]; exact le_trans (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left 2000 hN_cu) _),
       by rw [tm2Spec_snd_spaceOf]; simp only [intBitEnc_length]; omega⟩
      (by have h0 : 4 * (pairBitEnc intBitEnc natEnc (θ, B)).length + 4 * (int2Enc (sPs θ B)).length +
            4 * (intBitEnc (sPs θ B).2).length + 18 ≤ 2000 * N + 2000 := by
            simp only [pairBitEnc_length, intBitEnc_length]; omega
          exact le_trans h0 (Nat.add_le_add_right (Nat.mul_le_mul_left 2000 hN_cu) _))
      (by simp only [pairBitEnc_length, intBitEnc_length]; omega) (by norm_num) (by norm_num)
    have hP := pair_ts_big (cT := 23 * 10 ^ 24) (cS := 5 * 10 ^ 10) _ _ (θ, B) hS hG
      (lin_le_2000 hN_cu (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
        (by dsimp only; rw [intBitEnc_length]; omega) (by dsimp only; omega)).2.2.1
      (lin_le_2000 hN_cu (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
        (by dsimp only; rw [intBitEnc_length]; omega) (by dsimp only; omega)).2.2.2 (by norm_num) (by norm_num)
    have hR0 := tmRoundHalfUp_cost ((sPs θ B).2, sG θ B); dsimp only at hR0
    have hR : tmRoundHalfUp.timeOf ((sPs θ B).2, sG θ B) ≤ 10 ^ 12 * N ^ 3 + 10 ^ 12 ∧
        tmRoundHalfUp.spaceOf ((sPs θ B).2, sG θ B) ≤ 2 * 10 ^ 6 * N + 2 * 10 ^ 6 :=
      ⟨le_trans hR0.1 (scale_sq_to_cube_le hN1 hRArg2 (by norm_num) (by norm_num)),
       le_trans hR0.2 (scale_lin_le hRArg2 (by norm_num) (by norm_num))⟩
    exact comp_ts_big (c₂ := 10 ^ 12) (s₂ := 2 * 10 ^ 6) (cT := 5 * 10 ^ 25) (cS := 6 * 10 ^ 10)
      _ tmRoundHalfUp (θ, B) hP hR
      (lin_le_2000 hN_cu (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
        (by dsimp only; simp only [pairBitEnc_length, intBitEnc_length]; omega)
        (by dsimp only; rw [intBitEnc_length]; omega)).1
      (lin_le_2000 hN_cu (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
        (by dsimp only; simp only [pairBitEnc_length, intBitEnc_length]; omega)
        (by dsimp only; rw [intBitEnc_length]; omega)).2.1 (by norm_num) (by norm_num)

attribute [irreducible] tmScCosOut tmScSinOut

/-- `FinTM2` machine computing `sinCosFixed θ B` (certified to error `≤ 2^(-B)` in both
coordinates by `sinCosFixed_cos_spec` and `sinCosFixed_sin_spec`). -/
noncomputable def tmSinCosFixed :
    TM2Spec (pairBitEnc intBitEnc natEnc) int2Enc (fun p : ℤ × ℕ => sinCosFixed p.1 p.2) :=
  let m := TM2Spec.pair tmScCosOut tmScSinOut
  m.weaken (fun p => by
    unfold sinCosFixed; dsimp only
    rw [sPs_eq, sP0_eq, sY_eq, sS_spec, sG_spec, sB'_spec, sK_spec])
    m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

theorem tmSinCosFixed_cost (p : ℤ × ℕ) :
    let N := p.2 + (natEnc p.1.natAbs).length + 1
    tmSinCosFixed.timeOf p ≤ 3 * 10 ^ 26 * N ^ 3 + 3 * 10 ^ 26 ∧
    tmSinCosFixed.spaceOf p ≤ 2 * 10 ^ 11 * N + 2 * 10 ^ 11 := by
  rcases p with ⟨θ, B⟩
  set N := B + (natEnc θ.natAbs).length + 1
  have hN1 : 1 ≤ N := by omega
  have hNsq : N ≤ N ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left N hN1
  have hNcu : N ^ 2 ≤ N ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right (N ^ 2) hN1
  have hN_cu : N ≤ N ^ 3 := le_trans hNsq hNcu
  have hBL : (natEnc B).length ≤ N := le_trans (natEnc_length_le_self _) (by omega)
  have hpsL := sPs_len_le θ B
  have hCosOutL : (natEnc (roundHalfUp (sPs θ B).1 (sG θ B)).natAbs).length ≤ 36 * N + 4 := by
    have h1 := natEnc_length_mono (roundHalfUp_natAbs_le (sPs θ B).1 (sG θ B))
    have h2 := natEnc_length_succ_le (sPs θ B).1.natAbs; omega
  have hSinOutL : (natEnc (roundHalfUp (sPs θ B).2 (sG θ B)).natAbs).length ≤ 36 * N + 4 := by
    have h1 := natEnc_length_mono (roundHalfUp_natAbs_le (sPs θ B).2 (sG θ B))
    have h2 := natEnc_length_succ_le (sPs θ B).2.natAbs; omega
  have hLL := lin_le_2000 hN_cu
    (a := (pairBitEnc intBitEnc natEnc (θ, B)).length)
    (b := (intBitEnc (roundHalfUp (sPs θ B).1 (sG θ B))).length)
    (c := (intBitEnc (roundHalfUp (sPs θ B).2 (sG θ B))).length)
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
    (by rw [intBitEnc_length]; omega) (by rw [intBitEnc_length]; omega)
  have hOut := tmScOut_cost (θ, B)
  dsimp only [tmSinCosFixed, TM2Spec.weaken]
  exact pair_ts_big (cT := 3 * 10 ^ 26) (cS := 2 * 10 ^ 11) tmScCosOut tmScSinOut (θ, B)
    hOut.1 hOut.2 hLL.2.2.1 hLL.2.2.2 (by norm_num) (by norm_num)

attribute [irreducible] tmSinCosFixed

end PrimeDirichletTM2.TM2.ArithSubroutines.Transcendentals
