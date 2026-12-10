import PrimeDirichletTM2.ArithSubroutines.Transcendentals.ExpParams

/-!
# `FinTM2` Fixed-Point Exponential Machine (`Transcendentals.ExpMachine`)

Assembles `tmExpFixed` from `ExpParams`, `ExpTaylorLoop`, and `TaylorStep` (`tmExpSqLoop`),
proving cubic time `O(N^3)` and linear space `O(N)` where
`N = B + expM x B + (natEnc x.natAbs).length + 1`.
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines

namespace PrimeDirichletTM2.TM2.ArithSubroutines.Transcendentals

set_option Elab.async false

/-! ## Section 1: Value Bounds for Taylor Output & Squaring Loop -/

private lemma exp_y_natAbs_le (x : ℤ) (B : ℕ) : (eY x B).natAbs ≤ 2 ^ eB' x B := by
  rw [eY_eq, eG_spec, eS_spec, eB'_spec]
  have hred := (exp_reduced_bound x B).1
  have h2p : (0 : ℝ) < (2 : ℝ) ^ expB' x B := by positivity
  rw [abs_div, abs_of_pos h2p, div_le_iff₀ h2p] at hred
  have hle : ((x * ((2 ^ (expG x B - expS x B) : ℕ) : ℤ)).natAbs : ℝ) ≤ ((2 ^ expB' x B : ℕ) : ℝ) := by
    rw [int_natAbs_cast_real]; push_cast at hred ⊢; linarith
  exact_mod_cast hle

private lemma exp_sq_cap (x : ℤ) (B : ℕ) :
    ∀ j ≤ eS x B, (expSqLoop (eB' x B) j (eU0 x B)).natAbs ≤ 2 ^ (2 * eB' x B) := by
  intro j hj
  have hinv := (expSqLoop_inv x B j (by rwa [← eS_spec])).2
  have hB' : 2 * expM x B + 1 ≤ expB' x B := by dsimp only [expB', expG]; omega
  have hpow : 2 ^ (expB' x B + 2 * expM x B + 1) ≤ 2 ^ (2 * expB' x B) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hu0_eq : eU0 x B = expTaylorLoop (x * ((2 ^ (expG x B - expS x B) : ℕ) : ℤ)) (expB' x B) (expK x B)
      0 ((2 ^ expB' x B : ℕ) : ℤ) 0 := by
    rw [eU0_eq, eY_eq, eG_spec, eS_spec, eB'_spec, eK_spec]
  rw [eB'_spec, hu0_eq]; exact le_trans hinv hpow

private lemma eU0_len_le (x : ℤ) (B : ℕ) :
    let N := B + expM x B + (natEnc x.natAbs).length + 1
    (natEnc (eU0 x B).natAbs).length ≤ 78 * N + 1 := by
  intro N
  have hpb := eParams_bounds x B
  have hcap := exp_sq_cap x B 0 (Nat.zero_le _)
  exact le_trans (natEnc_length_mono hcap) (le_trans (natEnc_length_two_pow_le _) (by clear hcap; omega))

private lemma eUs_len_le (x : ℤ) (B : ℕ) :
    let N := B + expM x B + (natEnc x.natAbs).length + 1
    (natEnc (eUs x B).natAbs).length ≤ 78 * N + 1 := by
  intro N
  have hpb := eParams_bounds x B
  have hcap := exp_sq_cap x B (eS x B) le_rfl
  rw [eUs_eq]
  exact le_trans (natEnc_length_mono hcap) (le_trans (natEnc_length_two_pow_le _) (by clear hcap; omega))

/-! ## Section 2: `tmExpU0`, `tmExpSqIn`, `tmExpUs` -/

private noncomputable def tmExpU0 :
    TM2Spec (pairBitEnc intBitEnc natEnc) intBitEnc (fun p : ℤ × ℕ => eU0 p.1 p.2) :=
  let m := TM2Spec.comp tmExpTayIn tmExpTaylorLoop
  m.weaken (fun p => by dsimp only; rw [eU0_eq]) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmExpU0_cost (p : ℤ × ℕ) :
    let N := p.2 + expM p.1 p.2 + (natEnc p.1.natAbs).length + 1
    tmExpU0.timeOf p ≤ 3 * 10 ^ 23 * N ^ 3 + 3 * 10 ^ 23 ∧
    tmExpU0.spaceOf p ≤ 2 * 10 ^ 10 * N + 2 * 10 ^ 10 := by
  rcases p with ⟨x, B⟩
  set N := B + expM x B + (natEnc x.natAbs).length + 1
  have hN1 : 1 ≤ N := by omega
  have hNsq : N ≤ N ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left N hN1
  have hNcu : N ^ 2 ≤ N ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right (N ^ 2) hN1
  have hN_cu : N ≤ N ^ 3 := le_trans hNsq hNcu
  have hpb := eParams_bounds x B
  have hpl := eParams_lens x B
  have hBL : (natEnc B).length ≤ N := le_trans (natEnc_length_le_self _) (by omega)
  have h0L : (natEnc 0).length = 0 := natEnc_length_zero
  have hYL : (natEnc (eY x B).natAbs).length ≤ 39 * N := by
    rw [eY_eq, Int.natAbs_mul, Int.natAbs_natCast]
    exact le_trans (natEnc_length_mul_two_pow_le x.natAbs (eG x B - eS x B)) (by omega)
  have hPowL : (natEnc (2 ^ eB' x B)).length ≤ 39 * N + 1 :=
    le_trans (natEnc_length_two_pow_le _) (by omega)
  have hu0L : (natEnc (eU0 x B).natAbs).length ≤ 78 * N + 1 := eU0_len_le x B
  have hW : (natEnc (eY x B).natAbs).length + (natEnc (eB' x B)).length +
      (natEnc (0 : ℤ).natAbs).length + (natEnc ((2 ^ eB' x B : ℕ) : ℤ).natAbs).length +
      (natEnc 0).length + eK x B + 8 ≤ 150 * N := by
    rw [Int.natAbs_zero, Int.natAbs_natCast, h0L]; omega
  have hK1 : eK x B + 1 ≤ 48 * N := by omega
  have hLL1 : 4 * (pairBitEnc intBitEnc natEnc (x, B)).length +
      4 * (expTayEnc ((eY x B, eB' x B), ((0, ((2 ^ eB' x B : ℕ) : ℤ)), (0, eK x B)))).length +
      4 * (intBitEnc (eU0 x B)).length + 18 ≤ 2000 * N ^ 3 + 2000 := by
    have h0 : 4 * (pairBitEnc intBitEnc natEnc (x, B)).length +
        4 * (expTayEnc ((eY x B, eB' x B), ((0, ((2 ^ eB' x B : ℕ) : ℤ)), (0, eK x B)))).length +
        4 * (intBitEnc (eU0 x B)).length + 18 ≤ 2000 * N + 2000 := by
      simp only [expTayEnc, int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length,
        Int.natAbs_zero, Int.natAbs_natCast, h0L]; omega
    exact le_trans h0 (Nat.add_le_add_right (Nat.mul_le_mul_left 2000 hN_cu) _)
  have hLL2 : 2 * (pairBitEnc intBitEnc natEnc (x, B)).length +
      (expTayEnc ((eY x B, eB' x B), ((0, ((2 ^ eB' x B : ℕ) : ℤ)), (0, eK x B)))).length +
      2 * (intBitEnc (eU0 x B)).length + 1 ≤ 1000 * N + 1000 := by
    simp only [expTayEnc, int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length,
      Int.natAbs_zero, Int.natAbs_natCast, h0L]; omega
  dsimp only [tmExpU0, TM2Spec.weaken]
  have hIn0 : tmExpTayIn.timeOf (x, B) ≤ 3 * 10 ^ 17 * N ^ 2 + 3 * 10 ^ 17 ∧
      tmExpTayIn.spaceOf (x, B) ≤ 2 * 10 ^ 8 * N + 2 * 10 ^ 8 := tmExpTayIn_cost (x, B)
  have hIn : tmExpTayIn.timeOf (x, B) ≤ 3 * 10 ^ 17 * N ^ 3 + 3 * 10 ^ 17 ∧
      tmExpTayIn.spaceOf (x, B) ≤ 2 * 10 ^ 8 * N + 2 * 10 ^ 8 :=
    ⟨le_trans hIn0.1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hNcu) _), hIn0.2⟩
  have hLoop0 := tmExpTaylorLoop_cost ((eY x B, eB' x B), ((0, ((2 ^ eB' x B : ℕ) : ℤ)), (0, eK x B)))
    (exp_y_natAbs_le x B) hW (by rw [← eU0_eq]; omega)
  have hLoop : tmExpTaylorLoop.timeOf ((eY x B, eB' x B), ((0, ((2 ^ eB' x B : ℕ) : ℤ)), (0, eK x B))) ≤
      12 * 10 ^ 22 * N ^ 3 + 12 * 10 ^ 22 ∧
      tmExpTaylorLoop.spaceOf ((eY x B, eB' x B), ((0, ((2 ^ eB' x B : ℕ) : ℤ)), (0, eK x B))) ≤
      15 * 10 ^ 9 * N + 15 * 10 ^ 9 := by
    constructor
    · refine le_trans hLoop0.1 ?_
      have hKW2 : (eK x B + 1) * (150 * N) ^ 2 ≤ 108 * 10 ^ 4 * N ^ 3 := by
        have h1 : (48 * N) * (150 * N) ^ 2 = 108 * 10 ^ 4 * N ^ 3 := (fun n : ℕ => by ring) N
        rw [← h1]; exact Nat.mul_le_mul_right _ hK1
      have h1 : 10 ^ 17 * ((eK x B + 1) * (150 * N) ^ 2) ≤ 108 * 10 ^ 21 * N ^ 3 := by
        refine le_trans (Nat.mul_le_mul_left _ hKW2) ?_
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right (N ^ 3) (by norm_num)
      have h2 : 10 ^ 17 * (eK x B + 1) ≤ 48 * 10 ^ 17 * N ^ 3 := by
        refine le_trans (Nat.mul_le_mul_left _ (le_trans hK1 (Nat.mul_le_mul_left 48 hN_cu))) ?_
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right (N ^ 3) (by norm_num)
      have h3 : 10 ^ 6 * (150 * N) ≤ 150 * 10 ^ 6 * N ^ 3 := by
        refine le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 150 hN_cu)) ?_
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right (N ^ 3) (by norm_num)
      have hsum : 108 * 10 ^ 21 * N ^ 3 + 48 * 10 ^ 17 * N ^ 3 + 150 * 10 ^ 6 * N ^ 3 + 10 ^ 6 ≤
          12 * 10 ^ 22 * N ^ 3 + 12 * 10 ^ 22 := by
        have h12 : 108 * 10 ^ 21 * N ^ 3 + 48 * 10 ^ 17 * N ^ 3 + 150 * 10 ^ 6 * N ^ 3 =
            (108 * 10 ^ 21 + 48 * 10 ^ 17 + 150 * 10 ^ 6) * N ^ 3 :=
          (fun a b c d => by ring) (108 * 10 ^ 21) (48 * 10 ^ 17) (150 * 10 ^ 6) (N ^ 3)
        rw [h12]; exact Nat.add_le_add (Nat.mul_le_mul_right _ (by norm_num)) (by norm_num)
      exact le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add h1 h2) h3) _) hsum
    · refine le_trans hLoop0.2 ?_
      have h1 : 10 ^ 8 * (150 * N) = 15 * 10 ^ 9 * N := (fun a n => by ring) (10 ^ 8) N
      rw [h1]; exact Nat.add_le_add_left (by norm_num) _
  exact comp_ts_big (c₂ := 12 * 10 ^ 22) (s₂ := 15 * 10 ^ 9) (cT := 3 * 10 ^ 23) (cS := 2 * 10 ^ 10)
    tmExpTayIn tmExpTaylorLoop (x, B) hIn hLoop
    (by dsimp only; rw [← eU0_eq]; exact hLL1)
    (by dsimp only; rw [← eU0_eq]; exact hLL2) (by norm_num) (by norm_num)

attribute [irreducible] tmExpU0

private noncomputable def tmExpSqIn :
    TM2Spec (pairBitEnc intBitEnc natEnc) expSqEnc (fun p : ℤ × ℕ => (eB' p.1 p.2, (eU0 p.1 p.2, eS p.1 p.2))) :=
  let mB' := TM2Spec.comp tmExpParams tmP4_3
  let mS := TM2Spec.comp tmExpParams tmP4_1
  TM2Spec.pair mB' (TM2Spec.pair tmExpU0 mS)

private lemma tmExpSqIn_cost (p : ℤ × ℕ) :
    let N := p.2 + expM p.1 p.2 + (natEnc p.1.natAbs).length + 1
    tmExpSqIn.timeOf p ≤ 2 * 10 ^ 24 * N ^ 3 + 2 * 10 ^ 24 ∧
    tmExpSqIn.spaceOf p ≤ 3 * 10 ^ 10 * N + 3 * 10 ^ 10 := by
  rcases p with ⟨x, B⟩
  set N := B + expM x B + (natEnc x.natAbs).length + 1
  have hN1 : 1 ≤ N := by omega
  have hNsq : N ≤ N ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left N hN1
  have hNcu : N ^ 2 ≤ N ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right (N ^ 2) hN1
  have hN_cu : N ≤ N ^ 3 := le_trans hNsq hNcu
  have hpl := eParams_lens x B
  have hBL : (natEnc B).length ≤ N := le_trans (natEnc_length_le_self _) (by omega)
  have hu0L : (natEnc (eU0 x B).natAbs).length ≤ 78 * N + 1 := eU0_len_le x B
  have hLB' := lin_le_2000 hN_cu
    (a := (pairBitEnc intBitEnc natEnc (x, B)).length)
    (b := (nat4Enc ((eS x B, eG x B), (eB' x B, eK x B))).length)
    (c := (natEnc (eB' x B)).length)
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
    (le_trans hpl.2.2.2.2 (by omega)) (by omega)
  have hLS := lin_le_2000 hN_cu
    (a := (pairBitEnc intBitEnc natEnc (x, B)).length)
    (b := (nat4Enc ((eS x B, eG x B), (eB' x B, eK x B))).length)
    (c := (natEnc (eS x B)).length)
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
    (le_trans hpl.2.2.2.2 (by omega)) (by omega)
  have hLP1 := lin_le_2000 hN_cu
    (a := (pairBitEnc intBitEnc natEnc (x, B)).length)
    (b := (intBitEnc (eU0 x B)).length)
    (c := (natEnc (eS x B)).length)
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
    (by rw [intBitEnc_length]; omega) (by omega)
  have hLL1 : 6 * (pairBitEnc intBitEnc natEnc (x, B)).length +
      4 * (natEnc (eB' x B)).length +
      4 * (pairBitEnc intBitEnc natEnc (eU0 x B, eS x B)).length + 22 ≤ 2000 * N ^ 3 + 2000 := by
    have h0 : 6 * (pairBitEnc intBitEnc natEnc (x, B)).length +
        4 * (natEnc (eB' x B)).length +
        4 * (pairBitEnc intBitEnc natEnc (eU0 x B, eS x B)).length + 22 ≤ 2000 * N + 2000 := by
      simp only [pairBitEnc_length, intBitEnc_length]; omega
    exact le_trans h0 (Nat.add_le_add_right (Nat.mul_le_mul_left 2000 hN_cu) _)
  have hLL2 : 3 * (pairBitEnc intBitEnc natEnc (x, B)).length +
      3 * (natEnc (eB' x B)).length +
      2 * (pairBitEnc intBitEnc natEnc (eU0 x B, eS x B)).length + 3 ≤ 1000 * N + 1000 := by
    simp only [pairBitEnc_length, intBitEnc_length]; omega
  have hp4 := tmP4_cost ((eS x B, eG x B), (eB' x B, eK x B)); dsimp only at hp4
  have hp4B' : tmP4_3.timeOf ((eS x B, eG x B), (eB' x B, eK x B)) ≤ 5000 * N ^ 3 + 5000 ∧
      tmP4_3.spaceOf ((eS x B, eG x B), (eB' x B, eK x B)) ≤ 2000 * N + 2000 :=
    ⟨le_trans hp4.2.2.1.1 (le_trans (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hN_cu) _)),
     le_trans hp4.2.2.1.2 (by omega)⟩
  have hp4S : tmP4_1.timeOf ((eS x B, eG x B), (eB' x B, eK x B)) ≤ 5000 * N ^ 3 + 5000 ∧
      tmP4_1.spaceOf ((eS x B, eG x B), (eB' x B, eK x B)) ≤ 2000 * N + 2000 :=
    ⟨le_trans hp4.1.1 (le_trans (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hN_cu) _)),
     le_trans hp4.1.2 (by omega)⟩
  dsimp only [tmExpSqIn]
  have hPar0 : tmExpParams.timeOf (x, B) ≤ 4 * 10 ^ 14 * N ^ 2 + 4 * 10 ^ 14 ∧
      tmExpParams.spaceOf (x, B) ≤ 2 * 10 ^ 7 * N + 2 * 10 ^ 7 := tmExpParams_cost (x, B)
  have hPar : tmExpParams.timeOf (x, B) ≤ 4 * 10 ^ 14 * N ^ 3 + 4 * 10 ^ 14 ∧
      tmExpParams.spaceOf (x, B) ≤ 2 * 10 ^ 7 * N + 2 * 10 ^ 7 :=
    ⟨le_trans hPar0.1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hNcu) _), hPar0.2⟩
  have hB' := comp_ts_big (c₂ := 5000) (s₂ := 2000) (cT := 9 * 10 ^ 14) (cS := 21 * 10 ^ 6)
    tmExpParams tmP4_3 (x, B) hPar hp4B' hLB'.1 hLB'.2.1 (by norm_num) (by norm_num)
  have hS := comp_ts_big (c₂ := 5000) (s₂ := 2000) (cT := 9 * 10 ^ 14) (cS := 21 * 10 ^ 6)
    tmExpParams tmP4_1 (x, B) hPar hp4S hLS.1 hLS.2.1 (by norm_num) (by norm_num)
  have hU0 : tmExpU0.timeOf (x, B) ≤ 3 * 10 ^ 23 * N ^ 3 + 3 * 10 ^ 23 ∧
      tmExpU0.spaceOf (x, B) ≤ 2 * 10 ^ 10 * N + 2 * 10 ^ 10 := tmExpU0_cost (x, B)
  have hP1 := pair_ts_big (cT := 7 * 10 ^ 23) (cS := 21 * 10 ^ 9)
    tmExpU0 _ (x, B) hU0 hS hLP1.2.2.1 hLP1.2.2.2 (by norm_num) (by norm_num)
  exact pair_ts_big (cT := 2 * 10 ^ 24) (cS := 3 * 10 ^ 10)
    _ _ (x, B) hB' hP1 hLL1 hLL2 (by norm_num) (by norm_num)

attribute [irreducible] tmExpSqIn

private noncomputable def tmExpUs :
    TM2Spec (pairBitEnc intBitEnc natEnc) intBitEnc (fun p : ℤ × ℕ => eUs p.1 p.2) :=
  let m := TM2Spec.comp tmExpSqIn tmExpSqLoop
  m.weaken (fun p => by dsimp only; rw [eUs_eq]) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmExpUs_cost (p : ℤ × ℕ) :
    let N := p.2 + expM p.1 p.2 + (natEnc p.1.natAbs).length + 1
    tmExpUs.timeOf p ≤ 5 * 10 ^ 24 * N ^ 3 + 5 * 10 ^ 24 ∧
    tmExpUs.spaceOf p ≤ 4 * 10 ^ 10 * N + 4 * 10 ^ 10 := by
  rcases p with ⟨x, B⟩
  set N := B + expM x B + (natEnc x.natAbs).length + 1
  have hN1 : 1 ≤ N := by omega
  have hNsq : N ≤ N ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left N hN1
  have hNcu : N ^ 2 ≤ N ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right (N ^ 2) hN1
  have hN_cu : N ≤ N ^ 3 := le_trans hNsq hNcu
  have hpb := eParams_bounds x B
  have hpl := eParams_lens x B
  have hBL : (natEnc B).length ≤ N := le_trans (natEnc_length_le_self _) (by omega)
  have hu0L : (natEnc (eU0 x B).natAbs).length ≤ 78 * N + 1 := eU0_len_le x B
  have husL : (natEnc (eUs x B).natAbs).length ≤ 78 * N + 1 := eUs_len_le x B
  have hW : 4 * eB' x B + (natEnc (eU0 x B).natAbs).length + eS x B + 8 ≤ 250 * N := by omega
  have hs1 : eS x B + 1 ≤ 3 * N := by omega
  have hLL1 : 4 * (pairBitEnc intBitEnc natEnc (x, B)).length +
      4 * (expSqEnc (eB' x B, (eU0 x B, eS x B))).length +
      4 * (intBitEnc (eUs x B)).length + 18 ≤ 2000 * N ^ 3 + 2000 := by
    have h0 : 4 * (pairBitEnc intBitEnc natEnc (x, B)).length +
        4 * (expSqEnc (eB' x B, (eU0 x B, eS x B))).length +
        4 * (intBitEnc (eUs x B)).length + 18 ≤ 2000 * N + 2000 := by
      simp only [expSqEnc, pairBitEnc_length, intBitEnc_length]; omega
    exact le_trans h0 (Nat.add_le_add_right (Nat.mul_le_mul_left 2000 hN_cu) _)
  have hLL2 : 2 * (pairBitEnc intBitEnc natEnc (x, B)).length +
      (expSqEnc (eB' x B, (eU0 x B, eS x B))).length +
      2 * (intBitEnc (eUs x B)).length + 1 ≤ 1000 * N + 1000 := by
    simp only [expSqEnc, pairBitEnc_length, intBitEnc_length]; omega
  dsimp only [tmExpUs, TM2Spec.weaken]
  have hIn : tmExpSqIn.timeOf (x, B) ≤ 2 * 10 ^ 24 * N ^ 3 + 2 * 10 ^ 24 ∧
      tmExpSqIn.spaceOf (x, B) ≤ 3 * 10 ^ 10 * N + 3 * 10 ^ 10 := tmExpSqIn_cost (x, B)
  have hSq0 := tmExpSqLoop_cost (eB' x B, (eU0 x B, eS x B)) (exp_sq_cap x B) hW
  have hSq : tmExpSqLoop.timeOf (eB' x B, (eU0 x B, eS x B)) ≤ 10 ^ 18 * N ^ 3 + 10 ^ 18 ∧
      tmExpSqLoop.spaceOf (eB' x B, (eU0 x B, eS x B)) ≤ 3 * 10 ^ 8 * N + 3 * 10 ^ 8 := by
    constructor
    · refine le_trans hSq0.1 ?_
      have hSW2 : (eS x B + 1) * (250 * N) ^ 2 ≤ 2 * 10 ^ 5 * N ^ 3 := by
        have h1 : (3 * N) * (250 * N) ^ 2 = (3 * 250 ^ 2) * N ^ 3 := (fun n : ℕ => by ring) N
        exact le_trans (Nat.mul_le_mul_right _ hs1) (by rw [h1]; exact Nat.mul_le_mul_right _ (by norm_num))
      have h1 : 3 * 10 ^ 11 * ((eS x B + 1) * (250 * N) ^ 2) ≤ 6 * 10 ^ 16 * N ^ 3 := by
        refine le_trans (Nat.mul_le_mul_left _ hSW2) ?_
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right (N ^ 3) (by norm_num)
      have h2 : 3 * 10 ^ 11 * (eS x B + 1) ≤ 9 * 10 ^ 11 * N ^ 3 := by
        refine le_trans (Nat.mul_le_mul_left _ (le_trans hs1 (Nat.mul_le_mul_left 3 hN_cu))) ?_
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right (N ^ 3) (by norm_num)
      have h3 : 10 ^ 5 * (250 * N) ≤ 250 * 10 ^ 5 * N ^ 3 := by
        refine le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 250 hN_cu)) ?_
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right (N ^ 3) (by norm_num)
      have hsum : 6 * 10 ^ 16 * N ^ 3 + 9 * 10 ^ 11 * N ^ 3 + 250 * 10 ^ 5 * N ^ 3 + 10 ^ 5 ≤
          10 ^ 18 * N ^ 3 + 10 ^ 18 := by
        have h12 : 6 * 10 ^ 16 * N ^ 3 + 9 * 10 ^ 11 * N ^ 3 + 250 * 10 ^ 5 * N ^ 3 =
            (6 * 10 ^ 16 + 9 * 10 ^ 11 + 250 * 10 ^ 5) * N ^ 3 :=
          (fun a b c d => by ring) (6 * 10 ^ 16) (9 * 10 ^ 11) (250 * 10 ^ 5) (N ^ 3)
        rw [h12]; exact Nat.add_le_add (Nat.mul_le_mul_right _ (by norm_num)) (by norm_num)
      exact le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add h1 h2) h3) _) hsum
    · refine le_trans hSq0.2 ?_
      have h1 : 10 ^ 6 * (250 * N) = 250 * 10 ^ 6 * N := (fun a n => by ring) (10 ^ 6) N
      rw [h1]; exact Nat.add_le_add (Nat.mul_le_mul_right N (by norm_num)) (by norm_num)
  exact comp_ts_big (c₂ := 10 ^ 18) (s₂ := 3 * 10 ^ 8) (cT := 5 * 10 ^ 24) (cS := 4 * 10 ^ 10)
    tmExpSqIn tmExpSqLoop (x, B) hIn hSq
    (by dsimp only; rw [← eUs_eq]; exact hLL1)
    (by dsimp only; rw [← eUs_eq]; exact hLL2) (by norm_num) (by norm_num)

attribute [irreducible] tmExpUs

/-! ## Section 3: Final `tmExpFixed` & Polynomial Cost Theorem -/

/-- `FinTM2` machine computing `expFixed x B` (certified to error `≤ 2^(-B)` by `expFixed_spec`). -/
noncomputable def tmExpFixed :
    TM2Spec (pairBitEnc intBitEnc natEnc) intBitEnc (fun p : ℤ × ℕ => expFixed p.1 p.2) :=
  let mG := TM2Spec.comp tmExpParams tmP4_2
  let m := TM2Spec.comp (TM2Spec.pair tmExpUs mG) tmRoundHalfUp
  m.weaken (fun p => by
    unfold expFixed
    dsimp only
    rw [eUs_eq, eU0_eq, eY_eq, eS_spec, eG_spec, eB'_spec, eK_spec])
    m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

theorem tmExpFixed_cost (p : ℤ × ℕ) :
    let N := p.2 + expM p.1 p.2 + (natEnc p.1.natAbs).length + 1
    tmExpFixed.timeOf p ≤ 3 * 10 ^ 25 * N ^ 3 + 3 * 10 ^ 25 ∧
    tmExpFixed.spaceOf p ≤ 6 * 10 ^ 10 * N + 6 * 10 ^ 10 := by
  rcases p with ⟨x, B⟩
  set N := B + expM x B + (natEnc x.natAbs).length + 1
  have hN1 : 1 ≤ N := by omega
  have hNsq : N ≤ N ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left N hN1
  have hNcu : N ^ 2 ≤ N ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right (N ^ 2) hN1
  have hN_cu : N ≤ N ^ 3 := le_trans hNsq hNcu
  have hpb := eParams_bounds x B
  have hpl := eParams_lens x B
  have hBL : (natEnc B).length ≤ N := le_trans (natEnc_length_le_self _) (by omega)
  have husL : (natEnc (eUs x B).natAbs).length ≤ 78 * N + 1 := eUs_len_le x B
  have hOutL : (natEnc (roundHalfUp (eUs x B) (eG x B)).natAbs).length ≤ 80 * N + 4 := by
    have h1 := roundHalfUp_natAbs_le (eUs x B) (eG x B)
    have h2 := natEnc_length_mono h1
    have h3 := natEnc_length_succ_le (eUs x B).natAbs
    omega
  have hRArg : (natEnc (eUs x B).natAbs).length + eG x B + 1 ≤ 120 * N := by omega
  have hLG := lin_le_2000 hN_cu
    (a := (pairBitEnc intBitEnc natEnc (x, B)).length)
    (b := (nat4Enc ((eS x B, eG x B), (eB' x B, eK x B))).length)
    (c := (natEnc (eG x B)).length)
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
    (le_trans hpl.2.2.2.2 (by omega)) (by omega)
  have hLP := lin_le_2000 hN_cu
    (a := (pairBitEnc intBitEnc natEnc (x, B)).length)
    (b := (intBitEnc (eUs x B)).length)
    (c := (natEnc (eG x B)).length)
    (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
    (by rw [intBitEnc_length]; omega) (by omega)
  have hLL1 : 4 * (pairBitEnc intBitEnc natEnc (x, B)).length +
      4 * (pairBitEnc intBitEnc natEnc (eUs x B, eG x B)).length +
      4 * (intBitEnc (roundHalfUp (eUs x B) (eG x B))).length + 18 ≤ 2000 * N ^ 3 + 2000 := by
    have h0 : 4 * (pairBitEnc intBitEnc natEnc (x, B)).length +
        4 * (pairBitEnc intBitEnc natEnc (eUs x B, eG x B)).length +
        4 * (intBitEnc (roundHalfUp (eUs x B) (eG x B))).length + 18 ≤ 2000 * N + 2000 := by
      simp only [pairBitEnc_length, intBitEnc_length]; omega
    exact le_trans h0 (Nat.add_le_add_right (Nat.mul_le_mul_left 2000 hN_cu) _)
  have hLL2 : 2 * (pairBitEnc intBitEnc natEnc (x, B)).length +
      (pairBitEnc intBitEnc natEnc (eUs x B, eG x B)).length +
      2 * (intBitEnc (roundHalfUp (eUs x B) (eG x B))).length + 1 ≤ 1000 * N + 1000 := by
    simp only [pairBitEnc_length, intBitEnc_length]; omega
  have hp4 := tmP4_cost ((eS x B, eG x B), (eB' x B, eK x B)); dsimp only at hp4
  have hp4G : tmP4_2.timeOf ((eS x B, eG x B), (eB' x B, eK x B)) ≤ 5000 * N ^ 3 + 5000 ∧
      tmP4_2.spaceOf ((eS x B, eG x B), (eB' x B, eK x B)) ≤ 2000 * N + 2000 :=
    ⟨le_trans hp4.2.1.1 (le_trans (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hN_cu) _)),
     le_trans hp4.2.1.2 (by omega)⟩
  dsimp only [tmExpFixed, TM2Spec.weaken]
  have hUs : tmExpUs.timeOf (x, B) ≤ 5 * 10 ^ 24 * N ^ 3 + 5 * 10 ^ 24 ∧
      tmExpUs.spaceOf (x, B) ≤ 4 * 10 ^ 10 * N + 4 * 10 ^ 10 := tmExpUs_cost (x, B)
  have hPar0 : tmExpParams.timeOf (x, B) ≤ 4 * 10 ^ 14 * N ^ 2 + 4 * 10 ^ 14 ∧
      tmExpParams.spaceOf (x, B) ≤ 2 * 10 ^ 7 * N + 2 * 10 ^ 7 := tmExpParams_cost (x, B)
  have hPar : tmExpParams.timeOf (x, B) ≤ 4 * 10 ^ 14 * N ^ 3 + 4 * 10 ^ 14 ∧
      tmExpParams.spaceOf (x, B) ≤ 2 * 10 ^ 7 * N + 2 * 10 ^ 7 :=
    ⟨le_trans hPar0.1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hNcu) _), hPar0.2⟩
  have hG := comp_ts_big (c₂ := 5000) (s₂ := 2000) (cT := 9 * 10 ^ 14) (cS := 21 * 10 ^ 6)
    tmExpParams tmP4_2 (x, B) hPar hp4G hLG.1 hLG.2.1 (by norm_num) (by norm_num)
  have hP := pair_ts_big (cT := 11 * 10 ^ 24) (cS := 45 * 10 ^ 9)
    tmExpUs _ (x, B) hUs hG hLP.2.2.1 hLP.2.2.2 (by norm_num) (by norm_num)
  have hR0 := tmRoundHalfUp_cost (eUs x B, eG x B); dsimp only at hR0
  have hR : tmRoundHalfUp.timeOf (eUs x B, eG x B) ≤ 2 * 10 ^ 12 * N ^ 3 + 2 * 10 ^ 12 ∧
      tmRoundHalfUp.spaceOf (eUs x B, eG x B) ≤ 2 * 10 ^ 6 * N + 2 * 10 ^ 6 :=
    ⟨le_trans hR0.1 (scale_sq_to_cube_le hN1 hRArg (by norm_num) (by norm_num)),
     le_trans hR0.2 (scale_lin_le hRArg (by norm_num) (by norm_num))⟩
  exact comp_ts_big (c₂ := 2 * 10 ^ 12) (s₂ := 2 * 10 ^ 6) (cT := 3 * 10 ^ 25) (cS := 6 * 10 ^ 10)
    _ tmRoundHalfUp (x, B) hP hR hLL1 hLL2 (by norm_num) (by norm_num)

attribute [irreducible] tmExpFixed

end PrimeDirichletTM2.TM2.ArithSubroutines.Transcendentals
