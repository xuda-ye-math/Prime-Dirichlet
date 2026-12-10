import PrimeDirichletTM2.ArithSubroutines.CombinatorCosts

/-!
# Capped Natural Powers and Integer Floor Roots (`CappedPowAndRoot`)

Irreducible `Turing.FinTM2` (`TM2Spec`) arithmetic subroutines over `PrimeDirichletTM2.TM2.ArithSubroutines`:

1. `tmNatPowCapped : TM2Spec nat3Enc natEnc (fun x => min (x.1 ^ x.2.1) (x.2.2 + 1))`
   in `O((|e| + 1) * (|a| + |e| + |cap| + 1)^2)` time and `O(|a| + |e| + |cap| + 1)` space.
2. `intRoot (n j : ℕ) : ℕ` and `tmIntRoot : TM2Spec nat2Enc natEnc (fun p => intRoot p.1 p.2)`
   computing `⌊n^(1/j)⌋` for `j ≥ 1` via binary search in `O((|n| + 1)^4 + |j|)` time and
   `O(|n| + |j| + 1)` space.
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines

namespace PrimeDirichletTM2.TM2.ArithSubroutines
private lemma le_pow_two {n : ℕ} (h : 1 ≤ n) : n ≤ n ^ 2 := by
  rw [sq]; exact Nat.le_mul_of_pos_left n h
private lemma le_pow_three {n : ℕ} (h : 1 ≤ n) : n ≤ n ^ 3 :=
  le_trans (le_pow_two h) (by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ h)
private lemma le_pow_four {n : ℕ} (h : 1 ≤ n) : n ≤ n ^ 4 :=
  le_trans (le_pow_three h) (by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ h)
private lemma two_mul_add_bound {a b c d e f X : ℕ}
    (h1 : a ≤ c * X + d) (h2 : b ≤ e * X + f) {g h : ℕ}
    (hcg : 2 * c + e ≤ g) (hdh : 2 * d + f ≤ h) :
    2 * a + b ≤ g * X + h := by
  calc 2 * a + b ≤ 2 * (c * X + d) + (e * X + f) := Nat.add_le_add (Nat.mul_le_mul_left 2 h1) h2
    _ = (2 * c + e) * X + (2 * d + f) := by ring
    _ ≤ g * X + h := Nat.add_le_add (Nat.mul_le_mul_right X hcg) hdh
private lemma small_le_two_term {x c d X Y : ℕ} (hx : x ≤ 10 * X + 10 * Y + 10)
    (hc : 10 ≤ c) (hd : 10 ≤ d) : x ≤ c * X + d * Y + c :=
  le_trans hx (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right X hc) (Nat.mul_le_mul_right Y hd)) hc)
private lemma two_mul_add_bound_two {a b c d e f X Y : ℕ}
    (h1 : a ≤ c * X + d * Y + c) (h2 : b ≤ e * X + f * Y + e) {g h : ℕ}
    (hcg : 2 * c + e ≤ g) (hdh : 2 * d + f ≤ h) :
    2 * a + b ≤ g * X + h * Y + g := by
  calc 2 * a + b ≤ 2 * (c * X + d * Y + c) + (e * X + f * Y + e) := Nat.add_le_add (Nat.mul_le_mul_left 2 h1) h2
    _ = (2 * c + e) * X + (2 * d + f) * Y + (2 * c + e) := by ring
    _ ≤ g * X + h * Y + g := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right X hcg) (Nat.mul_le_mul_right Y hdh)) hcg

/-! ## Section 1: Capped Natural Multiplication & Power (`tmNatPowCapped`) -/
private noncomputable def tmNatMinRaw :
    TM2Spec nat2Enc natEnc (fun p => if decide (p.1 ≤ p.2) then p.1 else p.2) :=
  TM2Spec.cond tmNatLe (TM2Spec.fst natEnc natEnc) (TM2Spec.snd natEnc natEnc)
private lemma tmNatMinRaw_cost (p : ℕ × ℕ) :
    let L := (natEnc p.1).length + (natEnc p.2).length + 1
    tmNatMinRaw.timeOf p ≤ 80 * L + 160 ∧ tmNatMinRaw.spaceOf p ≤ 30 * L + 50 := by
  intro L
  dsimp only [tmNatMinRaw]
  have h := cond_ts tmNatLe (TM2Spec.fst natEnc natEnc) (TM2Spec.snd natEnc natEnc) p
    ⟨tmNatLe_timeOf_le p, tmNatLe_spaceOf_le p⟩
    (tB := 4 * (natEnc p.1).length + 4 * (natEnc p.2).length + 10)
    (sB := 4 * (natEnc p.1).length + 3 * (natEnc p.2).length + 3)
    ⟨by split_ifs <;> simp only [tm2Spec_fst_timeOf, tm2Spec_snd_timeOf] <;> omega,
     by split_ifs <;> simp only [tm2Spec_fst_spaceOf, tm2Spec_snd_spaceOf] <;> omega⟩
  simp only [nat2Enc_len] at h
  exact ⟨le_trans h.1 (by split_ifs <;> (dsimp only [L]; omega)),
         le_trans h.2 (by split_ifs <;> (dsimp only [L]; omega))⟩
attribute [irreducible] tmNatMinRaw
private noncomputable def tmNatMin : TM2Spec nat2Enc natEnc (fun p => min p.1 p.2) :=
  tmNatMinRaw.weaken
    (fun p => show (if decide (p.1 ≤ p.2) = true then p.1 else p.2) = min p.1 p.2 by
      by_cases h : p.1 ≤ p.2 <;> simp [h, Nat.le_of_not_le])
    tmNatMinRaw.timeOf tmNatMinRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)
private lemma tmNatMin_cost (p : ℕ × ℕ) :
    let L := (natEnc p.1).length + (natEnc p.2).length + 1
    tmNatMin.timeOf p ≤ 80 * L + 160 ∧ tmNatMin.spaceOf p ≤ 30 * L + 50 := by
  dsimp only [tmNatMin]; rw [tm2Spec_weaken_timeOf, tm2Spec_weaken_spaceOf]; exact tmNatMinRaw_cost p
attribute [irreducible] tmNatMin
private noncomputable def tmCapMul :
    TM2Spec nat3Enc natEnc (fun x => min (x.1 * x.2.1) (x.2.2 + 1)) :=
  TM2Spec.comp
    (TM2Spec.pair
      (TM2Spec.comp (TM2Spec.pair tmP3_1 tmP3_2) tmSchoolMul)
      (TM2Spec.comp tmP3_3 (tmAddConst 1)))
    tmNatMin
private lemma tmCapMul_cost (x : ℕ × (ℕ × ℕ)) :
    let L := (natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
    tmCapMul.timeOf x ≤ 2 * 10 ^ 7 * L ^ 2 + 2 * 10 ^ 7 ∧
    tmCapMul.spaceOf x ≤ 30000 * L + 30000 := by
  intro L
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hLsq : L ≤ L ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left L hL1
  have hp := tmP3_cost x
  have hmL : (natEnc (x.1 * x.2.1)).length ≤ L := by have := natEnc_length_mul_le x.1 x.2.1; dsimp only [L]; omega
  have hcL : (natEnc (x.2.2 + 1)).length ≤ L := by have := natEnc_length_succ_le x.2.2; dsimp only [L]; omega
  have houtL : (natEnc (min (x.1 * x.2.1) (x.2.2 + 1))).length ≤ L :=
    le_trans (natEnc_length_mono (min_le_right _ _)) hcL
  have h12 := pair_ts tmP3_1 tmP3_2 x hp.1 hp.2.1
  have hMul := comp_ts _ tmSchoolMul x h12 ⟨tmSchoolMul_timeOf_le (x.1, x.2.1), tmSchoolMul_spaceOf_le (x.1, x.2.1)⟩
  have hC1 := comp_ts tmP3_3 (tmAddConst 1) x hp.2.2 (tmAddConst_cost 1 x.2.2)
  simp only [nat3Enc_len, nat2Enc_len] at hMul
  simp only [nat3Enc_len, natEnc_length_one] at hC1
  have hsq : ((natEnc x.1).length + (natEnc x.2.1).length + 1) ^ 2 ≤ L ^ 2 :=
    Nat.pow_le_pow_left (by dsimp only [L]; omega) 2
  have hMul' : (TM2Spec.comp (TM2Spec.pair tmP3_1 tmP3_2) tmSchoolMul).timeOf x ≤
      4100000 * L ^ 2 + 4100000 ∧
    (TM2Spec.comp (TM2Spec.pair tmP3_1 tmP3_2) tmSchoolMul).spaceOf x ≤ 13000 * L + 13000 :=
    ⟨by dsimp only [L] at hmL hLsq hsq hMul ⊢; omega, by dsimp only [L] at hmL hMul ⊢; omega⟩
  have hPair := pair_ts _ _ x hMul' hC1
  have hMin := comp_ts _ tmNatMin x hPair (tmNatMin_cost (x.1 * x.2.1, x.2.2 + 1))
  simp only [nat3Enc_len, nat2Enc_len] at hMin
  dsimp only [tmCapMul]
  exact ⟨by dsimp only [L] at hmL hcL houtL hLsq hMin ⊢; omega,
         by dsimp only [L] at hmL hcL houtL hMin ⊢; omega⟩
attribute [irreducible] tmCapMul

private def powCapStepFn (s : (ℕ × ℕ) × (ℕ × ℕ)) : ((ℕ × ℕ) × (ℕ × ℕ)) ⊕ ℕ :=
  if decide (s.2.1 = 0) then .inr (min s.1.1 (s.2.2 + 1))
  else
    let acc' := if decide (s.2.1 % 2 = 1) then min (s.1.1 * s.1.2) (s.2.2 + 1) else s.1.1
    let base' := min (s.1.2 * s.1.2) (s.2.2 + 1)
    .inl ((acc', base'), (s.2.1 / 2, s.2.2))
private noncomputable def tmPowCapAcc :
    TM2Spec nat4Enc natEnc
      (fun s => if decide (s.2.1 % 2 = 1) then min (s.1.1 * s.1.2) (s.2.2 + 1) else s.1.1) :=
  TM2Spec.cond (TM2Spec.comp tmP4_3 tmNatMod2)
    (TM2Spec.comp (TM2Spec.pair tmP4_1 (TM2Spec.pair tmP4_2 tmP4_4)) tmCapMul) tmP4_1
private lemma tmPowCapAcc_cost (s : (ℕ × ℕ) × (ℕ × ℕ)) :
    let L := (natEnc s.1.1).length + (natEnc s.1.2).length + (natEnc s.2.1).length + (natEnc s.2.2).length + 1
    tmPowCapAcc.timeOf s ≤ 10 ^ 8 * L ^ 2 + 10 ^ 8 ∧ tmPowCapAcc.spaceOf s ≤ 50000 * L + 50000 := by
  intro L
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hLsq : L ≤ L ^ 2 := le_pow_two hL1
  have hp := tmP4_cost s
  have hcL : (natEnc (s.2.2 + 1)).length ≤ L := by have := natEnc_length_succ_le s.2.2; dsimp only [L]; omega
  have hmL : (natEnc (min (s.1.1 * s.1.2) (s.2.2 + 1))).length ≤ L :=
    le_trans (natEnc_length_mono (min_le_right _ _)) hcL
  have hT := comp_ts tmP4_3 tmNatMod2 s hp.2.2.1 ⟨tmNatMod2_timeOf_le s.2.1, tmNatMod2_spaceOf_le s.2.1⟩
  have hP24 := pair_ts tmP4_2 tmP4_4 s hp.2.1 hp.2.2.2
  have hP124 := pair_ts tmP4_1 _ s hp.1 hP24
  have hMul := comp_ts _ tmCapMul s hP124 (tmCapMul_cost (s.1.1, (s.1.2, s.2.2)))
  simp only [nat4Enc_len, nat3Enc_len, nat2Enc_len, boolBitEnc_len] at hT hMul
  have hsq : ((natEnc s.1.1).length + (natEnc s.1.2).length + (natEnc s.2.2).length + 1) ^ 2 ≤ L ^ 2 :=
    Nat.pow_le_pow_left (by dsimp only [L]; omega) 2
  have hc := cond_ts _ _ tmP4_1 s hT (tB := 45 * 10 ^ 6 * L ^ 2 + 45 * 10 ^ 6) (sB := 40000 * L + 40000)
    ⟨by split_ifs
        · exact hMul.1.trans (by dsimp only [L] at hmL hLsq hsq ⊢; omega)
        · exact hp.1.1.trans (by dsimp only [L] at hLsq ⊢; omega),
     by split_ifs
        · exact hMul.2.trans (by dsimp only [L] at hmL ⊢; omega)
        · exact hp.1.2.trans (by dsimp only [L]; omega)⟩
  simp only [nat4Enc_len] at hc
  dsimp only [tmPowCapAcc]
  exact ⟨le_trans hc.1 (by split_ifs <;> (dsimp only [L] at hmL hLsq ⊢; omega)),
         le_trans hc.2 (by split_ifs <;> (dsimp only [L] at hmL ⊢; omega))⟩
attribute [irreducible] tmPowCapAcc
private noncomputable def tmPowCapSq :
    TM2Spec nat4Enc natEnc (fun s => min (s.1.2 * s.1.2) (s.2.2 + 1)) :=
  TM2Spec.comp (TM2Spec.pair tmP4_2 (TM2Spec.pair tmP4_2 tmP4_4)) tmCapMul
private lemma tmPowCapSq_cost (s : (ℕ × ℕ) × (ℕ × ℕ)) :
    let L := (natEnc s.1.1).length + (natEnc s.1.2).length + (natEnc s.2.1).length + (natEnc s.2.2).length + 1
    tmPowCapSq.timeOf s ≤ 2 * 10 ^ 8 * L ^ 2 + 2 * 10 ^ 8 ∧ tmPowCapSq.spaceOf s ≤ 70000 * L + 70000 := by
  intro L
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hLsq : L ≤ L ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left L hL1
  have hp := tmP4_cost s
  have hcL : (natEnc (s.2.2 + 1)).length ≤ L := by have := natEnc_length_succ_le s.2.2; dsimp only [L]; omega
  have hmL : (natEnc (min (s.1.2 * s.1.2) (s.2.2 + 1))).length ≤ L :=
    le_trans (natEnc_length_mono (min_le_right _ _)) hcL
  have hP24 := pair_ts tmP4_2 tmP4_4 s hp.2.1 hp.2.2.2
  have hP224 := pair_ts tmP4_2 _ s hp.2.1 hP24
  have hC := comp_ts _ tmCapMul s hP224 (tmCapMul_cost (s.1.2, (s.1.2, s.2.2)))
  simp only [nat4Enc_len, nat3Enc_len, nat2Enc_len] at hC
  have hsq : ((natEnc s.1.2).length + (natEnc s.1.2).length + (natEnc s.2.2).length + 1) ^ 2 ≤ 4 * L ^ 2 := by
    have h1 := Nat.pow_le_pow_left (show (natEnc s.1.2).length + (natEnc s.1.2).length + (natEnc s.2.2).length + 1 ≤ 2 * L by
      dsimp only [L]; omega) 2
    have h2 : (2 * L) ^ 2 = 4 * L ^ 2 := by ring
    omega
  dsimp only [tmPowCapSq]
  exact ⟨by dsimp only [L] at hmL hLsq hsq hC ⊢; omega, by dsimp only [L] at hmL hC ⊢; omega⟩
attribute [irreducible] tmPowCapSq
private noncomputable def tmPowCapDone :
    TM2Spec nat4Enc (sumBitEnc nat4Enc natEnc) (fun s => .inr (min s.1.1 (s.2.2 + 1))) :=
  TM2Spec.comp
    (TM2Spec.comp (TM2Spec.pair tmP4_1 (TM2Spec.comp tmP4_4 (tmAddConst 1))) tmNatMin)
    (tmInr nat4Enc natEnc)
private lemma tmPowCapDone_cost (s : (ℕ × ℕ) × (ℕ × ℕ)) :
    let L := (natEnc s.1.1).length + (natEnc s.1.2).length + (natEnc s.2.1).length + (natEnc s.2.2).length + 1
    tmPowCapDone.timeOf s ≤ 12000 * L + 24000 ∧ tmPowCapDone.spaceOf s ≤ 1000 * L + 1600 := by
  intro L
  have hp := tmP4_cost s
  have hcL : (natEnc (s.2.2 + 1)).length ≤ L := by have := natEnc_length_succ_le s.2.2; dsimp only [L]; omega
  have hmL : (natEnc (min s.1.1 (s.2.2 + 1))).length ≤ L :=
    le_trans (natEnc_length_mono (min_le_right _ _)) hcL
  have hC1 := comp_ts tmP4_4 (tmAddConst 1) s hp.2.2.2 (tmAddConst_cost 1 s.2.2)
  have hP := pair_ts tmP4_1 _ s hp.1 hC1
  have hM := comp_ts _ tmNatMin s hP (tmNatMin_cost (s.1.1, s.2.2 + 1))
  have hR := comp_ts _ (tmInr nat4Enc natEnc) s hM
    ⟨tmInr_timeOf_le nat4Enc natEnc _, tmInr_spaceOf_le nat4Enc natEnc _⟩
  simp only [nat4Enc_len, nat2Enc_len, natEnc_length_one, sumBitEnc_inr_len] at hR
  dsimp only [tmPowCapDone]
  exact ⟨by dsimp only [L] at hcL hmL hR ⊢; omega, by dsimp only [L] at hcL hmL hR ⊢; omega⟩
attribute [irreducible] tmPowCapDone
private noncomputable def tmPowCapInl :
    TM2Spec nat4Enc (sumBitEnc nat4Enc natEnc)
      (fun s => .inl ((if decide (s.2.1 % 2 = 1) then min (s.1.1 * s.1.2) (s.2.2 + 1) else s.1.1,
        min (s.1.2 * s.1.2) (s.2.2 + 1)), (s.2.1 / 2, s.2.2))) :=
  TM2Spec.comp
    (TM2Spec.pair (TM2Spec.pair tmPowCapAcc tmPowCapSq)
      (TM2Spec.pair (TM2Spec.comp tmP4_3 tmNatShiftR1) tmP4_4))
    (tmInl nat4Enc natEnc)
private lemma tmPowCapInl_cost (s : (ℕ × ℕ) × (ℕ × ℕ)) :
    let L := (natEnc s.1.1).length + (natEnc s.1.2).length + (natEnc s.2.1).length + (natEnc s.2.2).length + 1
    tmPowCapInl.timeOf s ≤ 3 * 10 ^ 9 * L ^ 2 + 3 * 10 ^ 9 ∧ tmPowCapInl.spaceOf s ≤ 130000 * L + 130000 := by
  intro L
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hLsq : L ≤ L ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left L hL1
  have hp := tmP4_cost s
  have hA := tmPowCapAcc_cost s
  have hS := tmPowCapSq_cost s
  have hcL : (natEnc (s.2.2 + 1)).length ≤ L := by have := natEnc_length_succ_le s.2.2; dsimp only [L]; omega
  have hm1L : (natEnc (min (s.1.1 * s.1.2) (s.2.2 + 1))).length ≤ L :=
    le_trans (natEnc_length_mono (min_le_right _ _)) hcL
  have hm2L : (natEnc (min (s.1.2 * s.1.2) (s.2.2 + 1))).length ≤ L :=
    le_trans (natEnc_length_mono (min_le_right _ _)) hcL
  have hrL : (natEnc (s.2.1 / 2)).length ≤ L := le_trans (natEnc_length_div_le s.2.1 2) (by dsimp only [L]; omega)
  have hL12 := pair_ts tmPowCapAcc tmPowCapSq s hA hS
  have hR1 := comp_ts tmP4_3 tmNatShiftR1 s hp.2.2.1 ⟨tmNatShiftR1_timeOf_le s.2.1, tmNatShiftR1_spaceOf_le s.2.1⟩
  have hR := pair_ts _ tmP4_4 s hR1 hp.2.2.2
  have hNx := pair_ts _ _ s hL12 hR
  have hInl := comp_ts _ (tmInl nat4Enc natEnc) s hNx
    ⟨tmInl_timeOf_le nat4Enc natEnc _, tmInl_spaceOf_le nat4Enc natEnc _⟩
  simp only [nat4Enc_len, nat2Enc_len, sumBitEnc_inl_len] at hInl
  dsimp only [tmPowCapInl]
  exact ⟨le_trans hInl.1 (by split_ifs <;> (dsimp only [L] at hm1L hm2L hrL hLsq ⊢; omega)),
         le_trans hInl.2 (by split_ifs <;> (dsimp only [L] at hm1L hm2L hrL ⊢; omega))⟩
attribute [irreducible] tmPowCapInl
private noncomputable def tmPowCapStep :
    TM2Spec nat4Enc (sumBitEnc nat4Enc natEnc) powCapStepFn :=
  TM2Spec.cond (TM2Spec.comp tmP4_3 tmIsZero) tmPowCapDone tmPowCapInl
private lemma tmPowCapStep_cost (s : (ℕ × ℕ) × (ℕ × ℕ)) :
    let L := (natEnc s.1.1).length + (natEnc s.1.2).length + (natEnc s.2.1).length + (natEnc s.2.2).length + 1
    tmPowCapStep.timeOf s ≤ 7 * 10 ^ 9 * L ^ 2 + 7 * 10 ^ 9 ∧ tmPowCapStep.spaceOf s ≤ 160000 * L + 160000 := by
  intro L
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hLsq : L ≤ L ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left L hL1
  have hp := tmP4_cost s
  have hD := tmPowCapDone_cost s
  have hInl := tmPowCapInl_cost s
  have hcL : (natEnc (s.2.2 + 1)).length ≤ L := by have := natEnc_length_succ_le s.2.2; dsimp only [L]; omega
  have hm0L : (natEnc (min s.1.1 (s.2.2 + 1))).length ≤ L := le_trans (natEnc_length_mono (min_le_right _ _)) hcL
  have hm1L : (natEnc (min (s.1.1 * s.1.2) (s.2.2 + 1))).length ≤ L :=
    le_trans (natEnc_length_mono (min_le_right _ _)) hcL
  have hm2L : (natEnc (min (s.1.2 * s.1.2) (s.2.2 + 1))).length ≤ L :=
    le_trans (natEnc_length_mono (min_le_right _ _)) hcL
  have hrL : (natEnc (s.2.1 / 2)).length ≤ L := le_trans (natEnc_length_div_le s.2.1 2) (by dsimp only [L]; omega)
  have hT := comp_ts tmP4_3 tmIsZero s hp.2.2.1 (tmIsZero_cost s.2.1)
  simp only [nat4Enc_len, boolBitEnc_len] at hT
  have hc := cond_ts _ tmPowCapDone tmPowCapInl s hT (tB := 3 * 10 ^ 9 * L ^ 2 + 3 * 10 ^ 9) (sB := 130000 * L + 130000)
    ⟨by split_ifs <;> [exact hD.1.trans (by dsimp only [L] at hLsq ⊢; omega); exact hInl.1],
     by split_ifs <;> [exact hD.2.trans (by dsimp only [L]; omega); exact hInl.2]⟩
  simp only [nat4Enc_len] at hc
  dsimp only [tmPowCapStep]
  exact ⟨le_trans hc.1 (by split_ifs <;> simp only [sumBitEnc_inl_len, sumBitEnc_inr_len, nat4Enc_len] <;>
           (dsimp only [L] at hm0L hm1L hm2L hrL hLsq ⊢; omega)),
         le_trans hc.2 (by split_ifs <;> simp only [sumBitEnc_inl_len, sumBitEnc_inr_len, nat4Enc_len] <;>
           (dsimp only [L] at hm0L hm1L hm2L hrL ⊢; omega))⟩
attribute [irreducible] tmPowCapStep
private lemma min_mul_cap_left (a b c : ℕ) : min (min a c * b) c = min (a * b) c := by
  by_cases ha : a ≤ c
  · rw [min_eq_left ha]
  · rw [min_eq_right (Nat.le_of_not_le ha)]
    by_cases hb : b = 0
    · simp [hb]
    · have h1 : c ≤ c * b := Nat.le_mul_of_pos_right c (Nat.pos_of_ne_zero hb)
      have h2 : c ≤ a * b := le_trans h1 (Nat.mul_le_mul_right b (Nat.le_of_not_le ha))
      rw [min_eq_right h1, min_eq_right h2]
private lemma min_mul_cap_right (a b c : ℕ) : min (a * min b c) c = min (a * b) c := by
  rw [mul_comm, mul_comm a b]; exact min_mul_cap_left b a c
private lemma min_pow_cap (a e c : ℕ) : min ((min a c) ^ e) c = min (a ^ e) c := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, pow_succ, ← min_mul_cap_left _ _ c, ih, min_mul_cap_left, min_mul_cap_right]
private noncomputable def tmPowCapLoop :
    TM2Spec nat4Enc natEnc (fun s => min (s.1.1 * s.1.2 ^ s.2.1) (s.2.2 + 1)) :=
  let W0 : (ℕ × ℕ) × (ℕ × ℕ) → ℕ := fun s =>
    (natEnc s.1.1).length + (natEnc s.1.2).length + (natEnc s.2.1).length + (natEnc s.2.2).length + 2
  tmLoopBounded (fun s => min (s.1.1 * s.1.2 ^ s.2.1) (s.2.2 + 1)) tmPowCapStep
    (fun s => ((natEnc s.2.1).length + 1) * (4 * 10 ^ 11 * W0 s ^ 2 + 4 * 10 ^ 11))
    (fun s => 10 ^ 6 * W0 s + 10 ^ 6)
    (fun s0 => by
      set W := (natEnc s0.1.1).length + (natEnc s0.1.2).length +
        (natEnc s0.2.1).length + (natEnc s0.2.2).length + 2
      have hW1 : 1 ≤ W := by dsimp only [W]; omega
      have hWsq : W ≤ W ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left W hW1
      refine loopTrace_of_measure_le
        (fun s : (ℕ × ℕ) × (ℕ × ℕ) =>
          min (s.1.1 * s.1.2 ^ s.2.1) (s.2.2 + 1) = min (s0.1.1 * s0.1.2 ^ s0.2.1) (s0.2.2 + 1) ∧
          s.2.2 = s0.2.2 ∧
          (natEnc s.1.1).length ≤ W ∧ (natEnc s.1.2).length ≤ W ∧
          (natEnc s.2.1).length ≤ W ∧ (natEnc s.2.2).length ≤ W)
        (fun s => (natEnc s.2.1).length)
        (fun s => min (s.1.1 * s.1.2 ^ s.2.1) (s.2.2 + 1))
        ((natEnc s0.2.1).length + 1) (4 * 10 ^ 11 * W ^ 2 + 4 * 10 ^ 11) (10 ^ 6 * W + 10 ^ 6)
        (fun s hs => by
          rcases hs with ⟨hinv, hcap_eq, hl1, hl2, hl3, hl4⟩
          have hC := tmPowCapStep_cost s
          set Lx := (natEnc s.1.1).length + (natEnc s.1.2).length + (natEnc s.2.1).length + (natEnc s.2.2).length + 1
          have hLx : Lx ≤ 5 * W := by dsimp only [Lx]; omega
          have hLxSq : Lx ^ 2 ≤ 25 * W ^ 2 := by
            have h1 := Nat.pow_le_pow_left hLx 2
            have h2 : (5 * W) ^ 2 = 25 * W ^ 2 := by ring
            omega
          have hcL : (natEnc (s.2.2 + 1)).length ≤ W := by
            have := natEnc_length_succ_le s.2.2; rw [hcap_eq] at *; dsimp only [W]; omega
          have hm0L : (natEnc (min s.1.1 (s.2.2 + 1))).length ≤ W := le_trans (natEnc_length_mono (min_le_right _ _)) hcL
          have hm1L : (natEnc (min (s.1.1 * s.1.2) (s.2.2 + 1))).length ≤ W :=
            le_trans (natEnc_length_mono (min_le_right _ _)) hcL
          have hm2L : (natEnc (min (s.1.2 * s.1.2) (s.2.2 + 1))).length ≤ W :=
            le_trans (natEnc_length_mono (min_le_right _ _)) hcL
          have hrL : (natEnc (s.2.1 / 2)).length ≤ W := le_trans (natEnc_length_div_le s.2.1 2) hl3
          have hCT : tmPowCapStep.timeOf s ≤ 175 * 10 ^ 9 * W ^ 2 + 7 * 10 ^ 9 :=
            le_trans hC.1 (Nat.add_le_add_right
              (le_trans (Nat.mul_le_mul_left _ hLxSq) (by rw [← mul_assoc]; exact le_rfl)) _)
          have hCS : tmPowCapStep.spaceOf s ≤ 800000 * W + 160000 :=
            le_trans hC.2 (Nat.add_le_add_right
              (le_trans (Nat.mul_le_mul_left _ hLx) (by rw [← mul_assoc]; exact le_rfl)) _)
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [powCapStepFn]; split_ifs <;> simp only [nat4Enc_len] <;> omega
          · dsimp only [powCapStepFn]; split_ifs <;> simp only [nat4Enc_len] <;> omega
          dsimp only [powCapStepFn]
          by_cases he0 : s.2.1 = 0
          · simp only [he0, decide_true, ↓reduceIte, pow_zero, mul_one]
          · simp only [decide_eq_false he0, Bool.false_eq_true, ↓reduceIte]
            have hlen : (natEnc (s.2.1 / 2)).length + 1 = (natEnc s.2.1).length := by
              rw [natEnc_cons_div_mod he0, List.length_cons]
            have hnext : min ((if decide (s.2.1 % 2 = 1) = true then min (s.1.1 * s.1.2) (s.2.2 + 1) else s.1.1) *
                min (s.1.2 * s.1.2) (s.2.2 + 1) ^ (s.2.1 / 2)) (s.2.2 + 1) =
                min (s.1.1 * s.1.2 ^ s.2.1) (s.2.2 + 1) := by
              rw [← min_mul_cap_right _ _ (s.2.2 + 1), min_pow_cap, min_mul_cap_right]
              rcases Nat.mod_two_eq_zero_or_one s.2.1 with h0 | h1
              · simp only [h0, zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte]
                congr 1; rw [← sq, ← pow_mul, show 2 * (s.2.1 / 2) = s.2.1 by omega]
              · simp only [h1, decide_true, ↓reduceIte]
                rw [min_mul_cap_left]
                congr 1; rw [← sq, ← pow_mul, mul_assoc, ← pow_succ', show 2 * (s.2.1 / 2) + 1 = s.2.1 by omega]
            refine ⟨⟨hnext.trans hinv, hcap_eq, ?_, hm2L, hrL, hl4⟩, hnext, by omega⟩
            split_ifs <;> [exact hm1L; exact hl1])
        s0 ⟨rfl, rfl, by dsimp only [W]; omega, by dsimp only [W]; omega,
            by dsimp only [W]; omega, by dsimp only [W]; omega⟩ le_rfl)
private lemma tmPowCapLoop_cost (s : (ℕ × ℕ) × (ℕ × ℕ)) :
    let W := (natEnc s.1.1).length + (natEnc s.1.2).length + (natEnc s.2.1).length + (natEnc s.2.2).length + 2
    tmPowCapLoop.timeOf s ≤ ((natEnc s.2.1).length + 1) * (4 * 10 ^ 11 * W ^ 2 + 4 * 10 ^ 11) + 200 * W + 200 ∧
    tmPowCapLoop.spaceOf s ≤ 2 * 10 ^ 6 * W + 2 * 10 ^ 6 := by
  intro W
  have hcL : (natEnc (s.2.2 + 1)).length ≤ W := by have := natEnc_length_succ_le s.2.2; dsimp only [W]; omega
  have houtL : (natEnc (min (s.1.1 * s.1.2 ^ s.2.1) (s.2.2 + 1))).length ≤ W :=
    le_trans (natEnc_length_mono (min_le_right _ _)) hcL
  constructor
  · dsimp only [tmPowCapLoop]; rw [tmLoopBounded_timeOf]; simp only [nat4Enc_len]; dsimp only [W] at houtL ⊢; omega
  · dsimp only [tmPowCapLoop]; rw [tmLoopBounded_spaceOf]; simp only [nat4Enc_len]; dsimp only [W] at houtL ⊢; omega
attribute [irreducible] tmPowCapLoop
private noncomputable def tmNatPowCappedRaw :
    TM2Spec nat3Enc natEnc (fun x => min (1 * x.1 ^ x.2.1) (x.2.2 + 1)) :=
  TM2Spec.comp
    (TM2Spec.pair (TM2Spec.pair (TM2Spec.const nat3Enc natEnc 1) tmP3_1)
      (TM2Spec.pair tmP3_2 tmP3_3))
    tmPowCapLoop

/-- Capped power `(a, (e, cap)) ↦ min (a ^ e) (cap + 1)` on `FinTM2` in
`O((|e| + 1) * (|a| + |e| + |cap| + 1)^2)` time and `O(|a| + |e| + |cap| + 1)` space. -/
noncomputable def tmNatPowCapped :
    TM2Spec nat3Enc natEnc (fun x => min (x.1 ^ x.2.1) (x.2.2 + 1)) :=
  tmNatPowCappedRaw.weaken (fun x => show min (1 * x.1 ^ x.2.1) (x.2.2 + 1) = min (x.1 ^ x.2.1) (x.2.2 + 1) by simp)
    tmNatPowCappedRaw.timeOf tmNatPowCappedRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)
lemma tmNatPowCapped_cost (x : ℕ × (ℕ × ℕ)) :
    let L := (natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
    tmNatPowCapped.timeOf x ≤ 2 * 10 ^ 13 * L ^ 3 + 2 * 10 ^ 13 ∧
    tmNatPowCapped.spaceOf x ≤ 10 ^ 7 * L + 10 ^ 7 := by
  intro L
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hLsq : L ≤ L ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left L hL1
  have hLcube : L ^ 2 ≤ L ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right (L ^ 2) hL1
  have hL3 : L ≤ L ^ 3 := le_trans hLsq hLcube
  have hp := tmP3_cost x
  have hcL : (natEnc (x.2.2 + 1)).length ≤ L := by have := natEnc_length_succ_le x.2.2; dsimp only [L]; omega
  have houtL : (natEnc (min (1 * x.1 ^ x.2.1) (x.2.2 + 1))).length ≤ L :=
    le_trans (natEnc_length_mono (min_le_right _ _)) hcL
  have hL1p := pair_ts (TM2Spec.const nat3Enc natEnc 1) tmP3_1 x ⟨le_rfl, le_rfl⟩ hp.1
  have hR23 := pair_ts tmP3_2 tmP3_3 x hp.2.1 hp.2.2
  have hInit := pair_ts _ _ x hL1p hR23
  have hLoop := tmPowCapLoop_cost ((1, x.1), (x.2.1, x.2.2))
  set W := 1 + (natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 2
  have hW : W ≤ 4 * L := by dsimp only [W, L]; omega
  have hWsq : W ^ 2 ≤ 16 * L ^ 2 := by
    have h1 := Nat.pow_le_pow_left hW 2
    have h2 : (4 * L) ^ 2 = 16 * L ^ 2 := by ring
    omega
  have hmul : ((natEnc x.2.1).length + 1) * (4 * 10 ^ 11 * W ^ 2 + 4 * 10 ^ 11) ≤
      68 * 10 ^ 11 * L ^ 3 := by
    have h1 : ((natEnc x.2.1).length + 1) * (4 * 10 ^ 11 * W ^ 2 + 4 * 10 ^ 11) ≤
        L * (64 * 10 ^ 11 * L ^ 2 + 4 * 10 ^ 11) :=
      Nat.mul_le_mul (by dsimp only [L]; omega)
        (Nat.add_le_add_right (le_trans (Nat.mul_le_mul_left _ hWsq)
          (le_of_eq (by rw [← mul_assoc, mul_right_comm 4, show 4 * 16 = 64 by rfl]))) _)
    have h2 : L * (64 * 10 ^ 11 * L ^ 2 + 4 * 10 ^ 11) = 64 * 10 ^ 11 * L ^ 3 + 4 * 10 ^ 11 * L := by ring
    have h3 : 64 * 10 ^ 11 * L ^ 3 + 4 * 10 ^ 11 * L ^ 3 = 68 * 10 ^ 11 * L ^ 3 := by ring
    exact le_trans h1 (by rw [h2]; exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hL3) _) (le_of_eq h3))
  dsimp only [tmNatPowCapped]; rw [tm2Spec_weaken_timeOf, tm2Spec_weaken_spaceOf]; dsimp only [tmNatPowCappedRaw]
  have hLoopT : tmPowCapLoop.timeOf ((1, x.1), (x.2.1, x.2.2)) ≤ 68 * 10 ^ 11 * L ^ 3 + 800 * L + 200 := by
    have h1 := hLoop.1; simp only [natEnc_length_one] at h1
    have h200 : 200 * W ≤ 800 * L := by omega
    exact le_trans h1 (Nat.add_le_add_right (Nat.add_le_add hmul h200) 200)
  have hLoopS : tmPowCapLoop.spaceOf ((1, x.1), (x.2.1, x.2.2)) ≤ 8 * 10 ^ 6 * L + 2 * 10 ^ 6 := by
    have h2 := hLoop.2; simp only [natEnc_length_one] at h2
    have h2M : 2 * 10 ^ 6 * W ≤ 8 * 10 ^ 6 * L := by omega
    exact le_trans h2 (Nat.add_le_add_right h2M _)
  have hC := comp_ts _ tmPowCapLoop x hInit ⟨hLoopT, hLoopS⟩
  simp only [tm2Spec_const_timeOf, tm2Spec_const_spaceOf, nat3Enc_len, nat4Enc_len, nat2Enc_len,
    natEnc_length_one] at hC
  exact ⟨by dsimp only [L] at houtL hL3 hC ⊢; omega,
         by dsimp only [L] at houtL hC ⊢; omega⟩
attribute [irreducible] tmNatPowCapped

/-! ## Section 2: Integer `j`-th Floor Root (`intRoot`, `tmIntRoot`) -/

/-- Binary search for `⌊n^(1/j)⌋` on `[lo, hi)` maintaining `lo^j ≤ n < hi^j`. -/
def intRootSearch (lo hi n j : ℕ) : ℕ :=
  if _h : lo + 1 < hi then
    let mid := (lo + hi) / 2
    if min (mid ^ j) (n + 1) ≤ n then intRootSearch mid hi n j
    else intRootSearch lo mid n j
  else lo
termination_by hi - lo
decreasing_by all_goals omega

/-- Exact integer `j`-th floor root `⌊n^(1/j)⌋` (returns `0` if `j = 0`). -/
def intRoot (n j : ℕ) : ℕ :=
  if j = 0 ∨ n = 0 then 0
  else if j = 1 then n
  else if (natEnc n).length ≤ j then 1
  else intRootSearch 1 (n + 1) n j
private lemma intRootSearch_spec (n j : ℕ) :
    ∀ d lo hi, hi - lo = d → lo < hi → lo ^ j ≤ n → n < hi ^ j →
      (intRootSearch lo hi n j) ^ j ≤ n ∧ n < (intRootSearch lo hi n j + 1) ^ j := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro lo hi hd hlt hlo hhi
    rw [intRootSearch]
    by_cases hgap : lo + 1 < hi
    · simp only [hgap, ↓reduceDIte]
      set mid := (lo + hi) / 2
      have hlm : lo < mid := by omega
      have hmh : mid < hi := by omega
      by_cases hmid : min (mid ^ j) (n + 1) ≤ n
      · simp only [hmid, ↓reduceIte]
        have hmle : mid ^ j ≤ n := by omega
        exact ih (hi - mid) (by omega) mid hi rfl hmh hmle hhi
      · simp only [hmid, ↓reduceIte]
        have hmlt : n < mid ^ j := by omega
        exact ih (mid - lo) (by omega) lo mid rfl hlm hlo hmlt
    · simp only [hgap, ↓reduceDIte]
      have heq : hi = lo + 1 := by omega
      rw [← heq]; exact ⟨hlo, hhi⟩
theorem intRoot_spec (n j : ℕ) (hj : 1 ≤ j) :
    (intRoot n j) ^ j ≤ n ∧ n < (intRoot n j + 1) ^ j := by
  unfold intRoot
  have hj0 : j ≠ 0 := by omega
  by_cases hn0 : n = 0
  · simp [hn0, Nat.zero_pow (by omega : 0 < j)]
  · simp only [hj0, hn0, or_self, ↓reduceIte]
    by_cases hj1 : j = 1
    · simp [hj1]
    · simp only [hj1, ↓reduceIte]
      by_cases hbig : (natEnc n).length ≤ j
      · simp only [hbig, ↓reduceIte, one_pow]
        refine ⟨by omega, ?_⟩
        exact lt_of_lt_of_le (lt_two_pow_natEnc_length n) (Nat.pow_le_pow_right (by decide) hbig)
      · simp only [hbig, ↓reduceIte]
        refine intRootSearch_spec n j n 1 (n + 1) (by omega) (by omega) (by simp; omega) ?_
        have h1 : n + 1 ≤ (n + 1) ^ j := Nat.le_self_pow hj0 (n + 1)
        omega
theorem intRoot_unique {n j r : ℕ} (hj : 1 ≤ j) (h1 : r ^ j ≤ n) (h2 : n < (r + 1) ^ j) :
    intRoot n j = r := by
  have ⟨hs1, hs2⟩ := intRoot_spec n j hj
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have : (intRoot n j + 1) ^ j ≤ r ^ j := Nat.pow_le_pow_left hlt j
    omega
  · have : (r + 1) ^ j ≤ (intRoot n j) ^ j := Nat.pow_le_pow_left hgt j
    omega
theorem intRoot_le_self (n j : ℕ) : intRoot n j ≤ n := by
  by_cases hj : j = 0
  · simp [intRoot, hj]
  · have h1 := (intRoot_spec n j (by omega)).1
    exact le_trans (Nat.le_self_pow hj (intRoot n j)) h1

private def rootStepFn (s : (ℕ × ℕ) × (ℕ × ℕ)) : ((ℕ × ℕ) × (ℕ × ℕ)) ⊕ ℕ :=
  if decide (s.1.1 + 1 < s.1.2) then
    let mid := (s.1.1 + s.1.2) / 2
    if decide (min (mid ^ s.2.2) (s.2.1 + 1) ≤ s.2.1) then .inl ((mid, s.1.2), (s.2.1, s.2.2))
    else .inl ((s.1.1, mid), (s.2.1, s.2.2))
  else .inr s.1.1
private noncomputable def tmRootMid : TM2Spec nat4Enc natEnc (fun s => (s.1.1 + s.1.2) / 2) :=
  TM2Spec.comp (TM2Spec.comp (TM2Spec.pair tmP4_1 tmP4_2) tmNatAdd) tmNatShiftR1
private lemma tmRootMid_cost (s : (ℕ × ℕ) × (ℕ × ℕ)) :
    let L := (natEnc s.1.1).length + (natEnc s.1.2).length + (natEnc s.2.1).length + (natEnc s.2.2).length + 1
    tmRootMid.timeOf s ≤ 3000 * L + 6000 ∧ tmRootMid.spaceOf s ≤ 400 * L + 700 := by
  intro L
  have hp := tmP4_cost s
  have haL := natEnc_length_add_le s.1.1 s.1.2
  have hmL := natEnc_length_div_le (s.1.1 + s.1.2) 2
  have hP := pair_ts tmP4_1 tmP4_2 s hp.1 hp.2.1
  have hA := comp_ts _ tmNatAdd s hP ⟨tmNatAdd_timeOf_le (s.1.1, s.1.2), tmNatAdd_spaceOf_le (s.1.1, s.1.2)⟩
  have hR := comp_ts _ tmNatShiftR1 s hA ⟨tmNatShiftR1_timeOf_le _, tmNatShiftR1_spaceOf_le _⟩
  simp only [nat4Enc_len, nat2Enc_len] at hR
  dsimp only [tmRootMid]
  exact ⟨by dsimp only [L] at *; omega, by dsimp only [L] at *; omega⟩
attribute [irreducible] tmRootMid
private noncomputable def tmRootCmp :
    TM2Spec nat4Enc boolBitEnc (fun s => decide (min (((s.1.1 + s.1.2) / 2) ^ s.2.2) (s.2.1 + 1) ≤ s.2.1)) :=
  TM2Spec.comp
    (TM2Spec.pair
      (TM2Spec.comp (TM2Spec.pair tmRootMid (TM2Spec.pair tmP4_4 tmP4_3)) tmNatPowCapped)
      tmP4_3)
    tmNatLe
private lemma tmRootCmp_cost (s : (ℕ × ℕ) × (ℕ × ℕ)) :
    let L := (natEnc s.1.1).length + (natEnc s.1.2).length + (natEnc s.2.1).length + (natEnc s.2.2).length + 1
    tmRootCmp.timeOf s ≤ 2 * 10 ^ 15 * L ^ 3 + 2 * 10 ^ 15 ∧ tmRootCmp.spaceOf s ≤ 3 * 10 ^ 7 * L + 3 * 10 ^ 7 := by
  intro L
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hLsq : L ≤ L ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left L hL1
  have hLcube : L ^ 2 ≤ L ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right (L ^ 2) hL1
  have hL3 : L ≤ L ^ 3 := le_trans hLsq hLcube
  have hp := tmP4_cost s
  have hM := tmRootMid_cost s
  have hmL : (natEnc ((s.1.1 + s.1.2) / 2)).length ≤ L := by
    have := natEnc_length_div_le (s.1.1 + s.1.2) 2
    have := natEnc_length_add_le s.1.1 s.1.2; dsimp only [L]; omega
  have hcL : (natEnc (s.2.1 + 1)).length ≤ L := by have := natEnc_length_succ_le s.2.1; dsimp only [L]; omega
  have hpowL : (natEnc (min (((s.1.1 + s.1.2) / 2) ^ s.2.2) (s.2.1 + 1))).length ≤ L :=
    le_trans (natEnc_length_mono (min_le_right _ _)) hcL
  have hP43 := pair_ts tmP4_4 tmP4_3 s hp.2.2.2 hp.2.2.1
  have hP3 := pair_ts tmRootMid _ s hM hP43
  have hPow := comp_ts _ tmNatPowCapped s hP3 (tmNatPowCapped_cost ((s.1.1 + s.1.2) / 2, (s.2.2, s.2.1)))
  have hP2 := pair_ts _ tmP4_3 s hPow hp.2.2.1
  have hLe := comp_ts _ tmNatLe s hP2 ⟨tmNatLe_timeOf_le _, tmNatLe_spaceOf_le _⟩
  simp only [nat4Enc_len, nat3Enc_len, nat2Enc_len, boolBitEnc_len] at hLe
  have hcube : ((natEnc ((s.1.1 + s.1.2) / 2)).length + (natEnc s.2.2).length + (natEnc s.2.1).length + 1) ^ 3 ≤
      8 * L ^ 3 := by
    have h1 := Nat.pow_le_pow_left
      (show (natEnc ((s.1.1 + s.1.2) / 2)).length + (natEnc s.2.2).length + (natEnc s.2.1).length + 1 ≤ 2 * L by
        dsimp only [L] at hmL ⊢; omega) 3
    have h2 : (2 * L) ^ 3 = 8 * L ^ 3 := by ring
    omega
  dsimp only [tmRootCmp]
  exact ⟨by dsimp only [L] at hmL hpowL hL3 hcube hLe ⊢; omega,
         by dsimp only [L] at hmL hpowL hLe ⊢; omega⟩
attribute [irreducible] tmRootCmp
private noncomputable def tmRootBranch :
    TM2Spec nat4Enc (sumBitEnc nat4Enc natEnc)
      (fun s => if decide (min (((s.1.1 + s.1.2) / 2) ^ s.2.2) (s.2.1 + 1) ≤ s.2.1)
        then .inl (((s.1.1 + s.1.2) / 2, s.1.2), (s.2.1, s.2.2))
        else .inl ((s.1.1, (s.1.1 + s.1.2) / 2), (s.2.1, s.2.2))) :=
  TM2Spec.cond tmRootCmp
    (TM2Spec.comp (TM2Spec.pair (TM2Spec.pair tmRootMid tmP4_2) (TM2Spec.pair tmP4_3 tmP4_4)) (tmInl nat4Enc natEnc))
    (TM2Spec.comp (TM2Spec.pair (TM2Spec.pair tmP4_1 tmRootMid) (TM2Spec.pair tmP4_3 tmP4_4)) (tmInl nat4Enc natEnc))
private lemma tmRootBranch_cost (s : (ℕ × ℕ) × (ℕ × ℕ)) :
    let L := (natEnc s.1.1).length + (natEnc s.1.2).length + (natEnc s.2.1).length + (natEnc s.2.2).length + 1
    tmRootBranch.timeOf s ≤ 5 * 10 ^ 15 * L ^ 3 + 5 * 10 ^ 15 ∧
    tmRootBranch.spaceOf s ≤ 4 * 10 ^ 7 * L + 4 * 10 ^ 7 := by
  intro L
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hL3 : L ≤ L ^ 3 := le_pow_three hL1
  have hp := tmP4_cost s
  have hM := tmRootMid_cost s
  have hC := tmRootCmp_cost s
  have hmL : (natEnc ((s.1.1 + s.1.2) / 2)).length ≤ L := by
    have := natEnc_length_div_le (s.1.1 + s.1.2) 2
    have := natEnc_length_add_le s.1.1 s.1.2; dsimp only [L]; omega
  let mB1 := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair tmRootMid tmP4_2) (TM2Spec.pair tmP4_3 tmP4_4)) (tmInl nat4Enc natEnc)
  let mB2 := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair tmP4_1 tmRootMid) (TM2Spec.pair tmP4_3 tmP4_4)) (tmInl nat4Enc natEnc)
  have hR := pair_ts tmP4_3 tmP4_4 s hp.2.2.1 hp.2.2.2
  have hB1 := comp_ts (TM2Spec.pair (TM2Spec.pair tmRootMid tmP4_2) (TM2Spec.pair tmP4_3 tmP4_4))
    (tmInl nat4Enc natEnc) s (pair_ts _ _ s (pair_ts tmRootMid tmP4_2 s hM hp.2.1) hR)
    ⟨tmInl_timeOf_le nat4Enc natEnc _, tmInl_spaceOf_le nat4Enc natEnc _⟩
  have hB2 := comp_ts (TM2Spec.pair (TM2Spec.pair tmP4_1 tmRootMid) (TM2Spec.pair tmP4_3 tmP4_4))
    (tmInl nat4Enc natEnc) s (pair_ts _ _ s (pair_ts tmP4_1 tmRootMid s hp.1 hM) hR)
    ⟨tmInl_timeOf_le nat4Enc natEnc _, tmInl_spaceOf_le nat4Enc natEnc _⟩
  simp only [nat4Enc_len, nat2Enc_len, sumBitEnc_inl_len] at hB1 hB2
  have hCond := cond_ts tmRootCmp mB1 mB2 s hC (tB := 50000 * L + 100000) (sB := 6000 * L + 10000)
    ⟨by split_ifs <;> (dsimp only [mB1, mB2, L] at hmL hB1 hB2 ⊢; omega),
     by split_ifs <;> (dsimp only [mB1, mB2, L] at hmL hB1 hB2 ⊢; omega)⟩
  simp only [nat4Enc_len] at hCond
  dsimp only [tmRootBranch]
  exact ⟨le_trans hCond.1 (by split_ifs <;> simp only [sumBitEnc_inl_len, nat4Enc_len] <;> (dsimp only [L] at hmL hL3 ⊢; omega)),
         le_trans hCond.2 (by split_ifs <;> simp only [sumBitEnc_inl_len, nat4Enc_len] <;> (dsimp only [L] at hmL ⊢; omega))⟩
attribute [irreducible] tmRootBranch
private noncomputable def tmRootStep :
    TM2Spec nat4Enc (sumBitEnc nat4Enc natEnc) rootStepFn :=
  TM2Spec.cond
    (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp tmP4_1 (tmAddConst 1)) tmP4_2) tmNatLt)
    tmRootBranch (TM2Spec.comp tmP4_1 (tmInr nat4Enc natEnc))
private lemma tmRootStep_cost (s : (ℕ × ℕ) × (ℕ × ℕ)) :
    let L := (natEnc s.1.1).length + (natEnc s.1.2).length + (natEnc s.2.1).length + (natEnc s.2.2).length + 1
    tmRootStep.timeOf s ≤ 11 * 10 ^ 15 * L ^ 3 + 11 * 10 ^ 15 ∧
    tmRootStep.spaceOf s ≤ 5 * 10 ^ 7 * L + 5 * 10 ^ 7 := by
  intro L
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hL3 : L ≤ L ^ 3 := le_pow_three hL1
  have hp := tmP4_cost s
  have hBr := tmRootBranch_cost s
  have hmL : (natEnc ((s.1.1 + s.1.2) / 2)).length ≤ L := by
    have := natEnc_length_div_le (s.1.1 + s.1.2) 2
    have := natEnc_length_add_le s.1.1 s.1.2; dsimp only [L]; omega
  have h1L : (natEnc (s.1.1 + 1)).length ≤ L := by have := natEnc_length_succ_le s.1.1; dsimp only [L]; omega
  have hAdd := comp_ts tmP4_1 (tmAddConst 1) s hp.1 (tmAddConst_cost 1 s.1.1)
  have hT := comp_ts _ tmNatLt s (pair_ts _ tmP4_2 s hAdd hp.2.1) ⟨tmNatLt_timeOf_le _, tmNatLt_spaceOf_le _⟩
  have hD := comp_ts tmP4_1 (tmInr nat4Enc natEnc) s hp.1
    ⟨tmInr_timeOf_le nat4Enc natEnc _, tmInr_spaceOf_le nat4Enc natEnc _⟩
  simp only [nat4Enc_len, nat2Enc_len, natEnc_length_one, boolBitEnc_len, sumBitEnc_inr_len] at hT hD
  have hc := cond_ts _ tmRootBranch _ s hT (tB := 5 * 10 ^ 15 * L ^ 3 + 5 * 10 ^ 15) (sB := 4 * 10 ^ 7 * L + 4 * 10 ^ 7)
    ⟨by split_ifs <;> [exact hBr.1; exact hD.1.trans (by dsimp only [L] at hL3 ⊢; omega)],
     by split_ifs <;> [exact hBr.2; exact hD.2.trans (by dsimp only [L]; omega)]⟩
  simp only [nat4Enc_len] at hc
  dsimp only [tmRootStep]
  exact ⟨le_trans hc.1 (by split_ifs <;> simp only [sumBitEnc_inl_len, sumBitEnc_inr_len, nat4Enc_len] <;>
           (dsimp only [L] at hmL h1L hL3 ⊢; omega)),
         le_trans hc.2 (by split_ifs <;> simp only [sumBitEnc_inl_len, sumBitEnc_inr_len, nat4Enc_len] <;>
           (dsimp only [L] at hmL h1L ⊢; omega))⟩
attribute [irreducible] tmRootStep
private lemma natEnc_length_gap_drop {lo hi : ℕ} (h : lo + 1 < hi) :
    (natEnc (hi - (lo + hi) / 2 - 1)).length < (natEnc (hi - lo - 1)).length ∧
    (natEnc ((lo + hi) / 2 - lo - 1)).length < (natEnc (hi - lo - 1)).length := by
  have hg : hi - lo - 1 ≠ 0 := by omega
  have hdiv : (natEnc ((hi - lo - 1) / 2)).length + 1 = (natEnc (hi - lo - 1)).length := by
    rw [natEnc_cons_div_mod hg, List.length_cons]
  have h1 : hi - (lo + hi) / 2 - 1 ≤ (hi - lo - 1) / 2 := by omega
  have h2 : (lo + hi) / 2 - lo - 1 ≤ (hi - lo - 1) / 2 := by omega
  exact ⟨lt_of_le_of_lt (natEnc_length_mono h1) (by omega),
         lt_of_le_of_lt (natEnc_length_mono h2) (by omega)⟩
private noncomputable def tmRootLoop :
    TM2Spec nat4Enc natEnc (fun s => intRootSearch s.1.1 s.1.2 s.2.1 s.2.2) :=
  let W0 : (ℕ × ℕ) × (ℕ × ℕ) → ℕ := fun s =>
    (natEnc s.1.1).length + (natEnc s.1.2).length + (natEnc s.2.1).length + (natEnc s.2.2).length + 2
  tmLoopBounded (fun s => intRootSearch s.1.1 s.1.2 s.2.1 s.2.2) tmRootStep
    (fun s => ((natEnc (s.1.2 - s.1.1 - 1)).length + 1) * (3 * 10 ^ 18 * W0 s ^ 3 + 3 * 10 ^ 18))
    (fun s => 3 * 10 ^ 8 * W0 s + 3 * 10 ^ 8)
    (fun s0 => by
      set W := (natEnc s0.1.1).length + (natEnc s0.1.2).length +
        (natEnc s0.2.1).length + (natEnc s0.2.2).length + 2
      have hW1 : 1 ≤ W := by dsimp only [W]; omega
      have hW3 : W ≤ W ^ 3 := le_pow_three hW1
      refine loopTrace_of_measure_le
        (fun s : (ℕ × ℕ) × (ℕ × ℕ) =>
          intRootSearch s.1.1 s.1.2 s.2.1 s.2.2 = intRootSearch s0.1.1 s0.1.2 s0.2.1 s0.2.2 ∧
          s.1.2 ≤ s0.1.2 ∧
          (natEnc s.1.1).length ≤ W ∧ (natEnc s.1.2).length ≤ W ∧
          (natEnc s.2.1).length ≤ W ∧ (natEnc s.2.2).length ≤ W)
        (fun s => (natEnc (s.1.2 - s.1.1 - 1)).length)
        (fun s => intRootSearch s.1.1 s.1.2 s.2.1 s.2.2)
        ((natEnc (s0.1.2 - s0.1.1 - 1)).length + 1)
        (3 * 10 ^ 18 * W ^ 3 + 3 * 10 ^ 18) (3 * 10 ^ 8 * W + 3 * 10 ^ 8)
        (fun s hs => by
          rcases hs with ⟨hinv, hhi, hl1, hl2, hl3, hl4⟩
          have hC := tmRootStep_cost s
          set Lx := (natEnc s.1.1).length + (natEnc s.1.2).length + (natEnc s.2.1).length + (natEnc s.2.2).length + 1
          have hLx : Lx ≤ 5 * W := by dsimp only [Lx]; omega
          have hLx3 : Lx ^ 3 ≤ 125 * W ^ 3 := by
            have h1 := Nat.pow_le_pow_left hLx 3
            have h2 : (5 * W) ^ 3 = 125 * W ^ 3 := by ring
            omega
          have hmidL : (natEnc ((s.1.1 + s.1.2) / 2)).length ≤ W := by
            have hlt : (s.1.1 + s.1.2) / 2 ≤ max s.1.1 s.1.2 := by omega
            exact le_trans (natEnc_length_mono hlt) (by
              rcases le_total s.1.1 s.1.2 with h | h
              · rw [max_eq_right h]; exact hl2
              · rw [max_eq_left h]; exact hl1)
          have hCT : tmRootStep.timeOf s ≤ 1375 * 10 ^ 15 * W ^ 3 + 11 * 10 ^ 15 :=
            le_trans hC.1 (Nat.add_le_add_right
              (le_trans (Nat.mul_le_mul_left _ hLx3)
                (le_of_eq (by rw [← mul_assoc, mul_right_comm 11, show 11 * 125 = 1375 by rfl]))) _)
          have hCS : tmRootStep.spaceOf s ≤ 25 * 10 ^ 7 * W + 5 * 10 ^ 7 :=
            le_trans hC.2 (Nat.add_le_add_right
              (le_trans (Nat.mul_le_mul_left _ hLx)
                (le_of_eq (by rw [← mul_assoc, mul_right_comm 5, show 5 * 5 = 25 by rfl]))) _)
          refine ⟨?_, ?_, ?_⟩
          · have hsm : 4 * (nat4Enc s).length +
                4 * (match rootStepFn s with | .inl x' => (nat4Enc x').length | .inr b => (natEnc b).length) + 12 ≤
                200 * W ^ 3 + 200 := by
              dsimp only [rootStepFn]; split_ifs <;> simp only [nat4Enc_len] <;> omega
            have htot := two_mul_add_bound hCT hsm (g := 3 * 10 ^ 18) (h := 3 * 10 ^ 18) (by norm_num) (by norm_num)
            cases hst : rootStepFn s with
            | inl x' =>
              simp only [hst] at htot ⊢
              rw [show 2 * tmRootStep.timeOf s + 4 * (nat4Enc s).length + 4 * (nat4Enc x').length + 12 =
                  2 * tmRootStep.timeOf s + (4 * (nat4Enc s).length + 4 * (nat4Enc x').length + 12) by omega]
              exact htot
            | inr b =>
              simp only [hst] at htot ⊢
              rw [show 2 * tmRootStep.timeOf s + 4 * (nat4Enc s).length + 4 * (natEnc b).length + 12 =
                  2 * tmRootStep.timeOf s + (4 * (nat4Enc s).length + 4 * (natEnc b).length + 12) by omega]
              exact htot
          · have hsm : max (nat4Enc s).length
                (match rootStepFn s with | .inl x' => (nat4Enc x').length | .inr b => (natEnc b).length) ≤
                50 * W + 50 := by
              dsimp only [rootStepFn]; split_ifs <;> simp only [nat4Enc_len] <;> omega
            cases hst : rootStepFn s with
            | inl x' => simp only [hst] at hsm ⊢; exact max_le (le_trans hCS (by omega)) (le_trans hsm (by omega))
            | inr b => simp only [hst] at hsm ⊢; exact max_le (le_trans hCS (by omega)) (le_trans hsm (by omega))
          dsimp only [rootStepFn]
          by_cases hgap : s.1.1 + 1 < s.1.2
          · simp only [hgap, decide_true, ↓reduceIte]
            have hdrop := natEnc_length_gap_drop hgap
            by_cases hcmp : min (((s.1.1 + s.1.2) / 2) ^ s.2.2) (s.2.1 + 1) ≤ s.2.1
            · simp only [hcmp, decide_true, ↓reduceIte]
              have hrec : intRootSearch ((s.1.1 + s.1.2) / 2) s.1.2 s.2.1 s.2.2 =
                  intRootSearch s.1.1 s.1.2 s.2.1 s.2.2 := by
                conv_rhs => rw [intRootSearch]; simp only [hgap, hcmp, ↓reduceDIte, ↓reduceIte]
              exact ⟨⟨hrec.trans hinv, hhi, hmidL, hl2, hl3, hl4⟩, hrec, hdrop.1⟩
            · simp only [decide_eq_false hcmp, Bool.false_eq_true, ↓reduceIte]
              have hrec : intRootSearch s.1.1 ((s.1.1 + s.1.2) / 2) s.2.1 s.2.2 =
                  intRootSearch s.1.1 s.1.2 s.2.1 s.2.2 := by
                conv_rhs => rw [intRootSearch]; simp only [hgap, hcmp, ↓reduceDIte, ↓reduceIte]
              exact ⟨⟨hrec.trans hinv, le_trans (by omega) hhi, hl1, hmidL, hl3, hl4⟩, hrec, hdrop.2⟩
          · simp only [decide_eq_false hgap, Bool.false_eq_true, ↓reduceIte]
            rw [intRootSearch]; simp only [hgap, ↓reduceDIte])
        s0 ⟨rfl, le_rfl, by dsimp only [W]; omega, by dsimp only [W]; omega,
            by dsimp only [W]; omega, by dsimp only [W]; omega⟩ le_rfl)
private lemma intRootSearch_le_hi (n j : ℕ) :
    ∀ d lo hi, hi - lo = d → lo ≤ hi → intRootSearch lo hi n j ≤ hi := by
  intro d; induction d using Nat.strong_induction_on with
  | h d ih =>
    intro lo hi hd hle; rw [intRootSearch]
    by_cases hgap : lo + 1 < hi
    · simp only [hgap, ↓reduceDIte]; split_ifs
      · exact ih (hi - (lo + hi) / 2) (by omega) _ hi rfl (by omega)
      · exact le_trans (ih ((lo + hi) / 2 - lo) (by omega) lo _ rfl (by omega)) (by omega)
    · simp only [hgap, ↓reduceDIte]; omega
private lemma tmRootLoop_init_timeOf (n j : ℕ) (hsmall : j < (natEnc n).length) :
    let L := (natEnc n).length + 1
    tmRootLoop.timeOf ((1, n + 1), (n, j)) ≤ 4 * 10 ^ 20 * L ^ 4 + 4 * 10 ^ 20 := by
  intro L
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hL4 : L ≤ L ^ 4 := le_pow_four hL1
  have hjL : (natEnc j).length ≤ (natEnc n).length := le_trans (natEnc_length_le_self j) (le_of_lt hsmall)
  have hn1L : (natEnc (n + 1)).length ≤ L := by have := natEnc_length_succ_le n; dsimp only [L]; omega
  have hgapL : (natEnc (n + 1 - 1 - 1)).length ≤ (natEnc n).length := natEnc_length_mono (by omega)
  have houtL : (natEnc (intRootSearch 1 (n + 1) n j)).length ≤ L :=
    le_trans (natEnc_length_mono (intRootSearch_le_hi n j n 1 (n + 1) (by omega) (by omega))) hn1L
  set W := 1 + (natEnc (n + 1)).length + (natEnc n).length + (natEnc j).length + 2
  have hW : W ≤ 5 * L := by dsimp only [W, L] at hjL hn1L ⊢; omega
  have hW3 : W ^ 3 ≤ 125 * L ^ 3 := by
    have h1 := Nat.pow_le_pow_left hW 3
    have h2 : (5 * L) ^ 3 = 125 * L ^ 3 := by ring
    omega
  dsimp only [tmRootLoop]; rw [tmLoopBounded_timeOf]; simp only [nat4Enc_len, natEnc_length_one]
  have hmul1 : ((natEnc (n + 1 - 1 - 1)).length + 1) * (3 * 10 ^ 18 * W ^ 3 + 3 * 10 ^ 18) ≤
      L * (375 * 10 ^ 18 * L ^ 3 + 3 * 10 ^ 18) :=
    Nat.mul_le_mul (by dsimp only [L] at hgapL ⊢; omega)
      (Nat.add_le_add_right (le_trans (Nat.mul_le_mul_left _ hW3)
        (le_of_eq (by rw [← mul_assoc, mul_right_comm 3, show 3 * 125 = 375 by rfl]))) _)
  have hmul2 : L * (375 * 10 ^ 18 * L ^ 3 + 3 * 10 ^ 18) = 375 * 10 ^ 18 * L ^ 4 + 3 * 10 ^ 18 * L := by ring
  have hmul3 : 375 * 10 ^ 18 * L ^ 4 + 3 * 10 ^ 18 * L ≤ 378 * 10 ^ 18 * L ^ 4 := by
    have h3 : 375 * 10 ^ 18 * L ^ 4 + 3 * 10 ^ 18 * L ^ 4 = 378 * 10 ^ 18 * L ^ 4 := by ring
    exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hL4) _) (le_of_eq h3)
  have hloop : ((natEnc (n + 1 - 1 - 1)).length + 1) * (3 * 10 ^ 18 * W ^ 3 + 3 * 10 ^ 18) ≤
      378 * 10 ^ 18 * L ^ 4 := le_trans hmul1 (by rw [hmul2]; exact hmul3)
  have hsm : 4 * (4 * 1 + 2 * (natEnc (n + 1)).length + 2 * (natEnc n).length + (natEnc j).length + 8) +
      4 * (natEnc (intRootSearch 1 (n + 1) n j)).length + 14 ≤ 100 * L ^ 4 + 100 := by
    dsimp only [L] at hjL hn1L houtL hL4 ⊢; omega
  have hsum : 4 * (4 * 1 + 2 * (natEnc (n + 1)).length + 2 * (natEnc n).length + (natEnc j).length + 8) +
      ((natEnc (n + 1 - 1 - 1)).length + 1) * (3 * 10 ^ 18 * W ^ 3 + 3 * 10 ^ 18) +
      4 * (natEnc (intRootSearch 1 (n + 1) n j)).length + 14 =
      ((natEnc (n + 1 - 1 - 1)).length + 1) * (3 * 10 ^ 18 * W ^ 3 + 3 * 10 ^ 18) +
      (4 * (4 * 1 + 2 * (natEnc (n + 1)).length + 2 * (natEnc n).length + (natEnc j).length + 8) +
      4 * (natEnc (intRootSearch 1 (n + 1) n j)).length + 14) := by ring
  dsimp only [W] at hloop hsum
  rw [hsum]
  calc _ ≤ 378 * 10 ^ 18 * L ^ 4 + (100 * L ^ 4 + 100) := Nat.add_le_add hloop hsm
    _ = (378 * 10 ^ 18 + 100) * L ^ 4 + 100 := by ring
    _ ≤ 4 * 10 ^ 20 * L ^ 4 + 4 * 10 ^ 20 :=
        Nat.add_le_add (Nat.mul_le_mul_right _ (by norm_num)) (by norm_num)
private lemma tmRootLoop_init_spaceOf (n j : ℕ) (hsmall : j < (natEnc n).length) :
    let L := (natEnc n).length + 1
    tmRootLoop.spaceOf ((1, n + 1), (n, j)) ≤ 3 * 10 ^ 9 * L + 3 * 10 ^ 9 := by
  intro L
  have hjL : (natEnc j).length ≤ (natEnc n).length := le_trans (natEnc_length_le_self j) (le_of_lt hsmall)
  have hn1L : (natEnc (n + 1)).length ≤ L := by have := natEnc_length_succ_le n; dsimp only [L]; omega
  have houtL : (natEnc (intRootSearch 1 (n + 1) n j)).length ≤ L :=
    le_trans (natEnc_length_mono (intRootSearch_le_hi n j n 1 (n + 1) (by omega) (by omega))) hn1L
  dsimp only [tmRootLoop]; rw [tmLoopBounded_spaceOf]; simp only [nat4Enc_len, natEnc_length_one]
  dsimp only [L] at hjL hn1L houtL ⊢; omega
attribute [irreducible] tmRootLoop
private noncomputable def tmIntRootSearch :
    TM2Spec nat2Enc natEnc (fun p => intRootSearch 1 (p.1 + 1) p.1 p.2) :=
  TM2Spec.comp
    (TM2Spec.pair
      (TM2Spec.pair (TM2Spec.const nat2Enc natEnc 1) (TM2Spec.comp (TM2Spec.fst natEnc natEnc) (tmAddConst 1)))
      (TM2Spec.id nat2Enc))
    tmRootLoop
private lemma tmIntRootSearch_cost (p : ℕ × ℕ) (hsmall : p.2 < (natEnc p.1).length) :
    let L := (natEnc p.1).length + 1
    tmIntRootSearch.timeOf p ≤ 10 ^ 21 * L ^ 4 + 10 ^ 21 ∧
    tmIntRootSearch.spaceOf p ≤ 4 * 10 ^ 9 * L + 4 * 10 ^ 9 := by
  intro L
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hL4 : L ≤ L ^ 4 := le_pow_four hL1
  have hjL : (natEnc p.2).length ≤ (natEnc p.1).length := le_trans (natEnc_length_le_self p.2) (le_of_lt hsmall)
  have hn1L : (natEnc (p.1 + 1)).length ≤ L := by have := natEnc_length_succ_le p.1; dsimp only [L]; omega
  have houtL : (natEnc (intRootSearch 1 (p.1 + 1) p.1 p.2)).length ≤ L :=
    le_trans (natEnc_length_mono (intRootSearch_le_hi p.1 p.2 p.1 1 (p.1 + 1) (by omega) (by omega))) hn1L
  have hAdd := comp_ts (TM2Spec.fst natEnc natEnc) (tmAddConst 1) p ⟨le_rfl, le_rfl⟩ (tmAddConst_cost 1 p.1)
  have hP1 := pair_ts (TM2Spec.const nat2Enc natEnc 1) _ p ⟨le_rfl, le_rfl⟩ hAdd
  have hInit := pair_ts _ (TM2Spec.id nat2Enc) p hP1 ⟨le_rfl, le_rfl⟩
  have hLoop : tmRootLoop.timeOf ((1, p.1 + 1), (p.1, p.2)) ≤ 4 * 10 ^ 20 * L ^ 4 + 4 * 10 ^ 20 ∧
      tmRootLoop.spaceOf ((1, p.1 + 1), (p.1, p.2)) ≤ 3 * 10 ^ 9 * L + 3 * 10 ^ 9 :=
    ⟨tmRootLoop_init_timeOf p.1 p.2 hsmall, tmRootLoop_init_spaceOf p.1 p.2 hsmall⟩
  have hComp := comp_ts _ tmRootLoop p hInit hLoop
  simp only [tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf, tm2Spec_const_timeOf, tm2Spec_const_spaceOf,
    tm2Spec_id_timeOf, tm2Spec_id_spaceOf, nat2Enc_len, nat4Enc_len, natEnc_length_one] at hComp
  dsimp only [tmIntRootSearch]
  constructor
  · have hrest : 2 * (2 * (2 * (2 * (2 * (natEnc p.1).length + 2 + (natEnc p.2).length) + 5) +
        2 * (2 * (4 * (natEnc p.1).length + 2 * (natEnc p.2).length + 10) +
          2 * (120 * ((natEnc p.1).length + 1 + 1) + 200) +
          4 * (2 * (natEnc p.1).length + 2 + (natEnc p.2).length) +
          4 * (natEnc p.1).length + 4 * (natEnc (p.1 + 1)).length + 18) +
        6 * (2 * (natEnc p.1).length + 2 + (natEnc p.2).length) +
        4 * 1 + 4 * (natEnc (p.1 + 1)).length + 22) +
        2 * (4 * (2 * (natEnc p.1).length + 2 + (natEnc p.2).length) + 6) +
        6 * (2 * (natEnc p.1).length + 2 + (natEnc p.2).length) +
        4 * (2 * 1 + 2 + (natEnc (p.1 + 1)).length) +
        4 * (2 * (natEnc p.1).length + 2 + (natEnc p.2).length) + 22) +
        4 * (2 * (natEnc p.1).length + 2 + (natEnc p.2).length) +
        4 * (4 * 1 + 2 * (natEnc (p.1 + 1)).length + 2 * (natEnc p.1).length + (natEnc p.2).length + 8) +
        4 * (natEnc (intRootSearch 1 (p.1 + 1) p.1 p.2)).length + 18 ≤ 50000 * L ^ 4 + 50000 := by
      dsimp only [L] at hjL hn1L houtL hL4 ⊢; omega
    have h1 := hComp.1
    have h2 : (TM2Spec.comp
        (TM2Spec.pair (TM2Spec.pair (TM2Spec.const nat2Enc natEnc 1) (TM2Spec.comp (TM2Spec.fst natEnc natEnc) (tmAddConst 1)))
          (TM2Spec.id nat2Enc)) tmRootLoop).timeOf p ≤
        2 * (4 * 10 ^ 20 * L ^ 4 + 4 * 10 ^ 20) + (50000 * L ^ 4 + 50000) := by
      calc _ ≤ _ := h1
        _ = 2 * (4 * 10 ^ 20 * L ^ 4 + 4 * 10 ^ 20) + _ := by ring
        _ ≤ _ := Nat.add_le_add_left hrest _
    exact le_trans h2 (by
      calc 2 * (4 * 10 ^ 20 * L ^ 4 + 4 * 10 ^ 20) + (50000 * L ^ 4 + 50000)
          = (8 * 10 ^ 20 + 50000) * L ^ 4 + (8 * 10 ^ 20 + 50000) := by ring
        _ ≤ 10 ^ 21 * L ^ 4 + 10 ^ 21 := Nat.add_le_add (Nat.mul_le_mul_right _ (by norm_num)) (by norm_num))
  · dsimp only [L] at hjL hn1L houtL hComp ⊢; omega
attribute [irreducible] tmIntRootSearch
private noncomputable def tmIntRootCap :
    TM2Spec nat2Enc natEnc
      (fun p => if decide ((natEnc p.1).length ≤ p.2) then 1 else intRootSearch 1 (p.1 + 1) p.1 p.2) :=
  TM2Spec.cond
    (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.fst natEnc natEnc) tmNatBitLen) (TM2Spec.snd natEnc natEnc)) tmNatLe)
    (TM2Spec.const nat2Enc natEnc 1) tmIntRootSearch
private lemma tmIntRootCap_cost (p : ℕ × ℕ) :
    let Ln := (natEnc p.1).length + 1
    let Lj := (natEnc p.2).length + 1
    tmIntRootCap.timeOf p ≤ 21 * 10 ^ 20 * Ln ^ 4 + 4000 * Lj + 21 * 10 ^ 20 ∧
    tmIntRootCap.spaceOf p ≤ 41 * 10 ^ 8 * Ln + 500 * Lj + 41 * 10 ^ 8 := by
  intro Ln Lj
  have hLn1 : 1 ≤ Ln := by dsimp only [Ln]; omega
  have hLn4 : Ln ≤ Ln ^ 4 := le_pow_four hLn1
  have hblL : (natEnc (natEnc p.1).length).length ≤ Ln := by
    have := natEnc_length_le_self (natEnc p.1).length; dsimp only [Ln]; omega
  let mT4 := TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.fst natEnc natEnc) tmNatBitLen) (TM2Spec.snd natEnc natEnc)) tmNatLe
  have hBL := comp_ts (TM2Spec.fst natEnc natEnc) tmNatBitLen p ⟨le_rfl, le_rfl⟩
    ⟨tmNatBitLen_timeOf_le p.1, tmNatBitLen_spaceOf_le p.1⟩
  have hT4 := comp_ts _ tmNatLe p (pair_ts _ (TM2Spec.snd natEnc natEnc) p hBL ⟨le_rfl, le_rfl⟩)
    ⟨tmNatLe_timeOf_le ((natEnc p.1).length, p.2), tmNatLe_spaceOf_le ((natEnc p.1).length, p.2)⟩
  simp only [tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf, tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf,
    nat2Enc_len, boolBitEnc_len] at hT4
  have hT4T : mT4.timeOf p ≤ 1000 * Ln + 1000 * Lj + 1000 := by
    have h1 := hT4.1; dsimp only [mT4, Ln, Lj] at hblL ⊢; omega
  have hT4S : mT4.spaceOf p ≤ 200 * Ln + 200 * Lj + 200 := by
    have h2 := hT4.2; dsimp only [mT4, Ln, Lj] at hblL ⊢; omega
  have hC4 := cond_ts mT4 (TM2Spec.const nat2Enc natEnc 1) tmIntRootSearch p ⟨hT4T, hT4S⟩
    (tB := 10 ^ 21 * Ln ^ 4 + 100 * Lj + 10 ^ 21) (sB := 4 * 10 ^ 9 * Ln + 50 * Lj + 4 * 10 ^ 9)
    ⟨by split_ifs with h
        · simp only [tm2Spec_const_timeOf, nat2Enc_len]
          exact small_le_two_term (by dsimp only [Ln, Lj] at hLn4 ⊢; omega) (by norm_num) (by norm_num)
        · have h1 := (tmIntRootSearch_cost p (by simp at h; omega)).1; dsimp only [Ln] at h1 ⊢; omega,
     by split_ifs with h
        · simp only [tm2Spec_const_spaceOf, nat2Enc_len, natEnc_length_one]; dsimp only [Ln, Lj]; omega
        · have h2 := (tmIntRootSearch_cost p (by simp at h; omega)).2; dsimp only [Ln] at h2 ⊢; omega⟩
  simp only [nat2Enc_len] at hC4
  have hC4L : (natEnc (if decide ((natEnc p.1).length ≤ p.2) = true then 1 else intRootSearch 1 (p.1 + 1) p.1 p.2)).length ≤ Ln := by
    split_ifs
    · simp only [natEnc_length_one]; omega
    · exact le_trans (natEnc_length_mono (intRootSearch_le_hi p.1 p.2 p.1 1 (p.1 + 1) (by omega) (by omega)))
        (by have := natEnc_length_succ_le p.1; dsimp only [Ln]; omega)
  dsimp only [tmIntRootCap]
  constructor
  · have hrest : 2 * (1000 * Ln + 1000 * Lj + 1000) +
        6 * (2 * (natEnc p.1).length + 2 + (natEnc p.2).length) +
        4 * (natEnc (if decide ((natEnc p.1).length ≤ p.2) = true then 1 else intRootSearch 1 (p.1 + 1) p.1 p.2)).length + 20 ≤
        3000 * Ln ^ 4 + 3000 * Lj + 3000 := by dsimp only [Ln, Lj] at hLn4 hC4L ⊢; omega
    calc _ ≤ _ := hC4.1
      _ = 2 * (10 ^ 21 * Ln ^ 4 + 100 * Lj + 10 ^ 21) + _ := by ring
      _ ≤ 2 * (10 ^ 21 * Ln ^ 4 + 100 * Lj + 10 ^ 21) + (3000 * Ln ^ 4 + 3000 * Lj + 3000) := Nat.add_le_add_left hrest _
      _ ≤ 21 * 10 ^ 20 * Ln ^ 4 + 4000 * Lj + 21 * 10 ^ 20 :=
          two_mul_add_bound_two le_rfl le_rfl (by norm_num) (by norm_num)
  · dsimp only [mT4, Ln, Lj] at hC4L hC4 ⊢; omega
attribute [irreducible] tmIntRootCap
private noncomputable def tmIntRootGe1 :
    TM2Spec nat2Enc natEnc
      (fun p => if decide (p.2 = 1) then p.1
        else if decide ((natEnc p.1).length ≤ p.2) then 1 else intRootSearch 1 (p.1 + 1) p.1 p.2) :=
  TM2Spec.cond
    (TM2Spec.comp (TM2Spec.pair (TM2Spec.snd natEnc natEnc) (TM2Spec.const nat2Enc natEnc 1)) tmNatEq)
    (TM2Spec.fst natEnc natEnc) tmIntRootCap
private lemma tmIntRootGe1_cost (p : ℕ × ℕ) :
    let Ln := (natEnc p.1).length + 1
    let Lj := (natEnc p.2).length + 1
    tmIntRootGe1.timeOf p ≤ 43 * 10 ^ 20 * Ln ^ 4 + 9000 * Lj + 43 * 10 ^ 20 ∧
    tmIntRootGe1.spaceOf p ≤ 42 * 10 ^ 8 * Ln + 700 * Lj + 42 * 10 ^ 8 := by
  intro Ln Lj
  have hLn1 : 1 ≤ Ln := by dsimp only [Ln]; omega
  have hLn4 : Ln ≤ Ln ^ 4 := le_pow_four hLn1
  let mT3 := TM2Spec.comp (TM2Spec.pair (TM2Spec.snd natEnc natEnc) (TM2Spec.const nat2Enc natEnc 1)) tmNatEq
  have hT3 := comp_ts _ tmNatEq p
    (pair_ts (TM2Spec.snd natEnc natEnc) (TM2Spec.const nat2Enc natEnc 1) p ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩)
    ⟨tmNatEq_timeOf_le (p.2, 1), tmNatEq_spaceOf_le (p.2, 1)⟩
  simp only [tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf, tm2Spec_const_timeOf, tm2Spec_const_spaceOf,
    nat2Enc_len, natEnc_length_one, boolBitEnc_len] at hT3
  have hT3T : mT3.timeOf p ≤ 200 * Ln + 200 * Lj + 200 := by
    have h1 := hT3.1; dsimp only [mT3, Ln, Lj] at ⊢; omega
  have hT3S : mT3.spaceOf p ≤ 60 * Ln + 60 * Lj + 60 := by
    have h2 := hT3.2; dsimp only [mT3, Ln, Lj] at ⊢; omega
  have hCap := tmIntRootCap_cost p
  have hC3 := cond_ts mT3 (TM2Spec.fst natEnc natEnc) tmIntRootCap p ⟨hT3T, hT3S⟩
    (tB := 21 * 10 ^ 20 * Ln ^ 4 + 4000 * Lj + 21 * 10 ^ 20) (sB := 41 * 10 ^ 8 * Ln + 500 * Lj + 41 * 10 ^ 8)
    ⟨by split_ifs
        · simp only [tm2Spec_fst_timeOf]
          exact small_le_two_term (by dsimp only [Ln, Lj] at hLn4 ⊢; omega) (by norm_num) (by norm_num)
        · exact hCap.1,
     by split_ifs <;> [simp only [tm2Spec_fst_spaceOf]; exact hCap.2]; dsimp only [Ln, Lj]; omega⟩
  simp only [nat2Enc_len] at hC3
  have hC3L : (natEnc (if decide (p.2 = 1) = true then p.1 else if decide ((natEnc p.1).length ≤ p.2) = true then 1 else intRootSearch 1 (p.1 + 1) p.1 p.2)).length ≤ Ln := by
    split_ifs
    · dsimp only [Ln]; omega
    · simp only [natEnc_length_one]; omega
    · exact le_trans (natEnc_length_mono (intRootSearch_le_hi p.1 p.2 p.1 1 (p.1 + 1) (by omega) (by omega)))
        (by have := natEnc_length_succ_le p.1; dsimp only [Ln]; omega)
  dsimp only [tmIntRootGe1]
  constructor
  · have hrest : 2 * (200 * Ln + 200 * Lj + 200) +
        6 * (2 * (natEnc p.1).length + 2 + (natEnc p.2).length) +
        4 * (natEnc (if decide (p.2 = 1) = true then p.1 else if decide ((natEnc p.1).length ≤ p.2) = true then 1 else intRootSearch 1 (p.1 + 1) p.1 p.2)).length + 20 ≤
        600 * Ln ^ 4 + 600 * Lj + 600 := by dsimp only [Ln, Lj] at hLn4 hC3L ⊢; omega
    calc _ ≤ _ := hC3.1
      _ = 2 * (21 * 10 ^ 20 * Ln ^ 4 + 4000 * Lj + 21 * 10 ^ 20) + _ := by ring
      _ ≤ 2 * (21 * 10 ^ 20 * Ln ^ 4 + 4000 * Lj + 21 * 10 ^ 20) + (600 * Ln ^ 4 + 600 * Lj + 600) := Nat.add_le_add_left hrest _
      _ ≤ 43 * 10 ^ 20 * Ln ^ 4 + 9000 * Lj + 43 * 10 ^ 20 :=
          two_mul_add_bound_two le_rfl le_rfl (by norm_num) (by norm_num)
  · dsimp only [mT3, Ln, Lj] at hC3L hC3 ⊢; omega
attribute [irreducible] tmIntRootGe1
private noncomputable def tmIntRootNz :
    TM2Spec nat2Enc natEnc
      (fun p => if decide (p.1 = 0) then 0 else if decide (p.2 = 1) then p.1
        else if decide ((natEnc p.1).length ≤ p.2) then 1 else intRootSearch 1 (p.1 + 1) p.1 p.2) :=
  TM2Spec.cond (TM2Spec.comp (TM2Spec.fst natEnc natEnc) tmIsZero)
    (TM2Spec.const nat2Enc natEnc 0) tmIntRootGe1
private lemma tmIntRootNz_cost (p : ℕ × ℕ) :
    let Ln := (natEnc p.1).length + 1
    let Lj := (natEnc p.2).length + 1
    tmIntRootNz.timeOf p ≤ 87 * 10 ^ 20 * Ln ^ 4 + 19000 * Lj + 87 * 10 ^ 20 ∧
    tmIntRootNz.spaceOf p ≤ 43 * 10 ^ 8 * Ln + 900 * Lj + 43 * 10 ^ 8 := by
  intro Ln Lj
  have hLn1 : 1 ≤ Ln := by dsimp only [Ln]; omega
  have hLn4 : Ln ≤ Ln ^ 4 := le_pow_four hLn1
  have hT2 := comp_ts (TM2Spec.fst natEnc natEnc) tmIsZero p ⟨le_rfl, le_rfl⟩ (tmIsZero_cost p.1)
  simp only [tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf, nat2Enc_len, boolBitEnc_len] at hT2
  have hT2T : (TM2Spec.comp (TM2Spec.fst natEnc natEnc) tmIsZero).timeOf p ≤ 200 * Ln + 200 * Lj + 200 := by
    have h1 := hT2.1; dsimp only [Ln, Lj] at ⊢; omega
  have hT2S : (TM2Spec.comp (TM2Spec.fst natEnc natEnc) tmIsZero).spaceOf p ≤ 60 * Ln + 60 * Lj + 60 := by
    have h2 := hT2.2; dsimp only [Ln, Lj] at ⊢; omega
  have hG := tmIntRootGe1_cost p
  have hC2 := cond_ts _ (TM2Spec.const nat2Enc natEnc 0) tmIntRootGe1 p ⟨hT2T, hT2S⟩
    (tB := 43 * 10 ^ 20 * Ln ^ 4 + 9000 * Lj + 43 * 10 ^ 20) (sB := 42 * 10 ^ 8 * Ln + 700 * Lj + 42 * 10 ^ 8)
    ⟨by split_ifs
        · simp only [tm2Spec_const_timeOf, nat2Enc_len]
          exact small_le_two_term (by dsimp only [Ln, Lj] at hLn4 ⊢; omega) (by norm_num) (by norm_num)
        · exact hG.1,
     by split_ifs <;> [simp only [tm2Spec_const_spaceOf, nat2Enc_len, natEnc_length_zero]; exact hG.2]; dsimp only [Ln, Lj]; omega⟩
  simp only [nat2Enc_len] at hC2
  have hC2L : (natEnc (if decide (p.1 = 0) = true then 0 else if decide (p.2 = 1) = true then p.1 else if decide ((natEnc p.1).length ≤ p.2) = true then 1 else intRootSearch 1 (p.1 + 1) p.1 p.2)).length ≤ Ln := by
    split_ifs
    · simp only [natEnc_length_zero]; omega
    · dsimp only [Ln]; omega
    · simp only [natEnc_length_one]; omega
    · exact le_trans (natEnc_length_mono (intRootSearch_le_hi p.1 p.2 p.1 1 (p.1 + 1) (by omega) (by omega)))
        (by have := natEnc_length_succ_le p.1; dsimp only [Ln]; omega)
  dsimp only [tmIntRootNz]
  constructor
  · have hrest : 2 * (200 * Ln + 200 * Lj + 200) +
        6 * (2 * (natEnc p.1).length + 2 + (natEnc p.2).length) +
        4 * (natEnc (if decide (p.1 = 0) = true then 0 else if decide (p.2 = 1) = true then p.1 else if decide ((natEnc p.1).length ≤ p.2) = true then 1 else intRootSearch 1 (p.1 + 1) p.1 p.2)).length + 20 ≤
        600 * Ln ^ 4 + 600 * Lj + 600 := by dsimp only [Ln, Lj] at hLn4 hC2L ⊢; omega
    calc _ ≤ _ := hC2.1
      _ = 2 * (43 * 10 ^ 20 * Ln ^ 4 + 9000 * Lj + 43 * 10 ^ 20) + _ := by ring
      _ ≤ 2 * (43 * 10 ^ 20 * Ln ^ 4 + 9000 * Lj + 43 * 10 ^ 20) + (600 * Ln ^ 4 + 600 * Lj + 600) := Nat.add_le_add_left hrest _
      _ ≤ 87 * 10 ^ 20 * Ln ^ 4 + 19000 * Lj + 87 * 10 ^ 20 :=
          two_mul_add_bound_two le_rfl le_rfl (by norm_num) (by norm_num)
  · dsimp only [Ln, Lj] at hC2L hC2 ⊢; omega
attribute [irreducible] tmIntRootNz
private noncomputable def tmIntRootRaw :
    TM2Spec nat2Enc natEnc
      (fun p => if decide (p.2 = 0) then 0 else if decide (p.1 = 0) then 0
        else if decide (p.2 = 1) then p.1
        else if decide ((natEnc p.1).length ≤ p.2) then 1 else intRootSearch 1 (p.1 + 1) p.1 p.2) :=
  TM2Spec.cond (TM2Spec.comp (TM2Spec.snd natEnc natEnc) tmIsZero)
    (TM2Spec.const nat2Enc natEnc 0) tmIntRootNz
private lemma tmIntRootRaw_cost (p : ℕ × ℕ) :
    let Ln := (natEnc p.1).length + 1
    let Lj := (natEnc p.2).length + 1
    tmIntRootRaw.timeOf p ≤ 2 * 10 ^ 22 * Ln ^ 4 + 40000 * Lj + 2 * 10 ^ 22 ∧
    tmIntRootRaw.spaceOf p ≤ 6 * 10 ^ 9 * Ln + 2000 * Lj + 6 * 10 ^ 9 := by
  intro Ln Lj
  have hLn1 : 1 ≤ Ln := by dsimp only [Ln]; omega
  have hLn4 : Ln ≤ Ln ^ 4 := le_pow_four hLn1
  have hT1 := comp_ts (TM2Spec.snd natEnc natEnc) tmIsZero p ⟨le_rfl, le_rfl⟩ (tmIsZero_cost p.2)
  simp only [tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf, nat2Enc_len, boolBitEnc_len] at hT1
  have hT1T : (TM2Spec.comp (TM2Spec.snd natEnc natEnc) tmIsZero).timeOf p ≤ 200 * Ln + 200 * Lj + 200 := by
    have h1 := hT1.1; dsimp only [Ln, Lj] at ⊢; omega
  have hT1S : (TM2Spec.comp (TM2Spec.snd natEnc natEnc) tmIsZero).spaceOf p ≤ 60 * Ln + 60 * Lj + 60 := by
    have h2 := hT1.2; dsimp only [Ln, Lj] at ⊢; omega
  have hNz := tmIntRootNz_cost p
  have hC1 := cond_ts _ (TM2Spec.const nat2Enc natEnc 0) tmIntRootNz p ⟨hT1T, hT1S⟩
    (tB := 87 * 10 ^ 20 * Ln ^ 4 + 19000 * Lj + 87 * 10 ^ 20) (sB := 43 * 10 ^ 8 * Ln + 900 * Lj + 43 * 10 ^ 8)
    ⟨by split_ifs
        · simp only [tm2Spec_const_timeOf, nat2Enc_len]
          exact small_le_two_term (by dsimp only [Ln, Lj] at hLn4 ⊢; omega) (by norm_num) (by norm_num)
        · exact hNz.1,
     by split_ifs <;> [simp only [tm2Spec_const_spaceOf, nat2Enc_len, natEnc_length_zero]; exact hNz.2]; dsimp only [Ln, Lj]; omega⟩
  simp only [nat2Enc_len] at hC1
  have hOutL : (natEnc (if decide (p.2 = 0) = true then 0 else if decide (p.1 = 0) = true then 0
      else if decide (p.2 = 1) = true then p.1
      else if decide ((natEnc p.1).length ≤ p.2) = true then 1 else intRootSearch 1 (p.1 + 1) p.1 p.2)).length ≤ Ln := by
    have heq : (if decide (p.2 = 0) = true then 0 else if decide (p.1 = 0) = true then 0
      else if decide (p.2 = 1) = true then p.1
      else if decide ((natEnc p.1).length ≤ p.2) = true then 1 else intRootSearch 1 (p.1 + 1) p.1 p.2) = intRoot p.1 p.2 := by
      unfold intRoot; by_cases h1 : p.2 = 0 <;> by_cases h2 : p.1 = 0 <;> simp [h1, h2]
    rw [heq]; exact le_trans (natEnc_length_mono (intRoot_le_self p.1 p.2)) (by dsimp only [Ln]; omega)
  dsimp only [tmIntRootRaw]
  constructor
  · have hrest : 2 * (200 * Ln + 200 * Lj + 200) +
        6 * (2 * (natEnc p.1).length + 2 + (natEnc p.2).length) +
        4 * (natEnc (if decide (p.2 = 0) = true then 0 else if decide (p.1 = 0) = true then 0
          else if decide (p.2 = 1) = true then p.1
          else if decide ((natEnc p.1).length ≤ p.2) = true then 1 else intRootSearch 1 (p.1 + 1) p.1 p.2)).length + 20 ≤
        600 * Ln ^ 4 + 600 * Lj + 600 := by dsimp only [Ln, Lj] at hLn4 hOutL ⊢; omega
    calc _ ≤ _ := hC1.1
      _ = 2 * (87 * 10 ^ 20 * Ln ^ 4 + 19000 * Lj + 87 * 10 ^ 20) + _ := by ring
      _ ≤ 2 * (87 * 10 ^ 20 * Ln ^ 4 + 19000 * Lj + 87 * 10 ^ 20) + (600 * Ln ^ 4 + 600 * Lj + 600) := Nat.add_le_add_left hrest _
      _ ≤ 2 * 10 ^ 22 * Ln ^ 4 + 40000 * Lj + 2 * 10 ^ 22 :=
          two_mul_add_bound_two le_rfl le_rfl (by norm_num) (by norm_num)
  · dsimp only [Ln, Lj] at hOutL hC1 ⊢; omega
attribute [irreducible] tmIntRootRaw

/-- Integer `j`-th floor root `(n, j) ↦ intRoot n j` on `FinTM2` in
`O((|n| + 1)^4 + |j|)` time and `O(|n| + |j| + 1)` space. -/
noncomputable def tmIntRoot : TM2Spec nat2Enc natEnc (fun p => intRoot p.1 p.2) :=
  tmIntRootRaw.weaken
    (fun p => show (if decide (p.2 = 0) = true then 0
        else if decide (p.1 = 0) = true then 0
        else if decide (p.2 = 1) = true then p.1
        else if decide ((natEnc p.1).length ≤ p.2) = true then 1
        else intRootSearch 1 (p.1 + 1) p.1 p.2) = intRoot p.1 p.2 by
      unfold intRoot; by_cases h1 : p.2 = 0 <;> by_cases h2 : p.1 = 0 <;> simp [h1, h2])
    tmIntRootRaw.timeOf tmIntRootRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)
lemma tmIntRoot_cost (p : ℕ × ℕ) :
    let Ln := (natEnc p.1).length + 1
    let Lj := (natEnc p.2).length + 1
    tmIntRoot.timeOf p ≤ 2 * 10 ^ 22 * Ln ^ 4 + 40000 * Lj + 2 * 10 ^ 22 ∧
    tmIntRoot.spaceOf p ≤ 6 * 10 ^ 9 * Ln + 2000 * Lj + 6 * 10 ^ 9 := by
  dsimp only [tmIntRoot]; rw [tm2Spec_weaken_timeOf, tm2Spec_weaken_spaceOf]; exact tmIntRootRaw_cost p
attribute [irreducible] tmIntRoot


end PrimeDirichletTM2.TM2.ArithSubroutines
