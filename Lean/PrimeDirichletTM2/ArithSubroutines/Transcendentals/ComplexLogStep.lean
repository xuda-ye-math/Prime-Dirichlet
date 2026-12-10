import PrimeDirichletTM2.ArithSubroutines.Transcendentals.ComplexLogSpec
import PrimeDirichletTM2.ArithSubroutines.Transcendentals.ExpSinCos

/-!
# Step Sub-Machines for `complexLogCircleFixed` (`Transcendentals.ComplexLogStep`)

Defines the loop state `ClogS`, `[irreducible]` projections `tmClP_*`, and `[irreducible]`
step components `tmClSc`, `tmClDeltaRe`/`tmClDeltaIm`, `tmClAccNext`, `tmClTailNext`
with `O(L^3)` time and `O(L)` space bounds.
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines

namespace PrimeDirichletTM2.TM2.ArithSubroutines.Transcendentals

set_option Elab.async false

/-! ## Section 1: State Type, Encoding, Magnitude Bounds & `[irreducible]` Projections -/

abbrev ClogS := (ℤ × (ℕ × ℕ)) × ((ℤ × ℤ) × (ℕ × (ℕ × ℕ)))

abbrev clogEnc : ClogS → List Bool :=
  pairBitEnc (pairBitEnc intBitEnc nat2Enc) (pairBitEnc int2Enc (pairBitEnc natEnc nat2Enc))

def clogStepFn (s : ClogS) : ClogS ⊕ (ℤ × ℤ) :=
  if s.2.2.2.2 = 0 then Sum.inr s.2.1
  else
    let sc := sinCosFixed ((s.2.2.2.1 : ℤ) * s.1.1 * ((2 ^ s.1.2.1 : ℕ) : ℤ)) s.1.2.2
    let dRe := Int.fdiv (Int.fdiv ((s.2.2.1 : ℤ) * sc.1) ((2 ^ s.1.2.2 : ℕ) : ℤ)) (s.2.2.2.1 : ℤ)
    let dIm := Int.fdiv (Int.fdiv ((s.2.2.1 : ℤ) * sc.2) ((2 ^ s.1.2.2 : ℕ) : ℤ)) (s.2.2.2.1 : ℤ)
    let re' := if s.2.2.2.1 % 2 = 1 then s.2.1.1 + dRe else s.2.1.1 - dRe
    let im' := if s.2.2.2.1 % 2 = 1 then s.2.1.2 + dIm else s.2.1.2 - dIm
    Sum.inl (s.1, ((re', im'), ((2 * s.2.2.1) / 3, (s.2.2.2.1 + 1, s.2.2.2.2 - 1))))

private lemma intFdiv_natAbs_div_le (a : ℤ) (d : ℕ) (hd : 0 < d) :
    (Int.fdiv a (d : ℤ)).natAbs ≤ a.natAbs / d + 1 := by
  have h1 := abs_intFdiv_sub_div_le_one a hd
  have h2 : |(a : ℝ) / (d : ℝ)| < ((a.natAbs / d + 1 : ℕ) : ℝ) := by
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    rw [abs_div, abs_of_pos hdR, div_lt_iff₀ hdR, ← int_natAbs_cast_real]
    have hlt : a.natAbs < (a.natAbs / d + 1) * d := by
      have hdm := Nat.div_add_mod a.natAbs d
      have hml := Nat.mod_lt a.natAbs hd
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega
    exact_mod_cast hlt
  have h3 : |(Int.fdiv a (d : ℤ) : ℝ)| < ((a.natAbs / d + 2 : ℕ) : ℝ) := by
    have htri := abs_add_le ((Int.fdiv a (d : ℤ) : ℝ) - (a : ℝ) / (d : ℝ)) ((a : ℝ) / (d : ℝ))
    rw [sub_add_cancel] at htri; push_cast at h2 ⊢; linarith
  have h4 : ((Int.fdiv a (d : ℤ)).natAbs : ℝ) < ((a.natAbs / d + 2 : ℕ) : ℝ) := by
    rw [int_natAbs_cast_real]; exact h3
  have h5 : (Int.fdiv a (d : ℤ)).natAbs < a.natAbs / d + 2 := by exact_mod_cast h4
  omega

lemma clog_delta_natAbs_le (pm B' m : ℕ) (v : ℤ) (hv : v.natAbs ≤ 2 ^ (B' + 1)) :
    (Int.fdiv (Int.fdiv ((pm : ℤ) * v) ((2 ^ B' : ℕ) : ℤ)) (m : ℤ)).natAbs ≤ 2 * pm + 2 := by
  have h2p : 0 < 2 ^ B' := by positivity
  set q1 := Int.fdiv ((pm : ℤ) * v) ((2 ^ B' : ℕ) : ℤ)
  have hq1 : q1.natAbs ≤ 2 * pm + 1 := by
    have h1 : q1.natAbs ≤ ((pm : ℤ) * v).natAbs / 2 ^ B' + 1 :=
      intFdiv_natAbs_div_le ((pm : ℤ) * v) (2 ^ B') h2p
    have hmul : ((pm : ℤ) * v).natAbs ≤ (2 ^ B') * (2 * pm) := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      calc pm * v.natAbs ≤ pm * 2 ^ (B' + 1) := Nat.mul_le_mul_left pm hv
        _ = (2 ^ B') * (2 * pm) := by rw [pow_succ']; ring
    have hdiv : ((pm : ℤ) * v).natAbs / 2 ^ B' ≤ 2 * pm := Nat.div_le_of_le_mul hmul
    exact le_trans h1 (Nat.add_le_add_right hdiv 1)
  by_cases hm : m = 0
  · subst hm; simp [Int.fdiv_zero]
  · have h2 := intFdiv_natAbs_div_le q1 m (by omega)
    have h3 : q1.natAbs / m ≤ q1.natAbs := Nat.div_le_self _ _
    exact le_trans h2 (by omega)

lemma clog_delta_len_le (pm B' m : ℕ) (v : ℤ) (hv : v.natAbs ≤ 2 ^ (B' + 1)) :
    (natEnc (Int.fdiv (Int.fdiv ((pm : ℤ) * v) ((2 ^ B' : ℕ) : ℤ)) (m : ℤ)).natAbs).length ≤
      (natEnc pm).length + 4 := by
  have h1 := natEnc_length_mono (clog_delta_natAbs_le pm B' m v hv)
  rw [show 2 * pm + 2 = 2 * pm + 1 + 1 from rfl] at h1
  have h2 := natEnc_length_succ_le (2 * pm + 1)
  have h3 := natEnc_length_succ_le (2 * pm)
  have h4 := natEnc_length_two_mul_le pm
  omega

abbrev clogL (s : ClogS) : ℕ :=
  s.1.2.1 + s.1.2.2 + (natEnc s.1.1.natAbs).length +
  (natEnc s.2.1.1.natAbs).length + (natEnc s.2.1.2.natAbs).length +
  (natEnc s.2.2.1).length + (natEnc s.2.2.2.1).length + (natEnc s.2.2.2.2).length + 1

lemma clogL_le_cube (s : ClogS) : clogL s ≤ clogL s ^ 3 := by
  have h1 : 1 ≤ clogL s := by dsimp only [clogL]; omega
  have h2 : clogL s ≤ clogL s ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ h1
  have h3 : clogL s ^ 2 ≤ clogL s ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ h1
  exact le_trans h2 h3

lemma clog_sub_lens (s : ClogS) :
    (clogEnc s).length ≤ 30 * clogL s + 50 ∧
    (pairBitEnc intBitEnc nat2Enc s.1).length ≤ 6 * clogL s + 10 ∧
    (pairBitEnc int2Enc (pairBitEnc natEnc nat2Enc) s.2).length ≤ 14 * clogL s + 24 ∧
    (nat2Enc s.1.2).length ≤ 3 * clogL s + 4 ∧
    (int2Enc s.2.1).length ≤ 3 * clogL s + 6 ∧
    (pairBitEnc natEnc nat2Enc s.2.2).length ≤ 6 * clogL s + 10 ∧
    (nat2Enc s.2.2.2).length ≤ 3 * clogL s + 4 ∧
    (intBitEnc s.1.1).length ≤ clogL s + 1 ∧
    (natEnc s.1.2.1).length ≤ clogL s ∧
    (natEnc s.1.2.2).length ≤ clogL s ∧
    (natEnc s.2.2.1).length ≤ clogL s ∧
    (natEnc s.2.2.2.1).length ≤ clogL s ∧
    (natEnc s.2.2.2.2).length ≤ clogL s := by
  rcases s with ⟨⟨φ, ⟨g, B'⟩⟩, ⟨⟨reA, imA⟩, ⟨pm, ⟨m, rem⟩⟩⟩⟩
  have hgL := natEnc_length_le_self g; have hB'L := natEnc_length_le_self B'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [clogEnc, clogL, int2Enc, nat2Enc, pairBitEnc_length, intBitEnc_length]; omega)

noncomputable def tmClP_1 : TM2Spec clogEnc (pairBitEnc intBitEnc nat2Enc) (fun s : ClogS => s.1) :=
  TM2Spec.fst (pairBitEnc intBitEnc nat2Enc) (pairBitEnc int2Enc (pairBitEnc natEnc nat2Enc))
lemma tmClP_1_cost (s : ClogS) :
    tmClP_1.timeOf s ≤ 500 * clogL s + 500 ∧ tmClP_1.spaceOf s ≤ 300 * clogL s + 300 := by
  have hl := clog_sub_lens s
  dsimp only [tmClP_1]; rw [tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf]; omega
attribute [irreducible] tmClP_1

private noncomputable def tmClP_2 :
    TM2Spec clogEnc (pairBitEnc int2Enc (pairBitEnc natEnc nat2Enc)) (fun s : ClogS => s.2) :=
  TM2Spec.snd (pairBitEnc intBitEnc nat2Enc) (pairBitEnc int2Enc (pairBitEnc natEnc nat2Enc))
private lemma tmClP_2_cost (s : ClogS) :
    tmClP_2.timeOf s ≤ 500 * clogL s + 500 ∧ tmClP_2.spaceOf s ≤ 300 * clogL s + 300 := by
  have hl := clog_sub_lens s
  dsimp only [tmClP_2]; rw [tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf]; omega
attribute [irreducible] tmClP_2

noncomputable def tmClP_phi : TM2Spec clogEnc intBitEnc (fun s : ClogS => s.1.1) :=
  TM2Spec.comp tmClP_1 (TM2Spec.fst intBitEnc nat2Enc)
lemma tmClP_phi_cost (s : ClogS) :
    tmClP_phi.timeOf s ≤ 4000 * clogL s + 4000 ∧ tmClP_phi.spaceOf s ≤ 2000 * clogL s + 2000 := by
  have hl := clog_sub_lens s
  dsimp only [tmClP_phi]
  exact comp_ts_big (c₂ := 200) (s₂ := 150) (cT := 4000) (cS := 2000) tmClP_1 (TM2Spec.fst intBitEnc nat2Enc) s
    (tmClP_1_cost s)
    ⟨by rw [tm2Spec_fst_timeOf]; omega, by rw [tm2Spec_fst_spaceOf]; omega⟩
    (by omega) (by omega) (by norm_num) (by norm_num)
attribute [irreducible] tmClP_phi

private noncomputable def tmClP_gB : TM2Spec clogEnc nat2Enc (fun s : ClogS => s.1.2) :=
  TM2Spec.comp tmClP_1 (TM2Spec.snd intBitEnc nat2Enc)
private lemma tmClP_gB_cost (s : ClogS) :
    tmClP_gB.timeOf s ≤ 4000 * clogL s + 4000 ∧ tmClP_gB.spaceOf s ≤ 2000 * clogL s + 2000 := by
  have hl := clog_sub_lens s
  dsimp only [tmClP_gB]
  exact comp_ts_big (c₂ := 200) (s₂ := 150) (cT := 4000) (cS := 2000) tmClP_1 (TM2Spec.snd intBitEnc nat2Enc) s
    (tmClP_1_cost s)
    ⟨by rw [tm2Spec_snd_timeOf]; omega, by rw [tm2Spec_snd_spaceOf]; omega⟩
    (by omega) (by omega) (by norm_num) (by norm_num)
attribute [irreducible] tmClP_gB

noncomputable def tmClP_g : TM2Spec clogEnc natEnc (fun s : ClogS => s.1.2.1) :=
  TM2Spec.comp tmClP_gB (TM2Spec.fst natEnc natEnc)
lemma tmClP_g_cost (s : ClogS) :
    tmClP_g.timeOf s ≤ 15000 * clogL s + 15000 ∧ tmClP_g.spaceOf s ≤ 4000 * clogL s + 4000 := by
  have hl := clog_sub_lens s
  dsimp only [tmClP_g]
  exact comp_ts_big (c₂ := 150) (s₂ := 100) (cT := 15000) (cS := 4000) tmClP_gB (TM2Spec.fst natEnc natEnc) s
    (tmClP_gB_cost s)
    ⟨by rw [tm2Spec_fst_timeOf]; omega, by rw [tm2Spec_fst_spaceOf]; omega⟩
    (by omega) (by omega) (by norm_num) (by norm_num)
attribute [irreducible] tmClP_g

noncomputable def tmClP_B' : TM2Spec clogEnc natEnc (fun s : ClogS => s.1.2.2) :=
  TM2Spec.comp tmClP_gB (TM2Spec.snd natEnc natEnc)
lemma tmClP_B'_cost (s : ClogS) :
    tmClP_B'.timeOf s ≤ 15000 * clogL s + 15000 ∧ tmClP_B'.spaceOf s ≤ 4000 * clogL s + 4000 := by
  have hl := clog_sub_lens s
  dsimp only [tmClP_B']
  exact comp_ts_big (c₂ := 150) (s₂ := 100) (cT := 15000) (cS := 4000) tmClP_gB (TM2Spec.snd natEnc natEnc) s
    (tmClP_gB_cost s)
    ⟨by rw [tm2Spec_snd_timeOf]; omega, by rw [tm2Spec_snd_spaceOf]; omega⟩
    (by omega) (by omega) (by norm_num) (by norm_num)
attribute [irreducible] tmClP_B'

noncomputable def tmClP_acc : TM2Spec clogEnc int2Enc (fun s : ClogS => s.2.1) :=
  TM2Spec.comp tmClP_2 (TM2Spec.fst int2Enc (pairBitEnc natEnc nat2Enc))
lemma tmClP_acc_cost (s : ClogS) :
    tmClP_acc.timeOf s ≤ 4000 * clogL s + 4000 ∧ tmClP_acc.spaceOf s ≤ 2000 * clogL s + 2000 := by
  have hl := clog_sub_lens s
  dsimp only [tmClP_acc]
  exact comp_ts_big (c₂ := 300) (s₂ := 200) (cT := 4000) (cS := 2000) tmClP_2
    (TM2Spec.fst int2Enc (pairBitEnc natEnc nat2Enc)) s (tmClP_2_cost s)
    ⟨by rw [tm2Spec_fst_timeOf]; omega, by rw [tm2Spec_fst_spaceOf]; omega⟩
    (by omega) (by omega) (by norm_num) (by norm_num)
attribute [irreducible] tmClP_acc

private noncomputable def tmClP_pmr : TM2Spec clogEnc (pairBitEnc natEnc nat2Enc) (fun s : ClogS => s.2.2) :=
  TM2Spec.comp tmClP_2 (TM2Spec.snd int2Enc (pairBitEnc natEnc nat2Enc))
private lemma tmClP_pmr_cost (s : ClogS) :
    tmClP_pmr.timeOf s ≤ 4000 * clogL s + 4000 ∧ tmClP_pmr.spaceOf s ≤ 2000 * clogL s + 2000 := by
  have hl := clog_sub_lens s
  dsimp only [tmClP_pmr]
  exact comp_ts_big (c₂ := 300) (s₂ := 200) (cT := 4000) (cS := 2000) tmClP_2
    (TM2Spec.snd int2Enc (pairBitEnc natEnc nat2Enc)) s (tmClP_2_cost s)
    ⟨by rw [tm2Spec_snd_timeOf]; omega, by rw [tm2Spec_snd_spaceOf]; omega⟩
    (by omega) (by omega) (by norm_num) (by norm_num)
attribute [irreducible] tmClP_pmr

noncomputable def tmClP_pm : TM2Spec clogEnc natEnc (fun s : ClogS => s.2.2.1) :=
  TM2Spec.comp tmClP_pmr (TM2Spec.fst natEnc nat2Enc)
lemma tmClP_pm_cost (s : ClogS) :
    tmClP_pm.timeOf s ≤ 15000 * clogL s + 15000 ∧ tmClP_pm.spaceOf s ≤ 4000 * clogL s + 4000 := by
  have hl := clog_sub_lens s
  dsimp only [tmClP_pm]
  exact comp_ts_big (c₂ := 200) (s₂ := 100) (cT := 15000) (cS := 4000) tmClP_pmr
    (TM2Spec.fst natEnc nat2Enc) s (tmClP_pmr_cost s)
    ⟨by rw [tm2Spec_fst_timeOf]; omega, by rw [tm2Spec_fst_spaceOf]; omega⟩
    (by omega) (by omega) (by norm_num) (by norm_num)
attribute [irreducible] tmClP_pm

private noncomputable def tmClP_mr : TM2Spec clogEnc nat2Enc (fun s : ClogS => s.2.2.2) :=
  TM2Spec.comp tmClP_pmr (TM2Spec.snd natEnc nat2Enc)
private lemma tmClP_mr_cost (s : ClogS) :
    tmClP_mr.timeOf s ≤ 15000 * clogL s + 15000 ∧ tmClP_mr.spaceOf s ≤ 4000 * clogL s + 4000 := by
  have hl := clog_sub_lens s
  dsimp only [tmClP_mr]
  exact comp_ts_big (c₂ := 200) (s₂ := 100) (cT := 15000) (cS := 4000) tmClP_pmr
    (TM2Spec.snd natEnc nat2Enc) s (tmClP_pmr_cost s)
    ⟨by rw [tm2Spec_snd_timeOf]; omega, by rw [tm2Spec_snd_spaceOf]; omega⟩
    (by omega) (by omega) (by norm_num) (by norm_num)
attribute [irreducible] tmClP_mr

noncomputable def tmClP_m : TM2Spec clogEnc natEnc (fun s : ClogS => s.2.2.2.1) :=
  TM2Spec.comp tmClP_mr (TM2Spec.fst natEnc natEnc)
lemma tmClP_m_cost (s : ClogS) :
    tmClP_m.timeOf s ≤ 4 * 10 ^ 4 * clogL s + 4 * 10 ^ 4 ∧ tmClP_m.spaceOf s ≤ 6000 * clogL s + 6000 := by
  have hl := clog_sub_lens s
  dsimp only [tmClP_m]
  exact comp_ts_big (c₂ := 100) (s₂ := 60) (cT := 4 * 10 ^ 4) (cS := 6000) tmClP_mr
    (TM2Spec.fst natEnc natEnc) s (tmClP_mr_cost s)
    ⟨by rw [tm2Spec_fst_timeOf]; omega, by rw [tm2Spec_fst_spaceOf]; omega⟩
    (by omega) (by omega) (by norm_num) (by norm_num)
attribute [irreducible] tmClP_m

noncomputable def tmClP_rem : TM2Spec clogEnc natEnc (fun s : ClogS => s.2.2.2.2) :=
  TM2Spec.comp tmClP_mr (TM2Spec.snd natEnc natEnc)
lemma tmClP_rem_cost (s : ClogS) :
    tmClP_rem.timeOf s ≤ 4 * 10 ^ 4 * clogL s + 4 * 10 ^ 4 ∧ tmClP_rem.spaceOf s ≤ 6000 * clogL s + 6000 := by
  have hl := clog_sub_lens s
  dsimp only [tmClP_rem]
  exact comp_ts_big (c₂ := 100) (s₂ := 60) (cT := 4 * 10 ^ 4) (cS := 6000) tmClP_mr
    (TM2Spec.snd natEnc natEnc) s (tmClP_mr_cost s)
    ⟨by rw [tm2Spec_snd_timeOf]; omega, by rw [tm2Spec_snd_spaceOf]; omega⟩
    (by omega) (by omega) (by norm_num) (by norm_num)
attribute [irreducible] tmClP_rem

/-! ## Section 2: `tmClSc` and `tmClDeltaRe`/`tmClDeltaIm` -/

noncomputable def tmClSc :
    TM2Spec clogEnc int2Enc
      (fun s : ClogS => sinCosFixed ((s.2.2.2.1 : ℤ) * s.1.1 * ((2 ^ s.1.2.1 : ℕ) : ℤ)) s.1.2.2) :=
  let mM := TM2Spec.comp tmClP_m tmNatToInt
  let mMPhi := TM2Spec.comp (TM2Spec.pair mM tmClP_phi) tmIntMul
  let mArg := TM2Spec.comp (TM2Spec.pair mMPhi tmClP_g) tmIntShiftL
  TM2Spec.comp (TM2Spec.pair mArg tmClP_B') tmSinCosFixed

lemma tmClSc_cost (s : ClogS) :
    tmClSc.timeOf s ≤ 2 * 10 ^ 28 * clogL s ^ 3 + 2 * 10 ^ 28 ∧
    tmClSc.spaceOf s ≤ 10 ^ 12 * clogL s + 10 ^ 12 := by
  set L := clogL s
  have hLdef : L = s.1.2.1 + s.1.2.2 + (natEnc s.1.1.natAbs).length +
      (natEnc s.2.1.1.natAbs).length + (natEnc s.2.1.2.natAbs).length +
      (natEnc s.2.2.1).length + (natEnc s.2.2.2.1).length + (natEnc s.2.2.2.2).length + 1 := rfl
  have hL1 : 1 ≤ L := by omega
  have hLsq : L ≤ L ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left L hL1
  have hLcu : L ^ 2 ≤ L ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right (L ^ 2) hL1
  have hL_cu : L ≤ L ^ 3 := le_trans hLsq hLcu
  have hsL : (clogEnc s).length ≤ 30 * L + 50 := (clog_sub_lens s).1
  have hgL := natEnc_length_le_self s.1.2.1; have hB'L := natEnc_length_le_self s.1.2.2
  have hmPhiL : (natEnc ((s.2.2.2.1 : ℤ) * s.1.1).natAbs).length ≤ L := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]; exact le_trans (natEnc_length_mul_le _ _) (by omega)
  have hArgL : (natEnc ((s.2.2.2.1 : ℤ) * s.1.1 * ((2 ^ s.1.2.1 : ℕ) : ℤ)).natAbs).length ≤ 2 * L := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact le_trans (natEnc_length_mul_two_pow_le _ _) (by omega)
  have hscCap := sinCosFixed_natAbs_le ((s.2.2.2.1 : ℤ) * s.1.1 * ((2 ^ s.1.2.1 : ℕ) : ℤ)) s.1.2.2
  have hsc1L : (natEnc (sinCosFixed ((s.2.2.2.1 : ℤ) * s.1.1 * ((2 ^ s.1.2.1 : ℕ) : ℤ)) s.1.2.2).1.natAbs).length ≤ s.1.2.2 + 2 :=
    le_trans (natEnc_length_mono hscCap.1) (natEnc_length_two_pow_le _)
  have hsc2L : (natEnc (sinCosFixed ((s.2.2.2.1 : ℤ) * s.1.1 * ((2 ^ s.1.2.1 : ℕ) : ℤ)) s.1.2.2).2.natAbs).length ≤ s.1.2.2 + 2 :=
    le_trans (natEnc_length_mono hscCap.2) (natEnc_length_two_pow_le _)
  have hLL_MPhi := lin_le_2000 hL_cu (a := (clogEnc s).length)
    (b := (int2Enc ((s.2.2.2.1 : ℤ), s.1.1)).length) (c := (intBitEnc ((s.2.2.2.1 : ℤ) * s.1.1)).length)
    (by omega) (by simp only [int2Enc, pairBitEnc_length, intBitEnc_length, Int.natAbs_natCast]; omega)
    (by rw [intBitEnc_length]; omega)
  have hLL_ArgP := lin_le_2000 hL_cu (a := (clogEnc s).length)
    (b := (intBitEnc ((s.2.2.2.1 : ℤ) * s.1.1)).length) (c := (natEnc s.1.2.1).length)
    (by omega) (by rw [intBitEnc_length]; omega) (by omega)
  have hLL_Arg := lin_le_2000 hL_cu (a := (clogEnc s).length)
    (b := (pairBitEnc intBitEnc natEnc ((s.2.2.2.1 : ℤ) * s.1.1, s.1.2.1)).length)
    (c := (intBitEnc ((s.2.2.2.1 : ℤ) * s.1.1 * ((2 ^ s.1.2.1 : ℕ) : ℤ))).length)
    (by omega) (by simp only [pairBitEnc_length, intBitEnc_length]; omega) (by rw [intBitEnc_length]; omega)
  have hLL_ScIn := lin_le_2000 hL_cu (a := (clogEnc s).length)
    (b := (intBitEnc ((s.2.2.2.1 : ℤ) * s.1.1 * ((2 ^ s.1.2.1 : ℕ) : ℤ))).length) (c := (natEnc s.1.2.2).length)
    (by omega) (by rw [intBitEnc_length]; omega) (by omega)
  have hLL_Sc := lin_le_2000 hL_cu (a := (clogEnc s).length)
    (b := (pairBitEnc intBitEnc natEnc (((s.2.2.2.1 : ℤ) * s.1.1 * ((2 ^ s.1.2.1 : ℕ) : ℤ)), s.1.2.2)).length)
    (c := (int2Enc (sinCosFixed ((s.2.2.2.1 : ℤ) * s.1.1 * ((2 ^ s.1.2.1 : ℕ) : ℤ)) s.1.2.2)).length)
    (by omega) (by simp only [pairBitEnc_length, intBitEnc_length]; omega)
    (by simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega)
  set mM := TM2Spec.comp tmClP_m tmNatToInt
  set mMPhiP := TM2Spec.pair mM tmClP_phi
  set mMPhi := TM2Spec.comp mMPhiP tmIntMul
  set mArgP := TM2Spec.pair mMPhi tmClP_g
  set mArg := TM2Spec.comp mArgP tmIntShiftL
  set mScIn := TM2Spec.pair mArg tmClP_B'
  have hM : mM.timeOf s ≤ 10 ^ 5 * L + 10 ^ 5 ∧ mM.spaceOf s ≤ 8000 * L + 8000 :=
    comp_ts_big (c₂ := 50) (s₂ := 50) (cT := 10 ^ 5) (cS := 8000) tmClP_m tmNatToInt s (tmClP_m_cost s)
      ⟨le_trans (tmNatToInt_cost s.2.2.2.1).1 (by omega), le_trans (tmNatToInt_cost s.2.2.2.1).2 (by omega)⟩
      (by rw [intBitEnc_length, Int.natAbs_natCast]; omega)
      (by rw [intBitEnc_length, Int.natAbs_natCast]; omega) (by norm_num) (by norm_num)
  have hMPhiP0 := pair_ts_big (cT := 3 * 10 ^ 5) (cS := 12 * 10 ^ 3) mM tmClP_phi s hM (tmClP_phi_cost s)
    (by rw [intBitEnc_length, intBitEnc_length, Int.natAbs_natCast]; omega)
    (by rw [intBitEnc_length, intBitEnc_length, Int.natAbs_natCast]; omega) (by norm_num) (by norm_num)
  have hMPhiP : mMPhiP.timeOf s ≤ 3 * 10 ^ 5 * L ^ 3 + 3 * 10 ^ 5 ∧ mMPhiP.spaceOf s ≤ 12 * 10 ^ 3 * L + 12 * 10 ^ 3 :=
    ⟨le_trans hMPhiP0.1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hL_cu) _), hMPhiP0.2⟩
  have hMul0 := tmIntMul_cost ((s.2.2.2.1 : ℤ), s.1.1); dsimp only at hMul0
  have hMulW : (natEnc (s.2.2.2.1 : ℤ).natAbs).length + (natEnc s.1.1.natAbs).length + 1 ≤ 1 * L := by
    rw [Int.natAbs_natCast]; omega
  have hMul : tmIntMul.timeOf ((s.2.2.2.1 : ℤ), s.1.1) ≤ 10 ^ 8 * L ^ 3 + 10 ^ 8 ∧
      tmIntMul.spaceOf ((s.2.2.2.1 : ℤ), s.1.1) ≤ 2 * 10 ^ 4 * L + 2 * 10 ^ 4 :=
    ⟨le_trans hMul0.1 (scale_sq_to_cube_le hL1 hMulW (by norm_num) (by norm_num)),
     le_trans hMul0.2 (scale_lin_le hMulW (by norm_num) (by norm_num))⟩
  have hMPhi : mMPhi.timeOf s ≤ 3 * 10 ^ 8 * L ^ 3 + 3 * 10 ^ 8 ∧ mMPhi.spaceOf s ≤ 4 * 10 ^ 4 * L + 4 * 10 ^ 4 :=
    comp_ts_big (c₂ := 10 ^ 8) (s₂ := 2 * 10 ^ 4) (cT := 3 * 10 ^ 8) (cS := 4 * 10 ^ 4) mMPhiP tmIntMul s hMPhiP hMul
      hLL_MPhi.1 hLL_MPhi.2.1 (by norm_num) (by norm_num)
  have hGcu : tmClP_g.timeOf s ≤ 15000 * L ^ 3 + 15000 ∧ tmClP_g.spaceOf s ≤ 4000 * L + 4000 :=
    ⟨le_trans (tmClP_g_cost s).1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hL_cu) _), (tmClP_g_cost s).2⟩
  have hArgP : mArgP.timeOf s ≤ 7 * 10 ^ 8 * L ^ 3 + 7 * 10 ^ 8 ∧ mArgP.spaceOf s ≤ 5 * 10 ^ 4 * L + 5 * 10 ^ 4 :=
    pair_ts_big (cT := 7 * 10 ^ 8) (cS := 5 * 10 ^ 4) mMPhi tmClP_g s hMPhi hGcu
      hLL_ArgP.2.2.1 hLL_ArgP.2.2.2 (by norm_num) (by norm_num)
  have hSh0 := tmIntShiftL_cost ((s.2.2.2.1 : ℤ) * s.1.1, s.1.2.1); dsimp only at hSh0
  have hShProd : (s.1.2.1 + 1) * ((natEnc ((s.2.2.2.1 : ℤ) * s.1.1).natAbs).length + s.1.2.1 + 1) ≤ 4 * L ^ 2 := by
    have h1 : s.1.2.1 + 1 ≤ L := by omega
    have h2 : (natEnc ((s.2.2.2.1 : ℤ) * s.1.1).natAbs).length + s.1.2.1 + 1 ≤ 2 * L := by omega
    have h3 : L * (2 * L) = 2 * L ^ 2 := (fun n : ℕ => by ring) L
    exact le_trans (Nat.mul_le_mul h1 h2) (by rw [h3]; exact Nat.mul_le_mul_right _ (by norm_num))
  have hSh : tmIntShiftL.timeOf ((s.2.2.2.1 : ℤ) * s.1.1, s.1.2.1) ≤ 10 ^ 7 * L ^ 3 + 10 ^ 7 ∧
      tmIntShiftL.spaceOf ((s.2.2.2.1 : ℤ) * s.1.1, s.1.2.1) ≤ 10 ^ 4 * L + 10 ^ 4 :=
    ⟨le_trans hSh0.1 (Nat.add_le_add (le_trans (Nat.mul_le_mul_left _ (le_trans hShProd (Nat.mul_le_mul_left 4 hLcu)))
        (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right (L ^ 3) (by norm_num))) (by norm_num)),
     le_trans hSh0.2 (by omega)⟩
  have hArg : mArg.timeOf s ≤ 2 * 10 ^ 9 * L ^ 3 + 2 * 10 ^ 9 ∧ mArg.spaceOf s ≤ 7 * 10 ^ 4 * L + 7 * 10 ^ 4 :=
    comp_ts_big (c₂ := 10 ^ 7) (s₂ := 10 ^ 4) (cT := 2 * 10 ^ 9) (cS := 7 * 10 ^ 4) mArgP tmIntShiftL s hArgP hSh
      hLL_Arg.1 hLL_Arg.2.1 (by norm_num) (by norm_num)
  have hB'cu : tmClP_B'.timeOf s ≤ 15000 * L ^ 3 + 15000 ∧ tmClP_B'.spaceOf s ≤ 4000 * L + 4000 :=
    ⟨le_trans (tmClP_B'_cost s).1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hL_cu) _), (tmClP_B'_cost s).2⟩
  have hScIn : mScIn.timeOf s ≤ 5 * 10 ^ 9 * L ^ 3 + 5 * 10 ^ 9 ∧ mScIn.spaceOf s ≤ 8 * 10 ^ 4 * L + 8 * 10 ^ 4 :=
    pair_ts_big (cT := 5 * 10 ^ 9) (cS := 8 * 10 ^ 4) mArg tmClP_B' s hArg hB'cu
      hLL_ScIn.2.2.1 hLL_ScIn.2.2.2 (by norm_num) (by norm_num)
  have hSc0 := tmSinCosFixed_cost (((s.2.2.2.1 : ℤ) * s.1.1 * ((2 ^ s.1.2.1 : ℕ) : ℤ)), s.1.2.2); dsimp only at hSc0
  have hScN : s.1.2.2 + (natEnc ((s.2.2.2.1 : ℤ) * s.1.1 * ((2 ^ s.1.2.1 : ℕ) : ℤ)).natAbs).length + 1 ≤ 3 * L := by omega
  have hSc : tmSinCosFixed.timeOf (((s.2.2.2.1 : ℤ) * s.1.1 * ((2 ^ s.1.2.1 : ℕ) : ℤ)), s.1.2.2) ≤ 9 * 10 ^ 27 * L ^ 3 + 9 * 10 ^ 27 ∧
      tmSinCosFixed.spaceOf (((s.2.2.2.1 : ℤ) * s.1.1 * ((2 ^ s.1.2.1 : ℕ) : ℤ)), s.1.2.2) ≤ 6 * 10 ^ 11 * L + 6 * 10 ^ 11 :=
    ⟨le_trans hSc0.1 (scale_cube_le hScN (by norm_num) (by norm_num)),
     le_trans hSc0.2 (scale_lin_le hScN (by norm_num) (by norm_num))⟩
  dsimp only [tmClSc]
  exact comp_ts_big (c₂ := 9 * 10 ^ 27) (s₂ := 6 * 10 ^ 11) (cT := 2 * 10 ^ 28) (cS := 10 ^ 12)
    mScIn tmSinCosFixed s hScIn hSc hLL_Sc.1 hLL_Sc.2.1 (by norm_num) (by norm_num)

attribute [irreducible] tmClSc

noncomputable def tmClDeltaRe :
    TM2Spec clogEnc intBitEnc (fun s : ClogS =>
      Int.fdiv (Int.fdiv ((s.2.2.1 : ℤ) * (sinCosFixed ((s.2.2.2.1 : ℤ) * s.1.1 * ((2 ^ s.1.2.1 : ℕ) : ℤ)) s.1.2.2).1)
        ((2 ^ s.1.2.2 : ℕ) : ℤ)) (s.2.2.2.1 : ℤ)) :=
  let mPm := TM2Spec.comp tmClP_pm tmNatToInt
  let mC := TM2Spec.comp tmClSc (TM2Spec.fst intBitEnc intBitEnc)
  let mQ1 := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mPm mC) tmClP_B') tmIntScaleMul
  let mM := TM2Spec.comp tmClP_m tmNatToInt
  TM2Spec.comp (TM2Spec.pair mQ1 mM) tmIntDivFloor

noncomputable def tmClDeltaIm :
    TM2Spec clogEnc intBitEnc (fun s : ClogS =>
      Int.fdiv (Int.fdiv ((s.2.2.1 : ℤ) * (sinCosFixed ((s.2.2.2.1 : ℤ) * s.1.1 * ((2 ^ s.1.2.1 : ℕ) : ℤ)) s.1.2.2).2)
        ((2 ^ s.1.2.2 : ℕ) : ℤ)) (s.2.2.2.1 : ℤ)) :=
  let mPm := TM2Spec.comp tmClP_pm tmNatToInt
  let mS := TM2Spec.comp tmClSc (TM2Spec.snd intBitEnc intBitEnc)
  let mQ1 := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mPm mS) tmClP_B') tmIntScaleMul
  let mM := TM2Spec.comp tmClP_m tmNatToInt
  TM2Spec.comp (TM2Spec.pair mQ1 mM) tmIntDivFloor

private lemma tmClDelta_from_proj (s : ClogS) (v : ClogS → ℤ)
    (mV : TM2Spec clogEnc intBitEnc v)
    (hvCap : (v s).natAbs ≤ 2 ^ (s.1.2.2 + 1))
    (hmV : mV.timeOf s ≤ 5 * 10 ^ 28 * clogL s ^ 3 + 5 * 10 ^ 28 ∧
      mV.spaceOf s ≤ 11 * 10 ^ 11 * clogL s + 11 * 10 ^ 11) :
    let mPm := TM2Spec.comp tmClP_pm tmNatToInt
    let mQ1 := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mPm mV) tmClP_B') tmIntScaleMul
    let mM := TM2Spec.comp tmClP_m tmNatToInt
    (TM2Spec.comp (TM2Spec.pair mQ1 mM) tmIntDivFloor).timeOf s ≤ 3 * 10 ^ 30 * clogL s ^ 3 + 3 * 10 ^ 30 ∧
    (TM2Spec.comp (TM2Spec.pair mQ1 mM) tmIntDivFloor).spaceOf s ≤ 2 * 10 ^ 12 * clogL s + 2 * 10 ^ 12 := by
  set L := clogL s
  have hLdef : L = s.1.2.1 + s.1.2.2 + (natEnc s.1.1.natAbs).length +
      (natEnc s.2.1.1.natAbs).length + (natEnc s.2.1.2.natAbs).length +
      (natEnc s.2.2.1).length + (natEnc s.2.2.2.1).length + (natEnc s.2.2.2.2).length + 1 := rfl
  have hL1 : 1 ≤ L := by omega
  have hLsq : L ≤ L ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left L hL1
  have hLcu : L ^ 2 ≤ L ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right (L ^ 2) hL1
  have hL_cu : L ≤ L ^ 3 := le_trans hLsq hLcu
  have hsL : (clogEnc s).length ≤ 30 * L + 50 := (clog_sub_lens s).1
  have hB'L := natEnc_length_le_self s.1.2.2
  have hvL : (natEnc (v s).natAbs).length ≤ s.1.2.2 + 2 :=
    le_trans (natEnc_length_mono hvCap) (natEnc_length_two_pow_le _)
  set q1 := Int.fdiv ((s.2.2.1 : ℤ) * v s) ((2 ^ s.1.2.2 : ℕ) : ℤ)
  have hq1L : (natEnc q1.natAbs).length ≤ 3 * L := by
    have h1 : (natEnc q1.natAbs).length ≤ (natEnc ((s.2.2.1 : ℤ) * v s).natAbs).length + 1 :=
      natEnc_length_intShiftR_le ((s.2.2.1 : ℤ) * v s) s.1.2.2
    have h2 : (natEnc ((s.2.2.1 : ℤ) * v s).natAbs).length ≤ (natEnc s.2.2.1).length + (natEnc (v s).natAbs).length := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]; exact natEnc_length_mul_le _ _
    omega
  have hdL : (natEnc (Int.fdiv q1 (s.2.2.2.1 : ℤ)).natAbs).length ≤ (natEnc s.2.2.1).length + 4 :=
    clog_delta_len_le s.2.2.1 s.1.2.2 s.2.2.2.1 (v s) hvCap
  have l2 := lin_le_2000 hL_cu (a := (clogEnc s).length) (b := (intBitEnc (s.2.2.1 : ℤ)).length) (c := (intBitEnc (v s)).length)
    (by omega) (by rw [intBitEnc_length, Int.natAbs_natCast]; omega) (by rw [intBitEnc_length]; omega)
  have l3 := lin_le_2000 hL_cu (a := (clogEnc s).length) (b := (int2Enc ((s.2.2.1 : ℤ), v s)).length) (c := (natEnc s.1.2.2).length)
    (by omega) (by simp only [int2Enc, pairBitEnc_length, intBitEnc_length, Int.natAbs_natCast]; omega) (by omega)
  have l4 := lin_le_2000 hL_cu (a := (clogEnc s).length)
    (b := (pairBitEnc int2Enc natEnc (((s.2.2.1 : ℤ), v s), s.1.2.2)).length) (c := (intBitEnc q1).length)
    (by omega) (by simp only [int2Enc, pairBitEnc_length, intBitEnc_length, Int.natAbs_natCast]; omega) (by rw [intBitEnc_length]; omega)
  have l5 := lin_le_2000 hL_cu (a := (clogEnc s).length) (b := (intBitEnc q1).length) (c := (intBitEnc (s.2.2.2.1 : ℤ)).length)
    (by omega) (by rw [intBitEnc_length]; omega) (by rw [intBitEnc_length, Int.natAbs_natCast]; omega)
  have l6 := lin_le_2000 hL_cu (a := (clogEnc s).length)
    (b := (int2Enc (q1, (s.2.2.2.1 : ℤ))).length) (c := (intBitEnc (Int.fdiv q1 (s.2.2.2.1 : ℤ))).length)
    (by omega) (by simp only [int2Enc, pairBitEnc_length, intBitEnc_length, Int.natAbs_natCast]; omega) (by rw [intBitEnc_length]; omega)
  have hSM : tmIntScaleMul.timeOf (((s.2.2.1 : ℤ), v s), s.1.2.2) ≤ 4 * 10 ^ 9 * L ^ 3 + 4 * 10 ^ 9 ∧
      tmIntScaleMul.spaceOf (((s.2.2.1 : ℤ), v s), s.1.2.2) ≤ 10 ^ 5 * L + 10 ^ 5 := by
    have h0 := tmIntScaleMul_cost (((s.2.2.1 : ℤ), v s), s.1.2.2); dsimp only at h0
    have hW4 : (natEnc (s.2.2.1 : ℤ).natAbs).length + (natEnc (v s).natAbs).length + (natEnc s.1.2.2).length + 1 ≤ 4 * L := by
      rw [Int.natAbs_natCast]; omega
    exact ⟨le_trans h0.1 (scale_sq_to_cube_le hL1 hW4 (by norm_num) (by norm_num)),
           le_trans h0.2 (scale_lin_le hW4 (by norm_num) (by norm_num))⟩
  have hDF : tmIntDivFloor.timeOf (q1, (s.2.2.2.1 : ℤ)) ≤ 4 * 10 ^ 11 * L ^ 3 + 4 * 10 ^ 11 ∧
      tmIntDivFloor.spaceOf (q1, (s.2.2.2.1 : ℤ)) ≤ 5 * 10 ^ 5 * L + 5 * 10 ^ 5 := by
    have h0 := tmIntDivFloor_cost (q1, (s.2.2.2.1 : ℤ)); dsimp only at h0
    have hW4 : (natEnc q1.natAbs).length + (natEnc (s.2.2.2.1 : ℤ).natAbs).length + 1 ≤ 4 * L := by
      rw [Int.natAbs_natCast]; omega
    exact ⟨le_trans h0.1 (scale_sq_to_cube_le hL1 hW4 (by norm_num) (by norm_num)),
           le_trans h0.2 (scale_lin_le hW4 (by norm_num) (by norm_num))⟩
  set mPm := TM2Spec.comp tmClP_pm tmNatToInt
  set mM := TM2Spec.comp tmClP_m tmNatToInt
  set mP1 := TM2Spec.pair mPm mV
  set mP2 := TM2Spec.pair mP1 tmClP_B'
  set mQ1 := TM2Spec.comp mP2 tmIntScaleMul
  set mP3 := TM2Spec.pair mQ1 mM
  have hPm0 := comp_ts_big (c₂ := 50) (s₂ := 50) (cT := 4 * 10 ^ 4) (cS := 6000) tmClP_pm tmNatToInt s (tmClP_pm_cost s)
    ⟨le_trans (tmNatToInt_cost s.2.2.1).1 (by omega), le_trans (tmNatToInt_cost s.2.2.1).2 (by omega)⟩
    (by rw [intBitEnc_length, Int.natAbs_natCast]; omega) (by rw [intBitEnc_length, Int.natAbs_natCast]; omega) (by norm_num) (by norm_num)
  have hPm : mPm.timeOf s ≤ 4 * 10 ^ 4 * L ^ 3 + 4 * 10 ^ 4 ∧ mPm.spaceOf s ≤ 6000 * L + 6000 :=
    ⟨le_trans hPm0.1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hL_cu) _), hPm0.2⟩
  have hM0 := comp_ts_big (c₂ := 50) (s₂ := 50) (cT := 10 ^ 5) (cS := 8000) tmClP_m tmNatToInt s (tmClP_m_cost s)
    ⟨le_trans (tmNatToInt_cost s.2.2.2.1).1 (by omega), le_trans (tmNatToInt_cost s.2.2.2.1).2 (by omega)⟩
    (by rw [intBitEnc_length, Int.natAbs_natCast]; omega) (by rw [intBitEnc_length, Int.natAbs_natCast]; omega) (by norm_num) (by norm_num)
  have hM : mM.timeOf s ≤ 10 ^ 5 * L ^ 3 + 10 ^ 5 ∧ mM.spaceOf s ≤ 8000 * L + 8000 :=
    ⟨le_trans hM0.1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hL_cu) _), hM0.2⟩
  have hB'cu : tmClP_B'.timeOf s ≤ 15000 * L ^ 3 + 15000 ∧ tmClP_B'.spaceOf s ≤ 4000 * L + 4000 :=
    ⟨le_trans (tmClP_B'_cost s).1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hL_cu) _), (tmClP_B'_cost s).2⟩
  have hP1 := pair_ts_big (cT := 11 * 10 ^ 28) (cS := 12 * 10 ^ 11) mPm mV s hPm hmV l2.2.2.1 l2.2.2.2 (by norm_num) (by norm_num)
  have hP2 := pair_ts_big (cT := 23 * 10 ^ 28) (cS := 13 * 10 ^ 11) mP1 tmClP_B' s hP1 hB'cu l3.2.2.1 l3.2.2.2 (by norm_num) (by norm_num)
  have hQ1 := comp_ts_big (c₂ := 4 * 10 ^ 9) (s₂ := 10 ^ 5) (cT := 5 * 10 ^ 29) (cS := 14 * 10 ^ 11)
    mP2 tmIntScaleMul s hP2 hSM l4.1 l4.2.1 (by norm_num) (by norm_num)
  have hP3 := pair_ts_big (cT := 11 * 10 ^ 29) (cS := 15 * 10 ^ 11) mQ1 mM s hQ1 hM l5.2.2.1 l5.2.2.2 (by norm_num) (by norm_num)
  exact comp_ts_big (c₂ := 4 * 10 ^ 11) (s₂ := 5 * 10 ^ 5) (cT := 3 * 10 ^ 30) (cS := 2 * 10 ^ 12)
    mP3 tmIntDivFloor s hP3 hDF l6.1 l6.2.1 (by norm_num) (by norm_num)

lemma tmClDeltaRe_cost (s : ClogS) :
    tmClDeltaRe.timeOf s ≤ 3 * 10 ^ 30 * clogL s ^ 3 + 3 * 10 ^ 30 ∧
    tmClDeltaRe.spaceOf s ≤ 2 * 10 ^ 12 * clogL s + 2 * 10 ^ 12 := by
  set L := clogL s
  have hLdef : L = s.1.2.1 + s.1.2.2 + (natEnc s.1.1.natAbs).length +
      (natEnc s.2.1.1.natAbs).length + (natEnc s.2.1.2.natAbs).length +
      (natEnc s.2.2.1).length + (natEnc s.2.2.2.1).length + (natEnc s.2.2.2.2).length + 1 := rfl
  have hL_cu : L ≤ L ^ 3 := clogL_le_cube s
  have hsL : (clogEnc s).length ≤ 30 * L + 50 := (clog_sub_lens s).1
  set sc := sinCosFixed ((s.2.2.2.1 : ℤ) * s.1.1 * ((2 ^ s.1.2.1 : ℕ) : ℤ)) s.1.2.2
  have hscCap : sc.1.natAbs ≤ 2 ^ (s.1.2.2 + 1) ∧ sc.2.natAbs ≤ 2 ^ (s.1.2.2 + 1) := sinCosFixed_natAbs_le _ _
  have hsc1L : (natEnc sc.1.natAbs).length ≤ s.1.2.2 + 2 := le_trans (natEnc_length_mono hscCap.1) (natEnc_length_two_pow_le _)
  have hsc2L : (natEnc sc.2.natAbs).length ≤ s.1.2.2 + 2 := le_trans (natEnc_length_mono hscCap.2) (natEnc_length_two_pow_le _)
  have l1 := lin_le_2000 hL_cu (a := (clogEnc s).length) (b := (int2Enc sc).length) (c := (intBitEnc sc.1).length)
    (by omega) (by simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by rw [intBitEnc_length]; omega)
  have hFst : (TM2Spec.fst intBitEnc intBitEnc).timeOf sc ≤ 500 * L ^ 3 + 500 ∧
      (TM2Spec.fst intBitEnc intBitEnc).spaceOf sc ≤ 200 * L + 200 := by
    rw [tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf]; simp only [intBitEnc_length]
    exact ⟨le_trans (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left 500 hL_cu) _), by omega⟩
  have hC := comp_ts_big (c₂ := 500) (s₂ := 200) (cT := 5 * 10 ^ 28) (cS := 11 * 10 ^ 11)
    tmClSc (TM2Spec.fst intBitEnc intBitEnc) s (tmClSc_cost s) hFst l1.1 l1.2.1 (by norm_num) (by norm_num)
  dsimp only [tmClDeltaRe]
  exact tmClDelta_from_proj s _ (TM2Spec.comp tmClSc (TM2Spec.fst intBitEnc intBitEnc)) hscCap.1 hC

lemma tmClDeltaIm_cost (s : ClogS) :
    tmClDeltaIm.timeOf s ≤ 3 * 10 ^ 30 * clogL s ^ 3 + 3 * 10 ^ 30 ∧
    tmClDeltaIm.spaceOf s ≤ 2 * 10 ^ 12 * clogL s + 2 * 10 ^ 12 := by
  set L := clogL s
  have hLdef : L = s.1.2.1 + s.1.2.2 + (natEnc s.1.1.natAbs).length +
      (natEnc s.2.1.1.natAbs).length + (natEnc s.2.1.2.natAbs).length +
      (natEnc s.2.2.1).length + (natEnc s.2.2.2.1).length + (natEnc s.2.2.2.2).length + 1 := rfl
  have hL_cu : L ≤ L ^ 3 := clogL_le_cube s
  have hsL : (clogEnc s).length ≤ 30 * L + 50 := (clog_sub_lens s).1
  set sc := sinCosFixed ((s.2.2.2.1 : ℤ) * s.1.1 * ((2 ^ s.1.2.1 : ℕ) : ℤ)) s.1.2.2
  have hscCap : sc.1.natAbs ≤ 2 ^ (s.1.2.2 + 1) ∧ sc.2.natAbs ≤ 2 ^ (s.1.2.2 + 1) := sinCosFixed_natAbs_le _ _
  have hsc1L : (natEnc sc.1.natAbs).length ≤ s.1.2.2 + 2 := le_trans (natEnc_length_mono hscCap.1) (natEnc_length_two_pow_le _)
  have hsc2L : (natEnc sc.2.natAbs).length ≤ s.1.2.2 + 2 := le_trans (natEnc_length_mono hscCap.2) (natEnc_length_two_pow_le _)
  have l1 := lin_le_2000 hL_cu (a := (clogEnc s).length) (b := (int2Enc sc).length) (c := (intBitEnc sc.2).length)
    (by omega) (by simp only [int2Enc, pairBitEnc_length, intBitEnc_length]; omega) (by rw [intBitEnc_length]; omega)
  have hSnd : (TM2Spec.snd intBitEnc intBitEnc).timeOf sc ≤ 500 * L ^ 3 + 500 ∧
      (TM2Spec.snd intBitEnc intBitEnc).spaceOf sc ≤ 200 * L + 200 := by
    rw [tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf]; simp only [intBitEnc_length]
    exact ⟨le_trans (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left 500 hL_cu) _), by omega⟩
  have hS := comp_ts_big (c₂ := 500) (s₂ := 200) (cT := 5 * 10 ^ 28) (cS := 11 * 10 ^ 11)
    tmClSc (TM2Spec.snd intBitEnc intBitEnc) s (tmClSc_cost s) hSnd l1.1 l1.2.1 (by norm_num) (by norm_num)
  dsimp only [tmClDeltaIm]
  exact tmClDelta_from_proj s _ (TM2Spec.comp tmClSc (TM2Spec.snd intBitEnc intBitEnc)) hscCap.2 hS

attribute [irreducible] tmClDeltaRe tmClDeltaIm

end PrimeDirichletTM2.TM2.ArithSubroutines.Transcendentals
