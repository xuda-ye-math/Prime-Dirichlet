import PrimeDirichletTM2.AffineCounting.GoldbachMobiusStepTM2

/-!
# Goldbach `M^2` Möbius Inversion Loop Machine (`GoldbachMobiusTM2`)

Builds the bounded `M^2`-iteration Goldbach Möbius inversion loop `tmGmbLoop` and the core
`FinTM2` machine `tmGoldbachPrefixCore` computing `goldbachPrefix x.N x.N₀` from
`gmbKeyEnc x = nat2Enc (x.N, x.N₀)` in bit time `≤ At * M^dt * 2^(c_t * M / √(log M))` and
working space `≤ As * M^ds`.
-/

open Turing Computability StateTransition BigOperators Finset
open scoped Classical
open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory PrimeDirichletTM2.QuadratureMath
open PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines
open PrimeDirichletTM2.TM2.BTNEngine PrimeDirichletTM2.TM2.ArithSubroutines

namespace PrimeDirichletTM2.TM2.AffineCounting

set_option Elab.async false

/-! ## Section 1: Bounded `M^2` Goldbach Möbius Inversion Loop (`tmGmbLoop`) -/

noncomputable def gmbFinal (s : GmbState) : ℤ × ℕ :=
  (s.val.2.2.2.2 + ∑ k ∈ Finset.Ico s.val.2.2.1 (s.val.1.M * s.val.1.M), gmbTermRaw s.val.1 k,
   (L_M s.val.1.M) ^ 2)

lemma gmbFinal_length_le (s0 : GmbState) :
    let M := s0.val.1.M
    let W0 := 24 * (M + (natEnc s0.val.2.2.1).length + (intBitEnc s0.val.2.2.2.2).length)
    (mobInvOutEnc (gmbFinal s0)).length ≤ 10 * W0 := by
  intro M W0
  have hM3 : 3 ≤ M := goldbachPrefixInput_M_ge_3 s0.val.1
  have hM2_2 : M * M ≤ 2 ^ (2 * M) := by
    have hm2 : M ≤ 2 ^ M := le_of_lt Nat.lt_two_pow_self
    calc M * M ≤ 2 ^ M * 2 ^ M := Nat.mul_le_mul hm2 hm2
      _ = 2 ^ (2 * M) := by rw [← pow_add, two_mul]
  have hSum_le : (∑ k ∈ Finset.Ico s0.val.2.2.1 (M * M), gmbTermRaw s0.val.1 k).natAbs ≤
      2 ^ (11 * M) := by
    have hcard : (Finset.Ico s0.val.2.2.1 (M * M)).card ≤ M * M := by rw [Nat.card_Ico]; omega
    have htri : ∀ s : Finset ℕ, (∑ k ∈ s, gmbTermRaw s0.val.1 k).natAbs ≤
        ∑ k ∈ s, (gmbTermRaw s0.val.1 k).natAbs := by
      intro s
      refine Finset.induction_on s (by simp) (fun a s ha ih => ?_)
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)
    calc (∑ k ∈ Finset.Ico s0.val.2.2.1 (M * M), gmbTermRaw s0.val.1 k).natAbs
        ≤ ∑ k ∈ Finset.Ico s0.val.2.2.1 (M * M), (gmbTermRaw s0.val.1 k).natAbs := htri _
      _ ≤ ∑ _k ∈ Finset.Ico s0.val.2.2.1 (M * M), 2 ^ (9 * M) :=
            Finset.sum_le_sum fun k _ => gmbTermRaw_natAbs_le s0.val.1 k
      _ = (Finset.Ico s0.val.2.2.1 (M * M)).card * 2 ^ (9 * M) := by simp
      _ ≤ 2 ^ (2 * M) * 2 ^ (9 * M) := Nat.mul_le_mul_right _ (le_trans hcard hM2_2)
      _ = 2 ^ (11 * M) := by rw [← pow_add]; congr 1; ring
  have hAccL : (intBitEnc (gmbFinal s0).1).length ≤ (intBitEnc s0.val.2.2.2.2).length + 11 * M + 3 := by
    unfold gmbFinal; dsimp only
    have h1 := Int.natAbs_add_le s0.val.2.2.2.2 (∑ k ∈ Finset.Ico s0.val.2.2.1 (M * M), gmbTermRaw s0.val.1 k)
    have h2 := le_trans (natEnc_length_mono h1) (natEnc_length_add_le _ _)
    have h3 := natEnc_length_le_of_le_two_pow hSum_le
    rw [intBitEnc_length, intBitEnc_length]; dsimp only [M] at h2 h3 ⊢; omega
  have hL2L : (natEnc ((L_M M) ^ 2)).length ≤ 4 * M + 1 := by
    have hL2 : (L_M M) ^ 2 ≤ 2 ^ (4 * M) := by
      calc (L_M M) ^ 2 ≤ (2 ^ (2 * M)) ^ 2 := Nat.pow_le_pow_left (L_M_le_two_pow_two_mul M) 2
        _ = 2 ^ (4 * M) := by rw [← pow_mul]; congr 1; ring
    exact natEnc_length_le_of_le_two_pow hL2
  simp only [mobInvOutEnc, pairBitEnc_length]
  have h2eq : (gmbFinal s0).2 = (L_M M) ^ 2 := rfl
  rw [h2eq]
  dsimp only [W0]; omega

private def gmbW0 (s0 : GmbState) : ℕ :=
  24 * (s0.val.1.M + (natEnc s0.val.2.2.1).length + (intBitEnc s0.val.2.2.2.2).length)

private noncomputable def gmbLoopStepT (ora : GoldbachEvalOracleTM2) (s0 : GmbState) : ℕ :=
  6 * (gmbW0 s0 ^ gmbStepDt ora * expBudget ora.c_t (gmbStepAt ora) 0 s0.val.1.M) +
    1200 * gmbW0 s0 + 40

private noncomputable def gmbLoopStepS (ora : GoldbachEvalOracleTM2) (s0 : GmbState) : ℕ :=
  gmbStepAs ora * gmbW0 s0 ^ gmbStepDs ora + 600 * gmbW0 s0 + 40

private lemma gmbStepOut_length_le (s0 s : GmbState) (_hx : s.val.1 = s0.val.1)
    (hWs : gmbW s ≤ gmbW0 s0) :
    (match gmbStepFn s with
      | .inl x' => (gmbStateEnc x').length
      | .inr b => (mobInvOutEnc b).length) ≤ 100 * gmbW0 s0 := by
  have hM3 : 3 ≤ s.val.1.M := goldbachPrefixInput_M_ge_3 s.val.1
  have hMW : s.val.1.M ≤ gmbW s := gmbW_ge_M s
  have hW3 : 3 ≤ gmbW s := gmbW_ge_3 s
  have hL2_L : (natEnc s.val.2.1.2.2).length ≤ 4 * s.val.1.M + 1 := by
    rw [s.property.2.2.1]
    have hL2 : (L_M s.val.1.M) ^ 2 ≤ 2 ^ (4 * s.val.1.M) := by
      calc (L_M s.val.1.M) ^ 2 ≤ (2 ^ (2 * s.val.1.M)) ^ 2 := Nat.pow_le_pow_left (L_M_le_two_pow_two_mul _) 2
        _ = 2 ^ (4 * s.val.1.M) := by rw [← pow_mul]; congr 1; ring
    exact natEnc_length_le_of_le_two_pow hL2
  unfold gmbStepFn
  split_ifs with h
  · change (mobInvOutEnc (s.val.2.2.2.2, s.val.2.1.2.2)).length ≤ 100 * gmbW0 s0
    simp only [mobInvOutEnc, pairBitEnc_length]
    have hAcc : (intBitEnc s.val.2.2.2.2).length ≤ gmbW s := by unfold gmbW; omega
    omega
  · change (gmbStateEnc ⟨(s.val.1, (s.val.2.1, (s.val.2.2.1 + 1,
      (s.val.2.2.2.1, s.val.2.2.2.2 + gmbTermRaw s.val.1 s.val.2.2.1)))), s.property⟩).length ≤ 100 * gmbW0 s0
    have hIdx1 : (natEnc (s.val.2.2.1 + 1)).length ≤ (natEnc s.val.2.2.1).length + 1 :=
      ArithSubroutines.natEnc_length_succ_le _
    have hAcc1 : (intBitEnc (s.val.2.2.2.2 + gmbTermRaw s.val.1 s.val.2.2.1)).length ≤
        (intBitEnc s.val.2.2.2.2).length + 9 * s.val.1.M + 3 := by
      have h1 := Int.natAbs_add_le s.val.2.2.2.2 (gmbTermRaw s.val.1 s.val.2.2.1)
      have h2 := le_trans (natEnc_length_mono h1) (natEnc_length_add_le _ _)
      have h3 := natEnc_length_le_of_le_two_pow (gmbTermRaw_natAbs_le s.val.1 s.val.2.2.1)
      rw [intBitEnc_length, intBitEnc_length]; omega
    have hK := goldbachKey_length_le s.val.1
    have hM_L : (natEnc s.val.1.M).length ≤ s.val.1.M := natEnc_length_le_self _
    have hL_L : (natEnc (L_M s.val.1.M)).length ≤ 2 * s.val.1.M + 1 :=
      natEnc_length_le_of_le_two_pow (L_M_le_two_pow_two_mul _)
    have hM2_L : (natEnc s.val.2.2.2.1).length ≤ 2 * s.val.1.M + 1 := by
      rw [s.property.2.2.2]
      have hm2 : s.val.1.M ≤ 2 ^ s.val.1.M := le_of_lt Nat.lt_two_pow_self
      exact natEnc_length_le_of_le_two_pow (by
        calc s.val.1.M * s.val.1.M ≤ 2 ^ s.val.1.M * 2 ^ s.val.1.M := Nat.mul_le_mul hm2 hm2
          _ = 2 ^ (2 * s.val.1.M) := by rw [← pow_add, two_mul])
    have hIdx : (natEnc s.val.2.2.1).length ≤ gmbW s := by unfold gmbW; omega
    have hAcc : (intBitEnc s.val.2.2.2.2).length ≤ gmbW s := by unfold gmbW; omega
    simp only [gmbStateEnc, gmbKeyEnc, mobInvAuxEnc, pairBitEnc_length] at hK ⊢
    rw [s.property.1, s.property.2.1]
    omega

/-- Bounded `M^2`-step `FinTM2` loop executing Goldbach Möbius inversion. -/
noncomputable def tmGmbLoop (ora : GoldbachEvalOracleTM2) :
    TM2Spec gmbStateEnc mobInvOutEnc gmbFinal :=
  tmLoopBounded gmbFinal (tmGmbStep ora)
    (fun s0 => (s0.val.1.M * s0.val.1.M - s0.val.2.2.1 + 1) * gmbLoopStepT ora s0)
    (fun s0 => gmbLoopStepS ora s0)
    (fun s0 => by
      set M := s0.val.1.M
      set W0 := gmbW0 s0
      have hM3 : 3 ≤ M := goldbachPrefixInput_M_ge_3 s0.val.1
      have hM2_2 : M * M ≤ 2 ^ (2 * M) := by
        have hm2 : M ≤ 2 ^ M := le_of_lt Nat.lt_two_pow_self
        calc M * M ≤ 2 ^ M * 2 ^ M := Nat.mul_le_mul hm2 hm2
          _ = 2 ^ (2 * M) := by rw [← pow_add, two_mul]
      exact loopTrace_of_measure_le (step := gmbStepFn)
        (I := fun s : GmbState =>
          gmbFinal s = gmbFinal s0 ∧ s.val.1 = s0.val.1 ∧
          s0.val.2.2.1 ≤ s.val.2.2.1 ∧
          s.val.2.2.1 ≤ max (M * M) s0.val.2.2.1 ∧
          s.val.2.2.2.2.natAbs ≤ s0.val.2.2.2.2.natAbs +
            (s.val.2.2.1 - s0.val.2.2.1) * 2 ^ (9 * M))
        (Φ := fun s : GmbState => M * M - s.val.2.2.1)
        gmbFinal (M * M - s0.val.2.2.1 + 1) (gmbLoopStepT ora s0) (gmbLoopStepS ora s0)
        (fun s ⟨hfin, hx, hidx_lo, hidx_hi, hacc_le⟩ => by
          have hM_s : s.val.1.M = M := by rw [hx]
          have hM2_s : s.val.2.2.2.1 = M * M := by rw [s.property.2.2.2, hM_s]
          have hL2_s : s.val.2.1.2.2 = (L_M M) ^ 2 := by rw [s.property.2.2.1, hM_s]
          have hIdx_L : (natEnc s.val.2.2.1).length ≤ (natEnc s0.val.2.2.1).length + 2 * M + 1 := by
            rcases le_total (M * M) s0.val.2.2.1 with hle | hle
            · have heq : s.val.2.2.1 = s0.val.2.2.1 := by omega
              rw [heq]; omega
            · have hle2 : s.val.2.2.1 ≤ 2 ^ (2 * M) := le_trans (by omega) hM2_2
              have := natEnc_length_le_of_le_two_pow hle2; omega
          have hAcc_L : (intBitEnc s.val.2.2.2.2).length ≤ (intBitEnc s0.val.2.2.2.2).length + 11 * M + 3 := by
            have hdiff : s.val.2.2.1 - s0.val.2.2.1 ≤ M * M := by omega
            have hprod : (s.val.2.2.1 - s0.val.2.2.1) * 2 ^ (9 * M) ≤ 2 ^ (11 * M) := by
              calc _ ≤ 2 ^ (2 * M) * 2 ^ (9 * M) := Nat.mul_le_mul_right _ (le_trans hdiff hM2_2)
                _ = 2 ^ (11 * M) := by rw [← pow_add]; congr 1; ring
            have h1 : s.val.2.2.2.2.natAbs ≤ s0.val.2.2.2.2.natAbs + 2 ^ (11 * M) :=
              le_trans hacc_le (Nat.add_le_add_left hprod _)
            have h2 := le_trans (natEnc_length_mono h1) (natEnc_length_add_le _ _)
            have h3 := natEnc_length_le_of_le_two_pow (le_refl (2 ^ (11 * M)))
            rw [intBitEnc_length, intBitEnc_length]; omega
          have hWs_le : gmbW s ≤ W0 := by
            unfold gmbW; rw [hM_s]; dsimp only [W0, gmbW0]; omega
          have hStL : (gmbStateEnc s).length ≤ 60 * W0 :=
            le_trans (gmbStateEnc_length_le s) (Nat.mul_le_mul_left _ hWs_le)
          have hOutDirect := gmbStepOut_length_le s0 s hx hWs_le
          have hStep := tmGmbStep_spec ora s
          rw [hM_s] at hStep
          have hStepT_le : (tmGmbStep ora).timeOf s ≤
              W0 ^ gmbStepDt ora * expBudget ora.c_t (gmbStepAt ora) 0 M := by
            have h1 : ((tmGmbStep ora).timeOf s : ℝ) ≤
                ((W0 ^ gmbStepDt ora * expBudget ora.c_t (gmbStepAt ora) 0 M : ℕ) : ℝ) := by
              have hWpow : (gmbW s : ℝ) ^ gmbStepDt ora ≤ (W0 : ℝ) ^ gmbStepDt ora :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hWs_le) _
              have hEB : (gmbStepAt ora : ℝ) * (2 : ℝ) ^ (ora.c_t * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))) ≤
                  (expBudget ora.c_t (gmbStepAt ora) 0 M : ℝ) := by
                unfold expBudget
                simp only [pow_zero, mul_one]
                have hc := Nat.le_ceil ((gmbStepAt ora : ℝ) *
                  (2 : ℝ) ^ (ora.c_t * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))))
                push_cast; linarith only [hc]
              push_cast
              calc ((tmGmbStep ora).timeOf s : ℝ)
                  ≤ (gmbStepAt ora : ℝ) * (gmbW s : ℝ) ^ gmbStepDt ora *
                    (2 : ℝ) ^ (ora.c_t * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))) := hStep.1
                _ = (gmbW s : ℝ) ^ gmbStepDt ora * ((gmbStepAt ora : ℝ) *
                    (2 : ℝ) ^ (ora.c_t * (M : ℝ) / Real.sqrt (Real.log (M : ℝ)))) := by ring
                _ ≤ (W0 : ℝ) ^ gmbStepDt ora * (expBudget ora.c_t (gmbStepAt ora) 0 M : ℝ) :=
                    mul_le_mul hWpow hEB (by positivity) (by positivity)
            exact Nat.cast_le.mp h1
          have hStepS_le : (tmGmbStep ora).spaceOf s ≤ gmbStepAs ora * W0 ^ gmbStepDs ora :=
            le_trans hStep.2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hWs_le _))
          have hTdef : gmbLoopStepT ora s0 =
              6 * (W0 ^ gmbStepDt ora * expBudget ora.c_t (gmbStepAt ora) 0 M) + 1200 * W0 + 40 := rfl
          have hSdef : gmbLoopStepS ora s0 = gmbStepAs ora * W0 ^ gmbStepDs ora + 600 * W0 + 40 := rfl
          refine ⟨by cases hst : gmbStepFn s <;> rw [hst] at hOutDirect <;> dsimp only at hOutDirect ⊢ <;> omega,
            by cases hst : gmbStepFn s <;> rw [hst] at hOutDirect <;> dsimp only at hOutDirect ⊢ <;> omega, ?_⟩
          unfold gmbStepFn
          split_ifs with hdone
          · dsimp only
            unfold gmbFinal
            have hge : M * M ≤ s.val.2.2.1 := by rw [← hM2_s]; exact hdone
            simp only [hL2_s, hM_s, Finset.Ico_eq_empty_of_le hge, Finset.sum_empty, add_zero]
          · dsimp only
            have hlt : s.val.2.2.1 < M * M := by omega
            have hfin_next : gmbFinal ⟨(s.val.1, (s.val.2.1, (s.val.2.2.1 + 1,
                (s.val.2.2.2.1, s.val.2.2.2.2 + gmbTermRaw s.val.1 s.val.2.2.1)))), s.property⟩ =
                gmbFinal s := by
              unfold gmbFinal; dsimp only; congr 1
              have hlt' : s.val.2.2.1 < s.val.1.M * s.val.1.M := by rw [hM_s]; exact hlt
              rw [Finset.sum_eq_sum_Ico_succ_bot hlt']; ring
            have hacc_next : (s.val.2.2.2.2 + gmbTermRaw s.val.1 s.val.2.2.1).natAbs ≤
                s0.val.2.2.2.2.natAbs + (s.val.2.2.1 + 1 - s0.val.2.2.1) * 2 ^ (9 * M) := by
              have h1 := Int.natAbs_add_le s.val.2.2.2.2 (gmbTermRaw s.val.1 s.val.2.2.1)
              have h2 := gmbTermRaw_natAbs_le s.val.1 s.val.2.2.1; rw [hM_s] at h2
              have hstep : (s.val.2.2.1 + 1 - s0.val.2.2.1) * 2 ^ (9 * M) =
                  (s.val.2.2.1 - s0.val.2.2.1) * 2 ^ (9 * M) + 2 ^ (9 * M) := by
                have : s.val.2.2.1 + 1 - s0.val.2.2.1 = (s.val.2.2.1 - s0.val.2.2.1) + 1 := by omega
                rw [this, add_mul, one_mul]
              omega
            exact ⟨⟨hfin_next.trans hfin, hx, by omega, by omega, hacc_next⟩, hfin_next, by omega⟩)
        s0 ⟨rfl, rfl, le_rfl, le_max_right _ _, by simp⟩ le_rfl)

private lemma tmGmbLoop_timeOf (ora : GoldbachEvalOracleTM2) (s0 : GmbState) :
    (tmGmbLoop ora).timeOf s0 =
      (s0.val.1.M * s0.val.1.M - s0.val.2.2.1 + 1) * gmbLoopStepT ora s0 +
      4 * (gmbStateEnc s0).length + 4 * (mobInvOutEnc (gmbFinal s0)).length + 14 := by
  dsimp only [tmGmbLoop]; rw [tmLoopBounded_timeOf]; ring

private lemma tmGmbLoop_spaceOf (ora : GoldbachEvalOracleTM2) (s0 : GmbState) :
    (tmGmbLoop ora).spaceOf s0 =
      max (gmbLoopStepS ora s0) (max (gmbStateEnc s0).length (mobInvOutEnc (gmbFinal s0)).length) +
      1 + (gmbStateEnc s0).length + (mobInvOutEnc (gmbFinal s0)).length := by
  dsimp only [tmGmbLoop]; rw [tmLoopBounded_spaceOf]

attribute [irreducible] tmGmbLoop

/-! ## Section 2: Initializer `tmGmbInit`, Finalizer `tmGmbFin`, and `tmGoldbachPrefixCore` -/

private def gmbInitFn (x : GoldbachPrefixInput) : GmbState :=
  ⟨(x, ((x.M, (L_M x.M, (L_M x.M) ^ 2)), (0, (x.M * x.M, 0)))), ⟨rfl, rfl, rfl, rfl⟩⟩

private noncomputable def ptmNatSq : PTM2 natEnc natEnc (fun n => n * n) :=
  ((PTM2.id natEnc).pair (PTM2.id natEnc)).comp PTM2.natMul

private noncomputable def tmNatSq : TM2Spec natEnc natEnc (fun n => n * n) := ptmNatSq.spec
private lemma polyTM2_natSq : PolyTM2 tmNatSq := ptmNatSq.poly
attribute [irreducible] tmNatSq

private noncomputable def tmGmbInitM :=
  TM2Spec.comp (TM2Spec.fst natEnc natEnc) tmNatEncLen
private lemma polyTM2_gmbInitM : PolyTM2 tmGmbInitM :=
  (PolyTM2.fst natEnc natEnc).comp polyTM2_natEncLen
attribute [irreducible] tmGmbInitM

private noncomputable def tmGmbInitL :=
  TM2Spec.comp tmGmbInitM tmLcmRange

private lemma tmGmbInitL_poly :
    ∃ C d : ℕ, ∀ x : GoldbachPrefixInput,
      tmGmbInitL.timeOf (x.N, x.N₀) ≤ C * x.M ^ d ∧
      tmGmbInitL.spaceOf (x.N, x.N₀) ≤ C * x.M ^ d := by
  rcases polyTM2_gmbInitM with ⟨Cm, dm, hCm⟩
  set Cl := 40 * 10 ^ 18
  set D := max dm 5
  set K := 10 * (Cm + Cl + 100) * 10 ^ D
  refine ⟨K, D, fun x => ?_⟩
  set M := x.M
  have hM3 : 3 ≤ M := goldbachPrefixInput_M_ge_3 x
  have hM1 : 1 ≤ M := by omega
  have hMeq : (natEnc x.N).length = M := natEnc_length_eq_bitLen (by have := x.hN; omega)
  have hKeyL : (nat2Enc (x.N, x.N₀)).length ≤ 3 * M + 4 := goldbachKey_length_le x
  have hKeyL' : (pairBitEnc natEnc natEnc (x.N, x.N₀)).length ≤ 3 * M + 4 := hKeyL
  have hML : (natEnc M).length ≤ M := natEnc_length_le_self M
  have hLL : (natEnc (L_M M)).length ≤ 2 * M + 1 := natEnc_length_le_of_le_two_pow (L_M_le_two_pow_two_mul M)
  have hD1 : 1 ≤ D := by dsimp only [D]; omega
  have hMD : M ≤ M ^ D := by simpa only [pow_one] using Nat.pow_le_pow_right hM1 hD1
  have h1D : 1 ≤ M ^ D := one_le_pow₀ hM1
  have h10 : 1 ≤ 10 ^ D := Nat.one_le_pow _ _ (by decide)
  set U := 10 ^ D * M ^ D
  have hMU : 10 * M ≤ U := by
    have : 10 ≤ 10 ^ D := by simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 1 ≤ 10) hD1
    exact Nat.mul_le_mul this hMD
  have h1U : 1 ≤ U := by omega
  have hpowM : ((nat2Enc (x.N, x.N₀)).length + 1) ^ dm ≤ U := by
    calc _ ≤ (10 * M) ^ dm := Nat.pow_le_pow_left (by omega) dm
      _ ≤ (10 * M) ^ D := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
      _ = U := Nat.mul_pow 10 M D
  have hMm_t : tmGmbInitM.timeOf (x.N, x.N₀) ≤ Cm * U := le_trans (hCm (x.N, x.N₀)).1 (Nat.mul_le_mul_left Cm hpowM)
  have hMm_s : tmGmbInitM.spaceOf (x.N, x.N₀) ≤ Cm * U := le_trans (hCm (x.N, x.N₀)).2 (Nat.mul_le_mul_left Cm hpowM)
  have hLcm_b := tmLcmRange_cost M
  have hM4D : (M + 1) ^ 4 ≤ 16 * M ^ D := by
    calc (M + 1) ^ 4 ≤ (2 * M) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      _ = 16 * M ^ 4 := by ring
      _ ≤ 16 * M ^ D := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right hM1 (le_trans (by decide : 4 ≤ 5) (le_max_right _ _)))
  have hLcm_t : tmLcmRange.timeOf M ≤ Cl * U := by
    have h1 : tmLcmRange.timeOf M ≤ Cl * M ^ D := by dsimp only [Cl]; nlinarith only [hLcm_b.1, hM4D, h1D]
    exact le_trans h1 (Nat.mul_le_mul_left Cl (Nat.le_mul_of_pos_left _ h10))
  have hLcm_s : tmLcmRange.spaceOf M ≤ Cl * U := by
    have h1 : tmLcmRange.spaceOf M ≤ Cl * M ^ D := by dsimp only [Cl]; nlinarith only [hLcm_b.2, hMD, h1D]
    exact le_trans h1 (Nat.mul_le_mul_left Cl (Nat.le_mul_of_pos_left _ h10))
  have ht : tmGmbInitL.timeOf (x.N, x.N₀) ≤ (2 * Cm + 2 * Cl + 66) * U := by
    dsimp only [tmGmbInitL]; rw [tm2Spec_comp_timeOf]; dsimp only; rw [hMeq]
    exact comp_lin_time_le hMm_t hLcm_t (by omega) (by omega) (by change (natEnc (L_M M)).length ≤ 4 * U; omega) h1U
  have hs : tmGmbInitL.spaceOf (x.N, x.N₀) ≤ (Cm + Cl + 21) * U := by
    have h1 := tm2Spec_comp_spaceOf_le tmGmbInitM tmLcmRange (x.N, x.N₀)
    dsimp only [tmGmbInitL]; dsimp only at h1; rw [hMeq] at h1
    exact le_trans h1 (comp_lin_space_le hMm_s hLcm_s (by omega) (by omega) (by change (natEnc (L_M M)).length ≤ 4 * U; omega) h1U)
  have hK : ∀ c : ℕ, c ≤ 10 * (Cm + Cl + 100) → c * U ≤ K * M ^ D := fun c hc => by
    calc c * U = (c * 10 ^ D) * M ^ D := by dsimp only [U]; ring
      _ ≤ K * M ^ D := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
  exact ⟨le_trans ht (hK _ (by omega)), le_trans hs (hK _ (by omega))⟩

attribute [irreducible] tmGmbInitL

private noncomputable def tmGmbInitRaw :=
  let mL2 := TM2Spec.comp tmGmbInitL tmNatSq
  let mM2 := TM2Spec.comp tmGmbInitM tmNatSq
  let mAux := TM2Spec.pair
    (TM2Spec.pair tmGmbInitM (TM2Spec.pair tmGmbInitL mL2))
    (TM2Spec.pair (TM2Spec.const nat2Enc natEnc 0)
      (TM2Spec.pair mM2 (TM2Spec.const nat2Enc intBitEnc 0)))
  TM2Spec.pair (TM2Spec.id nat2Enc) mAux

private lemma tmGmbInitRaw_poly :
    ∃ C d : ℕ, ∀ x : GoldbachPrefixInput,
      tmGmbInitRaw.timeOf (x.N, x.N₀) ≤ C * x.M ^ d ∧
      tmGmbInitRaw.spaceOf (x.N, x.N₀) ≤ C * x.M ^ d := by
  rcases polyTM2_gmbInitM with ⟨Cm, dm, hCm⟩
  obtain ⟨Cl, dl, hCl⟩ := tmGmbInitL_poly
  rcases polyTM2_natSq with ⟨Cq, dq, hCq⟩
  set D := max (max dm dl) (max dq 1)
  set K := 500 * (Cm + Cl + Cq + 50) * 20 ^ D + 50000
  refine ⟨K, D, fun x => ?_⟩
  set M := x.M
  have hM3 : 3 ≤ M := goldbachPrefixInput_M_ge_3 x
  have hM1 : 1 ≤ M := by omega
  have hMeq : (natEnc x.N).length = M := natEnc_length_eq_bitLen (by have := x.hN; omega)
  have hKeyL : (nat2Enc (x.N, x.N₀)).length ≤ 3 * M + 4 := goldbachKey_length_le x
  have hKeyL' : (pairBitEnc natEnc natEnc (x.N, x.N₀)).length ≤ 3 * M + 4 := hKeyL
  have hML : (natEnc M).length ≤ M := natEnc_length_le_self M
  have hLL : (natEnc (lcmRange M)).length ≤ 2 * M + 1 := natEnc_length_le_of_le_two_pow (L_M_le_two_pow_two_mul M)
  have hL2L : (natEnc (lcmRange M * lcmRange M)).length ≤ 4 * M + 1 := by
    have h1 : lcmRange M * lcmRange M ≤ 2 ^ (4 * M) := by
      calc lcmRange M * lcmRange M ≤ 2 ^ (2 * M) * 2 ^ (2 * M) := Nat.mul_le_mul (L_M_le_two_pow_two_mul M) (L_M_le_two_pow_two_mul M)
        _ = 2 ^ (4 * M) := by rw [← pow_add]; congr 1; ring
    exact natEnc_length_le_of_le_two_pow h1
  have hM2L : (natEnc (M * M)).length ≤ 2 * M + 1 := by
    have hm2 : M ≤ 2 ^ M := le_of_lt Nat.lt_two_pow_self
    exact natEnc_length_le_of_le_two_pow (by
      calc M * M ≤ 2 ^ M * 2 ^ M := Nat.mul_le_mul hm2 hm2
        _ = 2 ^ (2 * M) := by rw [← pow_add, two_mul])
  have hD1 : 1 ≤ D := by dsimp only [D]; omega
  have hMD : M ≤ M ^ D := by simpa only [pow_one] using Nat.pow_le_pow_right hM1 hD1
  have h20 : 1 ≤ 20 ^ D := Nat.one_le_pow _ _ (by decide)
  set U := 20 ^ D * M ^ D
  have hMU : 10 * M ≤ U := by
    have : 20 ≤ 20 ^ D := by simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 1 ≤ 20) hD1
    have := Nat.mul_le_mul this hMD; omega
  have h1U : 1 ≤ U := by omega
  have hpow : ∀ {n e : ℕ}, n ≤ 20 * M → e ≤ D → n ^ e ≤ U := fun {n e} hn he =>
    calc n ^ e ≤ (20 * M) ^ e := Nat.pow_le_pow_left hn e
      _ ≤ (20 * M) ^ D := Nat.pow_le_pow_right (by omega) he
      _ = U := Nat.mul_pow 20 M D
  have hMm_t : tmGmbInitM.timeOf (x.N, x.N₀) ≤ Cm * U :=
    le_trans (hCm (x.N, x.N₀)).1 (Nat.mul_le_mul_left Cm (hpow (by omega) (by dsimp only [D]; omega)))
  have hMm_s : tmGmbInitM.spaceOf (x.N, x.N₀) ≤ Cm * U :=
    le_trans (hCm (x.N, x.N₀)).2 (Nat.mul_le_mul_left Cm (hpow (by omega) (by dsimp only [D]; omega)))
  have hL_t : tmGmbInitL.timeOf (x.N, x.N₀) ≤ Cl * U :=
    le_trans (hCl x).1 (Nat.mul_le_mul_left Cl (le_trans (Nat.pow_le_pow_right hM1 (by dsimp only [D]; omega)) (Nat.le_mul_of_pos_left _ h20)))
  have hL_s : tmGmbInitL.spaceOf (x.N, x.N₀) ≤ Cl * U :=
    le_trans (hCl x).2 (Nat.mul_le_mul_left Cl (le_trans (Nat.pow_le_pow_right hM1 (by dsimp only [D]; omega)) (Nat.le_mul_of_pos_left _ h20)))
  have hSqL_t : tmNatSq.timeOf (lcmRange M) ≤ Cq * U :=
    le_trans (hCq (lcmRange M)).1 (Nat.mul_le_mul_left Cq (hpow (by omega) (by dsimp only [D]; omega)))
  have hSqL_s : tmNatSq.spaceOf (lcmRange M) ≤ Cq * U :=
    le_trans (hCq (lcmRange M)).2 (Nat.mul_le_mul_left Cq (hpow (by omega) (by dsimp only [D]; omega)))
  have hSqM_t : tmNatSq.timeOf M ≤ Cq * U :=
    le_trans (hCq M).1 (Nat.mul_le_mul_left Cq (hpow (by omega) (by dsimp only [D]; omega)))
  have hSqM_s : tmNatSq.spaceOf M ≤ Cq * U :=
    le_trans (hCq M).2 (Nat.mul_le_mul_left Cq (hpow (by omega) (by dsimp only [D]; omega)))
  have hmL2_t : (TM2Spec.comp tmGmbInitL tmNatSq).timeOf (x.N, x.N₀) ≤ (2 * Cl + 2 * Cq + 66) * U := by
    rw [tm2Spec_comp_timeOf]; dsimp only; rw [hMeq]
    exact comp_lin_time_le hL_t hSqL_t (by omega) (by omega) (by omega) h1U
  have hmL2_s : (TM2Spec.comp tmGmbInitL tmNatSq).spaceOf (x.N, x.N₀) ≤ (Cl + Cq + 21) * U := by
    have h1 := tm2Spec_comp_spaceOf_le tmGmbInitL tmNatSq (x.N, x.N₀); dsimp only at h1; rw [hMeq] at h1
    exact le_trans h1 (comp_lin_space_le hL_s hSqL_s (by omega) (by omega) (by omega) h1U)
  have hmM2_t : (TM2Spec.comp tmGmbInitM tmNatSq).timeOf (x.N, x.N₀) ≤ (2 * Cm + 2 * Cq + 66) * U := by
    rw [tm2Spec_comp_timeOf]; dsimp only; rw [hMeq]
    exact comp_lin_time_le hMm_t hSqM_t (by omega) (by omega) (by omega) h1U
  have hmM2_s : (TM2Spec.comp tmGmbInitM tmNatSq).spaceOf (x.N, x.N₀) ≤ (Cm + Cq + 21) * U := by
    have h1 := tm2Spec_comp_spaceOf_le tmGmbInitM tmNatSq (x.N, x.N₀); dsimp only at h1; rw [hMeq] at h1
    exact le_trans h1 (comp_lin_space_le hMm_s hSqM_s (by omega) (by omega) (by omega) h1U)
  have hZ1 : (intBitEnc 0).length = 1 := rfl
  have hP1L : (pairBitEnc natEnc nat2Enc (M, (lcmRange M, lcmRange M * lcmRange M))).length ≤ 4 * U := by
    simp only [pairBitEnc_length]; omega
  have hP2L : (pairBitEnc natEnc (pairBitEnc natEnc intBitEnc) (0, (M * M, 0))).length ≤ 4 * U := by
    simp only [pairBitEnc_length, natEnc_length_zero, hZ1]; omega
  have hAuxL : (mobInvAuxEnc ((M, (lcmRange M, lcmRange M * lcmRange M)), (0, (M * M, 0)))).length ≤ 4 * U := by
    simp only [mobInvAuxEnc, pairBitEnc_length, natEnc_length_zero, hZ1]; omega
  have hC0_t : (TM2Spec.const nat2Enc natEnc 0).timeOf (x.N, x.N₀) ≤ 20 * U := by
    rw [tm2Spec_const_timeOf]; omega
  have hC0_s : (TM2Spec.const nat2Enc natEnc 0).spaceOf (x.N, x.N₀) ≤ 20 * U := by
    rw [tm2Spec_const_spaceOf]; simp only [natEnc_length_zero]; omega
  have hCZ_t : (TM2Spec.const nat2Enc intBitEnc 0).timeOf (x.N, x.N₀) ≤ 20 * U := by
    rw [tm2Spec_const_timeOf]; omega
  have hCZ_s : (TM2Spec.const nat2Enc intBitEnc 0).spaceOf (x.N, x.N₀) ≤ 20 * U := by
    rw [tm2Spec_const_spaceOf]; omega
  have hId_t : (TM2Spec.id nat2Enc).timeOf (x.N, x.N₀) ≤ 20 * U := by rw [tm2Spec_id_timeOf]; omega
  have hId_s : (TM2Spec.id nat2Enc).spaceOf (x.N, x.N₀) ≤ 20 * U := by rw [tm2Spec_id_spaceOf]; omega
  have hLL2_t : (TM2Spec.pair tmGmbInitL (TM2Spec.comp tmGmbInitL tmNatSq)).timeOf (x.N, x.N₀) ≤ (6 * Cl + 4 * Cq + 300) * U := by
    rw [tm2Spec_pair_timeOf]; dsimp only; rw [hMeq]
    exact le_trans (pair_lin_time_le hL_t hmL2_t (by omega) (by omega) (by omega) h1U) (Nat.mul_le_mul_right U (by omega))
  have hLL2_s : (TM2Spec.pair tmGmbInitL (TM2Spec.comp tmGmbInitL tmNatSq)).spaceOf (x.N, x.N₀) ≤ (2 * Cl + Cq + 100) * U := by
    have h1 := tm2Spec_pair_spaceOf_le tmGmbInitL (TM2Spec.comp tmGmbInitL tmNatSq) (x.N, x.N₀); dsimp only at h1; rw [hMeq] at h1
    exact le_trans h1 (le_trans (pair_lin_space_le hL_s hmL2_s (by omega) (by omega) (by omega) h1U) (Nat.mul_le_mul_right U (by omega)))
  have hP1_t : (TM2Spec.pair tmGmbInitM (TM2Spec.pair tmGmbInitL (TM2Spec.comp tmGmbInitL tmNatSq))).timeOf (x.N, x.N₀) ≤ (2 * Cm + 12 * Cl + 8 * Cq + 800) * U := by
    rw [tm2Spec_pair_timeOf]; dsimp only; rw [hMeq]
    exact le_trans (pair_lin_time_le hMm_t hLL2_t (by omega) (by omega) (by rw [pairBitEnc_length]; dsimp only; omega) h1U) (Nat.mul_le_mul_right U (by omega))
  have hP1_s : (TM2Spec.pair tmGmbInitM (TM2Spec.pair tmGmbInitL (TM2Spec.comp tmGmbInitL tmNatSq))).spaceOf (x.N, x.N₀) ≤ (Cm + 2 * Cl + Cq + 150) * U := by
    have h1 := tm2Spec_pair_spaceOf_le tmGmbInitM (TM2Spec.pair tmGmbInitL (TM2Spec.comp tmGmbInitL tmNatSq)) (x.N, x.N₀); dsimp only at h1; rw [hMeq] at h1
    exact le_trans h1 (le_trans (pair_lin_space_le hMm_s hLL2_s (by omega) (by omega) (by rw [pairBitEnc_length]; dsimp only; omega) h1U) (Nat.mul_le_mul_right U (by omega)))
  have hM2Z_t : (TM2Spec.pair (TM2Spec.comp tmGmbInitM tmNatSq) (TM2Spec.const nat2Enc intBitEnc 0)).timeOf (x.N, x.N₀) ≤ (4 * Cm + 4 * Cq + 300) * U := by
    rw [tm2Spec_pair_timeOf]; dsimp only; rw [hMeq]
    exact le_trans (pair_lin_time_le hmM2_t hCZ_t (by omega) (by omega) (by rw [hZ1]; omega) h1U) (Nat.mul_le_mul_right U (by omega))
  have hM2Z_s : (TM2Spec.pair (TM2Spec.comp tmGmbInitM tmNatSq) (TM2Spec.const nat2Enc intBitEnc 0)).spaceOf (x.N, x.N₀) ≤ (Cm + Cq + 80) * U := by
    have h1 := tm2Spec_pair_spaceOf_le (TM2Spec.comp tmGmbInitM tmNatSq) (TM2Spec.const nat2Enc intBitEnc 0) (x.N, x.N₀); dsimp only at h1; rw [hMeq] at h1
    exact le_trans h1 (le_trans (pair_lin_space_le hmM2_s hCZ_s (by omega) (by omega) (by rw [hZ1]; omega) h1U) (Nat.mul_le_mul_right U (by omega)))
  have hP2_t : (TM2Spec.pair (TM2Spec.const nat2Enc natEnc 0) (TM2Spec.pair (TM2Spec.comp tmGmbInitM tmNatSq) (TM2Spec.const nat2Enc intBitEnc 0))).timeOf (x.N, x.N₀) ≤ (8 * Cm + 8 * Cq + 800) * U := by
    rw [tm2Spec_pair_timeOf]; dsimp only; rw [hMeq]
    have hL2' : (pairBitEnc natEnc intBitEnc (M * M, 0)).length ≤ 4 * U := by rw [pairBitEnc_length, hZ1]; dsimp only; omega
    exact le_trans (pair_lin_time_le hC0_t hM2Z_t (by omega) (by simp [natEnc_length_zero]) hL2' h1U) (Nat.mul_le_mul_right U (by omega))
  have hP2_s : (TM2Spec.pair (TM2Spec.const nat2Enc natEnc 0) (TM2Spec.pair (TM2Spec.comp tmGmbInitM tmNatSq) (TM2Spec.const nat2Enc intBitEnc 0))).spaceOf (x.N, x.N₀) ≤ (Cm + Cq + 150) * U := by
    have h1 := tm2Spec_pair_spaceOf_le (TM2Spec.const nat2Enc natEnc 0) (TM2Spec.pair (TM2Spec.comp tmGmbInitM tmNatSq) (TM2Spec.const nat2Enc intBitEnc 0)) (x.N, x.N₀); dsimp only at h1; rw [hMeq] at h1
    have hL2' : (pairBitEnc natEnc intBitEnc (M * M, 0)).length ≤ 4 * U := by rw [pairBitEnc_length, hZ1]; dsimp only; omega
    exact le_trans h1 (le_trans (pair_lin_space_le hC0_s hM2Z_s (by omega) (by simp [natEnc_length_zero]) hL2' h1U) (Nat.mul_le_mul_right U (by omega)))
  have hAux_t : (TM2Spec.pair (TM2Spec.pair tmGmbInitM (TM2Spec.pair tmGmbInitL (TM2Spec.comp tmGmbInitL tmNatSq)))
      (TM2Spec.pair (TM2Spec.const nat2Enc natEnc 0) (TM2Spec.pair (TM2Spec.comp tmGmbInitM tmNatSq) (TM2Spec.const nat2Enc intBitEnc 0)))).timeOf (x.N, x.N₀) ≤
      (20 * Cm + 24 * Cl + 32 * Cq + 3500) * U := by
    rw [tm2Spec_pair_timeOf]; dsimp only; rw [hMeq]
    exact le_trans (pair_lin_time_le hP1_t hP2_t (by change (nat2Enc (x.N, x.N₀)).length ≤ 4 * U; omega) hP1L hP2L h1U) (Nat.mul_le_mul_right U (by omega))
  have hAux_s : (TM2Spec.pair (TM2Spec.pair tmGmbInitM (TM2Spec.pair tmGmbInitL (TM2Spec.comp tmGmbInitL tmNatSq)))
      (TM2Spec.pair (TM2Spec.const nat2Enc natEnc 0) (TM2Spec.pair (TM2Spec.comp tmGmbInitM tmNatSq) (TM2Spec.const nat2Enc intBitEnc 0)))).spaceOf (x.N, x.N₀) ≤
      (2 * Cm + 2 * Cl + 2 * Cq + 400) * U := by
    have h1 := tm2Spec_pair_spaceOf_le (TM2Spec.pair tmGmbInitM (TM2Spec.pair tmGmbInitL (TM2Spec.comp tmGmbInitL tmNatSq)))
      (TM2Spec.pair (TM2Spec.const nat2Enc natEnc 0) (TM2Spec.pair (TM2Spec.comp tmGmbInitM tmNatSq) (TM2Spec.const nat2Enc intBitEnc 0))) (x.N, x.N₀)
    dsimp only at h1; rw [hMeq] at h1
    exact le_trans h1 (le_trans (pair_lin_space_le hP1_s hP2_s (by change (nat2Enc (x.N, x.N₀)).length ≤ 4 * U; omega) hP1L hP2L h1U) (Nat.mul_le_mul_right U (by omega)))
  have hFull_t : tmGmbInitRaw.timeOf (x.N, x.N₀) ≤ (40 * Cm + 48 * Cl + 64 * Cq + 7200) * U := by
    dsimp only [tmGmbInitRaw]; rw [tm2Spec_pair_timeOf]; dsimp only; rw [hMeq]
    exact le_trans (pair_lin_time_le hId_t hAux_t (by omega) (by omega) hAuxL h1U) (Nat.mul_le_mul_right U (by omega))
  have hFull_s : tmGmbInitRaw.spaceOf (x.N, x.N₀) ≤ (2 * Cm + 2 * Cl + 2 * Cq + 500) * U := by
    have h1 := tm2Spec_pair_spaceOf_le (TM2Spec.id nat2Enc)
      (TM2Spec.pair (TM2Spec.pair tmGmbInitM (TM2Spec.pair tmGmbInitL (TM2Spec.comp tmGmbInitL tmNatSq)))
        (TM2Spec.pair (TM2Spec.const nat2Enc natEnc 0) (TM2Spec.pair (TM2Spec.comp tmGmbInitM tmNatSq) (TM2Spec.const nat2Enc intBitEnc 0)))) (x.N, x.N₀)
    dsimp only [tmGmbInitRaw] at h1 ⊢; rw [hMeq] at h1
    exact le_trans h1 (le_trans (pair_lin_space_le hId_s hAux_s (by omega) (by omega) hAuxL h1U) (Nat.mul_le_mul_right U (by omega)))
  have hFin : ∀ c : ℕ, c ≤ 500 * (Cm + Cl + Cq + 50) → c * U ≤ K * M ^ D := fun c hc => by
    calc c * U = (c * 20 ^ D) * M ^ D := by dsimp only [U]; ring
      _ ≤ K * M ^ D := Nat.mul_le_mul_right _ (by have := Nat.mul_le_mul_right (20 ^ D) hc; dsimp only [K]; omega)
  exact ⟨le_trans hFull_t (hFin _ (by omega)), le_trans hFull_s (hFin _ (by omega))⟩

attribute [irreducible] tmGmbInitRaw

private noncomputable def tmGmbInit : TM2Spec gmbKeyEnc gmbStateEnc gmbInitFn :=
  tmGmbInitRaw.pullback (fun x : GoldbachPrefixInput => (x.N, x.N₀)) (fun _ => rfl) (fun x => by
    have hN1 : 1 ≤ x.N := by have := x.hN; omega
    have hMeq : (natEnc x.N).length = x.M := natEnc_length_eq_bitLen hN1
    simp only [gmbStateEnc, gmbInitFn, hMeq, sq]; rfl)

private lemma tmGmbInit_poly :
    ∃ C d : ℕ, ∀ x : GoldbachPrefixInput,
      tmGmbInit.timeOf x ≤ C * x.M ^ d ∧ tmGmbInit.spaceOf x ≤ C * x.M ^ d :=
  tmGmbInitRaw_poly
attribute [irreducible] tmGmbInit

private noncomputable def ptmGmbFin :
    PTM2 mobInvOutEnc natEnc (fun p : ℤ × ℕ => (Int.fdiv p.1 (((p.2 * p.2 : ℕ) : ℤ))).natAbs) :=
  let mAcc := PTM2.fst intBitEnc natEnc
  let mL2 := PTM2.snd intBitEnc natEnc
  let mDen := ((mL2.pair mL2).comp PTM2.natMul).comp ptmNatToInt
  ((mAcc.pair mDen).comp ptmIntDivFloor).comp ptmIntNatAbs

private noncomputable def tmGmbFin := ptmGmbFin.spec
private lemma polyTM2_gmbFin : PolyTM2 tmGmbFin := ptmGmbFin.poly
attribute [irreducible] tmGmbFin

lemma goldbachPrefix_le_N (x : GoldbachPrefixInput) : goldbachPrefix x.N x.N₀ ≤ x.N := by
  unfold goldbachPrefix
  have h1 : ((Finset.Icc 2 x.N₀).filter (fun n₁ => n₁.Prime ∧ (x.N - n₁).Prime)).card ≤
      (Finset.Icc 2 x.N₀).card := Finset.card_filter_le _ _
  have h2 : (Finset.Icc 2 x.N₀).card ≤ x.N₀ := by rw [Nat.card_Icc]; omega
  have h3 : x.N₀ ≤ x.N := le_trans x.hN₀_hi (Nat.div_le_self x.N 2)
  omega

/-- Core `FinTM2` machine computing `goldbachPrefix x.N x.N₀` from `gmbKeyEnc x = nat2Enc (x.N, x.N₀)`
via exact `M^2` Möbius inversion over common denominator `(L_M x.M)^4`. -/
noncomputable def tmGoldbachPrefixCore (ora : GoldbachEvalOracleTM2) :
    TM2Spec gmbKeyEnc natEnc (fun x => goldbachPrefix x.N x.N₀) :=
  (TM2Spec.comp tmGmbInit (TM2Spec.comp (tmGmbLoop ora) tmGmbFin)).pullback _root_.id
    (fun _ => rfl) (fun x => by
      dsimp only [id_eq, gmbInitFn, gmbFinal]
      simp only [zero_add, Nat.Ico_zero_eq_range]
      rw [gmbSum_eq_goldbachPrefix x])

private lemma tmGmbLoop_init_cost (ora : GoldbachEvalOracleTM2) (x : GoldbachPrefixInput) :
    let M := x.M
    let s0 := gmbInitFn x
    let E := (2 : ℝ) ^ (ora.c_t * (M : ℝ) / Real.sqrt (Real.log (M : ℝ)))
    let K := (gmbStepAt ora + gmbStepAs ora + 10) * 60 ^ max (gmbStepDt ora) (gmbStepDs ora) + 50000
    gmbW0 s0 ≤ 60 * M ∧
    (gmbStateEnc s0).length ≤ 3600 * M ∧
    (mobInvOutEnc (gmbFinal s0)).length ≤ 600 * M ∧
    (gmbLoopStepT ora s0 : ℝ) ≤ 6 * (K : ℝ) * (M : ℝ) ^ max (gmbStepDt ora) 1 * E ∧
    gmbLoopStepS ora s0 ≤ K * M ^ max (gmbStepDs ora) 1 := by
  intro M s0 E K
  have hM3 : 3 ≤ M := goldbachPrefixInput_M_ge_3 x
  have hM1 : 1 ≤ M := by omega
  have hW0 : gmbW0 s0 ≤ 60 * M := by
    unfold gmbW0 s0 gmbInitFn
    have h0 : (natEnc 0).length = 0 := natEnc_length_zero
    have hz : (intBitEnc 0).length = 1 := rfl
    dsimp only; rw [h0, hz]; omega
  have hSt0 : (gmbStateEnc s0).length ≤ 3600 * M := by
    have h1 := gmbStateEnc_length_le s0
    have hW : gmbW s0 ≤ gmbW0 s0 := by unfold gmbW gmbW0; omega
    omega
  have hFinL : (mobInvOutEnc (gmbFinal s0)).length ≤ 600 * M := by
    have h1 := gmbFinal_length_le s0
    change (mobInvOutEnc (gmbFinal s0)).length ≤ 10 * gmbW0 s0 at h1
    omega
  set Dt := max (gmbStepDt ora) 1
  set Ds := max (gmbStepDs ora) 1
  set D := max (gmbStepDt ora) (gmbStepDs ora)
  have h60_t : 60 ^ gmbStepDt ora ≤ 60 ^ D := Nat.pow_le_pow_right (by decide) (le_max_left _ _)
  have h60_s : 60 ^ gmbStepDs ora ≤ 60 ^ D := Nat.pow_le_pow_right (by decide) (le_max_right _ _)
  have hM_Ds : M ≤ M ^ Ds := by simpa only [pow_one] using Nat.pow_le_pow_right hM1 (le_max_right (gmbStepDs ora) 1)
  have hS : gmbLoopStepS ora s0 ≤ K * M ^ Ds := by
    unfold gmbLoopStepS
    have h1 : gmbW0 s0 ^ gmbStepDs ora ≤ 60 ^ D * M ^ Ds := by
      calc gmbW0 s0 ^ gmbStepDs ora ≤ (60 * M) ^ gmbStepDs ora := Nat.pow_le_pow_left hW0 _
        _ = 60 ^ gmbStepDs ora * M ^ gmbStepDs ora := Nat.mul_pow 60 M _
        _ ≤ 60 ^ D * M ^ Ds := Nat.mul_le_mul h60_s (Nat.pow_le_pow_right hM1 (le_max_left _ _))
    have h2 : gmbStepAs ora * gmbW0 s0 ^ gmbStepDs ora ≤ (gmbStepAs ora * 60 ^ D) * M ^ Ds := by
      have := Nat.mul_le_mul_left (gmbStepAs ora) h1; rw [← mul_assoc] at this; exact this
    have h3 : 600 * gmbW0 s0 + 40 ≤ 40000 * M ^ Ds := by
      have := Nat.mul_le_mul_left 40000 hM_Ds; omega
    have h4 : gmbStepAs ora * 60 ^ D + 40000 ≤ K := by
      have hm := Nat.mul_le_mul_right (60 ^ D) (by omega : gmbStepAs ora ≤ gmbStepAt ora + gmbStepAs ora + 10)
      dsimp only [K, D] at hm ⊢; omega
    calc gmbStepAs ora * gmbW0 s0 ^ gmbStepDs ora + 600 * gmbW0 s0 + 40
        ≤ (gmbStepAs ora * 60 ^ D + 40000) * M ^ Ds := by rw [add_mul]; omega
      _ ≤ K * M ^ Ds := Nat.mul_le_mul_right _ h4
  have hT : (gmbLoopStepT ora s0 : ℝ) ≤ 6 * (K : ℝ) * (M : ℝ) ^ Dt * E := by
    unfold gmbLoopStepT
    have hE1 : (1 : ℝ) ≤ E := one_le_subexp_pow ora.hc_t (by omega)
    have hM1r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    have hMDt : (M : ℝ) ≤ (M : ℝ) ^ Dt := by
      simpa only [pow_one] using pow_le_pow_right₀ hM1r (le_max_right (gmbStepDt ora) 1)
    have h1Dt : (1 : ℝ) ≤ (M : ℝ) ^ Dt := one_le_pow₀ hM1r
    have hWpow : (gmbW0 s0 : ℝ) ^ gmbStepDt ora ≤ (60 ^ D : ℕ) * (M : ℝ) ^ Dt := by
      have hn : gmbW0 s0 ^ gmbStepDt ora ≤ 60 ^ D * M ^ Dt := by
        calc gmbW0 s0 ^ gmbStepDt ora ≤ (60 * M) ^ gmbStepDt ora := Nat.pow_le_pow_left hW0 _
          _ = 60 ^ gmbStepDt ora * M ^ gmbStepDt ora := Nat.mul_pow 60 M _
          _ ≤ 60 ^ D * M ^ Dt := Nat.mul_le_mul h60_t (Nat.pow_le_pow_right hM1 (le_max_left _ _))
      exact_mod_cast hn
    have hEB : (expBudget ora.c_t (gmbStepAt ora) 0 M : ℝ) ≤ ((gmbStepAt ora + 2 : ℕ) : ℝ) * E := by
      unfold expBudget
      simp only [pow_zero, mul_one]
      have hE0 : (0 : ℝ) ≤ E := le_trans zero_le_one hE1
      have hceil : (⌈(gmbStepAt ora : ℝ) * E⌉₊ : ℝ) ≤ (gmbStepAt ora : ℝ) * E + 1 := by
        have hlt := Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg (gmbStepAt ora)) hE0)
        linarith only [hlt]
      change (⌈(gmbStepAt ora : ℝ) * E⌉₊ + 1 : ℕ) ≤ ((gmbStepAt ora + 2 : ℕ) : ℝ) * E
      push_cast; linarith only [hceil, hE1]
    have hMain : (gmbW0 s0 : ℝ) ^ gmbStepDt ora * (expBudget ora.c_t (gmbStepAt ora) 0 M : ℝ) ≤
        ((gmbStepAt ora + 2) * 60 ^ D : ℕ) * ((M : ℝ) ^ Dt * E) := by
      have h1 := mul_le_mul hWpow hEB (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
      have hr : (((60 ^ D : ℕ) : ℝ) * (M : ℝ) ^ Dt) * (((gmbStepAt ora + 2 : ℕ) : ℝ) * E) =
          (((gmbStepAt ora + 2) * 60 ^ D : ℕ) : ℝ) * ((M : ℝ) ^ Dt * E) := by push_cast; ring
      linarith only [h1, hr]
    have hRest : (1200 * gmbW0 s0 + 40 : ℝ) ≤ (73000 : ℝ) * ((M : ℝ) ^ Dt * E) := by
      have hW0r : (gmbW0 s0 : ℝ) ≤ 60 * (M : ℝ) := by exact_mod_cast hW0
      have hME : (M : ℝ) ≤ (M : ℝ) ^ Dt * E :=
        le_trans hMDt (le_mul_of_one_le_right (pow_nonneg (Nat.cast_nonneg _) _) hE1)
      have h1E : (1 : ℝ) ≤ (M : ℝ) ^ Dt * E :=
        le_trans h1Dt (le_mul_of_one_le_right (pow_nonneg (Nat.cast_nonneg _) _) hE1)
      linarith only [hW0r, hME, h1E]
    have hKge : 6 * ((gmbStepAt ora + 2) * 60 ^ D) + 73000 ≤ 6 * K := by
      have h1 := Nat.mul_le_mul_right (60 ^ D) (by omega : gmbStepAt ora + 2 ≤ gmbStepAt ora + gmbStepAs ora + 10)
      dsimp only [K, D] at h1 ⊢; omega
    have hKgeR : (6 : ℝ) * (((gmbStepAt ora + 2) * 60 ^ D : ℕ) : ℝ) + 73000 ≤ 6 * (K : ℝ) := by
      exact_mod_cast hKge
    have hPos : (0 : ℝ) ≤ (M : ℝ) ^ Dt * E := mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (by linarith only [hE1])
    change ((6 * (gmbW0 s0 ^ gmbStepDt ora * expBudget ora.c_t (gmbStepAt ora) 0 M) +
        1200 * gmbW0 s0 + 40 : ℕ) : ℝ) ≤ _
    have hcast : ((6 * (gmbW0 s0 ^ gmbStepDt ora * expBudget ora.c_t (gmbStepAt ora) 0 M) +
        1200 * gmbW0 s0 + 40 : ℕ) : ℝ) =
        6 * ((gmbW0 s0 : ℝ) ^ gmbStepDt ora * (expBudget ora.c_t (gmbStepAt ora) 0 M : ℝ)) +
        (1200 * (gmbW0 s0 : ℝ) + 40) := by push_cast; ring
    rw [hcast]
    calc _ ≤ 6 * ((((gmbStepAt ora + 2) * 60 ^ D : ℕ) : ℝ) * ((M : ℝ) ^ Dt * E)) +
            (73000 : ℝ) * ((M : ℝ) ^ Dt * E) := by linarith only [hMain, hRest]
      _ = (6 * (((gmbStepAt ora + 2) * 60 ^ D : ℕ) : ℝ) + 73000) * ((M : ℝ) ^ Dt * E) := by ring
      _ ≤ (6 * (K : ℝ)) * ((M : ℝ) ^ Dt * E) := mul_le_mul_of_nonneg_right hKgeR hPos
      _ = 6 * (K : ℝ) * (M : ℝ) ^ Dt * E := by ring
  exact ⟨hW0, hSt0, hFinL, hT, hS⟩

lemma tmGoldbachPrefixCore_bounds (ora : GoldbachEvalOracleTM2) :
    ∃ At dt As ds : ℕ, ∀ x : GoldbachPrefixInput,
      ((tmGoldbachPrefixCore ora).timeOf x : ℝ) ≤ (At : ℝ) * (x.M : ℝ) ^ dt *
        (2 : ℝ) ^ (ora.c_t * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
      (tmGoldbachPrefixCore ora).spaceOf x ≤ As * x.M ^ ds := by
  obtain ⟨Ci, di, hCi⟩ := tmGmbInit_poly
  rcases polyTM2_gmbFin with ⟨Cf, df, hCf⟩
  set Kloop := (gmbStepAt ora + gmbStepAs ora + 10) * 60 ^ max (gmbStepDt ora) (gmbStepDs ora) + 50000
  set Kfin := Cf * 601 ^ df + 1
  set D := max (max di df) (max (max (gmbStepDt ora) (gmbStepDs ora)) 1)
  set At := 100 * Ci + 100 * Kloop + 100 * Kfin + 500000
  set As := Ci + Kloop + Kfin + 50000
  refine ⟨At, D + 3, As, D, fun x => ?_⟩
  set M := x.M
  have hM3 : 3 ≤ M := goldbachPrefixInput_M_ge_3 x
  have hM1 : 1 ≤ M := by omega
  have hD1 : 1 ≤ D := by dsimp only [D]; omega
  have hMD : M ≤ M ^ D := by simpa only [pow_one] using Nat.pow_le_pow_right hM1 hD1
  have h1D : 1 ≤ M ^ D := one_le_pow₀ hM1
  have hInit := hCi x
  have hLoop := tmGmbLoop_init_cost ora x
  have hInL : (gmbKeyEnc x).length ≤ 5 * M := by have := goldbachKey_length_le x; unfold gmbKeyEnc; omega
  have hOutL : (natEnc (goldbachPrefix x.N x.N₀)).length ≤ M + 1 :=
    natEnc_length_le_of_le_two_pow (le_trans (goldbachPrefix_le_N x) (le_of_lt (goldbachPrefixInput_N_lt_two_pow x)))
  have hFinB := hCf (gmbFinal (gmbInitFn x))
  have hFinT : tmGmbFin.timeOf (gmbFinal (gmbInitFn x)) ≤ Kfin * M ^ D := by
    have h1 : ((mobInvOutEnc (gmbFinal (gmbInitFn x))).length + 1) ^ df ≤ 601 ^ df * M ^ D := by
      calc ((mobInvOutEnc (gmbFinal (gmbInitFn x))).length + 1) ^ df
          ≤ (601 * M) ^ df := Nat.pow_le_pow_left (by omega) df
        _ = 601 ^ df * M ^ df := Nat.mul_pow 601 M df
        _ ≤ 601 ^ df * M ^ D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (by dsimp only [D]; omega))
    have h2 := le_trans hFinB.1 (Nat.mul_le_mul_left Cf h1)
    rw [← mul_assoc] at h2
    exact le_trans h2 (Nat.mul_le_mul_right _ (by dsimp only [Kfin]; omega))
  have hFinS : tmGmbFin.spaceOf (gmbFinal (gmbInitFn x)) ≤ Kfin * M ^ D := by
    have h1 : ((mobInvOutEnc (gmbFinal (gmbInitFn x))).length + 1) ^ df ≤ 601 ^ df * M ^ D := by
      calc ((mobInvOutEnc (gmbFinal (gmbInitFn x))).length + 1) ^ df
          ≤ (601 * M) ^ df := Nat.pow_le_pow_left (by omega) df
        _ = 601 ^ df * M ^ df := Nat.mul_pow 601 M df
        _ ≤ 601 ^ df * M ^ D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (by dsimp only [D]; omega))
    have h2 := le_trans hFinB.2 (Nat.mul_le_mul_left Cf h1)
    rw [← mul_assoc] at h2
    exact le_trans h2 (Nat.mul_le_mul_right _ (by dsimp only [Kfin]; omega))
  have hInitT : tmGmbInit.timeOf x ≤ Ci * M ^ D :=
    le_trans hInit.1 (Nat.mul_le_mul_left Ci (Nat.pow_le_pow_right hM1 (by dsimp only [D]; omega)))
  have hInitS : tmGmbInit.spaceOf x ≤ Ci * M ^ D :=
    le_trans hInit.2 (Nat.mul_le_mul_left Ci (Nat.pow_le_pow_right hM1 (by dsimp only [D]; omega)))
  have hLoopS_step : gmbLoopStepS ora (gmbInitFn x) ≤ Kloop * M ^ D :=
    le_trans hLoop.2.2.2.2 (Nat.mul_le_mul_left Kloop (Nat.pow_le_pow_right hM1 (by dsimp only [D]; omega)))
  constructor
  · -- Time bound
    have ht1 : (tmGoldbachPrefixCore ora).timeOf x =
        2 * tmGmbInit.timeOf x + 2 * (TM2Spec.comp (tmGmbLoop ora) tmGmbFin).timeOf (gmbInitFn x) +
        4 * (gmbKeyEnc x).length + 4 * (gmbStateEnc (gmbInitFn x)).length +
        4 * (natEnc (goldbachPrefix x.N x.N₀)).length + 18 := by
      change (TM2Spec.comp tmGmbInit (TM2Spec.comp (tmGmbLoop ora) tmGmbFin)).timeOf x = _
      rw [tm2Spec_comp_timeOf]
      have hout : (natEnc (Int.fdiv (gmbFinal (gmbInitFn x)).1
          ((((gmbFinal (gmbInitFn x)).2 * (gmbFinal (gmbInitFn x)).2 : ℕ) : ℤ))).natAbs).length =
          (natEnc (goldbachPrefix x.N x.N₀)).length := by
        dsimp only [gmbFinal, gmbInitFn]
        simp only [zero_add, Nat.Ico_zero_eq_range]
        rw [gmbSum_eq_goldbachPrefix x]
      exact congrArg (fun z => 2 * tmGmbInit.timeOf x +
        2 * (TM2Spec.comp (tmGmbLoop ora) tmGmbFin).timeOf (gmbInitFn x) +
        4 * (gmbKeyEnc x).length + 4 * (gmbStateEnc (gmbInitFn x)).length + 4 * z + 18) hout
    have ht2 : (TM2Spec.comp (tmGmbLoop ora) tmGmbFin).timeOf (gmbInitFn x) =
        2 * (tmGmbLoop ora).timeOf (gmbInitFn x) + 2 * tmGmbFin.timeOf (gmbFinal (gmbInitFn x)) +
        4 * (gmbStateEnc (gmbInitFn x)).length + 4 * (mobInvOutEnc (gmbFinal (gmbInitFn x))).length +
        4 * (natEnc (goldbachPrefix x.N x.N₀)).length + 18 := by
      rw [tm2Spec_comp_timeOf]
      have hout : (natEnc (Int.fdiv (gmbFinal (gmbInitFn x)).1
          ((((gmbFinal (gmbInitFn x)).2 * (gmbFinal (gmbInitFn x)).2 : ℕ) : ℤ))).natAbs).length =
          (natEnc (goldbachPrefix x.N x.N₀)).length := by
        dsimp only [gmbFinal, gmbInitFn]
        simp only [zero_add, Nat.Ico_zero_eq_range]
        rw [gmbSum_eq_goldbachPrefix x]
      exact congrArg (fun z => 2 * (tmGmbLoop ora).timeOf (gmbInitFn x) +
        2 * tmGmbFin.timeOf (gmbFinal (gmbInitFn x)) +
        4 * (gmbStateEnc (gmbInitFn x)).length + 4 * (mobInvOutEnc (gmbFinal (gmbInitFn x))).length +
        4 * z + 18) hout
    have ht3 : (tmGmbLoop ora).timeOf (gmbInitFn x) =
        (M * M + 1) * gmbLoopStepT ora (gmbInitFn x) +
        4 * (gmbStateEnc (gmbInitFn x)).length + 4 * (mobInvOutEnc (gmbFinal (gmbInitFn x))).length + 14 := by
      rw [tmGmbLoop_timeOf]; rfl
    have hTotNat : (tmGoldbachPrefixCore ora).timeOf x ≤
        4 * ((M * M + 1) * gmbLoopStepT ora (gmbInitFn x)) +
        2 * tmGmbInit.timeOf x + 4 * tmGmbFin.timeOf (gmbFinal (gmbInitFn x)) +
        140000 * M + 200 := by omega
    set E := (2 : ℝ) ^ (ora.c_t * (M : ℝ) / Real.sqrt (Real.log (M : ℝ)))
    have hE1 : (1 : ℝ) ≤ E := one_le_subexp_pow ora.hc_t (by omega)
    have hM1r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    have hTotR : ((tmGoldbachPrefixCore ora).timeOf x : ℝ) ≤
        4 * (((M * M + 1 : ℕ) : ℝ) * (gmbLoopStepT ora (gmbInitFn x) : ℝ)) +
        2 * (tmGmbInit.timeOf x : ℝ) + 4 * (tmGmbFin.timeOf (gmbFinal (gmbInitFn x)) : ℝ) +
        140000 * (M : ℝ) + 200 := by
      have hcast := Nat.cast_le (α := ℝ).mpr hTotNat
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hcast
    have hM21 : ((M * M + 1 : ℕ) : ℝ) ≤ (M : ℝ) ^ 3 := by
      have hn : M * M + 1 ≤ M ^ 3 := by
        have h1 : M ^ 3 = M * (M * M) := by ring
        have h2 : 3 * (M * M) ≤ M * (M * M) := Nat.mul_le_mul_right (M * M) hM3
        nlinarith only [h1, h2, hM3]
      exact_mod_cast hn
    have hStepTr : (gmbLoopStepT ora (gmbInitFn x) : ℝ) ≤ 6 * (Kloop : ℝ) * (M : ℝ) ^ D * E := by
      have hpow : (M : ℝ) ^ max (gmbStepDt ora) 1 ≤ (M : ℝ) ^ D :=
        pow_le_pow_right₀ hM1r (by dsimp only [D]; omega)
      exact le_trans hLoop.2.2.2.1 (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (mul_nonneg (by norm_num) (Nat.cast_nonneg _))) (by linarith only [hE1]))
    have hLoopMain : ((M * M + 1 : ℕ) : ℝ) * (gmbLoopStepT ora (gmbInitFn x) : ℝ) ≤
        6 * (Kloop : ℝ) * (M : ℝ) ^ (D + 3) * E := by
      have h1 := mul_le_mul hM21 hStepTr (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
      have hp : (M : ℝ) ^ 3 * (M : ℝ) ^ D = (M : ℝ) ^ (D + 3) := by rw [← pow_add]; congr 1; omega
      calc _ ≤ (M : ℝ) ^ 3 * (6 * (Kloop : ℝ) * (M : ℝ) ^ D * E) := h1
        _ = 6 * (Kloop : ℝ) * ((M : ℝ) ^ 3 * (M : ℝ) ^ D) * E := by ring
        _ = 6 * (Kloop : ℝ) * (M : ℝ) ^ (D + 3) * E := by rw [hp]
    have hMD_big : (M : ℝ) ^ D ≤ (M : ℝ) ^ (D + 3) := pow_le_pow_right₀ hM1r (by omega)
    have hPosM : (0 : ℝ) ≤ (M : ℝ) ^ (D + 3) * E :=
      mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (by linarith only [hE1])
    have hLift : ∀ (c v : ℕ), v ≤ c * M ^ D → (v : ℝ) ≤ (c : ℝ) * ((M : ℝ) ^ (D + 3) * E) := fun c v hv => by
      have h1 : (v : ℝ) ≤ (c : ℝ) * (M : ℝ) ^ D := by exact_mod_cast hv
      have h2 : (c : ℝ) * (M : ℝ) ^ D ≤ (c : ℝ) * (M : ℝ) ^ (D + 3) :=
        mul_le_mul_of_nonneg_left hMD_big (Nat.cast_nonneg c)
      rw [← mul_assoc]
      exact le_trans (le_trans h1 h2) (le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg c) (pow_nonneg (Nat.cast_nonneg M) _)) hE1)
    have hInitR := hLift Ci _ hInitT
    have hFinR := hLift Kfin _ hFinT
    have hMR := hLift 1 M (by simpa only [one_mul] using hMD)
    have h1R : (1 : ℝ) ≤ (M : ℝ) ^ (D + 3) * E :=
      le_trans (one_le_pow₀ hM1r) (le_mul_of_one_le_right (pow_nonneg (Nat.cast_nonneg M) _) hE1)
    have hAtE : (At : ℝ) * (M : ℝ) ^ (D + 3) * E =
        100 * ((Ci : ℝ) * ((M : ℝ) ^ (D + 3) * E)) +
        100 * ((Kloop : ℝ) * ((M : ℝ) ^ (D + 3) * E)) +
        100 * ((Kfin : ℝ) * ((M : ℝ) ^ (D + 3) * E)) +
        500000 * ((M : ℝ) ^ (D + 3) * E) := by
      dsimp only [At]; push_cast; ring
    have hP1 : (0 : ℝ) ≤ (Ci : ℝ) * ((M : ℝ) ^ (D + 3) * E) := mul_nonneg (Nat.cast_nonneg _) hPosM
    have hP2 : (0 : ℝ) ≤ (Kloop : ℝ) * ((M : ℝ) ^ (D + 3) * E) := mul_nonneg (Nat.cast_nonneg _) hPosM
    have hP3 : (0 : ℝ) ≤ (Kfin : ℝ) * ((M : ℝ) ^ (D + 3) * E) := mul_nonneg (Nat.cast_nonneg _) hPosM
    simp only [Nat.cast_one, one_mul] at hMR
    linarith only [hTotR, hLoopMain, hInitR, hFinR, hMR, h1R, hAtE, hP1, hP2, hP3, hPosM]
  · -- Space bound
    have hs1 := tm2Spec_comp_spaceOf_le tmGmbInit (TM2Spec.comp (tmGmbLoop ora) tmGmbFin) x
    have hs2 := tm2Spec_comp_spaceOf_le (tmGmbLoop ora) tmGmbFin (gmbInitFn x)
    have hs3 := tmGmbLoop_spaceOf ora (gmbInitFn x)
    have hmax : max (gmbLoopStepS ora (gmbInitFn x))
        (max (gmbStateEnc (gmbInitFn x)).length (mobInvOutEnc (gmbFinal (gmbInitFn x))).length) ≤
        gmbLoopStepS ora (gmbInitFn x) + (gmbStateEnc (gmbInitFn x)).length + (mobInvOutEnc (gmbFinal (gmbInitFn x))).length := by
      omega
    have hout : (natEnc (Int.fdiv (gmbFinal (gmbInitFn x)).1
        ((((gmbFinal (gmbInitFn x)).2 * (gmbFinal (gmbInitFn x)).2 : ℕ) : ℤ))).natAbs).length =
        (natEnc (goldbachPrefix x.N x.N₀)).length := by
      dsimp only [gmbFinal, gmbInitFn]
      simp only [zero_add, Nat.Ico_zero_eq_range]
      rw [gmbSum_eq_goldbachPrefix x]
    change (TM2Spec.comp tmGmbInit (TM2Spec.comp (tmGmbLoop ora) tmGmbFin)).spaceOf x ≤ _
    have hM20 : 20000 * M + 20 ≤ 50000 * M ^ D := by
      have := Nat.mul_le_mul_left 50000 hMD; omega
    have hAs : As * M ^ D = Ci * M ^ D + Kloop * M ^ D + Kfin * M ^ D + 50000 * M ^ D := by
      dsimp only [As]; ring
    omega

attribute [irreducible] tmGoldbachPrefixCore

end PrimeDirichletTM2.TM2.AffineCounting
