import PrimeDirichletTM2.AffineCounting.MobInvStepTM2

/-!
# Goldbach Correlation-Sum Oracle Interface and Möbius-Inversion Step Machine (`GoldbachMobiusStepTM2`)

Defines the clean `r = 2` Goldbach evaluation oracle `GoldbachEvalOracleTM2` computing
`PiGoldbach_rat x.N x.N₀ j₁ j₂` (`Model.ratEnc`) in bit time
`≤ A_t * (x.M)^d_t * 2^(c_t * x.M / √(log x.M))` and working space `≤ A_s * (x.M)^d_s`,
together with the `bitLen` extractor and one-step Möbius inversion `FinTM2` machine `tmGmbStep`.
-/

open Turing Computability StateTransition BigOperators Finset
open scoped Classical
open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory PrimeDirichletTM2.QuadratureMath
open PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines
open PrimeDirichletTM2.TM2.BTNEngine PrimeDirichletTM2.TM2.ArithSubroutines

namespace PrimeDirichletTM2.TM2.AffineCounting

set_option Elab.async false

/-! ## Section 1: `GoldbachEvalOracleTM2`, Bit-Length Bounds, and `tmBitLen` -/

lemma one_le_subexp_pow {c : ℝ} (hc : 0 < c) {M : ℕ} (_hM : 2 ≤ M) :
    (1 : ℝ) ≤ (2 : ℝ) ^ (c * (M : ℝ) / Real.sqrt (Real.log (M : ℝ))) :=
  Real.one_le_rpow (by norm_num)
    (div_nonneg (mul_nonneg (le_of_lt hc) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _))

/-- Valid input `((N, N₀), (j₁, j₂))` for the `r = 2` Goldbach correlation-sum oracle:
`1 ≤ j₁, j₂ ≤ x.M`. -/
abbrev GoldbachEvalInput :=
  { p : GoldbachPrefixInput × (ℕ × ℕ) //
    1 ≤ p.2.1 ∧ p.2.1 ≤ p.1.M ∧ 1 ≤ p.2.2 ∧ p.2.2 ≤ p.1.M }

/-- Binary encoding of `GoldbachEvalInput` over `Bool`. -/
def encodeGoldbachEvalInput (p : GoldbachEvalInput) : List Bool :=
  pairBitEnc nat2Enc nat2Enc ((p.val.1.N, p.val.1.N₀), p.val.2)

lemma goldbachPrefixInput_M_ge_3 (x : GoldbachPrefixInput) : 3 ≤ x.M := by
  unfold GoldbachPrefixInput.M bitLen
  have h1 : 2 ≤ Nat.log 2 x.N := by
    have h4 : 2 ^ 2 ≤ x.N := by have := x.hN; omega
    exact Nat.le_log_of_pow_le (by decide) h4
  omega

lemma evenGe4_M_ge_3 (x : EvenGe4) : 3 ≤ x.M := by
  unfold EvenGe4.M bitLen
  have h1 : 2 ≤ Nat.log 2 x.N := by
    have h4 : 2 ^ 2 ≤ x.N := by have := x.hN; omega
    exact Nat.le_log_of_pow_le (by decide) h4
  omega

lemma goldbachPrefixInput_N_lt_two_pow (x : GoldbachPrefixInput) : x.N < 2 ^ x.M :=
  lt_two_pow_bitLen x.N

lemma evenGe4_N_lt_two_pow (x : EvenGe4) : x.N < 2 ^ x.M :=
  lt_two_pow_bitLen x.N

lemma natEnc_length_eq_bitLen {n : ℕ} (hn : 1 ≤ n) : (natEnc n).length = bitLen n :=
  natEnc_length_eq_log2_add_one (by omega)

lemma goldbachKey_length_le (x : GoldbachPrefixInput) :
    (nat2Enc (x.N, x.N₀)).length ≤ 3 * x.M + 4 := by
  have hN1 : 1 ≤ x.N := by have := x.hN; omega
  have hNL : (natEnc x.N).length = x.M := natEnc_length_eq_bitLen hN1
  have hN0_le : x.N₀ ≤ x.N := le_trans x.hN₀_hi (Nat.div_le_self x.N 2)
  have hN0L : (natEnc x.N₀).length ≤ x.M := hNL ▸ natEnc_length_mono hN0_le
  rw [pairBitEnc_length]; dsimp only; omega

lemma encodeGoldbachEvalInput_length_le (p : GoldbachEvalInput) :
    (encodeGoldbachEvalInput p).length ≤ 10 * p.val.1.M + 16 := by
  have hK := goldbachKey_length_le p.val.1
  have hj1 : (natEnc p.val.2.1).length ≤ p.val.1.M :=
    le_trans (natEnc_length_le_self _) p.property.2.1
  have hj2 : (natEnc p.val.2.2).length ≤ p.val.1.M :=
    le_trans (natEnc_length_le_self _) p.property.2.2.2
  simp only [encodeGoldbachEvalInput, pairBitEnc_length] at hK ⊢
  omega

/-- Clean `r = 2` Goldbach correlation-sum evaluation oracle for Corollary 6:
computes `PiGoldbach_rat x.N x.N₀ j₁ j₂` (`Model.ratEnc`) with `TM2IODiscipline`,
bit time `≤ A_t * (x.M)^d_t * 2^(c_t * x.M / √(log x.M))`, and working space `≤ A_s * (x.M)^d_s`. -/
structure GoldbachEvalOracleTM2 where
  machine : TM2ComputableAux Bool (Option Bool)
  io : Model.TM2IODiscipline machine.tm
  c_t : ℝ
  hc_t : 0 < c_t
  A_t : ℕ
  d_t : ℕ
  A_s : ℕ
  d_s : ℕ
  timeFn : GoldbachEvalInput → ℕ
  spaceFn : GoldbachEvalInput → ℕ
  hTime : ∀ p : GoldbachEvalInput,
    (timeFn p : ℝ) ≤ (A_t : ℝ) * (p.val.1.M : ℝ) ^ d_t *
      (2 : ℝ) ^ (c_t * (p.val.1.M : ℝ) / Real.sqrt (Real.log (p.val.1.M : ℝ)))
  hSpace : ∀ p : GoldbachEvalInput, spaceFn p ≤ A_s * p.val.1.M ^ d_s
  runs : ∀ p : GoldbachEvalInput,
    Nonempty (TM2OutputsInTimeSpace machine.tm
      ((encodeGoldbachEvalInput p).map machine.inputAlphabet.invFun)
      (some ((ratEnc (PiGoldbach_rat p.val.1.N p.val.1.N₀ p.val.2.1 p.val.2.2)).map
        machine.outputAlphabet.invFun))
      (timeFn p) (spaceFn p))

/-- Space-preserving `TM2Spec` lift of `GoldbachEvalOracleTM2`. -/
noncomputable def tmGoldbachEval (ora : GoldbachEvalOracleTM2) :
    TM2Spec encodeGoldbachEvalInput ratEnc
      (fun p => PiGoldbach_rat p.val.1.N p.val.1.N₀ p.val.2.1 p.val.2.2) :=
  TM2Spec.of_perInstanceOutputs ora.machine ora.io ora.timeFn ora.spaceFn ora.runs

lemma PiGoldbach_rat_nonneg (N N₀ j₁ j₂ : ℕ) : 0 ≤ PiGoldbach_rat N N₀ j₁ j₂ := by
  unfold PiGoldbach_rat
  refine Finset.sum_nonneg fun n₁ _ => ?_
  split_ifs
  · exact mul_nonneg (vonMangoldtDivLogRat_nonneg _) (vonMangoldtDivLogRat_nonneg _)
  · exact le_rfl

lemma PiGoldbach_rat_le_N {N N₀ : ℕ} (hN₀ : N₀ ≤ N) (j₁ j₂ : ℕ) :
    PiGoldbach_rat N N₀ j₁ j₂ ≤ (N : ℚ) := by
  unfold PiGoldbach_rat
  calc ∑ n₁ ∈ Finset.Icc 2 N₀,
        (if (∃ y₁ : ℕ, 2 ≤ y₁ ∧ (n₁ : ℤ) = ((y₁ ^ j₁ : ℕ) : ℤ)) ∧
            (∃ y₂ : ℕ, 2 ≤ y₂ ∧ ((N - n₁ : ℕ) : ℤ) = ((y₂ ^ j₂ : ℕ) : ℤ)) then
          vonMangoldtDivLogRat (rootOf (n₁ : ℤ) j₁) *
            vonMangoldtDivLogRat (rootOf ((N - n₁ : ℕ) : ℤ) j₂) else 0)
      ≤ ∑ _n₁ ∈ Finset.Icc 2 N₀, (1 : ℚ) := by
        refine Finset.sum_le_sum fun n₁ _ => ?_
        split_ifs
        · exact (mul_le_of_le_one_left (vonMangoldtDivLogRat_nonneg _)
            (vonMangoldtDivLogRat_le_one _)).trans (vonMangoldtDivLogRat_le_one _)
        · norm_num
    _ = ((Finset.Icc 2 N₀).card : ℚ) := by simp
    _ ≤ (N : ℚ) := by
        have hc : (Finset.Icc 2 N₀).card ≤ N := by rw [Nat.card_Icc]; omega
        exact_mod_cast hc

lemma piGoldbach_rat_parts_bound (x : GoldbachPrefixInput) (j₁ j₂ : ℕ)
    (hj₁ : 1 ≤ j₁) (hj₂ : 1 ≤ j₂) :
    let q := PiGoldbach_rat x.N x.N₀ j₁ j₂
    q.den ≤ 2 ^ (4 * x.M) ∧
    q.num.natAbs ≤ 2 ^ (5 * x.M) ∧
    (natEnc q.den).length ≤ 4 * x.M + 1 ∧
    (intBitEnc q.num).length ≤ 5 * x.M + 2 ∧
    (ratEnc q).length ≤ 9 * x.M + 4 := by
  intro q
  have hN_le : x.N ≤ 2 ^ x.M := le_of_lt (goldbachPrefixInput_N_lt_two_pow x)
  have hN0_le : x.N₀ ≤ x.N := le_trans x.hN₀_hi (Nat.div_le_self x.N 2)
  obtain ⟨z, hz⟩ := L_M_sq_mul_PiGoldbach_rat_isInt hN_le hN0_le hj₁ hj₂
  have hLpos : 0 < (L_M x.M) ^ 2 := pow_pos (L_M_pos x.M) 2
  have hz' : (((L_M x.M) ^ 2 : ℕ) : ℚ) * q = z := by push_cast; exact hz
  have hcl := rat_clear_den_spec hLpos hz'
  have hL2_le : (L_M x.M) ^ 2 ≤ 2 ^ (4 * x.M) := by
    calc (L_M x.M) ^ 2 ≤ (2 ^ (2 * x.M)) ^ 2 := Nat.pow_le_pow_left (L_M_le_two_pow_two_mul x.M) 2
      _ = 2 ^ (4 * x.M) := by rw [← pow_mul]; congr 1; ring
  have hden_le : q.den ≤ 2 ^ (4 * x.M) := le_trans hcl.2.2 hL2_le
  have hnum := rat_num_le_of_nonneg_le (PiGoldbach_rat_nonneg x.N x.N₀ j₁ j₂)
    (PiGoldbach_rat_le_N hN0_le j₁ j₂) hden_le
  have hnum_le : q.num.natAbs ≤ 2 ^ (5 * x.M) := by
    calc q.num.natAbs ≤ x.N * 2 ^ (4 * x.M) := hnum.2
      _ ≤ 2 ^ x.M * 2 ^ (4 * x.M) := Nat.mul_le_mul_right _ hN_le
      _ = 2 ^ (5 * x.M) := by rw [← pow_add]; congr 1; ring
  have hdenL : (natEnc q.den).length ≤ 4 * x.M + 1 := natEnc_length_le_of_le_two_pow hden_le
  have hnumL : (intBitEnc q.num).length ≤ 5 * x.M + 2 := by
    rw [intBitEnc_length]; have := natEnc_length_le_of_le_two_pow hnum_le; omega
  have hratL : (ratEnc q).length ≤ 9 * x.M + 4 := by
    rw [ratEnc_length]; omega
  exact ⟨hden_le, hnum_le, hdenL, hnumL, hratL⟩

lemma tmGoldbachEval_time_space (ora : GoldbachEvalOracleTM2) (p : GoldbachEvalInput) :
    ((tmGoldbachEval ora).timeOf p : ℝ) ≤ (ora.A_t : ℝ) * (p.val.1.M : ℝ) ^ ora.d_t *
      (2 : ℝ) ^ (ora.c_t * (p.val.1.M : ℝ) / Real.sqrt (Real.log (p.val.1.M : ℝ))) ∧
    (tmGoldbachEval ora).spaceOf p ≤
      (ora.A_s + 40) * p.val.1.M ^ max ora.d_s 1 := by
  refine ⟨ora.hTime p, ?_⟩
  change ora.spaceFn p + (encodeGoldbachEvalInput p).length +
    (ratEnc (PiGoldbach_rat p.val.1.N p.val.1.N₀ p.val.2.1 p.val.2.2)).length ≤ _
  set M := p.val.1.M
  have hM3 : 3 ≤ M := goldbachPrefixInput_M_ge_3 p.val.1
  have hM1 : 1 ≤ M := by omega
  have hMd : M ^ ora.d_s ≤ M ^ max ora.d_s 1 := Nat.pow_le_pow_right hM1 (le_max_left _ _)
  have hM_D : M ≤ M ^ max ora.d_s 1 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hM1 (le_max_right ora.d_s 1)
  have hSp : ora.spaceFn p ≤ ora.A_s * M ^ max ora.d_s 1 :=
    le_trans (ora.hSpace p) (Nat.mul_le_mul_left ora.A_s hMd)
  have hIn := encodeGoldbachEvalInput_length_le p
  have hOut := (piGoldbach_rat_parts_bound p.val.1 p.val.2.1 p.val.2.2 p.property.1 p.property.2.2.1).2.2.2.2
  have hlin : (encodeGoldbachEvalInput p).length +
      (ratEnc (PiGoldbach_rat p.val.1.N p.val.1.N₀ p.val.2.1 p.val.2.2)).length ≤
      40 * M ^ max ora.d_s 1 := by
    have h1 : (encodeGoldbachEvalInput p).length +
        (ratEnc (PiGoldbach_rat p.val.1.N p.val.1.N₀ p.val.2.1 p.val.2.2)).length ≤ 40 * M := by
      dsimp only [M] at hIn hOut ⊢; omega
    exact le_trans h1 (Nat.mul_le_mul_left 40 hM_D)
  have hring : (ora.A_s + 40) * M ^ max ora.d_s 1 =
      ora.A_s * M ^ max ora.d_s 1 + 40 * M ^ max ora.d_s 1 := by ring
  omega

attribute [irreducible] tmGoldbachEval

/-- Polynomial-time `FinTM2` computing `(natEnc n).length` (equals `bitLen n` for `n ≥ 1`). -/
noncomputable def tmNatEncLen : TM2Spec natEnc natEnc (fun n => (natEnc n).length) :=
  TM2Spec.comp
    (tmRawBitsToBoolListBit.pullback natEnc (fun _ => rfl) (fun _ => rfl))
    (PTM2.listLength boolBitEnc false).spec

lemma polyTM2_natEncLen : PolyTM2 tmNatEncLen := by
  have h1 : PolyTM2 (tmRawBitsToBoolListBit.pullback natEnc (fun _ => rfl) (fun _ => rfl)) := by
    rcases polyTM2_rawBitsToBoolListBit with ⟨C, d, hC⟩
    exact ⟨C, d, fun n => hC (natEnc n)⟩
  exact h1.comp (PTM2.listLength boolBitEnc false).poly

attribute [irreducible] tmNatEncLen

/-! ## Section 2: Goldbach Möbius Loop State, Exact Integer Summand, and Identity -/

abbrev GmbRaw := GoldbachPrefixInput × ((ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℤ)))

def GmbInvar (s : GmbRaw) : Prop :=
  s.2.1.1 = s.1.M ∧
  s.2.1.2.1 = L_M s.1.M ∧
  s.2.1.2.2 = (L_M s.1.M) ^ 2 ∧
  s.2.2.2.1 = s.1.M * s.1.M

/-- Loop state `(x, ((M, (L, L^2)), (idx, (M^2, acc))))` for the `M^2` Goldbach Möbius loop. -/
abbrev GmbState := { s : GmbRaw // GmbInvar s }

def gmbKeyEnc (x : GoldbachPrefixInput) : List Bool := nat2Enc (x.N, x.N₀)

def gmbStateEnc (s : GmbState) : List Bool :=
  pairBitEnc gmbKeyEnc mobInvAuxEnc s.val

/-- Exact integer contribution of index `idx` over common denominator `(L_M x.M)^4`. -/
noncomputable def gmbTermRaw (x : GoldbachPrefixInput) (idx : ℕ) : ℤ :=
  let j₁ := idx % x.M + 1
  let j₂ := (idx / x.M) % x.M + 1
  let q := PiGoldbach_rat x.N x.N₀ j₁ j₂
  mobiusProdWeight 2 (L_M x.M) x.M idx * Int.fdiv (q.num * (((L_M x.M) ^ 2 : ℕ) : ℤ)) (q.den : ℤ)

lemma mobiusProdWeight_two_cast_rat {M : ℕ} (hM : 1 ≤ M) (idx : ℕ) :
    (mobiusProdWeight 2 (L_M M) M idx : ℚ) =
      ((L_M M : ℚ) ^ 2) *
        (((ArithmeticFunction.moebius (idx % M + 1) : ℚ) / ((idx % M + 1 : ℕ) : ℚ)) *
         ((ArithmeticFunction.moebius ((idx / M) % M + 1) : ℚ) / (((idx / M) % M + 1 : ℕ) : ℚ))) := by
  have h := mobiusProdWeight_cast_rat (r := 2) (M := M) (idx := idx) hM
  rw [h, Fin.prod_univ_two]
  simp only [decodeTuple, Fin.val_zero, Fin.val_one, pow_zero, pow_one, Nat.div_one]

lemma gmbTermRaw_cast_rat (x : GoldbachPrefixInput) (idx : ℕ) :
    (gmbTermRaw x idx : ℚ) =
      ((L_M x.M : ℚ) ^ 4) *
        (((ArithmeticFunction.moebius (idx % x.M + 1) : ℚ) / ((idx % x.M + 1 : ℕ) : ℚ)) *
         ((ArithmeticFunction.moebius ((idx / x.M) % x.M + 1) : ℚ) / (((idx / x.M) % x.M + 1 : ℕ) : ℚ)) *
         PiGoldbach_rat x.N x.N₀ (idx % x.M + 1) ((idx / x.M) % x.M + 1)) := by
  have hM1 : 1 ≤ x.M := by have := goldbachPrefixInput_M_ge_3 x; omega
  have hN_le : x.N ≤ 2 ^ x.M := le_of_lt (goldbachPrefixInput_N_lt_two_pow x)
  have hN0_le : x.N₀ ≤ x.N := le_trans x.hN₀_hi (Nat.div_le_self x.N 2)
  set j₁ := idx % x.M + 1
  set j₂ := (idx / x.M) % x.M + 1
  obtain ⟨zPi, hzPi⟩ := L_M_sq_mul_PiGoldbach_rat_isInt hN_le hN0_le (by omega : 1 ≤ j₁) (by omega : 1 ≤ j₂)
  have hzPi' : (((L_M x.M) ^ 2 : ℕ) : ℚ) * PiGoldbach_rat x.N x.N₀ j₁ j₂ = zPi := by
    push_cast; exact hzPi
  have hcl := rat_clear_den_spec (pow_pos (L_M_pos x.M) 2) hzPi'
  unfold gmbTermRaw
  simp only [j₁, j₂] at hcl hzPi ⊢
  rw [hcl.2.1, Int.cast_mul, mobiusProdWeight_two_cast_rat hM1 idx, ← hzPi]
  ring

lemma gmbTermRaw_natAbs_le (x : GoldbachPrefixInput) (idx : ℕ) :
    (gmbTermRaw x idx).natAbs ≤ 2 ^ (9 * x.M) := by
  set M := x.M
  have hN_le : x.N ≤ 2 ^ M := le_of_lt (goldbachPrefixInput_N_lt_two_pow x)
  have hN0_le : x.N₀ ≤ x.N := le_trans x.hN₀_hi (Nat.div_le_self x.N 2)
  set j₁ := idx % M + 1
  set j₂ := (idx / M) % M + 1
  obtain ⟨zPi, hzPi⟩ := L_M_sq_mul_PiGoldbach_rat_isInt hN_le hN0_le (by omega : 1 ≤ j₁) (by omega : 1 ≤ j₂)
  have hzPi' : (((L_M M) ^ 2 : ℕ) : ℚ) * PiGoldbach_rat x.N x.N₀ j₁ j₂ = zPi := by
    push_cast; exact hzPi
  have hcl := rat_clear_den_spec (pow_pos (L_M_pos M) 2) hzPi'
  have hzPi_abs : zPi.natAbs ≤ 2 ^ (5 * M) := by
    have h0 : 0 ≤ (zPi : ℚ) := by rw [← hzPi]; exact mul_nonneg (by positivity) (PiGoldbach_rat_nonneg _ _ _ _)
    have hle : (zPi : ℚ) ≤ (2 : ℚ) ^ (5 * M) := by
      rw [← hzPi]
      have hL2 : (L_M M : ℚ) ^ 2 ≤ ((2 : ℚ) ^ (2 * M)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast L_M_le_two_pow_two_mul M) 2
      have hN2 : PiGoldbach_rat x.N x.N₀ j₁ j₂ ≤ (2 : ℚ) ^ M :=
        le_trans (PiGoldbach_rat_le_N hN0_le j₁ j₂) (by exact_mod_cast hN_le)
      calc (L_M M : ℚ) ^ 2 * PiGoldbach_rat x.N x.N₀ j₁ j₂
          ≤ ((2 : ℚ) ^ (2 * M)) ^ 2 * (2 : ℚ) ^ M :=
            mul_le_mul hL2 hN2 (PiGoldbach_rat_nonneg _ _ _ _) (by positivity)
        _ = (2 : ℚ) ^ (5 * M) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    have h0z : 0 ≤ zPi := by exact_mod_cast h0
    have hlez : zPi ≤ ((2 ^ (5 * M) : ℕ) : ℤ) := by exact_mod_cast hle
    omega
  have hzm_abs : (mobiusProdWeight 2 (L_M M) M idx).natAbs ≤ 2 ^ (4 * M) := by
    calc _ ≤ (L_M M) ^ 2 := mobiusProdWeight_natAbs_le 2 (L_M M) M idx
      _ ≤ (2 ^ (2 * M)) ^ 2 := Nat.pow_le_pow_left (L_M_le_two_pow_two_mul M) 2
      _ = 2 ^ (4 * M) := by rw [← pow_mul]; congr 1; ring
  have hterm : (gmbTermRaw x idx).natAbs =
      (mobiusProdWeight 2 (L_M M) M idx).natAbs * zPi.natAbs := by
    unfold gmbTermRaw; simp only [M, j₁, j₂] at hcl ⊢; rw [hcl.2.1, Int.natAbs_mul]
  rw [hterm]
  calc (mobiusProdWeight 2 (L_M M) M idx).natAbs * zPi.natAbs
      ≤ 2 ^ (4 * M) * 2 ^ (5 * M) := Nat.mul_le_mul hzm_abs hzPi_abs
    _ = 2 ^ (9 * M) := by rw [← pow_add]; congr 1; ring

lemma gmbSum_eq_goldbachPrefix (x : GoldbachPrefixInput) :
    (Int.fdiv (∑ k ∈ Finset.range (x.M * x.M), gmbTermRaw x k)
      ((((L_M x.M) ^ 2 * (L_M x.M) ^ 2 : ℕ) : ℤ))).natAbs = goldbachPrefix x.N x.N₀ := by
  set M := x.M
  have hM1 : 1 ≤ M := by have := goldbachPrefixInput_M_ge_3 x; omega
  have hN_le : x.N ≤ 2 ^ M := le_of_lt (goldbachPrefixInput_N_lt_two_pow x)
  have hN0_le : x.N₀ ≤ x.N := le_trans x.hN₀_hi (Nat.div_le_self x.N 2)
  have hSumQ : ((∑ k ∈ Finset.range (M * M), gmbTermRaw x k : ℤ) : ℚ) =
      ((L_M M : ℚ) ^ 4) * (goldbachPrefix x.N x.N₀ : ℚ) := by
    rw [Int.cast_sum, goldbachPrefix_eq_mobius_sum hN_le hN0_le, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun k _ => (k % M + 1, (k / M) % M + 1)) ?_ ?_ ?_ ?_
    · intro k _
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      have h1 := Nat.mod_lt k (by omega : 0 < M)
      have h2 := Nat.mod_lt (k / M) (by omega : 0 < M)
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_range] at hk₁ hk₂
      have hq1 : k₁ / M < M := (Nat.div_lt_iff_lt_mul (by omega)).mpr hk₁
      have hq2 : k₂ / M < M := (Nat.div_lt_iff_lt_mul (by omega)).mpr hk₂
      have hm : k₁ % M = k₂ % M := by have := congrArg Prod.fst heq; dsimp only at this; omega
      have hd : k₁ / M = k₂ / M := by
        have := congrArg Prod.snd heq; dsimp only at this
        rw [Nat.mod_eq_of_lt hq1, Nat.mod_eq_of_lt hq2] at this; omega
      have hmul : M * (k₁ / M) = M * (k₂ / M) := congrArg (M * ·) hd
      have := Nat.div_add_mod k₁ M; have := Nat.div_add_mod k₂ M; omega
    · intro p hp
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
      refine ⟨(p.1 - 1) + M * (p.2 - 1), ?_, ?_⟩
      · rw [Finset.mem_range]
        have h1 : (p.2 - 1) + 1 ≤ M := by omega
        have h2 : M * ((p.2 - 1) + 1) ≤ M * M := Nat.mul_le_mul_left M h1
        have h3 : M * ((p.2 - 1) + 1) = M * (p.2 - 1) + M := by ring
        omega
      · have hlt1 : p.1 - 1 < M := by omega
        have hlt2 : p.2 - 1 < M := by omega
        ext
        · dsimp only
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt1]; omega
        · dsimp only
          rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hlt1, zero_add,
            Nat.mod_eq_of_lt hlt2]; omega
    · intro k _
      exact gmbTermRaw_cast_rat x k
  have hSumZ : ∑ k ∈ Finset.range (M * M), gmbTermRaw x k =
      ((goldbachPrefix x.N x.N₀ : ℕ) : ℤ) * (((L_M M) ^ 2 * (L_M M) ^ 2 : ℕ) : ℤ) := by
    have hq : ((∑ k ∈ Finset.range (M * M), gmbTermRaw x k : ℤ) : ℚ) =
        ((((goldbachPrefix x.N x.N₀ : ℕ) : ℤ) * (((L_M M) ^ 2 * (L_M M) ^ 2 : ℕ) : ℤ) : ℤ) : ℚ) := by
      rw [hSumQ]; push_cast; ring
    exact_mod_cast hq
  rw [hSumZ, Int.fdiv_eq_ediv_of_nonneg _ (Int.natCast_nonneg _),
    Int.mul_ediv_cancel _ (Int.natCast_ne_zero.mpr (Nat.ne_of_gt (Nat.mul_pos (pow_pos (L_M_pos M) 2) (pow_pos (L_M_pos M) 2))))]
  simp

/-! ## Section 3: One-Step Function `gmbStepFn`, Machine `tmGmbStep`, and Cost Bounds -/

def gmbToOracleIn (s : GmbState) : GoldbachEvalInput :=
  have hM1 : 1 ≤ s.val.1.M := by have := goldbachPrefixInput_M_ge_3 s.val.1; omega
  have h1 : s.val.2.2.1 % s.val.1.M < s.val.1.M := Nat.mod_lt _ (by omega)
  have h2 : (s.val.2.2.1 / s.val.1.M) % s.val.1.M < s.val.1.M := Nat.mod_lt _ (by omega)
  ⟨(s.val.1, (s.val.2.2.1 % s.val.1.M + 1, (s.val.2.2.1 / s.val.1.M) % s.val.1.M + 1)),
    ⟨Nat.succ_pos _, h1, Nat.succ_pos _, h2⟩⟩

noncomputable def gmbStepFn (s : GmbState) : GmbState ⊕ (ℤ × ℕ) :=
  if s.val.2.2.2.1 ≤ s.val.2.2.1 then
    Sum.inr (s.val.2.2.2.2, s.val.2.1.2.2)
  else
    Sum.inl ⟨(s.val.1, (s.val.2.1, (s.val.2.2.1 + 1,
      (s.val.2.2.2.1, s.val.2.2.2.2 + gmbTermRaw s.val.1 s.val.2.2.1)))), s.property⟩

/-- Uniform size parameter `gmbW s := s.1.M + |idx| + |acc|` for `GmbState`. -/
def gmbW (s : GmbState) : ℕ :=
  s.val.1.M + (natEnc s.val.2.2.1).length + (intBitEnc s.val.2.2.2.2).length

lemma gmbW_ge_M (s : GmbState) : s.val.1.M ≤ gmbW s := by unfold gmbW; omega
lemma gmbW_ge_3 (s : GmbState) : 3 ≤ gmbW s := le_trans (goldbachPrefixInput_M_ge_3 s.val.1) (gmbW_ge_M s)

lemma gmbStateEnc_length_le (s : GmbState) :
    (gmbStateEnc s).length ≤ 60 * gmbW s := by
  set M := s.val.1.M
  have hM3 : 3 ≤ M := goldbachPrefixInput_M_ge_3 s.val.1
  have hK := goldbachKey_length_le s.val.1
  have hML : (natEnc s.val.2.1.1).length ≤ M := by
    rw [s.property.1]; exact natEnc_length_le_self M
  have hLL : (natEnc s.val.2.1.2.1).length ≤ 2 * M + 1 := by
    rw [s.property.2.1]; exact natEnc_length_le_of_le_two_pow (L_M_le_two_pow_two_mul M)
  have hL2L : (natEnc s.val.2.1.2.2).length ≤ 4 * M + 1 := by
    rw [s.property.2.2.1]
    have hL2 : (L_M M) ^ 2 ≤ 2 ^ (4 * M) := by
      calc (L_M M) ^ 2 ≤ (2 ^ (2 * M)) ^ 2 := Nat.pow_le_pow_left (L_M_le_two_pow_two_mul M) 2
        _ = 2 ^ (4 * M) := by rw [← pow_mul]; congr 1; ring
    exact natEnc_length_le_of_le_two_pow hL2
  have hM2L : (natEnc s.val.2.2.2.1).length ≤ 2 * M + 1 := by
    rw [s.property.2.2.2]
    have hM2 : M * M ≤ 2 ^ (2 * M) := by
      have hm2 : M ≤ 2 ^ M := le_of_lt Nat.lt_two_pow_self
      calc M * M ≤ 2 ^ M * 2 ^ M := Nat.mul_le_mul hm2 hm2
        _ = 2 ^ (2 * M) := by rw [← pow_add, two_mul]
    exact natEnc_length_le_of_le_two_pow hM2
  have hW : gmbW s = M + (natEnc s.val.2.2.1).length + (intBitEnc s.val.2.2.2.2).length := rfl
  simp only [gmbStateEnc, gmbKeyEnc, mobInvAuxEnc, pairBitEnc_length] at hK ⊢
  omega

private noncomputable def ptmGmbToOracleIn :
    PTM2 (pairBitEnc nat2Enc mobInvAuxEnc) (pairBitEnc nat2Enc nat2Enc)
      (fun p => (p.1, (p.2.2.1 % p.2.1.1 + 1, (p.2.2.1 / p.2.1.1) % p.2.1.1 + 1))) :=
  let mK := PTM2.fst nat2Enc mobInvAuxEnc
  let mAux := PTM2.snd nat2Enc mobInvAuxEnc
  let mM := (mAux.comp (PTM2.fst _ _)).comp (PTM2.fst natEnc nat2Enc)
  let mIdx := (mAux.comp (PTM2.snd _ _)).comp (PTM2.fst natEnc _)
  let mJ1 := ((mIdx.pair mM).comp PTM2.natMod).comp (PTM2.addConst 1)
  let mJ2 := ((((mIdx.pair mM).comp PTM2.natDiv).pair mM).comp PTM2.natMod).comp (PTM2.addConst 1)
  mK.pair (mJ1.pair mJ2)

private noncomputable def tmGmbToOracleInRaw := ptmGmbToOracleIn.spec
private lemma polyTM2_gmbToOracleInRaw : PolyTM2 tmGmbToOracleInRaw := ptmGmbToOracleIn.poly
attribute [irreducible] tmGmbToOracleInRaw

private noncomputable def tmGmbToOracleIn :
    TM2Spec gmbStateEnc encodeGoldbachEvalInput gmbToOracleIn :=
  tmGmbToOracleInRaw.pullback (fun s : GmbState => ((s.val.1.N, s.val.1.N₀), s.val.2))
    (fun _ => rfl) (fun s => by simp only [encodeGoldbachEvalInput, gmbToOracleIn, s.property.1])

private lemma tmGmbToOracleIn_poly :
    ∃ C d : ℕ, ∀ s : GmbState,
      tmGmbToOracleIn.timeOf s ≤ C * ((gmbStateEnc s).length + 1) ^ d ∧
      tmGmbToOracleIn.spaceOf s ≤ C * ((gmbStateEnc s).length + 1) ^ d := by
  rcases polyTM2_gmbToOracleInRaw with ⟨C, d, hC⟩
  exact ⟨C, d, fun s => hC ((s.val.1.N, s.val.1.N₀), s.val.2)⟩
attribute [irreducible] tmGmbToOracleIn

private noncomputable def ptmGmbMobArgs :
    PTM2 (pairBitEnc nat2Enc mobInvAuxEnc) nat3Enc
      (fun p => (p.2.1.2.1, p.2.1.1, p.2.2.1)) :=
  let mAux := PTM2.snd nat2Enc mobInvAuxEnc
  let mP1 := mAux.comp (PTM2.fst _ _)
  let mM := mP1.comp (PTM2.fst natEnc nat2Enc)
  let mL := (mP1.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let mIdx := (mAux.comp (PTM2.snd _ _)).comp (PTM2.fst natEnc _)
  mL.pair (mM.pair mIdx)

private noncomputable def tmGmbMobArgsRaw := ptmGmbMobArgs.spec
private lemma polyTM2_gmbMobArgsRaw : PolyTM2 tmGmbMobArgsRaw := ptmGmbMobArgs.poly
attribute [irreducible] tmGmbMobArgsRaw

private noncomputable def tmGmbMobArgs :
    TM2Spec gmbStateEnc nat3Enc (fun s => (L_M s.val.1.M, s.val.1.M, s.val.2.2.1)) :=
  tmGmbMobArgsRaw.pullback (fun s : GmbState => ((s.val.1.N, s.val.1.N₀), s.val.2))
    (fun _ => rfl) (fun s => by simp only [s.property.1, s.property.2.1])

private lemma tmGmbMobArgs_poly :
    ∃ C d : ℕ, ∀ s : GmbState,
      tmGmbMobArgs.timeOf s ≤ C * ((gmbStateEnc s).length + 1) ^ d ∧
      tmGmbMobArgs.spaceOf s ≤ C * ((gmbStateEnc s).length + 1) ^ d := by
  rcases polyTM2_gmbMobArgsRaw with ⟨C, d, hC⟩
  exact ⟨C, d, fun s => hC ((s.val.1.N, s.val.1.N₀), s.val.2)⟩
attribute [irreducible] tmGmbMobArgs

private noncomputable def ptmGmbCond :
    PTM2 (pairBitEnc nat2Enc mobInvAuxEnc) boolBitEnc (fun p => decide (p.2.2.2.1 ≤ p.2.2.1)) :=
  let mP2 := (PTM2.snd nat2Enc mobInvAuxEnc).comp (PTM2.snd _ _)
  let mIdx := mP2.comp (PTM2.fst natEnc _)
  let mM2 := (mP2.comp (PTM2.snd natEnc _)).comp (PTM2.fst natEnc intBitEnc)
  (mM2.pair mIdx).comp PTM2.natLe

private noncomputable def tmGmbCondRaw := ptmGmbCond.spec
private lemma polyTM2_gmbCondRaw : PolyTM2 tmGmbCondRaw := ptmGmbCond.poly
attribute [irreducible] tmGmbCondRaw

private noncomputable def tmGmbCond :
    TM2Spec gmbStateEnc boolBitEnc (fun s => decide (s.val.2.2.2.1 ≤ s.val.2.2.1)) :=
  tmGmbCondRaw.pullback (fun s : GmbState => ((s.val.1.N, s.val.1.N₀), s.val.2))
    (fun _ => rfl) (fun _ => rfl)

private lemma tmGmbCond_poly :
    ∃ C d : ℕ, ∀ s : GmbState,
      tmGmbCond.timeOf s ≤ C * ((gmbStateEnc s).length + 1) ^ d ∧
      tmGmbCond.spaceOf s ≤ C * ((gmbStateEnc s).length + 1) ^ d := by
  rcases polyTM2_gmbCondRaw with ⟨C, d, hC⟩
  exact ⟨C, d, fun s => hC ((s.val.1.N, s.val.1.N₀), s.val.2)⟩
attribute [irreducible] tmGmbCond

private noncomputable def ptmGmbDone :
    PTM2 (pairBitEnc nat2Enc mobInvAuxEnc) (sumBitEnc (pairBitEnc nat2Enc mobInvAuxEnc) mobInvOutEnc)
      (fun p => Sum.inr (p.2.2.2.2, p.2.1.2.2)) :=
  let mAux := PTM2.snd nat2Enc mobInvAuxEnc
  let mL2 := ((mAux.comp (PTM2.fst _ _)).comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let mAcc := ((mAux.comp (PTM2.snd _ _)).comp (PTM2.snd natEnc _)).comp (PTM2.snd natEnc intBitEnc)
  (mAcc.pair mL2).comp (PTM2.inr _ mobInvOutEnc)

private noncomputable def tmGmbDoneRaw := ptmGmbDone.spec
private lemma polyTM2_gmbDoneRaw : PolyTM2 tmGmbDoneRaw := ptmGmbDone.poly
attribute [irreducible] tmGmbDoneRaw

private noncomputable def tmGmbDone :
    TM2Spec gmbStateEnc (sumBitEnc gmbStateEnc mobInvOutEnc)
      (fun s => Sum.inr (s.val.2.2.2.2, s.val.2.1.2.2)) :=
  tmGmbDoneRaw.pullback (fun s : GmbState => ((s.val.1.N, s.val.1.N₀), s.val.2))
    (fun _ => rfl) (fun _ => rfl)

private lemma tmGmbDone_poly :
    ∃ C d : ℕ, ∀ s : GmbState,
      tmGmbDone.timeOf s ≤ C * ((gmbStateEnc s).length + 1) ^ d ∧
      tmGmbDone.spaceOf s ≤ C * ((gmbStateEnc s).length + 1) ^ d := by
  rcases polyTM2_gmbDoneRaw with ⟨C, d, hC⟩
  exact ⟨C, d, fun s => hC ((s.val.1.N, s.val.1.N₀), s.val.2)⟩
attribute [irreducible] tmGmbDone

private abbrev GmbStepArgEnc :=
  pairBitEnc (pairBitEnc nat2Enc mobInvAuxEnc) (pairBitEnc (pairBitEnc intBitEnc natEnc) intBitEnc)

private noncomputable def ptmGmbCombine :
    PTM2 GmbStepArgEnc (sumBitEnc (pairBitEnc nat2Enc mobInvAuxEnc) mobInvOutEnc)
      (fun p =>
        let raw := p.1
        let qNum := p.2.1.1
        let qDen := p.2.1.2
        let zM := p.2.2
        let L2 := raw.2.1.2.2
        let idx := raw.2.2.1
        let M2 := raw.2.2.2.1
        let acc := raw.2.2.2.2
        Sum.inl (raw.1, (raw.2.1, (idx + 1, (M2, acc + zM * Int.fdiv (qNum * (L2 : ℤ)) (qDen : ℤ)))))) :=
  let mRaw := PTM2.fst (pairBitEnc nat2Enc mobInvAuxEnc) (pairBitEnc (pairBitEnc intBitEnc natEnc) intBitEnc)
  let mRes := PTM2.snd (pairBitEnc nat2Enc mobInvAuxEnc) (pairBitEnc (pairBitEnc intBitEnc natEnc) intBitEnc)
  let mK := mRaw.comp (PTM2.fst nat2Enc mobInvAuxEnc)
  let mAux := mRaw.comp (PTM2.snd nat2Enc mobInvAuxEnc)
  let mP1 := mAux.comp (PTM2.fst _ _)
  let mP2 := mAux.comp (PTM2.snd _ _)
  let mL2 := (mP1.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let mIdx := mP2.comp (PTM2.fst natEnc _)
  let mP22 := mP2.comp (PTM2.snd natEnc _)
  let mM2 := mP22.comp (PTM2.fst natEnc intBitEnc)
  let mAcc := mP22.comp (PTM2.snd natEnc intBitEnc)
  let mRat := mRes.comp (PTM2.fst (pairBitEnc intBitEnc natEnc) intBitEnc)
  let mQNum := mRat.comp (PTM2.fst intBitEnc natEnc)
  let mQDen := mRat.comp (PTM2.snd intBitEnc natEnc)
  let mZM := mRes.comp (PTM2.snd (pairBitEnc intBitEnc natEnc) intBitEnc)
  let mZPi := ((mQNum.pair (mL2.comp ptmNatToInt)).comp ptmIntMul |>.pair (mQDen.comp ptmNatToInt)).comp ptmIntDivFloor
  let mTerm := (mZM.pair mZPi).comp ptmIntMul
  let mAcc' := (mAcc.pair mTerm).comp ptmIntAdd
  let mIdx' := mIdx.comp (PTM2.addConst 1)
  (mK.pair (mP1.pair (mIdx'.pair (mM2.pair mAcc')))).comp (PTM2.inl _ mobInvOutEnc)

private noncomputable def tmGmbCombineRaw := ptmGmbCombine.spec
private lemma polyTM2_gmbCombineRaw : PolyTM2 tmGmbCombineRaw := ptmGmbCombine.poly
attribute [irreducible] tmGmbCombineRaw

private noncomputable def tmGmbCombine :
    TM2Spec (pairBitEnc gmbStateEnc (pairBitEnc (pairBitEnc intBitEnc natEnc) intBitEnc))
      (sumBitEnc gmbStateEnc mobInvOutEnc)
      (fun p =>
        let s := p.1
        let qNum := p.2.1.1
        let qDen := p.2.1.2
        let zM := p.2.2
        let L2 := s.val.2.1.2.2
        let idx := s.val.2.2.1
        let M2 := s.val.2.2.2.1
        let acc := s.val.2.2.2.2
        Sum.inl ⟨(s.val.1, (s.val.2.1, (idx + 1, (M2, acc + zM * Int.fdiv (qNum * (L2 : ℤ)) (qDen : ℤ))))), s.property⟩) :=
  tmGmbCombineRaw.pullback
    (fun p : GmbState × ((ℤ × ℕ) × ℤ) => (((p.1.val.1.N, p.1.val.1.N₀), p.1.val.2), p.2))
    (fun _ => rfl) (fun _ => rfl)

private lemma tmGmbCombine_poly :
    ∃ C d : ℕ, ∀ p : GmbState × ((ℤ × ℕ) × ℤ),
      tmGmbCombine.timeOf p ≤
        C * ((pairBitEnc gmbStateEnc (pairBitEnc (pairBitEnc intBitEnc natEnc) intBitEnc) p).length + 1) ^ d ∧
      tmGmbCombine.spaceOf p ≤
        C * ((pairBitEnc gmbStateEnc (pairBitEnc (pairBitEnc intBitEnc natEnc) intBitEnc) p).length + 1) ^ d := by
  rcases polyTM2_gmbCombineRaw with ⟨C, d, hC⟩
  exact ⟨C, d, fun p => hC (((p.1.val.1.N, p.1.val.1.N₀), p.1.val.2), p.2)⟩
attribute [irreducible] tmGmbCombine

private noncomputable def tmGmbStepCont (ora : GoldbachEvalOracleTM2) :
    TM2Spec gmbStateEnc (sumBitEnc gmbStateEnc mobInvOutEnc)
      (fun s => Sum.inl ⟨(s.val.1, (s.val.2.1, (s.val.2.2.1 + 1,
        (s.val.2.2.2.1, s.val.2.2.2.2 + gmbTermRaw s.val.1 s.val.2.2.1)))), s.property⟩) :=
  let mRat := TM2Spec.comp tmGmbToOracleIn (TM2Spec.comp (tmGoldbachEval ora) tmDecodeRatEnc)
  let mMob := TM2Spec.comp tmGmbMobArgs (tmMobiusProdWeight 2)
  let mWork := TM2Spec.comp (TM2Spec.pair (TM2Spec.id gmbStateEnc) (TM2Spec.pair mRat mMob)) tmGmbCombine
  mWork.pullback _root_.id (fun _ => rfl) (fun s => by
    dsimp only [gmbTermRaw, gmbToOracleIn, id_eq]
    rw [s.property.2.2.1])

/-- One-step `FinTM2` machine for the `M^2` Goldbach Möbius inversion loop. -/
noncomputable def tmGmbStep (ora : GoldbachEvalOracleTM2) :
    TM2Spec gmbStateEnc (sumBitEnc gmbStateEnc mobInvOutEnc) gmbStepFn :=
  (TM2Spec.cond tmGmbCond tmGmbDone (tmGmbStepCont ora)).pullback _root_.id (fun _ => rfl)
    (fun s => by
      dsimp only [gmbStepFn, id_eq]
      by_cases h : s.val.2.2.2.1 ≤ s.val.2.2.1 <;> simp [h])

private lemma gmbStep_aux_lens (s : GmbState) :
    let W := gmbW s
    let p := gmbToOracleIn s
    let q := PiGoldbach_rat p.val.1.N p.val.1.N₀ p.val.2.1 p.val.2.2
    let zM := mobiusProdWeight 2 (L_M s.val.1.M) s.val.1.M s.val.2.2.1
    (gmbStateEnc s).length ≤ 60 * W ∧
    (encodeGoldbachEvalInput p).length ≤ 20 * W ∧
    (ratEnc q).length ≤ 12 * W ∧
    (pairBitEnc intBitEnc natEnc (q.num, q.den)).length ≤ 20 * W ∧
    (nat3Enc (L_M s.val.1.M, s.val.1.M, s.val.2.2.1)).length ≤ 12 * W ∧
    (intBitEnc zM).length ≤ 6 * W ∧
    (pairBitEnc (pairBitEnc intBitEnc natEnc) intBitEnc ((q.num, q.den), zM)).length ≤ 50 * W ∧
    (pairBitEnc gmbStateEnc (pairBitEnc (pairBitEnc intBitEnc natEnc) intBitEnc) (s, ((q.num, q.den), zM))).length ≤ 180 * W ∧
    (sumBitEnc gmbStateEnc mobInvOutEnc (Sum.inr (s.val.2.2.2.2, s.val.2.1.2.2))).length ≤ 12 * W ∧
    (sumBitEnc gmbStateEnc mobInvOutEnc (Sum.inl (⟨(s.val.1, (s.val.2.1, (s.val.2.2.1 + 1,
        (s.val.2.2.2.1, s.val.2.2.2.2 + gmbTermRaw s.val.1 s.val.2.2.1)))), s.property⟩ : GmbState))).length ≤ 100 * W := by
  intro W p q zM
  have hM3 : 3 ≤ s.val.1.M := goldbachPrefixInput_M_ge_3 s.val.1
  have hMW : s.val.1.M ≤ W := gmbW_ge_M s
  have hW3 : 3 ≤ W := gmbW_ge_3 s
  have hSt := gmbStateEnc_length_le s
  have hIn := encodeGoldbachEvalInput_length_le p
  have hQ := piGoldbach_rat_parts_bound p.val.1 p.val.2.1 p.val.2.2 p.property.1 p.property.2.2.1
  have hRpair : (pairBitEnc intBitEnc natEnc (q.num, q.den)).length ≤ 20 * W := by
    rw [pairBitEnc_length]; dsimp only [q, p, gmbToOracleIn] at hQ ⊢; omega
  have hL_L : (natEnc (L_M s.val.1.M)).length ≤ 2 * s.val.1.M + 1 :=
    natEnc_length_le_of_le_two_pow (L_M_le_two_pow_two_mul s.val.1.M)
  have hM_L : (natEnc s.val.1.M).length ≤ s.val.1.M := natEnc_length_le_self _
  have hIdx_L : (natEnc s.val.2.2.1).length ≤ W := by unfold W gmbW; omega
  have hAcc_L : (intBitEnc s.val.2.2.2.2).length ≤ W := by unfold W gmbW; omega
  have hMobArg : (nat3Enc (L_M s.val.1.M, s.val.1.M, s.val.2.2.1)).length ≤ 12 * W := by
    rw [BTNEngine.nat3Enc_len]; dsimp only; omega
  have hZM_L : (intBitEnc zM).length ≤ 6 * W := by
    have h1 : zM.natAbs ≤ 2 ^ (4 * s.val.1.M) := by
      calc zM.natAbs ≤ (L_M s.val.1.M) ^ 2 := mobiusProdWeight_natAbs_le 2 (L_M s.val.1.M) s.val.1.M s.val.2.2.1
        _ ≤ (2 ^ (2 * s.val.1.M)) ^ 2 := Nat.pow_le_pow_left (L_M_le_two_pow_two_mul s.val.1.M) 2
        _ = 2 ^ (4 * s.val.1.M) := by rw [← pow_mul]; congr 1; ring
    rw [intBitEnc_length]; have := natEnc_length_le_of_le_two_pow h1; omega
  have hRes : (pairBitEnc (pairBitEnc intBitEnc natEnc) intBitEnc ((q.num, q.den), zM)).length ≤ 50 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hArg : (pairBitEnc gmbStateEnc (pairBitEnc (pairBitEnc intBitEnc natEnc) intBitEnc) (s, ((q.num, q.den), zM))).length ≤ 180 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hL2_L : (natEnc s.val.2.1.2.2).length ≤ 4 * s.val.1.M + 1 := by
    rw [s.property.2.2.1]
    have hL2 : (L_M s.val.1.M) ^ 2 ≤ 2 ^ (4 * s.val.1.M) := by
      calc (L_M s.val.1.M) ^ 2 ≤ (2 ^ (2 * s.val.1.M)) ^ 2 := Nat.pow_le_pow_left (L_M_le_two_pow_two_mul _) 2
        _ = 2 ^ (4 * s.val.1.M) := by rw [← pow_mul]; congr 1; ring
    exact natEnc_length_le_of_le_two_pow hL2
  have hOutR : (sumBitEnc gmbStateEnc mobInvOutEnc (Sum.inr (s.val.2.2.2.2, s.val.2.1.2.2))).length ≤ 12 * W := by
    simp only [sumBitEnc, mobInvOutEnc, List.length_cons, pairBitEnc_length]; omega
  have hOutL : (sumBitEnc gmbStateEnc mobInvOutEnc (Sum.inl (⟨(s.val.1, (s.val.2.1, (s.val.2.2.1 + 1,
      (s.val.2.2.2.1, s.val.2.2.2.2 + gmbTermRaw s.val.1 s.val.2.2.1)))), s.property⟩ : GmbState))).length ≤ 100 * W := by
    have hIdx1 : (natEnc (s.val.2.2.1 + 1)).length ≤ (natEnc s.val.2.2.1).length + 1 :=
      ArithSubroutines.natEnc_length_succ_le _
    have hAcc1 : (intBitEnc (s.val.2.2.2.2 + gmbTermRaw s.val.1 s.val.2.2.1)).length ≤
        (intBitEnc s.val.2.2.2.2).length + 9 * s.val.1.M + 3 := by
      have h1 := Int.natAbs_add_le s.val.2.2.2.2 (gmbTermRaw s.val.1 s.val.2.2.1)
      have h2 := le_trans (natEnc_length_mono h1) (natEnc_length_add_le _ _)
      have h3 := natEnc_length_le_of_le_two_pow (gmbTermRaw_natAbs_le s.val.1 s.val.2.2.1)
      rw [intBitEnc_length, intBitEnc_length]; omega
    have hSt1 := gmbStateEnc_length_le ⟨(s.val.1, (s.val.2.1, (s.val.2.2.1 + 1,
      (s.val.2.2.2.1, s.val.2.2.2.2 + gmbTermRaw s.val.1 s.val.2.2.1)))), s.property⟩
    have hW1 : gmbW ⟨(s.val.1, (s.val.2.1, (s.val.2.2.1 + 1,
        (s.val.2.2.2.1, s.val.2.2.2.2 + gmbTermRaw s.val.1 s.val.2.2.1)))), s.property⟩ ≤ 12 * W := by
      unfold gmbW; dsimp only; unfold W gmbW; omega
    -- Tighter direct bound via `gmbStateEnc` fields:
    have hK := goldbachKey_length_le s.val.1
    have hM2_L : (natEnc s.val.2.2.2.1).length ≤ 2 * s.val.1.M + 1 := by
      rw [s.property.2.2.2]
      have hm2 : s.val.1.M ≤ 2 ^ s.val.1.M := le_of_lt Nat.lt_two_pow_self
      exact natEnc_length_le_of_le_two_pow (by
        calc s.val.1.M * s.val.1.M ≤ 2 ^ s.val.1.M * 2 ^ s.val.1.M := Nat.mul_le_mul hm2 hm2
          _ = 2 ^ (2 * s.val.1.M) := by rw [← pow_add, two_mul])
    simp only [sumBitEnc, gmbStateEnc, gmbKeyEnc, mobInvAuxEnc, List.length_cons, pairBitEnc_length] at hK ⊢
    rw [s.property.1, s.property.2.1]
    omega
  exact ⟨hSt, by dsimp only [p, gmbToOracleIn] at hIn ⊢; omega,
    by dsimp only [q, p, gmbToOracleIn] at hQ ⊢; omega, hRpair, hMobArg, hZM_L, hRes, hArg, hOutR, hOutL⟩

private lemma tmGmbStepCont_nat_bounds (ora : GoldbachEvalOracleTM2) (s : GmbState) :
    let M := s.val.1.M
    let W := gmbW s
    let p := gmbToOracleIn s
    let q := PiGoldbach_rat p.val.1.N p.val.1.N₀ p.val.2.1 p.val.2.2
    let zM := mobiusProdWeight 2 (L_M M) M s.val.2.2.1
    (tmGmbStepCont ora).timeOf s ≤
      32 * (tmGoldbachEval ora).timeOf p + 16 * tmGmbToOracleIn.timeOf s +
      16 * tmGmbMobArgs.timeOf s + 16 * (tmMobiusProdWeight 2).timeOf (L_M M, M, s.val.2.2.1) +
      2 * tmGmbCombine.timeOf (s, ((q.num, q.den), zM)) + 20000 * W + 1000 ∧
    (tmGmbStepCont ora).spaceOf s ≤
      (tmGoldbachEval ora).spaceOf p + tmGmbToOracleIn.spaceOf s +
      tmGmbMobArgs.spaceOf s + (tmMobiusProdWeight 2).spaceOf (L_M M, M, s.val.2.2.1) +
      tmGmbCombine.spaceOf (s, ((q.num, q.den), zM)) + 4000 * W + 500 := by
  intro M W p q zM
  have hW3 : 3 ≤ W := gmbW_ge_3 s
  have hL := gmbStep_aux_lens s
  have hDec := tmDecodeRatEnc_cost q
  set mRat := TM2Spec.comp tmGmbToOracleIn (TM2Spec.comp (tmGoldbachEval ora) tmDecodeRatEnc)
  set mMob := TM2Spec.comp tmGmbMobArgs (tmMobiusProdWeight 2)
  constructor
  · have ht1 : (tmGmbStepCont ora).timeOf s =
        2 * (TM2Spec.pair (TM2Spec.id gmbStateEnc) (TM2Spec.pair mRat mMob)).timeOf s +
        2 * tmGmbCombine.timeOf (s, ((q.num, q.den), zM)) +
        4 * (gmbStateEnc s).length +
        4 * (pairBitEnc gmbStateEnc (pairBitEnc (pairBitEnc intBitEnc natEnc) intBitEnc) (s, ((q.num, q.den), zM))).length +
        4 * (sumBitEnc gmbStateEnc mobInvOutEnc (Sum.inl (⟨(s.val.1, (s.val.2.1, (s.val.2.2.1 + 1,
          (s.val.2.2.2.1, s.val.2.2.2.2 + gmbTermRaw s.val.1 s.val.2.2.1)))), s.property⟩ : GmbState))).length + 18 := by
      change (TM2Spec.comp (TM2Spec.pair (TM2Spec.id gmbStateEnc) (TM2Spec.pair mRat mMob)) tmGmbCombine).timeOf s = _
      rw [tm2Spec_comp_timeOf]
      simp only [gmbTermRaw, gmbToOracleIn, s.property.2.2.1]; rfl
    have ht2 : (TM2Spec.pair (TM2Spec.id gmbStateEnc) (TM2Spec.pair mRat mMob)).timeOf s =
        2 * (TM2Spec.id gmbStateEnc).timeOf s + 2 * (TM2Spec.pair mRat mMob).timeOf s +
        6 * (gmbStateEnc s).length + 4 * (gmbStateEnc s).length +
        4 * (pairBitEnc (pairBitEnc intBitEnc natEnc) intBitEnc ((q.num, q.den), zM)).length + 22 := by
      rw [tm2Spec_pair_timeOf]
    have ht3 : (TM2Spec.pair mRat mMob).timeOf s =
        2 * mRat.timeOf s + 2 * mMob.timeOf s + 6 * (gmbStateEnc s).length +
        4 * (pairBitEnc intBitEnc natEnc (q.num, q.den)).length + 4 * (intBitEnc zM).length + 22 := by
      rw [tm2Spec_pair_timeOf]
    have ht4 : mRat.timeOf s =
        2 * tmGmbToOracleIn.timeOf s + 2 * (TM2Spec.comp (tmGoldbachEval ora) tmDecodeRatEnc).timeOf p +
        4 * (gmbStateEnc s).length + 4 * (encodeGoldbachEvalInput p).length +
        4 * (pairBitEnc intBitEnc natEnc (q.num, q.den)).length + 18 := by
      dsimp only [mRat]; rw [tm2Spec_comp_timeOf]
    have ht5 : (TM2Spec.comp (tmGoldbachEval ora) tmDecodeRatEnc).timeOf p =
        2 * (tmGoldbachEval ora).timeOf p + 2 * tmDecodeRatEnc.timeOf q +
        4 * (encodeGoldbachEvalInput p).length + 4 * (ratEnc q).length +
        4 * (pairBitEnc intBitEnc natEnc (q.num, q.den)).length + 18 := by
      rw [tm2Spec_comp_timeOf]
    have ht6 : mMob.timeOf s =
        2 * tmGmbMobArgs.timeOf s + 2 * (tmMobiusProdWeight 2).timeOf (L_M M, M, s.val.2.2.1) +
        4 * (gmbStateEnc s).length + 4 * (nat3Enc (L_M M, M, s.val.2.2.1)).length +
        4 * (intBitEnc zM).length + 18 := by
      dsimp only [mMob]; rw [tm2Spec_comp_timeOf]
    have hId_t : (TM2Spec.id gmbStateEnc).timeOf s ≤ 4 * (gmbStateEnc s).length + 8 := by
      rw [tm2Spec_id_timeOf]; omega
    dsimp only [M, W, p, q, zM] at hW3 hL hDec ht1 ht2 ht3 ht4 ht5 ht6 hId_t ⊢
    omega
  · have h1 := tm2Spec_comp_spaceOf_le (TM2Spec.pair (TM2Spec.id gmbStateEnc) (TM2Spec.pair mRat mMob)) tmGmbCombine s
    have h2 := tm2Spec_pair_spaceOf_le (TM2Spec.id gmbStateEnc) (TM2Spec.pair mRat mMob) s
    have h3 := tm2Spec_pair_spaceOf_le mRat mMob s
    have h4 := tm2Spec_comp_spaceOf_le tmGmbToOracleIn (TM2Spec.comp (tmGoldbachEval ora) tmDecodeRatEnc) s
    have h5 := tm2Spec_comp_spaceOf_le (tmGoldbachEval ora) tmDecodeRatEnc p
    have h6 := tm2Spec_comp_spaceOf_le tmGmbMobArgs (tmMobiusProdWeight 2) s
    have hId_s : (TM2Spec.id gmbStateEnc).spaceOf s = 3 * (gmbStateEnc s).length + 1 := tm2Spec_id_spaceOf _ _
    have hOutEq : (sumBitEnc gmbStateEnc mobInvOutEnc (Sum.inl (⟨(s.val.1, (s.val.2.1, (s.val.2.2.1 + 1,
        (s.val.2.2.2.1, s.val.2.2.2.2 + zM * Int.fdiv (q.num * (s.val.2.1.2.2 : ℤ)) (q.den : ℤ))))), s.property⟩ : GmbState))).length =
        (sumBitEnc gmbStateEnc mobInvOutEnc (Sum.inl (⟨(s.val.1, (s.val.2.1, (s.val.2.2.1 + 1,
        (s.val.2.2.2.1, s.val.2.2.2.2 + gmbTermRaw s.val.1 s.val.2.2.1)))), s.property⟩ : GmbState))).length := by
      simp only [gmbTermRaw, q, p, gmbToOracleIn, zM, M, s.property.2.2.1]
    change (TM2Spec.comp (TM2Spec.pair (TM2Spec.id gmbStateEnc) (TM2Spec.pair mRat mMob)) tmGmbCombine).spaceOf s ≤ _
    dsimp only [mRat, mMob, M, W, p, q, zM] at hW3 hL hDec h1 h2 h3 h4 h5 h6 hId_s hOutEq ⊢
    omega

attribute [irreducible] tmGmbStepCont

private lemma tmGmbStep_space_exists (ora : GoldbachEvalOracleTM2) :
    ∃ As ds : ℕ, ∀ s : GmbState, (tmGmbStep ora).spaceOf s ≤ As * gmbW s ^ ds := by
  obtain ⟨Cc, dc, hCc⟩ := tmGmbCond_poly
  obtain ⟨Cd, dd, hCd⟩ := tmGmbDone_poly
  obtain ⟨Co, do_, hCo⟩ := tmGmbToOracleIn_poly
  obtain ⟨Ca, da, hCa⟩ := tmGmbMobArgs_poly
  obtain ⟨Cm, dm, hCm⟩ := tmMobiusProdWeight_bound 2
  obtain ⟨Cb, db, hCb⟩ := tmGmbCombine_poly
  set Ds := max (max (max dc dd) (max do_ da)) (max (max dm db) (max ora.d_s 1))
  set P := Cc + Cd + Co + Ca + Cm + Cb + ora.A_s + 100
  set K := P * 200 ^ Ds + 10000
  refine ⟨K, Ds, fun s => ?_⟩
  set M := s.val.1.M
  set W := gmbW s
  have hM3 : 3 ≤ M := goldbachPrefixInput_M_ge_3 s.val.1
  have hMW : M ≤ W := gmbW_ge_M s
  have hW3 : 3 ≤ W := gmbW_ge_3 s
  have hW1 : 1 ≤ W := by omega
  have hDs1 : 1 ≤ Ds := by dsimp only [Ds]; omega
  have hL := gmbStep_aux_lens s
  set p := gmbToOracleIn s
  set q := PiGoldbach_rat p.val.1.N p.val.1.N₀ p.val.2.1 p.val.2.2
  set zM := mobiusProdWeight 2 (L_M M) M s.val.2.2.1
  have hpow : ∀ {n e : ℕ}, n ≤ 200 * W → e ≤ Ds → n ^ e ≤ 200 ^ Ds * W ^ Ds := fun {n e} hn he =>
    calc n ^ e ≤ (200 * W) ^ e := Nat.pow_le_pow_left hn e
      _ ≤ (200 * W) ^ Ds := Nat.pow_le_pow_right (by omega) he
      _ = 200 ^ Ds * W ^ Ds := Nat.mul_pow 200 W Ds
  have hC_s := le_trans (hCc s).2 (Nat.mul_le_mul_left Cc (hpow (by omega) (by dsimp only [Ds]; omega)))
  have hD_s := le_trans (hCd s).2 (Nat.mul_le_mul_left Cd (hpow (by omega) (by dsimp only [Ds]; omega)))
  have hO_s := le_trans (hCo s).2 (Nat.mul_le_mul_left Co (hpow (by omega) (by dsimp only [Ds]; omega)))
  have hA_s := le_trans (hCa s).2 (Nat.mul_le_mul_left Ca (hpow (by omega) (by dsimp only [Ds]; omega)))
  have hB_s := le_trans (hCb (s, ((q.num, q.den), zM))).2 (Nat.mul_le_mul_left Cb (hpow (by dsimp only [p, q, zM, M] at hL ⊢; omega) (by dsimp only [Ds]; omega)))
  have hL_W : (natEnc (L_M M)).length ≤ 3 * W := by
    have := natEnc_length_le_of_le_two_pow (L_M_le_two_pow_two_mul M); omega
  have hIdx_W : (natEnc s.val.2.2.1).length ≤ 3 * W := by unfold W gmbW; omega
  have hM_s := le_trans (hCm (L_M M) M s.val.2.2.1 (3 * W) (by omega) (by omega) (by omega) hL_W hIdx_W).2
    (Nat.mul_le_mul_left Cm (hpow (by omega) (by dsimp only [Ds]; omega)))
  have hOra_s : (tmGoldbachEval ora).spaceOf p ≤ (ora.A_s + 40) * (200 ^ Ds * W ^ Ds) := by
    have hp1 : M ^ max ora.d_s 1 ≤ W ^ Ds :=
      le_trans (Nat.pow_le_pow_left hMW _) (Nat.pow_le_pow_right hW1 (by dsimp only [Ds]; omega))
    have h1p : 1 ≤ 200 ^ Ds := Nat.one_le_pow _ _ (by decide)
    exact le_trans (tmGoldbachEval_time_space ora p).2
      (Nat.mul_le_mul_left _ (le_trans hp1 (Nat.le_mul_of_pos_left _ h1p)))
  have hCont := (tmGmbStepCont_nat_bounds ora s).2
  have hCond_s := tm2Spec_cond_spaceOf_le tmGmbCond tmGmbDone (tmGmbStepCont ora) s
  change (TM2Spec.cond tmGmbCond tmGmbDone (tmGmbStepCont ora)).spaceOf s ≤ _
  have hWD : W ≤ W ^ Ds := by simpa only [pow_one] using Nat.pow_le_pow_right hW1 hDs1
  have hSum : (TM2Spec.cond tmGmbCond tmGmbDone (tmGmbStepCont ora)).spaceOf s ≤
      (Cc + Cd + Co + Ca + Cm + Cb + ora.A_s + 40) * (200 ^ Ds * W ^ Ds) + 6000 * W := by
    have hring : (Cc + Cd + Co + Ca + Cm + Cb + ora.A_s + 40) * (200 ^ Ds * W ^ Ds) =
        Cc * (200 ^ Ds * W ^ Ds) + Cd * (200 ^ Ds * W ^ Ds) +
        Co * (200 ^ Ds * W ^ Ds) + Ca * (200 ^ Ds * W ^ Ds) +
        Cm * (200 ^ Ds * W ^ Ds) + Cb * (200 ^ Ds * W ^ Ds) +
        (ora.A_s + 40) * (200 ^ Ds * W ^ Ds) := by ring
    dsimp only [M, p, q, zM] at hC_s hD_s hO_s hA_s hB_s hM_s hOra_s hCont
    by_cases h : decide (s.val.2.2.2.1 ≤ s.val.2.2.1) = true <;>
      simp only [h, ↓reduceIte, Bool.false_eq_true] at hCond_s <;> omega
  have h1 : (Cc + Cd + Co + Ca + Cm + Cb + ora.A_s + 40) * 200 ^ Ds + 6000 ≤ K := by
    have hm := Nat.mul_le_mul_right (200 ^ Ds) (by dsimp only [P]; omega : Cc + Cd + Co + Ca + Cm + Cb + ora.A_s + 40 ≤ P)
    dsimp only [K]; omega
  calc (TM2Spec.cond tmGmbCond tmGmbDone (tmGmbStepCont ora)).spaceOf s
      ≤ ((Cc + Cd + Co + Ca + Cm + Cb + ora.A_s + 40) * 200 ^ Ds) * W ^ Ds + 6000 * W ^ Ds := by
          have := Nat.mul_le_mul_left 6000 hWD
          have hr : (Cc + Cd + Co + Ca + Cm + Cb + ora.A_s + 40) * (200 ^ Ds * W ^ Ds) =
              ((Cc + Cd + Co + Ca + Cm + Cb + ora.A_s + 40) * 200 ^ Ds) * W ^ Ds := by ring
          omega
    _ = ((Cc + Cd + Co + Ca + Cm + Cb + ora.A_s + 40) * 200 ^ Ds + 6000) * W ^ Ds := by ring
    _ ≤ K * W ^ Ds := Nat.mul_le_mul_right _ h1

private lemma tmGmbStep_time_exists (ora : GoldbachEvalOracleTM2) :
    ∃ At dt : ℕ, ∀ s : GmbState,
      ((tmGmbStep ora).timeOf s : ℝ) ≤ (At : ℝ) * (gmbW s : ℝ) ^ dt *
        (2 : ℝ) ^ (ora.c_t * (s.val.1.M : ℝ) / Real.sqrt (Real.log (s.val.1.M : ℝ))) := by
  obtain ⟨Cc, dc, hCc⟩ := tmGmbCond_poly
  obtain ⟨Cd, dd, hCd⟩ := tmGmbDone_poly
  obtain ⟨Co, do_, hCo⟩ := tmGmbToOracleIn_poly
  obtain ⟨Ca, da, hCa⟩ := tmGmbMobArgs_poly
  obtain ⟨Cm, dm, hCm⟩ := tmMobiusProdWeight_bound 2
  obtain ⟨Cb, db, hCb⟩ := tmGmbCombine_poly
  set Dt := max (max (max dc dd) (max do_ da)) (max (max dm db) (max ora.d_t 1))
  set P := Cc + Cd + Co + Ca + Cm + Cb + ora.A_t + 100
  set K := 128 * P * 200 ^ Dt + 60000
  refine ⟨K, Dt, fun s => ?_⟩
  set M := s.val.1.M
  set W := gmbW s
  have hM3 : 3 ≤ M := goldbachPrefixInput_M_ge_3 s.val.1
  have hMW : M ≤ W := gmbW_ge_M s
  have hW3 : 3 ≤ W := gmbW_ge_3 s
  have hW1 : 1 ≤ W := by omega
  have hDt1 : 1 ≤ Dt := by dsimp only [Dt]; omega
  have hL := gmbStep_aux_lens s
  set p := gmbToOracleIn s
  set q := PiGoldbach_rat p.val.1.N p.val.1.N₀ p.val.2.1 p.val.2.2
  set zM := mobiusProdWeight 2 (L_M M) M s.val.2.2.1
  have hpow : ∀ {n e : ℕ}, n ≤ 200 * W → e ≤ Dt → n ^ e ≤ 200 ^ Dt * W ^ Dt := fun {n e} hn he =>
    calc n ^ e ≤ (200 * W) ^ e := Nat.pow_le_pow_left hn e
      _ ≤ (200 * W) ^ Dt := Nat.pow_le_pow_right (by omega) he
      _ = 200 ^ Dt * W ^ Dt := Nat.mul_pow 200 W Dt
  have hC_t := le_trans (hCc s).1 (Nat.mul_le_mul_left Cc (hpow (by omega) (by dsimp only [Dt]; omega)))
  have hD_t := le_trans (hCd s).1 (Nat.mul_le_mul_left Cd (hpow (by omega) (by dsimp only [Dt]; omega)))
  have hO_t := le_trans (hCo s).1 (Nat.mul_le_mul_left Co (hpow (by omega) (by dsimp only [Dt]; omega)))
  have hA_t := le_trans (hCa s).1 (Nat.mul_le_mul_left Ca (hpow (by omega) (by dsimp only [Dt]; omega)))
  have hB_t := le_trans (hCb (s, ((q.num, q.den), zM))).1 (Nat.mul_le_mul_left Cb (hpow (by dsimp only [p, q, zM, M] at hL ⊢; omega) (by dsimp only [Dt]; omega)))
  have hL_W : (natEnc (L_M M)).length ≤ 3 * W := by
    have := natEnc_length_le_of_le_two_pow (L_M_le_two_pow_two_mul M); omega
  have hIdx_W : (natEnc s.val.2.2.1).length ≤ 3 * W := by unfold W gmbW; omega
  have hM_t := le_trans (hCm (L_M M) M s.val.2.2.1 (3 * W) (by omega) (by omega) (by omega) hL_W hIdx_W).1
    (Nat.mul_le_mul_left Cm (hpow (by omega) (by dsimp only [Dt]; omega)))
  have hCont := (tmGmbStepCont_nat_bounds ora s).1
  have hCond_t : (tmGmbStep ora).timeOf s ≤
      2 * tmGmbCond.timeOf s + 2 * (tmGmbDone.timeOf s + (tmGmbStepCont ora).timeOf s) +
      6 * (gmbStateEnc s).length + 400 * W + 22 := by
    change (TM2Spec.cond tmGmbCond tmGmbDone (tmGmbStepCont ora)).timeOf s ≤ _
    rw [tm2Spec_cond_timeOf]
    by_cases h : decide (s.val.2.2.2.1 ≤ s.val.2.2.1) = true <;>
      simp only [h, ↓reduceIte, Bool.false_eq_true] <;> omega
  have hTot : (tmGmbStep ora).timeOf s ≤
      64 * (tmGoldbachEval ora).timeOf p +
      ((2 * Cc + 2 * Cd + 32 * Co + 32 * Ca + 32 * Cm + 4 * Cb) * 200 ^ Dt) * W ^ Dt + 45000 * W + 3000 := by
    have hring : ((2 * Cc + 2 * Cd + 32 * Co + 32 * Ca + 32 * Cm + 4 * Cb) * 200 ^ Dt) * W ^ Dt =
        2 * (Cc * (200 ^ Dt * W ^ Dt)) + 2 * (Cd * (200 ^ Dt * W ^ Dt)) +
        32 * (Co * (200 ^ Dt * W ^ Dt)) + 32 * (Ca * (200 ^ Dt * W ^ Dt)) +
        32 * (Cm * (200 ^ Dt * W ^ Dt)) + 4 * (Cb * (200 ^ Dt * W ^ Dt)) := by ring
    dsimp only [M, p, q, zM] at hC_t hD_t hO_t hA_t hB_t hM_t hCont ⊢
    omega
  set E := (2 : ℝ) ^ (ora.c_t * (M : ℝ) / Real.sqrt (Real.log (M : ℝ)))
  have hE1 : (1 : ℝ) ≤ E := one_le_subexp_pow ora.hc_t (by omega)
  have hWDt0 : (0 : ℝ) ≤ (W : ℝ) ^ Dt := pow_nonneg (Nat.cast_nonneg _) _
  have hWE : (1 : ℝ) ≤ (W : ℝ) ^ Dt * E :=
    le_trans (one_le_pow₀ (by exact_mod_cast hW1)) (le_mul_of_one_le_right hWDt0 hE1)
  have hW_Dt : (W : ℝ) ≤ (W : ℝ) ^ Dt * E := by
    have h1 : (W : ℝ) ≤ (W : ℝ) ^ Dt := by
      simpa only [pow_one] using pow_le_pow_right₀ (by exact_mod_cast hW1 : (1 : ℝ) ≤ W) hDt1
    exact le_trans h1 (le_mul_of_one_le_right hWDt0 hE1)
  have hOra_t : ((tmGoldbachEval ora).timeOf p : ℝ) ≤ (ora.A_t : ℝ) * (W : ℝ) ^ Dt * E := by
    have hpowM : (M : ℝ) ^ ora.d_t ≤ (W : ℝ) ^ Dt :=
      le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hMW) _)
        (pow_le_pow_right₀ (by exact_mod_cast hW1) (by dsimp only [Dt]; omega))
    have h1 := (tmGoldbachEval_time_space ora p).1
    change ((tmGoldbachEval ora).timeOf p : ℝ) ≤ (ora.A_t : ℝ) * (M : ℝ) ^ ora.d_t * E at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpowM (Nat.cast_nonneg _)) (by linarith only [hE1]))
  have hTotR : ((tmGmbStep ora).timeOf s : ℝ) ≤
      64 * ((tmGoldbachEval ora).timeOf p : ℝ) +
      (((2 * Cc + 2 * Cd + 32 * Co + 32 * Ca + 32 * Cm + 4 * Cb) * 200 ^ Dt : ℕ) : ℝ) * (W : ℝ) ^ Dt +
      45000 * (W : ℝ) + 3000 := by
    have hcast : ((tmGmbStep ora).timeOf s : ℝ) ≤
        ((64 * (tmGoldbachEval ora).timeOf p +
          ((2 * Cc + 2 * Cd + 32 * Co + 32 * Ca + 32 * Cm + 4 * Cb) * 200 ^ Dt) * W ^ Dt +
          45000 * W + 3000 : ℕ) : ℝ) := Nat.cast_le.mpr hTot
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
  have hCoeff : (2 * Cc + 2 * Cd + 32 * Co + 32 * Ca + 32 * Cm + 4 * Cb) * 200 ^ Dt +
      64 * ora.A_t + 48000 ≤ K := by
    have h1p : 1 ≤ 200 ^ Dt := Nat.one_le_pow _ _ (by decide)
    have hmul := Nat.mul_le_mul_right (200 ^ Dt) (by dsimp only [P]; omega : 2 * Cc + 2 * Cd + 32 * Co + 32 * Ca + 32 * Cm + 4 * Cb ≤ 64 * P)
    have hA : 64 * ora.A_t ≤ 64 * P * 200 ^ Dt := le_trans (by dsimp only [P]; omega) (Nat.le_mul_of_pos_right _ h1p)
    have hsplit : 128 * P * 200 ^ Dt = 64 * P * 200 ^ Dt + 64 * P * 200 ^ Dt := by ring
    dsimp only [K]; omega
  have hCoeffR : (((2 * Cc + 2 * Cd + 32 * Co + 32 * Ca + 32 * Cm + 4 * Cb) * 200 ^ Dt : ℕ) : ℝ) +
      64 * (ora.A_t : ℝ) + 48000 ≤ (K : ℝ) := by exact_mod_cast hCoeff
  have hM1r : (((2 * Cc + 2 * Cd + 32 * Co + 32 * Ca + 32 * Cm + 4 * Cb) * 200 ^ Dt : ℕ) : ℝ) * (W : ℝ) ^ Dt ≤
      (((2 * Cc + 2 * Cd + 32 * Co + 32 * Ca + 32 * Cm + 4 * Cb) * 200 ^ Dt : ℕ) : ℝ) * ((W : ℝ) ^ Dt * E) := by
    rw [← mul_assoc]; exact le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg _) hWDt0) hE1
  have hKpos : (0 : ℝ) ≤ (W : ℝ) ^ Dt * E := mul_nonneg hWDt0 (by linarith only [hE1])
  calc ((tmGmbStep ora).timeOf s : ℝ)
      ≤ 64 * ((ora.A_t : ℝ) * (W : ℝ) ^ Dt * E) +
        (((2 * Cc + 2 * Cd + 32 * Co + 32 * Ca + 32 * Cm + 4 * Cb) * 200 ^ Dt : ℕ) : ℝ) * ((W : ℝ) ^ Dt * E) +
        45000 * ((W : ℝ) ^ Dt * E) + 3000 * ((W : ℝ) ^ Dt * E) := by
          linarith only [hTotR, hOra_t, hM1r, hW_Dt, hWE]
    _ = ((((2 * Cc + 2 * Cd + 32 * Co + 32 * Ca + 32 * Cm + 4 * Cb) * 200 ^ Dt : ℕ) : ℝ) +
          64 * (ora.A_t : ℝ) + 48000) * ((W : ℝ) ^ Dt * E) := by ring
    _ ≤ (K : ℝ) * ((W : ℝ) ^ Dt * E) := mul_le_mul_of_nonneg_right hCoeffR hKpos
    _ = (K : ℝ) * (W : ℝ) ^ Dt * E := by ring

private lemma tmGmbStep_time_space_exists (ora : GoldbachEvalOracleTM2) :
    ∃ At dt As ds : ℕ, ∀ s : GmbState,
      ((tmGmbStep ora).timeOf s : ℝ) ≤ (At : ℝ) * (gmbW s : ℝ) ^ dt *
        (2 : ℝ) ^ (ora.c_t * (s.val.1.M : ℝ) / Real.sqrt (Real.log (s.val.1.M : ℝ))) ∧
      (tmGmbStep ora).spaceOf s ≤ As * gmbW s ^ ds := by
  obtain ⟨At, dt, hT⟩ := tmGmbStep_time_exists ora
  obtain ⟨As, ds, hS⟩ := tmGmbStep_space_exists ora
  exact ⟨At, dt, As, ds, fun s => ⟨hT s, hS s⟩⟩

noncomputable def gmbStepAt (ora : GoldbachEvalOracleTM2) : ℕ :=
  Classical.choose (tmGmbStep_time_space_exists ora)
noncomputable def gmbStepDt (ora : GoldbachEvalOracleTM2) : ℕ :=
  Classical.choose (Classical.choose_spec (tmGmbStep_time_space_exists ora))
noncomputable def gmbStepAs (ora : GoldbachEvalOracleTM2) : ℕ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (tmGmbStep_time_space_exists ora)))
noncomputable def gmbStepDs (ora : GoldbachEvalOracleTM2) : ℕ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (tmGmbStep_time_space_exists ora))))

lemma tmGmbStep_spec (ora : GoldbachEvalOracleTM2) (s : GmbState) :
    ((tmGmbStep ora).timeOf s : ℝ) ≤ (gmbStepAt ora : ℝ) * (gmbW s : ℝ) ^ gmbStepDt ora *
      (2 : ℝ) ^ (ora.c_t * (s.val.1.M : ℝ) / Real.sqrt (Real.log (s.val.1.M : ℝ))) ∧
    (tmGmbStep ora).spaceOf s ≤ gmbStepAs ora * gmbW s ^ gmbStepDs ora :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (tmGmbStep_time_space_exists ora)))) s

attribute [irreducible] tmGmbStep

end PrimeDirichletTM2.TM2.AffineCounting
