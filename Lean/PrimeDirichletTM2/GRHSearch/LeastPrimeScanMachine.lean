import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import PrimeDirichletTM2.Model.MainStatements
import PrimeDirichletTM2.GRHSearch.ScanLoopCore
import PrimeDirichletTM2.StackMachine.StrictInputOutput
import PrimeDirichletTM2.IntegerMultiplication

/-!
# Paper Algorithm 1 (`LeastPrimeScanMachine`) and Theorem 1 (`thm:grh-ap`)

Assembles Paper Algorithm 1 (`tmLeastPrimeScan`) from `ScanLoopCore`, wraps it with
`PrimeDirichletTM2.TM2.Main.tm2SpecToStrictIOComputable` for `Model.TM2IODiscipline`, and proves
all four Theorem 1 exports:

1. `theorem1_linearSpace (κ : ℝ) : Model.Theorem1_LinearSpace κ`
2. `theorem1_ofSubNLogNMul : Model.Theorem1_OfSubNLogNMul`
3. `theorem1_linearSpace_of_nearSquareRoot`: direct instantiation from `NearSquareRootBridge`
4. `theorem1_platypii_unconditional`: direct instantiation from `subNLogNMul_bridge` (`platypii`).
-/

open scoped Classical
open Turing Computability StateTransition Asymptotics Filter Real
open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory PrimeDirichletTM2.TM2
open PrimeDirichletTM2.TM2.TapeSubroutines PrimeDirichletTM2.TM2.ArithSubroutines

namespace PrimeDirichletTM2.TM2.GRHSearch

/-! ## Section 1: Full Paper Algorithm 1 Machine (`tmLeastPrimeScan`) -/

private lemma apInput_valid_witness (oracle : DirichletGRHConsequences) (x : APInput) :
    ∃ t : ℕ, alg1AcceptsFn (x.k + t * x.N) = true := by
  rcases exists_grh_scan_halt oracle alg2H_validHorizon x.hN x.hkN x.hcop with ⟨t, ht⟩
  exact ⟨t, (alg1AcceptsFn_iff _).mpr ht⟩

private lemma apInput_scanFinal_eq (oracle : DirichletGRHConsequences) (x : APInput) :
    scanFinal ⟨(x.k, x.N), apInput_valid_witness oracle x⟩ = leastPrimeOfInput x ∧
    Nat.find (apInput_valid_witness oracle x) = (leastPrimeOfInput x - x.k) / x.N := by
  have hcor := grh_scan_correct oracle alg2H_validHorizon x.hN x.hkN x.hcop
  dsimp only at hcor
  have hfind : Nat.find (apInput_valid_witness oracle x) = (leastPrimeOfInput x - x.k) / x.N := by
    apply le_antisymm
    · apply Nat.find_min'
      exact (alg1AcceptsFn_iff _).mpr hcor.2.2.1
    · by_contra hlt
      have hspec := (alg1AcceptsFn_iff _).mp (Nat.find_spec (apInput_valid_witness oracle x))
      exact hcor.2.2.2 _ (by dsimp only [leastPrimeOfInput] at hlt; omega) hspec
  refine ⟨?_, hfind⟩
  unfold scanFinal; dsimp only; rw [hfind]; exact hcor.2.1

private noncomputable def tmDecodeAPInputValid (oracle : DirichletGRHConsequences) :
    TM2Spec encodeAPInput validScanEnc (fun x : APInput => ⟨(x.k, x.N), apInput_valid_witness oracle x⟩) where
  tm := tmDecodeAPInput.tm
  inputAlphabet := tmDecodeAPInput.inputAlphabet
  outputAlphabet := tmDecodeAPInput.outputAlphabet
  timeOf := tmDecodeAPInput.timeOf
  spaceOf := tmDecodeAPInput.spaceOf
  runs := tmDecodeAPInput.runs

/-- **Compiled Paper Algorithm 1 (`tmLeastPrimeScan mulSpec oracle`)**:
deterministically computes `leastPrimeOfInput x = p(N, k)` from `encodeAPInput x` on `Turing.FinTM2`. -/
noncomputable def tmLeastPrimeScan
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (oracle : DirichletGRHConsequences) :
    TM2Spec encodeAPInput natBitEnc leastPrimeOfInput :=
  (TM2Spec.comp (tmDecodeAPInputValid oracle) (tmScanLoop mulSpec)).weaken
    (fun x => (apInput_scanFinal_eq oracle x).1)
    (TM2Spec.comp (tmDecodeAPInputValid oracle) (tmScanLoop mulSpec)).timeOf
    (TM2Spec.comp (tmDecodeAPInputValid oracle) (tmScanLoop mulSpec)).spaceOf
    (fun _ => le_rfl) (fun _ => le_rfl)

theorem tmLeastPrimeScan_nat_cost
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (oracle : DirichletGRHConsequences) (x : APInput) :
    (tmLeastPrimeScan mulSpec oracle).timeOf x ≤
      10 * (2 ^ x.M * x.M ^ 2) * scanPerStepT mulSpec (4 * x.M + 1) + 10 ^ 4 * x.M + 10 ^ 4 ∧
    (tmLeastPrimeScan mulSpec oracle).spaceOf x ≤
      scanPerStepS mulSpec (4 * x.M + 1) + 10 ^ 3 * x.M + 10 ^ 3 := by
  have hM2 : 2 ≤ x.M := two_le_bitLen x.hN
  have hDec := tmDecodeAPInput_cost x
  set st : ValidScanState := ⟨(x.k, x.N), apInput_valid_witness oracle x⟩
  have hScan := tmScanLoop_cost mulSpec st
  have hfeq := apInput_scanFinal_eq oracle x
  have hcb := candidate_count_and_bitLen_bound oracle x.hN x.hk1 x.hkN x.hcop
  dsimp only at hcb
  have hBmax_le : max (Model.bitLen (scanFinal st)) (Model.bitLen st.1.2) ≤ 4 * x.M + 1 := by
    rw [hfeq.1]
    exact max_le hcb.2 (by change x.M ≤ 4 * x.M + 1; omega)
  have htStar_nat : Nat.find st.2 + 1 ≤ 3 * x.N * x.M ^ 2 := by
    rw [hfeq.2]
    have hR : (((leastPrimeOfInput x - x.k) / x.N + 1 : ℕ) : ℝ) ≤ ((3 * x.N * x.M ^ 2 : ℕ) : ℝ) := by
      have h1 : (((leastPrimeOfInput x - x.k) / x.N + 1 : ℕ) : ℝ) ≤ 3 * (x.N : ℝ) * (x.M : ℝ) ^ 2 := hcb.1
      simpa using h1
    exact Nat.cast_le.mp hR
  have hNlt : x.N ≤ 2 ^ x.M := le_of_lt (lt_two_pow_bitLen x.N)
  have htStar_pow : Nat.find st.2 + 1 ≤ 3 * (2 ^ x.M * x.M ^ 2) := by
    calc Nat.find st.2 + 1 ≤ 3 * x.N * x.M ^ 2 := htStar_nat
      _ ≤ 3 * 2 ^ x.M * x.M ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hNlt)
      _ = 3 * (2 ^ x.M * x.M ^ 2) := by ring
  have hStepT_le := scanPerStepT_mono mulSpec hBmax_le
  have hStepS_le := scanPerStepS_mono mulSpec hBmax_le
  have hScanT : (tmScanLoop mulSpec).timeOf st ≤
      3 * (2 ^ x.M * x.M ^ 2) * scanPerStepT mulSpec (4 * x.M + 1) + 50 * (4 * x.M + 1) := by
    have hm := Nat.mul_le_mul htStar_pow hStepT_le
    dsimp only at hScan; linarith only [hScan.1, hm, hBmax_le]
  have hScanS : (tmScanLoop mulSpec).spaceOf st ≤
      scanPerStepS mulSpec (4 * x.M + 1) + 10 * (4 * x.M + 1) := by
    dsimp only at hScan; linarith only [hScan.2, hStepS_le, hBmax_le]
  have hCompT := tm2Spec_comp_timeOf (tmDecodeAPInputValid oracle) (tmScanLoop mulSpec) x
  have hCompS := tm2Spec_comp_spaceOf_le (tmDecodeAPInputValid oracle) (tmScanLoop mulSpec) x
  have hInL : (encodeAPInput x).length = x.M := encodeAPInput_length x
  have hMidL : (validScanEnc st).length ≤ 3 * x.M + 2 := by
    unfold validScanEnc; rw [mb_nat2_len]; dsimp only [st]
    have hNl := natEnc_length_le_log2_add_one x.N
    have hkl := le_trans (natEnc_length_mono (le_of_lt x.hkN)) hNl
    change (natEnc x.N).length ≤ x.M at hNl
    change (natEnc x.k).length ≤ x.M at hkl
    omega
  have hOutL : (natEnc (scanFinal st)).length ≤ 4 * x.M + 1 := by
    rw [hfeq.1]; exact le_trans (natEnc_length_le_log2_add_one _) hcb.2
  dsimp only [tmLeastPrimeScan, TM2Spec.weaken]
  have hDec1 : (tmDecodeAPInputValid oracle).timeOf x ≤ 10 * x.M + 30 := hDec.1
  have hDec2 : (tmDecodeAPInputValid oracle).spaceOf x ≤ 6 * x.M + 5 := hDec.2
  have hnn : 0 ≤ (2 ^ x.M * x.M ^ 2) * scanPerStepT mulSpec (4 * x.M + 1) := Nat.zero_le _
  exact ⟨by rw [hCompT, hInL]; linarith only [hDec1, hScanT, hMidL, hOutL, hM2, hnn],
         by rw [hInL] at hCompS; linarith only [hCompS, hDec2, hScanS, hMidL, hOutL, hM2]⟩

attribute [irreducible] tmLeastPrimeScan

/-! ## Section 2: Real Asymptotic Bridge -/

private lemma exists_mulTime_uniform_bound {f : ℕ → ℕ} {κ₀ κ : ℝ}
    (_hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hκle : κ ≤ κ₀)
    (hBigO : (fun n : ℕ => (f n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) * Real.log n ^ (1 - κ₀))) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℕ, 2 ≤ k → ∀ n ≤ k,
      (f n : ℝ) ≤ C * (k : ℝ) * Real.log (k : ℝ) ^ (1 - κ) := by
  rcases hBigO.bound with ⟨C₀, hC₀⟩
  have hlog1 : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have hcomb : ∀ᶠ n : ℕ in atTop,
      ‖(f n : ℝ)‖ ≤ C₀ * ‖(n : ℝ) * Real.log n ^ (1 - κ₀)‖ ∧ (1 : ℝ) ≤ Real.log (n : ℝ) ∧ 2 ≤ n :=
    hC₀.and (hlog1.and (Filter.eventually_ge_atTop 2))
  rcases Filter.eventually_atTop.mp hcomb with ⟨N₀, hN₀⟩
  let B₀ : ℝ := (((Finset.range N₀).sup f : ℕ) : ℝ)
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hpow2_pos : 0 < Real.log (2 : ℝ) ^ (1 - κ) := Real.rpow_pos_of_pos hlog2_pos _
  let C : ℝ := max 1 (max C₀ (B₀ / (2 * Real.log (2 : ℝ) ^ (1 - κ))))
  refine ⟨C, le_max_left _ _, fun k hk n hnk => ?_⟩
  have hC_ge_C0 : C₀ ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC_ge_B : B₀ / (2 * Real.log (2 : ℝ) ^ (1 - κ)) ≤ C :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlogk_ge : Real.log (2 : ℝ) ≤ Real.log (k : ℝ) := Real.log_le_log (by norm_num) hk_ge2
  have hpowk_ge : Real.log (2 : ℝ) ^ (1 - κ) ≤ Real.log (k : ℝ) ^ (1 - κ) :=
    Real.rpow_le_rpow hlog2_pos.le hlogk_ge (by linarith)
  by_cases hn : n < N₀
  · have hfn_le : (f n : ℝ) ≤ B₀ := by
      dsimp only [B₀]; exact_mod_cast Finset.le_sup (f := f) (Finset.mem_range.mpr hn)
    have hdenom_pos : 0 < 2 * Real.log (2 : ℝ) ^ (1 - κ) := by positivity
    have hB_le : B₀ ≤ C * (2 * Real.log (2 : ℝ) ^ (1 - κ)) :=
      (div_le_iff₀ hdenom_pos).mp hC_ge_B
    have hmul_le : 2 * Real.log (2 : ℝ) ^ (1 - κ) ≤ (k : ℝ) * Real.log (k : ℝ) ^ (1 - κ) :=
      mul_le_mul hk_ge2 hpowk_ge hpow2_pos.le (by linarith)
    calc (f n : ℝ) ≤ B₀ := hfn_le
      _ ≤ C * (2 * Real.log (2 : ℝ) ^ (1 - κ)) := hB_le
      _ ≤ C * ((k : ℝ) * Real.log (k : ℝ) ^ (1 - κ)) := mul_le_mul_of_nonneg_left hmul_le hC_pos.le
      _ = C * (k : ℝ) * Real.log (k : ℝ) ^ (1 - κ) := by ring
  · have hnN0 : N₀ ≤ n := by omega
    rcases hN₀ n hnN0 with ⟨hbd, hlogn1, hn2⟩
    have hn_le_k : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hnk
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlogn_le_k : Real.log (n : ℝ) ≤ Real.log (k : ℝ) := Real.log_le_log hn_pos hn_le_k
    have hpow_exp : Real.log (n : ℝ) ^ (1 - κ₀) ≤ Real.log (n : ℝ) ^ (1 - κ) :=
      Real.rpow_le_rpow_of_exponent_le hlogn1 (by linarith)
    have hpow_base : Real.log (n : ℝ) ^ (1 - κ) ≤ Real.log (k : ℝ) ^ (1 - κ) :=
      Real.rpow_le_rpow (by linarith) hlogn_le_k (by linarith)
    have hpow_nn0 : 0 ≤ Real.log (n : ℝ) ^ (1 - κ₀) := Real.rpow_nonneg (by linarith) _
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (mul_nonneg hn_pos.le hpow_nn0)] at hbd
    have hprod_le : (n : ℝ) * Real.log (n : ℝ) ^ (1 - κ₀) ≤ (k : ℝ) * Real.log (k : ℝ) ^ (1 - κ) :=
      mul_le_mul hn_le_k (hpow_exp.trans hpow_base) hpow_nn0 (by linarith)
    calc (f n : ℝ) ≤ C₀ * ((n : ℝ) * Real.log (n : ℝ) ^ (1 - κ₀)) := hbd
      _ ≤ C * ((n : ℝ) * Real.log (n : ℝ) ^ (1 - κ₀)) :=
        mul_le_mul_of_nonneg_right hC_ge_C0 (mul_nonneg hn_pos.le hpow_nn0)
      _ ≤ C * ((k : ℝ) * Real.log (k : ℝ) ^ (1 - κ)) :=
        mul_le_mul_of_nonneg_left hprod_le hC_pos.le
      _ = C * (k : ℝ) * Real.log (k : ℝ) ^ (1 - κ) := by ring

private lemma exists_linearSpace_uniform_bound {g : ℕ → ℕ}
    (hBigO : (fun n : ℕ => (g n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ))) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℕ, 1 ≤ k → ∀ n ≤ k, (g n : ℝ) ≤ C * (k : ℝ) := by
  rcases hBigO.bound with ⟨C₀, hC₀⟩
  rcases Filter.eventually_atTop.mp hC₀ with ⟨N₀, hN₀⟩
  let B₀ : ℝ := (((Finset.range N₀).sup g : ℕ) : ℝ)
  let C : ℝ := max 1 (max C₀ B₀)
  refine ⟨C, le_max_left _ _, fun k hk n hnk => ?_⟩
  have hC_ge_C0 : C₀ ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC_ge_B : B₀ ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  by_cases hn : n < N₀
  · have hgn : (g n : ℝ) ≤ B₀ := by dsimp only [B₀]; exact_mod_cast Finset.le_sup (f := g) (Finset.mem_range.mpr hn)
    nlinarith only [hgn, hC_ge_B, hk_ge1, le_max_left (1 : ℝ) (max C₀ B₀)]
  · have hbd := hN₀ n (by omega)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)] at hbd
    have hn_le_k : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hnk
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    have hC_nn : (0 : ℝ) ≤ C := by linarith [le_max_left (1 : ℝ) (max C₀ B₀)]
    calc (g n : ℝ) ≤ C₀ * (n : ℝ) := hbd
      _ ≤ C * (n : ℝ) := mul_le_mul_of_nonneg_right hC_ge_C0 hn_nn
      _ ≤ C * (k : ℝ) := mul_le_mul_of_nonneg_left hn_le_k hC_nn

private lemma log_two_mul_le {k : ℕ} (hk : 2 ≤ k) :
    Real.log ((2 * k : ℕ) : ℝ) ≤ 2 * Real.log (k : ℝ) := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hle : ((2 * k : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by push_cast; nlinarith only [hk2]
  calc Real.log ((2 * k : ℕ) : ℝ) ≤ Real.log ((k : ℝ) ^ 2) := Real.log_le_log (by positivity) hle
    _ = 2 * Real.log (k : ℝ) := by rw [Real.log_pow]; norm_num

private lemma log_4m3_le {m : ℕ} (hm : 2 ≤ m) :
    Real.log ((4 * m + 3 : ℕ) : ℝ) ≤ 4 * Real.log (m : ℝ) := by
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpow : ((4 * m + 3 : ℕ) : ℝ) ≤ (m : ℝ) ^ 4 := by
    push_cast
    have h2 : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith only [hm2]
    have h3 : 4 * (m : ℝ) + 3 ≤ 4 * (m : ℝ) ^ 2 := by nlinarith only [hm2]
    nlinarith only [h2, h3]
  calc Real.log ((4 * m + 3 : ℕ) : ℝ) ≤ Real.log ((m : ℝ) ^ 4) := Real.log_le_log (by positivity) hpow
    _ = 4 * Real.log (m : ℝ) := by rw [Real.log_pow]; norm_num

private lemma mulSpecTimeMax_bound_of_bound
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    {f : ℕ → ℕ} {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hspec : ∀ p : ℕ × ℕ,
      mulSpec.timeOf p ≤ 2 * f ((natEnc p.1).length + (natEnc p.2).length) +
        32 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 50)
    {C_f : ℝ} (hCf1 : 1 ≤ C_f)
    (hf : ∀ k : ℕ, 2 ≤ k → ∀ n ≤ k, (f n : ℝ) ≤ C_f * (k : ℝ) * Real.log (k : ℝ) ^ (1 - κ)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℕ, 2 ≤ k →
      (mulSpecTimeMax mulSpec k : ℝ) ≤ C * (k : ℝ) * Real.log (k : ℝ) ^ (1 - κ) := by
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hpow2_pos : 0 < Real.log (2 : ℝ) ^ (1 - κ) := Real.rpow_pos_of_pos hlog2_pos _
  let C : ℝ := 8 * C_f + 200 / Real.log (2 : ℝ) ^ (1 - κ)
  refine ⟨C, by dsimp only [C]; have : (0 : ℝ) < 200 / Real.log (2 : ℝ) ^ (1 - κ) := (by positivity); linarith,
    fun k hk => ?_⟩
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlogk_ge : Real.log (2 : ℝ) ≤ Real.log (k : ℝ) := Real.log_le_log (by norm_num) hk2
  have hpowk_ge : Real.log (2 : ℝ) ^ (1 - κ) ≤ Real.log (k : ℝ) ^ (1 - κ) :=
    Real.rpow_le_rpow hlog2_pos.le hlogk_ge (by linarith)
  have h2pow : (2 : ℝ) ^ (1 - κ) ≤ 2 := by
    calc (2 : ℝ) ^ (1 - κ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one 2
  have hlog2k_pow : Real.log ((2 * k : ℕ) : ℝ) ^ (1 - κ) ≤ 2 * Real.log (k : ℝ) ^ (1 - κ) := by
    calc Real.log ((2 * k : ℕ) : ℝ) ^ (1 - κ)
        ≤ (2 * Real.log (k : ℝ)) ^ (1 - κ) :=
          Real.rpow_le_rpow (Real.log_nonneg (by push_cast; linarith)) (log_two_mul_le hk) (by linarith)
      _ = (2 : ℝ) ^ (1 - κ) * Real.log (k : ℝ) ^ (1 - κ) :=
          Real.mul_rpow (by norm_num) (by linarith)
      _ ≤ 2 * Real.log (k : ℝ) ^ (1 - κ) :=
          mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg (by linarith) _)
  unfold mulSpecTimeMax
  have hsup : ∀ p ∈ Finset.range (2 ^ k) ×ˢ Finset.range (2 ^ k),
      (mulSpec.timeOf p : ℝ) ≤ C * (k : ℝ) * Real.log (k : ℝ) ^ (1 - κ) := by
    intro p hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    have h1 : (natEnc p.1).length ≤ k := by rw [natEnc_length]; exact Nat.size_le.mpr hp.1
    have h2 : (natEnc p.2).length ≤ k := by rw [natEnc_length]; exact Nat.size_le.mpr hp.2
    have hlen : (natEnc p.1).length + (natEnc p.2).length ≤ 2 * k := by omega
    have h1r : (mulSpec.timeOf p : ℝ) ≤
        2 * (f ((natEnc p.1).length + (natEnc p.2).length) : ℝ) + 32 * (2 * (k : ℝ) + 1) + 50 := by
      have h0 := hspec p
      have h0' : mulSpec.timeOf p ≤ 2 * f ((natEnc p.1).length + (natEnc p.2).length) + 32 * (2 * k + 1) + 50 :=
        le_trans h0 (by omega)
      exact_mod_cast h0'
    have hf1 := hf (2 * k) (by omega) _ hlen
    have h2f : 2 * (f ((natEnc p.1).length + (natEnc p.2).length) : ℝ) ≤
        8 * C_f * (k : ℝ) * Real.log (k : ℝ) ^ (1 - κ) := by
      have hcast2k : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
      have hlog2k' : Real.log (2 * (k : ℝ)) ^ (1 - κ) ≤ 2 * Real.log (k : ℝ) ^ (1 - κ) := by rwa [hcast2k] at hlog2k_pow
      calc 2 * (f ((natEnc p.1).length + (natEnc p.2).length) : ℝ)
          ≤ 2 * (C_f * ((2 * k : ℕ) : ℝ) * Real.log ((2 * k : ℕ) : ℝ) ^ (1 - κ)) := by linarith only [hf1]
        _ ≤ 2 * (C_f * (2 * (k : ℝ)) * (2 * Real.log (k : ℝ) ^ (1 - κ))) := by
            rw [hcast2k]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog2k' (by positivity)) (by norm_num)
        _ = 8 * C_f * (k : ℝ) * Real.log (k : ℝ) ^ (1 - κ) := by ring
    have hlin : 32 * (2 * (k : ℝ) + 1) + 50 ≤ (200 / Real.log (2 : ℝ) ^ (1 - κ)) * (k : ℝ) * Real.log (k : ℝ) ^ (1 - κ) := by
      have h100 : 32 * (2 * (k : ℝ) + 1) + 50 ≤ 200 * (k : ℝ) := by linarith
      have hratio : (1 : ℝ) ≤ Real.log (k : ℝ) ^ (1 - κ) / Real.log (2 : ℝ) ^ (1 - κ) :=
        (one_le_div hpow2_pos).mpr hpowk_ge
      calc 32 * (2 * (k : ℝ) + 1) + 50 ≤ 200 * (k : ℝ) := h100
        _ ≤ 200 * (k : ℝ) * (Real.log (k : ℝ) ^ (1 - κ) / Real.log (2 : ℝ) ^ (1 - κ)) :=
            le_mul_of_one_le_right (by positivity) hratio
        _ = (200 / Real.log (2 : ℝ) ^ (1 - κ)) * (k : ℝ) * Real.log (k : ℝ) ^ (1 - κ) := by ring
    calc (mulSpec.timeOf p : ℝ)
        ≤ 2 * (f ((natEnc p.1).length + (natEnc p.2).length) : ℝ) + (32 * (2 * (k : ℝ) + 1) + 50) := by linarith only [h1r]
      _ ≤ 8 * C_f * (k : ℝ) * Real.log (k : ℝ) ^ (1 - κ) +
            (200 / Real.log (2 : ℝ) ^ (1 - κ)) * (k : ℝ) * Real.log (k : ℝ) ^ (1 - κ) := add_le_add h2f hlin
      _ = C * (k : ℝ) * Real.log (k : ℝ) ^ (1 - κ) := by dsimp only [C]; ring
  set S := Finset.range (2 ^ k) ×ˢ Finset.range (2 ^ k)
  have hne : S.Nonempty := ⟨(0, 0), by simp [S]⟩
  rcases Finset.exists_mem_eq_sup S hne mulSpec.timeOf with ⟨p0, hp0, heq⟩
  rw [heq]; exact hsup p0 hp0

private lemma mulSpecSpaceMax_bound_of_linear
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    {g : ℕ → ℕ}
    (hspec : ∀ p : ℕ × ℕ,
      mulSpec.spaceOf p ≤ g ((natEnc p.1).length + (natEnc p.2).length) +
        16 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 12)
    {C_g : ℝ} (hCg1 : 1 ≤ C_g)
    (hg : ∀ k : ℕ, 1 ≤ k → ∀ n ≤ k, (g n : ℝ) ≤ C_g * (k : ℝ)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℕ, 1 ≤ k → (mulSpecSpaceMax mulSpec k : ℝ) ≤ C * (k : ℝ) := by
  refine ⟨2 * C_g + 60, by linarith, fun k hk => ?_⟩
  unfold mulSpecSpaceMax
  set S := Finset.range (2 ^ k) ×ˢ Finset.range (2 ^ k)
  have hne : S.Nonempty := ⟨(0, 0), by simp [S]⟩
  rcases Finset.exists_mem_eq_sup S hne mulSpec.spaceOf with ⟨p0, hp0, heq⟩
  rw [heq]
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp0
  have h1 : (natEnc p0.1).length ≤ k := by rw [natEnc_length]; exact Nat.size_le.mpr hp0.1
  have h2 : (natEnc p0.2).length ≤ k := by rw [natEnc_length]; exact Nat.size_le.mpr hp0.2
  have hlen : (natEnc p0.1).length + (natEnc p0.2).length ≤ 2 * k := by omega
  have h0 : (mulSpec.spaceOf p0 : ℝ) ≤
      (g ((natEnc p0.1).length + (natEnc p0.2).length) : ℝ) + 16 * (2 * (k : ℝ) + 1) + 12 := by
    have h := hspec p0
    have h' : mulSpec.spaceOf p0 ≤ g ((natEnc p0.1).length + (natEnc p0.2).length) + 16 * (2 * k + 1) + 12 :=
      le_trans h (by omega)
    exact_mod_cast h'
  have hg1 := hg (2 * k) (by omega) _ hlen
  have hcast2k : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
  rw [hcast2k] at hg1
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  linarith only [h0, hg1, hk1]

private lemma mulSpecSpaceMax_bound_of_subNLogN
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    {f : ℕ → ℕ} {P_push : ℕ} {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hspec : ∀ p : ℕ × ℕ,
      mulSpec.spaceOf p ≤ f ((natEnc p.1).length + (natEnc p.2).length) * P_push +
        14 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 12)
    {C_f : ℝ} (hCf1 : 1 ≤ C_f)
    (hf : ∀ k : ℕ, 2 ≤ k → ∀ n ≤ k, (f n : ℝ) ≤ C_f * (k : ℝ) * Real.log (k : ℝ) ^ (1 - κ)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℕ, 2 ≤ k →
      (mulSpecSpaceMax mulSpec k : ℝ) ≤ C * (k : ℝ) * Real.log (k : ℝ) ^ (1 - κ) := by
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hpow2_pos : 0 < Real.log (2 : ℝ) ^ (1 - κ) := Real.rpow_pos_of_pos hlog2_pos _
  let C : ℝ := 4 * (P_push : ℝ) * C_f + 100 / Real.log (2 : ℝ) ^ (1 - κ) + 1
  refine ⟨C, by dsimp only [C]; have : (0 : ℝ) ≤ 4 * (P_push : ℝ) * C_f + 100 / Real.log (2 : ℝ) ^ (1 - κ) := (by positivity); linarith, fun k hk => ?_⟩
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlogk_ge : Real.log (2 : ℝ) ≤ Real.log (k : ℝ) := Real.log_le_log (by norm_num) hk2
  have hpowk_ge : Real.log (2 : ℝ) ^ (1 - κ) ≤ Real.log (k : ℝ) ^ (1 - κ) :=
    Real.rpow_le_rpow hlog2_pos.le hlogk_ge (by linarith)
  have h2pow : (2 : ℝ) ^ (1 - κ) ≤ 2 := by
    calc (2 : ℝ) ^ (1 - κ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one 2
  have hlog2k_pow : Real.log ((2 * k : ℕ) : ℝ) ^ (1 - κ) ≤ 2 * Real.log (k : ℝ) ^ (1 - κ) := by
    calc Real.log ((2 * k : ℕ) : ℝ) ^ (1 - κ)
        ≤ (2 * Real.log (k : ℝ)) ^ (1 - κ) :=
          Real.rpow_le_rpow (Real.log_nonneg (by push_cast; linarith)) (log_two_mul_le hk) (by linarith)
      _ = (2 : ℝ) ^ (1 - κ) * Real.log (k : ℝ) ^ (1 - κ) :=
          Real.mul_rpow (by norm_num) (by linarith)
      _ ≤ 2 * Real.log (k : ℝ) ^ (1 - κ) :=
          mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg (by linarith) _)
  unfold mulSpecSpaceMax
  set S := Finset.range (2 ^ k) ×ˢ Finset.range (2 ^ k)
  have hne : S.Nonempty := ⟨(0, 0), by simp [S]⟩
  rcases Finset.exists_mem_eq_sup S hne mulSpec.spaceOf with ⟨p0, hp0, heq⟩
  rw [heq]
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp0
  have h1 : (natEnc p0.1).length ≤ k := by rw [natEnc_length]; exact Nat.size_le.mpr hp0.1
  have h2 : (natEnc p0.2).length ≤ k := by rw [natEnc_length]; exact Nat.size_le.mpr hp0.2
  have hlen : (natEnc p0.1).length + (natEnc p0.2).length ≤ 2 * k := by omega
  have h0 : (mulSpec.spaceOf p0 : ℝ) ≤
      (f ((natEnc p0.1).length + (natEnc p0.2).length) : ℝ) * (P_push : ℝ) + 14 * (2 * (k : ℝ) + 1) + 12 := by
    have h := hspec p0
    have h' : mulSpec.spaceOf p0 ≤ f ((natEnc p0.1).length + (natEnc p0.2).length) * P_push + 14 * (2 * k + 1) + 12 :=
      le_trans h (by omega)
    exact_mod_cast h'
  have hf1 := hf (2 * k) (by omega) _ hlen
  have hcast2k : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
  have hfp : (f ((natEnc p0.1).length + (natEnc p0.2).length) : ℝ) * (P_push : ℝ) ≤
      4 * (P_push : ℝ) * C_f * (k : ℝ) * Real.log (k : ℝ) ^ (1 - κ) := by
    have hPnn : (0 : ℝ) ≤ (P_push : ℝ) := Nat.cast_nonneg _
    have hlog2k' : Real.log (2 * (k : ℝ)) ^ (1 - κ) ≤ 2 * Real.log (k : ℝ) ^ (1 - κ) := by rwa [hcast2k] at hlog2k_pow
    calc (f ((natEnc p0.1).length + (natEnc p0.2).length) : ℝ) * (P_push : ℝ)
        ≤ (C_f * ((2 * k : ℕ) : ℝ) * Real.log ((2 * k : ℕ) : ℝ) ^ (1 - κ)) * (P_push : ℝ) :=
          mul_le_mul_of_nonneg_right hf1 hPnn
      _ ≤ (C_f * (2 * (k : ℝ)) * (2 * Real.log (k : ℝ) ^ (1 - κ))) * (P_push : ℝ) := by
          rw [hcast2k]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog2k' (by positivity)) hPnn
      _ = 4 * (P_push : ℝ) * C_f * (k : ℝ) * Real.log (k : ℝ) ^ (1 - κ) := by ring
  have hlin : 14 * (2 * (k : ℝ) + 1) + 12 ≤ (100 / Real.log (2 : ℝ) ^ (1 - κ)) * (k : ℝ) * Real.log (k : ℝ) ^ (1 - κ) := by
    have h100 : 14 * (2 * (k : ℝ) + 1) + 12 ≤ 100 * (k : ℝ) := by linarith
    have hratio : (1 : ℝ) ≤ Real.log (k : ℝ) ^ (1 - κ) / Real.log (2 : ℝ) ^ (1 - κ) :=
      (one_le_div hpow2_pos).mpr hpowk_ge
    calc 14 * (2 * (k : ℝ) + 1) + 12 ≤ 100 * (k : ℝ) := h100
      _ ≤ 100 * (k : ℝ) * (Real.log (k : ℝ) ^ (1 - κ) / Real.log (2 : ℝ) ^ (1 - κ)) :=
          le_mul_of_one_le_right (by positivity) hratio
      _ = (100 / Real.log (2 : ℝ) ^ (1 - κ)) * (k : ℝ) * Real.log (k : ℝ) ^ (1 - κ) := by ring
  have hnn : 0 ≤ (k : ℝ) * Real.log (k : ℝ) ^ (1 - κ) := by positivity
  calc (mulSpec.spaceOf p0 : ℝ)
      ≤ (f ((natEnc p0.1).length + (natEnc p0.2).length) : ℝ) * (P_push : ℝ) + (14 * (2 * (k : ℝ) + 1) + 12) := by linarith only [h0]
    _ ≤ 4 * (P_push : ℝ) * C_f * (k : ℝ) * Real.log (k : ℝ) ^ (1 - κ) +
          (100 / Real.log (2 : ℝ) ^ (1 - κ)) * (k : ℝ) * Real.log (k : ℝ) ^ (1 - κ) := add_le_add hfp hlin
    _ ≤ C * (k : ℝ) * Real.log (k : ℝ) ^ (1 - κ) := by
        dsimp only [C]; nlinarith only [hnn]

private lemma alg1_time_real_master
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    {κ C_tm : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hCtm1 : 1 ≤ C_tm)
    (hmulT : ∀ k : ℕ, 2 ≤ k → (mulSpecTimeMax mulSpec k : ℝ) ≤ C_tm * (k : ℝ) * Real.log (k : ℝ) ^ (1 - κ)) :
    ∃ C_t : ℝ, 0 < C_t ∧ ∀ x : APInput,
      ((20 * (2 ^ x.M * x.M ^ 2) * scanPerStepT mulSpec (4 * x.M + 1) + 3 * 10 ^ 4 * x.M + 3 * 10 ^ 4 : ℕ) : ℝ) ≤
        C_t * (x.N : ℝ) * (x.M : ℝ) ^ 6 / Real.log (x.M : ℝ) ^ κ := by
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hpow2_pos : 0 < Real.log (2 : ℝ) ^ (1 - κ) := Real.rpow_pos_of_pos hlog2_pos _
  let K0 : ℝ := 24 * C_tm + 5 / Real.log (2 : ℝ) ^ (1 - κ)
  let C_t : ℝ := 10 ^ 34 * K0
  refine ⟨C_t, by dsimp only [C_t, K0]; positivity, fun x => ?_⟩
  set m := x.M
  have hm2 : 2 ≤ m := two_le_bitLen x.hN
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
  have hlogm_ge2 : Real.log (2 : ℝ) ≤ Real.log (m : ℝ) := Real.log_le_log (by norm_num) hm_ge2
  have hpowm_ge : Real.log (2 : ℝ) ^ (1 - κ) ≤ Real.log (m : ℝ) ^ (1 - κ) :=
    Real.rpow_le_rpow hlog2_pos.le hlogm_ge2 (by linarith)
  have h2pow_N : ((2 ^ m : ℕ) : ℝ) ≤ 2 * (x.N : ℝ) := by
    have hpow : 2 ^ (m - 1) ≤ x.N := two_pow_bitLen_sub_one_le (by have := x.hN; omega : 0 < x.N)
    have heq : 2 ^ m = 2 * 2 ^ (m - 1) := by
      have : m = (m - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ, mul_comm]
    have hnat : 2 ^ m ≤ 2 * x.N := by rw [heq]; omega
    exact_mod_cast hnat
  have hN_ge2 : (2 : ℝ) ≤ (x.N : ℝ) := by exact_mod_cast x.hN
  set B := 4 * m + 1
  have hB2 : 2 ≤ B := by omega
  have hB_le_5m : (B : ℝ) ≤ 5 * (m : ℝ) := by dsimp only [B]; push_cast; linarith
  have hB_ge_m : (m : ℝ) ≤ (B : ℝ) := by dsimp only [B]; push_cast; linarith
  have hlogB_pos : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
  have hlogm_le_B : Real.log (m : ℝ) ≤ Real.log (B : ℝ) := Real.log_le_log hm_pos hB_ge_m
  have hlogB_le_B : Real.log (B : ℝ) ≤ (B : ℝ) := by have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < B); linarith
  have hpiH : (primeCount (2 * B ^ 2) : ℝ) ≤ 12 * ((B : ℝ) ^ 2 / Real.log (B : ℝ)) := by
    have h := primeCount_horizon_bound (C_π := 6) (C_H := 2) (H := 2 * B ^ 2) (M := B)
      (by norm_num) (by norm_num) hB2 (by push_cast; exact le_rfl) primeCount_chebyshev_bound
    have hmax : max (1 : ℝ) (6 * 2) = 12 := by norm_num
    rwa [hmax] at h
  have hpiS : (primeCount (2 * B) : ℝ) ≤ 24 * ((B : ℝ) / Real.log (B : ℝ)) := by
    have h := primeCount_sieve_bound (C_π := 6) (A := 2) (S := 2 * B) (M := B)
      (by norm_num) (by norm_num) hB2 (by omega) (by push_cast; exact le_rfl) primeCount_chebyshev_bound
    have hmax : max (2 : ℝ) (2 * 6 * 2) = 24 := by norm_num
    rwa [hmax] at h
  have h1_Blog : (1 : ℝ) ≤ (B : ℝ) / Real.log (B : ℝ) := (one_le_div hlogB_pos).mpr hlogB_le_B
  have h1_B2log : (1 : ℝ) ≤ (B : ℝ) ^ 2 / Real.log (B : ℝ) := by
    rw [one_le_div hlogB_pos]; have hBg2 : (2 : ℝ) ≤ B := by exact_mod_cast hB2
    nlinarith only [hlogB_le_B, hBg2]
  have hMplusB : (mulSpecTimeMax mulSpec (B + 2) : ℝ) + (B : ℝ) ≤ K0 * (m : ℝ) * Real.log (m : ℝ) ^ (1 - κ) := by
    have hB2_eq : B + 2 = 4 * m + 3 := by omega
    have hmt := hmulT (B + 2) (by omega)
    rw [hB2_eq] at hmt ⊢
    have h4pow : (4 : ℝ) ^ (1 - κ) ≤ 4 := by
      calc (4 : ℝ) ^ (1 - κ) ≤ (4 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 4 := Real.rpow_one 4
    have hlog4m3 : Real.log ((4 * m + 3 : ℕ) : ℝ) ^ (1 - κ) ≤ 4 * Real.log (m : ℝ) ^ (1 - κ) := by
      calc Real.log ((4 * m + 3 : ℕ) : ℝ) ^ (1 - κ)
          ≤ (4 * Real.log (m : ℝ)) ^ (1 - κ) :=
            Real.rpow_le_rpow (Real.log_nonneg (by push_cast; linarith)) (log_4m3_le hm2) (by linarith)
        _ = (4 : ℝ) ^ (1 - κ) * Real.log (m : ℝ) ^ (1 - κ) := Real.mul_rpow (by norm_num) hlogm_pos.le
        _ ≤ 4 * Real.log (m : ℝ) ^ (1 - κ) := mul_le_mul_of_nonneg_right h4pow (Real.rpow_nonneg hlogm_pos.le _)
    have h4m3_le : ((4 * m + 3 : ℕ) : ℝ) ≤ 6 * (m : ℝ) := by push_cast; linarith
    have hm_part : (mulSpecTimeMax mulSpec (4 * m + 3) : ℝ) ≤ 24 * C_tm * (m : ℝ) * Real.log (m : ℝ) ^ (1 - κ) := by
      calc (mulSpecTimeMax mulSpec (4 * m + 3) : ℝ)
          ≤ C_tm * ((4 * m + 3 : ℕ) : ℝ) * Real.log ((4 * m + 3 : ℕ) : ℝ) ^ (1 - κ) := hmt
        _ ≤ C_tm * (6 * (m : ℝ)) * (4 * Real.log (m : ℝ) ^ (1 - κ)) := by gcongr
        _ = 24 * C_tm * (m : ℝ) * Real.log (m : ℝ) ^ (1 - κ) := by ring
    have hb_part : (B : ℝ) ≤ (5 / Real.log (2 : ℝ) ^ (1 - κ)) * (m : ℝ) * Real.log (m : ℝ) ^ (1 - κ) := by
      have hrat : (1 : ℝ) ≤ Real.log (m : ℝ) ^ (1 - κ) / Real.log (2 : ℝ) ^ (1 - κ) :=
        (one_le_div hpow2_pos).mpr hpowm_ge
      calc (B : ℝ) ≤ 5 * (m : ℝ) := hB_le_5m
        _ ≤ 5 * (m : ℝ) * (Real.log (m : ℝ) ^ (1 - κ) / Real.log (2 : ℝ) ^ (1 - κ)) :=
            le_mul_of_one_le_right (by positivity) hrat
        _ = (5 / Real.log (2 : ℝ) ^ (1 - κ)) * (m : ℝ) * Real.log (m : ℝ) ^ (1 - κ) := by ring
    calc (mulSpecTimeMax mulSpec (4 * m + 3) : ℝ) + (B : ℝ)
        ≤ 24 * C_tm * (m : ℝ) * Real.log (m : ℝ) ^ (1 - κ) +
          (5 / Real.log (2 : ℝ) ^ (1 - κ)) * (m : ℝ) * Real.log (m : ℝ) ^ (1 - κ) := add_le_add hm_part hb_part
      _ = K0 * (m : ℝ) * Real.log (m : ℝ) ^ (1 - κ) := by dsimp only [K0]; ring
  have hB3log : (B : ℝ) ^ 3 / Real.log (B : ℝ) ≤ 125 * ((m : ℝ) ^ 3 / Real.log (m : ℝ)) := by
    calc (B : ℝ) ^ 3 / Real.log (B : ℝ)
        ≤ (5 * (m : ℝ)) ^ 3 / Real.log (m : ℝ) :=
          div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) hB_le_5m 3) hlogm_pos hlogm_le_B
      _ = 125 * ((m : ℝ) ^ 3 / Real.log (m : ℝ)) := by ring
  have hrpow_div : Real.log (m : ℝ) ^ (1 - κ) / Real.log (m : ℝ) = 1 / Real.log (m : ℝ) ^ κ := by
    rw [Real.rpow_sub hlogm_pos, Real.rpow_one, div_div, mul_comm, ← div_div, div_self hlogm_pos.ne']
  have hstepR : (scanPerStepT mulSpec B : ℝ) ≤ 4 * 10 ^ 31 * K0 * ((m : ℝ) ^ 4 / Real.log (m : ℝ) ^ κ) := by
    set MM := (mulSpecTimeMax mulSpec (B + 2) : ℝ)
    have hMMnn : 0 ≤ MM := Nat.cast_nonneg _
    have hBg2 : (2 : ℝ) ≤ B := by exact_mod_cast hB2
    have hMB1 : (1 : ℝ) ≤ MM + (B : ℝ) := by linarith
    have hMB_nn : 0 ≤ MM + (B : ℝ) := by linarith
    have hB3_nn : 0 ≤ (B : ℝ) ^ 3 / Real.log (B : ℝ) := div_nonneg (pow_nonneg (Nat.cast_nonneg B) 3) hlogB_pos.le
    have hB3MB_nn : 0 ≤ ((B : ℝ) ^ 3 / Real.log (B : ℝ)) * (MM + (B : ℝ)) := mul_nonneg hB3_nn hMB_nn
    have ht1 : 10 ^ 20 * ((primeCount (2 * B ^ 2) : ℝ) + 1) * ((B : ℝ) * MM + (B : ℝ) ^ 2) ≤
        13 * 10 ^ 20 * (((B : ℝ) ^ 3 / Real.log (B : ℝ)) * (MM + (B : ℝ))) := by
      have hp1 : (primeCount (2 * B ^ 2) : ℝ) + 1 ≤ 13 * ((B : ℝ) ^ 2 / Real.log (B : ℝ)) := by linarith
      have hfac : (B : ℝ) * MM + (B : ℝ) ^ 2 = (B : ℝ) * (MM + (B : ℝ)) := by ring
      rw [hfac]
      calc 10 ^ 20 * ((primeCount (2 * B ^ 2) : ℝ) + 1) * ((B : ℝ) * (MM + (B : ℝ)))
          ≤ 10 ^ 20 * (13 * ((B : ℝ) ^ 2 / Real.log (B : ℝ))) * ((B : ℝ) * (MM + (B : ℝ))) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp1 (by norm_num)) (mul_nonneg (Nat.cast_nonneg B) hMB_nn)
        _ = 13 * 10 ^ 20 * (((B : ℝ) ^ 3 / Real.log (B : ℝ)) * (MM + (B : ℝ))) := by ring
    have ht2 : 3 * 10 ^ 27 * (B : ℝ) * (((primeCount (2 * B) : ℝ) + 1) * ((B : ℝ) + 1) + (B : ℝ)) ≤
        2 * 10 ^ 29 * (((B : ℝ) ^ 3 / Real.log (B : ℝ)) * (MM + (B : ℝ))) := by
      have hpS1 : (primeCount (2 * B) : ℝ) + 1 ≤ 25 * ((B : ℝ) / Real.log (B : ℝ)) := by linarith
      have hB1' : (B : ℝ) + 1 ≤ 2 * (B : ℝ) := by linarith
      have hBle : (B : ℝ) ≤ (B : ℝ) ^ 2 / Real.log (B : ℝ) := by
        rw [le_div_iff₀ hlogB_pos]; nlinarith only [hlogB_le_B, hBg2]
      have hbr : ((primeCount (2 * B) : ℝ) + 1) * ((B : ℝ) + 1) + (B : ℝ) ≤ 51 * ((B : ℝ) ^ 2 / Real.log (B : ℝ)) := by
        have hm := mul_le_mul hpS1 hB1' (by positivity) (by positivity)
        have hr : 25 * ((B : ℝ) / Real.log (B : ℝ)) * (2 * (B : ℝ)) = 50 * ((B : ℝ) ^ 2 / Real.log (B : ℝ)) := by ring
        linarith
      have h1 : 3 * 10 ^ 27 * (B : ℝ) * (((primeCount (2 * B) : ℝ) + 1) * ((B : ℝ) + 1) + (B : ℝ)) ≤
          153 * 10 ^ 27 * ((B : ℝ) ^ 3 / Real.log (B : ℝ)) := by
        calc 3 * 10 ^ 27 * (B : ℝ) * (((primeCount (2 * B) : ℝ) + 1) * ((B : ℝ) + 1) + (B : ℝ))
            ≤ 3 * 10 ^ 27 * (B : ℝ) * (51 * ((B : ℝ) ^ 2 / Real.log (B : ℝ))) :=
              mul_le_mul_of_nonneg_left hbr (mul_nonneg (by norm_num) (Nat.cast_nonneg B))
          _ = 153 * 10 ^ 27 * ((B : ℝ) ^ 3 / Real.log (B : ℝ)) := by ring
      have h2 : (B : ℝ) ^ 3 / Real.log (B : ℝ) ≤ ((B : ℝ) ^ 3 / Real.log (B : ℝ)) * (MM + (B : ℝ)) :=
        le_mul_of_one_le_right hB3_nn hMB1
      linarith only [h1, h2, hB3MB_nn]
    have hcomb : (scanPerStepT mulSpec B : ℝ) ≤ 3 * 10 ^ 29 * (((B : ℝ) ^ 3 / Real.log (B : ℝ)) * (MM + (B : ℝ))) := by
      have hcast : (scanPerStepT mulSpec B : ℝ) =
          10 ^ 20 * ((primeCount (2 * B ^ 2) : ℝ) + 1) * ((B : ℝ) * MM + (B : ℝ) ^ 2) +
          3 * 10 ^ 27 * (B : ℝ) * (((primeCount (2 * B) : ℝ) + 1) * ((B : ℝ) + 1) + (B : ℝ)) := by
        unfold scanPerStepT; push_cast; ring
      linarith only [hcast, ht1, ht2, hB3MB_nn]
    have hprod : ((B : ℝ) ^ 3 / Real.log (B : ℝ)) * (MM + (B : ℝ)) ≤
        125 * K0 * ((m : ℝ) ^ 4 / Real.log (m : ℝ) ^ κ) := by
      calc ((B : ℝ) ^ 3 / Real.log (B : ℝ)) * (MM + (B : ℝ))
          ≤ (125 * ((m : ℝ) ^ 3 / Real.log (m : ℝ))) * (K0 * (m : ℝ) * Real.log (m : ℝ) ^ (1 - κ)) :=
            mul_le_mul hB3log hMplusB hMB_nn (by positivity)
        _ = 125 * K0 * ((m : ℝ) ^ 4 * (Real.log (m : ℝ) ^ (1 - κ) / Real.log (m : ℝ))) := by ring
        _ = 125 * K0 * ((m : ℝ) ^ 4 * (1 / Real.log (m : ℝ) ^ κ)) := by rw [hrpow_div]
        _ = 125 * K0 * ((m : ℝ) ^ 4 / Real.log (m : ℝ) ^ κ) := by ring
    have hnn_fin : 0 ≤ K0 * ((m : ℝ) ^ 4 / Real.log (m : ℝ) ^ κ) := by dsimp only [K0]; positivity
    calc (scanPerStepT mulSpec B : ℝ)
        ≤ 3 * 10 ^ 29 * (125 * K0 * ((m : ℝ) ^ 4 / Real.log (m : ℝ) ^ κ)) :=
          hcomb.trans (mul_le_mul_of_nonneg_left hprod (by positivity))
      _ ≤ 4 * 10 ^ 31 * K0 * ((m : ℝ) ^ 4 / Real.log (m : ℝ) ^ κ) := by nlinarith only [hnn_fin]
  have hmain : (20 : ℝ) * (((2 ^ m : ℕ) : ℝ) * (m : ℝ) ^ 2) * (scanPerStepT mulSpec B : ℝ) ≤
      2 * 10 ^ 33 * K0 * ((x.N : ℝ) * (m : ℝ) ^ 6 / Real.log (m : ℝ) ^ κ) := by
    have h1 : (20 : ℝ) * (((2 ^ m : ℕ) : ℝ) * (m : ℝ) ^ 2) ≤ 40 * (x.N : ℝ) * (m : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right h2pow_N (sq_nonneg (m : ℝ))
      linarith only [this]
    have hnn : 0 ≤ K0 * ((x.N : ℝ) * (m : ℝ) ^ 6 / Real.log (m : ℝ) ^ κ) := by dsimp only [K0]; positivity
    calc (20 : ℝ) * (((2 ^ m : ℕ) : ℝ) * (m : ℝ) ^ 2) * (scanPerStepT mulSpec B : ℝ)
        ≤ (40 * (x.N : ℝ) * (m : ℝ) ^ 2) * (4 * 10 ^ 31 * K0 * ((m : ℝ) ^ 4 / Real.log (m : ℝ) ^ κ)) :=
          mul_le_mul h1 hstepR (Nat.cast_nonneg _) (by positivity)
      _ = 160 * 10 ^ 31 * K0 * ((x.N : ℝ) * (m : ℝ) ^ 6 / Real.log (m : ℝ) ^ κ) := by ring
      _ ≤ 2 * 10 ^ 33 * K0 * ((x.N : ℝ) * (m : ℝ) ^ 6 / Real.log (m : ℝ) ^ κ) := by nlinarith only [hnn]
  have hlogm_le_m : Real.log (m : ℝ) ≤ (m : ℝ) := by have := Real.log_le_sub_one_of_pos hm_pos; linarith
  have hlogk_le_m : Real.log (m : ℝ) ^ κ ≤ (m : ℝ) := by
    calc Real.log (m : ℝ) ^ κ ≤ (m : ℝ) ^ κ := Real.rpow_le_rpow hlogm_pos.le hlogm_le_m hκ0
      _ ≤ (m : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hκ1
      _ = (m : ℝ) := Real.rpow_one _
  have hsmall : 3 * 10 ^ 4 * (m : ℝ) + 3 * 10 ^ 4 ≤
      10 ^ 6 * K0 * ((x.N : ℝ) * (m : ℝ) ^ 6 / Real.log (m : ℝ) ^ κ) := by
    have hK0_ge1 : 1 ≤ K0 := by dsimp only [K0]; have : (0 : ℝ) < 5 / Real.log (2 : ℝ) ^ (1 - κ) := (by positivity); linarith
    have hpow_ge : (m : ℝ) ≤ (x.N : ℝ) * (m : ℝ) ^ 6 / Real.log (m : ℝ) ^ κ := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogm_pos _)]
      have h1 : (m : ℝ) * Real.log (m : ℝ) ^ κ ≤ (m : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hlogk_le_m hm_pos.le; linarith only [this]
      have h2 : (m : ℝ) ^ 2 ≤ (x.N : ℝ) * (m : ℝ) ^ 6 := by
        have hm2_le6 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 6 := by
          have h4 : (1 : ℝ) ≤ (m : ℝ) ^ 4 := by
            calc (1 : ℝ) = (1 : ℝ) ^ 4 := by norm_num
              _ ≤ (m : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
          have := mul_le_mul_of_nonneg_left h4 (sq_nonneg (m : ℝ))
          linarith only [this, show (m : ℝ) ^ 2 * (m : ℝ) ^ 4 = (m : ℝ) ^ 6 by ring]
        nlinarith only [hm2_le6, hN_ge2, sq_nonneg (m : ℝ)]
      linarith only [h1, h2]
    have h1 : 3 * 10 ^ 4 * (m : ℝ) + 3 * 10 ^ 4 ≤ 10 ^ 5 * (m : ℝ) := by linarith
    have h2 : (m : ℝ) ≤ K0 * ((x.N : ℝ) * (m : ℝ) ^ 6 / Real.log (m : ℝ) ^ κ) := by
      calc (m : ℝ) ≤ 1 * ((x.N : ℝ) * (m : ℝ) ^ 6 / Real.log (m : ℝ) ^ κ) := by simpa using hpow_ge
        _ ≤ K0 * ((x.N : ℝ) * (m : ℝ) ^ 6 / Real.log (m : ℝ) ^ κ) := mul_le_mul_of_nonneg_right hK0_ge1 (by positivity)
    linarith only [h1, h2]
  have hcast : ((20 * (2 ^ m * m ^ 2) * scanPerStepT mulSpec B + 3 * 10 ^ 4 * m + 3 * 10 ^ 4 : ℕ) : ℝ) =
      (20 : ℝ) * (((2 ^ m : ℕ) : ℝ) * (m : ℝ) ^ 2) * (scanPerStepT mulSpec B : ℝ) +
        (3 * 10 ^ 4 * (m : ℝ) + 3 * 10 ^ 4) := by push_cast; ring
  have hnn : 0 ≤ K0 * ((x.N : ℝ) * (m : ℝ) ^ 6 / Real.log (m : ℝ) ^ κ) := by dsimp only [K0]; positivity
  have hrhs : C_t * (x.N : ℝ) * (m : ℝ) ^ 6 / Real.log (m : ℝ) ^ κ =
      10 ^ 34 * (K0 * ((x.N : ℝ) * (m : ℝ) ^ 6 / Real.log (m : ℝ) ^ κ)) := by dsimp only [C_t]; ring
  rw [hcast, hrhs]
  linarith only [hmain, hsmall, hnn]

/-! ## Section 3: Strict-IO Wrapper & All Four Theorem 1 Exports -/

private noncomputable def alg1StrictIO
    (mulSpec : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (oracle : DirichletGRHConsequences) :
    Σ M : TM2ComputableInTimeSpace encodeAPInput natBitEnc leastPrimeOfInput,
      PLift (TM2IODiscipline M.tm ∧
        (∀ m : ℕ, M.time m = 20 * (2 ^ m * m ^ 2) * scanPerStepT mulSpec (4 * m + 1) + 3 * 10 ^ 4 * m + 3 * 10 ^ 4) ∧
        (∀ m : ℕ, M.space m = scanPerStepS mulSpec (4 * m + 1) + 2 * 10 ^ 3 * m + 2 * 10 ^ 3)) := by
  let timeFn : ℕ → ℕ := fun m =>
    20 * (2 ^ m * m ^ 2) * scanPerStepT mulSpec (4 * m + 1) + 3 * 10 ^ 4 * m + 3 * 10 ^ 4
  let spaceFn : ℕ → ℕ := fun m =>
    scanPerStepS mulSpec (4 * m + 1) + 2 * 10 ^ 3 * m + 2 * 10 ^ 3
  let hwrap := PrimeDirichletTM2.TM2.Main.tm2SpecToStrictIOComputable
    (tmLeastPrimeScan mulSpec oracle) timeFn spaceFn
    (fun x => by
      have hc := tmLeastPrimeScan_nat_cost mulSpec oracle x
      have hlen : (encodeAPInput x).length = x.M := encodeAPInput_length x
      have hcb := candidate_count_and_bitLen_bound oracle x.hN x.hk1 x.hkN x.hcop
      have houtL : (natBitEnc (leastPrimeOfInput x)).length ≤ 4 * x.M + 1 :=
        le_trans (natEnc_length_le_log2_add_one _) hcb.2
      rw [hlen]; dsimp only [timeFn]
      have hnn : 0 ≤ (2 ^ x.M * x.M ^ 2) * scanPerStepT mulSpec (4 * x.M + 1) := Nat.zero_le _
      linarith only [hc.1, houtL, hnn])
    (fun x => by
      have hc := tmLeastPrimeScan_nat_cost mulSpec oracle x
      have hlen : (encodeAPInput x).length = x.M := encodeAPInput_length x
      have hcb := candidate_count_and_bitLen_bound oracle x.hN x.hk1 x.hkN x.hcop
      have houtL : (natBitEnc (leastPrimeOfInput x)).length ≤ 4 * x.M + 1 :=
        le_trans (natEnc_length_le_log2_add_one _) hcb.2
      rw [hlen]; dsimp only [spaceFn]
      have hmax : max ((tmLeastPrimeScan mulSpec oracle).spaceOf x) (max x.M (natBitEnc (leastPrimeOfInput x)).length) ≤
          scanPerStepS mulSpec (4 * x.M + 1) + 10 ^ 3 * x.M + 10 ^ 3 :=
        max_le hc.2 (max_le (by omega) (by omega))
      linarith only [hmax, houtL])
  refine ⟨hwrap.1, ⟨⟨hwrap.2.down.1, fun _ => rfl, fun _ => rfl⟩⟩⟩

/-- **Theorem 1 (`thm:grh-ap`, strict linear-space form)**:
under Oracle 1 and `LinearSpaceMulTM2 κ` (`0 ≤ κ < 1/2`), there exists a deterministic
`Turing.FinTM2` with `Model.TM2IODiscipline` computing `p(N, k)` in bit time
`O(N M^6 / (log M)^κ)` and **strict linear working space `O(M)`**. -/
theorem theorem1_linearSpace (κ : ℝ) : Model.Theorem1_LinearSpace κ := by
  intro hZeta hDir hBridge hMul
  let oracle : DirichletGRHConsequences := hBridge hZeta hDir
  rcases hMul with ⟨hκ0, hκ1, M_mul, hIO_mul, hTimeBigO, hSpaceBigO⟩
  let mulSpec := mulSpecOfLinearSpace M_mul hIO_mul
  rcases exists_mulTime_uniform_bound hκ0 (by linarith) le_rfl hTimeBigO with ⟨C_f, hCf1, hCf⟩
  rcases exists_linearSpace_uniform_bound hSpaceBigO with ⟨C_g, hCg1, hCg⟩
  rcases mulSpecTimeMax_bound_of_bound mulSpec hκ0 (by linarith)
    (mulSpecOfLinearSpace_timeOf_le M_mul hIO_mul) hCf1 hCf with ⟨C_tm, hCtm1, hmulT⟩
  rcases mulSpecSpaceMax_bound_of_linear mulSpec
    (mulSpecOfLinearSpace_spaceOf_le M_mul hIO_mul) hCg1 hCg with ⟨C_sm, hCsm1, hmulS⟩
  rcases alg1_time_real_master mulSpec hκ0 (by linarith) hCtm1 hmulT with ⟨C_t, hCt_pos, hTimeBd⟩
  let wrap := alg1StrictIO mulSpec oracle
  let C_s : ℝ := 10 ^ 4 * C_sm + 10 ^ 12
  refine ⟨wrap.1, wrap.2.down.1, C_t, C_s, hCt_pos, by dsimp only [C_s]; positivity, fun x => ?_⟩
  rw [encodeAPInput_length x, wrap.2.down.2.1 x.M, wrap.2.down.2.2 x.M]
  refine ⟨hTimeBd x, ?_⟩
  have hm2 : 2 ≤ x.M := two_le_bitLen x.hN
  have hm_ge2 : (2 : ℝ) ≤ (x.M : ℝ) := by exact_mod_cast hm2
  have hsp := hmulS (4 * x.M + 3) (by omega)
  have hcast : ((scanPerStepS mulSpec (4 * x.M + 1) + 2 * 10 ^ 3 * x.M + 2 * 10 ^ 3 : ℕ) : ℝ) =
      10 ^ 3 * (mulSpecSpaceMax mulSpec (4 * x.M + 3) : ℝ) +
        4 * 10 ^ 10 * (4 * (x.M : ℝ) + 1) + 2 * 10 ^ 3 * (x.M : ℝ) + 2 * 10 ^ 3 := by
    unfold scanPerStepS
    have heq : 4 * x.M + 1 + 2 = 4 * x.M + 3 := by omega
    rw [heq]; push_cast; ring
  have h4m3 : ((4 * x.M + 3 : ℕ) : ℝ) ≤ 6 * (x.M : ℝ) := by push_cast; linarith
  have hsp6 : (mulSpecSpaceMax mulSpec (4 * x.M + 3) : ℝ) ≤ 6 * C_sm * (x.M : ℝ) := by
    calc (mulSpecSpaceMax mulSpec (4 * x.M + 3) : ℝ)
        ≤ C_sm * ((4 * x.M + 3 : ℕ) : ℝ) := hsp
      _ ≤ C_sm * (6 * (x.M : ℝ)) := mul_le_mul_of_nonneg_left h4m3 (by linarith)
      _ = 6 * C_sm * (x.M : ℝ) := by ring
  rw [hcast]; dsimp only [C_s]
  nlinarith only [hsp6, hm_ge2, hCsm1]

/-- **Theorem 1 (`thm:grh-ap`, unconditional-multiplier `platypii` form)**:
under Oracle 1 and `SubNLogNMul`, there exists `κ > 0` and a deterministic `Turing.FinTM2` with
`Model.TM2IODiscipline` computing `p(N, k)` in bit time `O(N M^6 / (log M)^κ)` and working space
`O(M (log M)^(1 - κ))`. -/
theorem theorem1_ofSubNLogNMul : Model.Theorem1_OfSubNLogNMul := by
  intro hZeta hDir hBridge hSub
  let oracle : DirichletGRHConsequences := hBridge hZeta hDir
  rcases hSub with ⟨κ₀, hκ₀_pos, M_mul, hTimeBigO⟩
  let κ : ℝ := min κ₀ (1 / 2)
  have hκ_pos : 0 < κ := lt_min hκ₀_pos (by norm_num)
  have hκ0 : 0 ≤ κ := hκ_pos.le
  have hκ1 : κ ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
  have hκle : κ ≤ κ₀ := min_le_left _ _
  let mulSpec := mulSpecOfSubNLogN M_mul
  rcases exists_mulTime_uniform_bound hκ0 hκ1 hκle hTimeBigO with ⟨C_f, hCf1, hCf⟩
  rcases mulSpecTimeMax_bound_of_bound mulSpec hκ0 hκ1
    (mulSpecOfSubNLogN_timeOf_le M_mul) hCf1 hCf with ⟨C_tm, hCtm1, hmulT⟩
  rcases mulSpecSpaceMax_bound_of_subNLogN mulSpec hκ0 hκ1
    (mulSpecOfSubNLogN_spaceOf_le M_mul) hCf1 hCf with ⟨C_sm, hCsm1, hmulS⟩
  rcases alg1_time_real_master mulSpec hκ0 hκ1 hCtm1 hmulT with ⟨C_t, hCt_pos, hTimeBd⟩
  let wrap := alg1StrictIO mulSpec oracle
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hpow2_pos : 0 < Real.log (2 : ℝ) ^ (1 - κ) := Real.rpow_pos_of_pos hlog2_pos _
  let C_s : ℝ := 3 * 10 ^ 4 * C_sm + 10 ^ 12 / Real.log (2 : ℝ) ^ (1 - κ)
  refine ⟨κ, hκ_pos, wrap.1, wrap.2.down.1, C_t, C_s, hCt_pos, by dsimp only [C_s]; positivity, fun x => ?_⟩
  rw [encodeAPInput_length x, wrap.2.down.2.1 x.M, wrap.2.down.2.2 x.M]
  refine ⟨hTimeBd x, ?_⟩
  have hm2 : 2 ≤ x.M := two_le_bitLen x.hN
  have hm_ge2 : (2 : ℝ) ≤ (x.M : ℝ) := by exact_mod_cast hm2
  have hlogm_pos : 0 < Real.log (x.M : ℝ) := Real.log_pos (by linarith)
  have hlogm_ge2 : Real.log (2 : ℝ) ≤ Real.log (x.M : ℝ) := Real.log_le_log (by norm_num) hm_ge2
  have hpowm_ge : Real.log (2 : ℝ) ^ (1 - κ) ≤ Real.log (x.M : ℝ) ^ (1 - κ) :=
    Real.rpow_le_rpow hlog2_pos.le hlogm_ge2 (by linarith)
  have h4pow : (4 : ℝ) ^ (1 - κ) ≤ 4 := by
    calc (4 : ℝ) ^ (1 - κ) ≤ (4 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 4 := Real.rpow_one 4
  have hlog4m3 : Real.log ((4 * x.M + 3 : ℕ) : ℝ) ^ (1 - κ) ≤ 4 * Real.log (x.M : ℝ) ^ (1 - κ) := by
    calc Real.log ((4 * x.M + 3 : ℕ) : ℝ) ^ (1 - κ)
        ≤ (4 * Real.log (x.M : ℝ)) ^ (1 - κ) :=
          Real.rpow_le_rpow (Real.log_nonneg (by push_cast; linarith)) (log_4m3_le hm2) (by linarith)
      _ = (4 : ℝ) ^ (1 - κ) * Real.log (x.M : ℝ) ^ (1 - κ) := Real.mul_rpow (by norm_num) hlogm_pos.le
      _ ≤ 4 * Real.log (x.M : ℝ) ^ (1 - κ) := mul_le_mul_of_nonneg_right h4pow (Real.rpow_nonneg hlogm_pos.le _)
  have h4m3_le : ((4 * x.M + 3 : ℕ) : ℝ) ≤ 6 * (x.M : ℝ) := by push_cast; linarith
  have hsp : (mulSpecSpaceMax mulSpec (4 * x.M + 3) : ℝ) ≤
      24 * C_sm * (x.M : ℝ) * Real.log (x.M : ℝ) ^ (1 - κ) := by
    calc (mulSpecSpaceMax mulSpec (4 * x.M + 3) : ℝ)
        ≤ C_sm * ((4 * x.M + 3 : ℕ) : ℝ) * Real.log ((4 * x.M + 3 : ℕ) : ℝ) ^ (1 - κ) := hmulS (4 * x.M + 3) (by omega)
      _ ≤ C_sm * (6 * (x.M : ℝ)) * (4 * Real.log (x.M : ℝ) ^ (1 - κ)) := by gcongr
      _ = 24 * C_sm * (x.M : ℝ) * Real.log (x.M : ℝ) ^ (1 - κ) := by ring
  have hlin : 4 * 10 ^ 10 * (4 * (x.M : ℝ) + 1) + 2 * 10 ^ 3 * (x.M : ℝ) + 2 * 10 ^ 3 ≤
      (10 ^ 12 / Real.log (2 : ℝ) ^ (1 - κ)) * (x.M : ℝ) * Real.log (x.M : ℝ) ^ (1 - κ) := by
    have h1 : 4 * 10 ^ 10 * (4 * (x.M : ℝ) + 1) + 2 * 10 ^ 3 * (x.M : ℝ) + 2 * 10 ^ 3 ≤ 10 ^ 12 * (x.M : ℝ) := by linarith
    have hrat : (1 : ℝ) ≤ Real.log (x.M : ℝ) ^ (1 - κ) / Real.log (2 : ℝ) ^ (1 - κ) :=
      (one_le_div hpow2_pos).mpr hpowm_ge
    calc 4 * 10 ^ 10 * (4 * (x.M : ℝ) + 1) + 2 * 10 ^ 3 * (x.M : ℝ) + 2 * 10 ^ 3
        ≤ 10 ^ 12 * (x.M : ℝ) := h1
      _ ≤ 10 ^ 12 * (x.M : ℝ) * (Real.log (x.M : ℝ) ^ (1 - κ) / Real.log (2 : ℝ) ^ (1 - κ)) :=
          le_mul_of_one_le_right (by positivity) hrat
      _ = (10 ^ 12 / Real.log (2 : ℝ) ^ (1 - κ)) * (x.M : ℝ) * Real.log (x.M : ℝ) ^ (1 - κ) := by ring
  have hcast : ((scanPerStepS mulSpec (4 * x.M + 1) + 2 * 10 ^ 3 * x.M + 2 * 10 ^ 3 : ℕ) : ℝ) =
      10 ^ 3 * (mulSpecSpaceMax mulSpec (4 * x.M + 3) : ℝ) +
        (4 * 10 ^ 10 * (4 * (x.M : ℝ) + 1) + 2 * 10 ^ 3 * (x.M : ℝ) + 2 * 10 ^ 3) := by
    unfold scanPerStepS
    have heq : 4 * x.M + 1 + 2 = 4 * x.M + 3 := by omega
    rw [heq]; push_cast; ring
  have hnn : 0 ≤ C_sm * (x.M : ℝ) * Real.log (x.M : ℝ) ^ (1 - κ) := by positivity
  rw [hcast]; dsimp only [C_s]
  linarith only [hsp, hlin, hnn]

/-- **Theorem 1 instantiated directly from `NearSquareRootBridge`**:
any inhabitant of `NearSquareRoot.UniformWorstCaseSpec` together with Oracle 1 yields a
deterministic `Turing.FinTM2` with `Model.TM2IODiscipline` computing `p(N, k)` in bit time
`O(N M^6 / (log M)^κ)` and **strict linear working space `O(M)`** for every `0 ≤ κ < 1/2`. -/
theorem theorem1_linearSpace_of_nearSquareRoot
    (hNSR : NearSquareRoot.UniformWorstCaseSpec)
    (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ < 1 / 2)
    (hZeta : RiemannZetaZerosOnLine) (hDir : DirichletLZerosOnLine)
    (hBridge : GRHAnalyticBridge) :
    ∃ M : TM2ComputableInTimeSpace encodeAPInput natBitEnc leastPrimeOfInput,
      TM2IODiscipline M.tm ∧
      ∃ C_t C_s : ℝ, 0 < C_t ∧ 0 < C_s ∧
        ∀ x : APInput,
          (M.time (encodeAPInput x).length : ℝ) ≤
            C_t * (x.N : ℝ) * (x.M : ℝ) ^ 6 / (Real.log (x.M : ℝ)) ^ κ ∧
          (M.space (encodeAPInput x).length : ℝ) ≤ C_s * (x.M : ℝ) :=
  theorem1_linearSpace κ hZeta hDir hBridge
    (PrimeDirichletTM2.IntegerMultiplication.linearSpaceMulTM2_of_uniformWorstCase hNSR κ hκ0 hκ1)

/-- **Theorem 1 instantiated unconditionally with `platypii`'s `FinTM2` multiplier**:
under Oracle 1 alone (no multiplication hypothesis!), there exists `κ > 0` and a deterministic
`Turing.FinTM2` with `Model.TM2IODiscipline` computing `p(N, k)` in bit time
`O(N M^6 / (log M)^κ)` and working space `O(M (log M)^(1 - κ))`. -/
theorem theorem1_platypii_unconditional
    (hZeta : RiemannZetaZerosOnLine) (hDir : DirichletLZerosOnLine)
    (hBridge : GRHAnalyticBridge) :
    ∃ κ : ℝ, 0 < κ ∧
      ∃ M : TM2ComputableInTimeSpace encodeAPInput natBitEnc leastPrimeOfInput,
        TM2IODiscipline M.tm ∧
        ∃ C_t C_s : ℝ, 0 < C_t ∧ 0 < C_s ∧
          ∀ x : APInput,
            (M.time (encodeAPInput x).length : ℝ) ≤
              C_t * (x.N : ℝ) * (x.M : ℝ) ^ 6 / (Real.log (x.M : ℝ)) ^ κ ∧
            (M.space (encodeAPInput x).length : ℝ) ≤
              C_s * (x.M : ℝ) * (Real.log (x.M : ℝ)) ^ (1 - κ) :=
  theorem1_ofSubNLogNMul hZeta hDir hBridge PrimeDirichletTM2.TM2.Main.subNLogNMul_bridge

end PrimeDirichletTM2.TM2.GRHSearch
