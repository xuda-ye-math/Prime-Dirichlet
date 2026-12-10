import PrimeDirichletTM2.BTNEngine.QuadNodesCore

/-!
# Shared Bitwise Exponential Weight Loop (`bitExpWeightsList`)

Generates `M` rounded `IntPair` weights for `j = 0, ..., M - 1` satisfying the exact `5/8`
coordinate rounding hypothesis of `matrixChain_driver_tm2`, together with its `[irreducible]`
padded `PTM2.loop` realization `tmBitExpWeightsListPad`.
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines
open PrimeDirichletTM2.TM2.ArithSubroutines
open PrimeDirichletTM2.TM2.ArithSubroutines.Transcendentals
open PrimeDirichletTM2.QuadratureMath

namespace PrimeDirichletTM2.TM2.BTNEngine

set_option Elab.async false

/-! ## Section 3: Shared Bitwise Exponential Weight Generator (`bitExpWeightsList`) -/

/-- Configuration tuple `((ℓ, (P₀, g)), (w, (strictLt, negIdxOpt)))` for `bitExpWeightsList`. -/
abbrev BitExpCfg := (ℕ × (ℕ × ℕ)) × (IntPair × (Bool × ℕ))
abbrev bitExpCfgEnc : BitExpCfg → List Bool :=
  pairBitEnc nat3Enc (pairBitEnc intPairEnc (pairBitEnc boolBitEnc natEnc))

/-- Single bit-`j` weight: if `j < ℓ` (when `strictLt`) or `j ≤ ℓ` (otherwise), computes
`roundWeight g (cExpFixed (P₀ + g) (w / 2^(ℓ - j)))` (negated if `negIdxOpt = j + 1`);
otherwise returns exact `1 = (2^P₀, 0)`. -/
def bitExpWeightAt (cfg : BitExpCfg) (j : ℕ) : IntPair :=
  let ℓ := cfg.1.1; let P₀ := cfg.1.2.1; let g := cfg.1.2.2
  let w := cfg.2.1; let strictLt := cfg.2.2.1; let negIdxOpt := cfg.2.2.2
  if (if strictLt then decide (j < ℓ) else decide (j ≤ ℓ)) then
    let s := ℓ - j
    let z : IntPair := (Int.fdiv w.1 ((2 ^ s : ℕ) : ℤ), Int.fdiv w.2 ((2 ^ s : ℕ) : ℤ))
    let e := roundWeight g (cExpFixed (P₀ + g) z)
    if decide (negIdxOpt = j + 1) then cNegFixed e else e
  else
    (((2 ^ P₀ : ℕ) : ℤ), 0)

/-- List of `M` rounded bitwise exponential weights for `j = 0, ..., M - 1`. -/
def bitExpWeightsList (cfg : BitExpCfg) (M : ℕ) : List IntPair :=
  (List.range M).map (bitExpWeightAt cfg)

lemma bitExpWeightsList_length (cfg : BitExpCfg) (M : ℕ) :
    (bitExpWeightsList cfg M).length = M := by
  simp [bitExpWeightsList]

lemma bitExpWeightsList_getElem (cfg : BitExpCfg) (M j : ℕ) (hj : j < M) :
    (bitExpWeightsList cfg M)[j]'(by rw [bitExpWeightsList_length]; exact hj) =
      bitExpWeightAt cfg j := by
  simp [bitExpWeightsList]

/-- Exact `5/8` coordinate rounding certificate for `bitExpWeightAt` whenever `w` approximates
`wExact` within `E / 2^(P₀ + g)` and `Real.exp (max ...) * (E + 2) + 2 * Real.exp (...) + 5 ≤ 2^(g - 3)`. -/
theorem bitExpWeightAt_hRound {ℓ P₀ g : ℕ} {w : IntPair} {strictLt : Bool} {negIdxOpt j : ℕ}
    {wExact : ℂ} {E R : ℝ} (hE : 0 ≤ E) (_hR : 0 ≤ R)
    (hw_err : ‖roundedWeightOfPair (P₀ + g) w - wExact‖ ≤ E / (2 : ℝ) ^ (P₀ + g))
    (hre_exact : wExact.re ≤ R)
    (hre_hat : (w.1 : ℝ) / (2 : ℝ) ^ (P₀ + g) ≤ R)
    (hguard : 3 ≤ g)
    (hbudget : (Real.exp (max 0 R + 1) * (E + 4) + 5) ≤ (2 : ℝ) ^ (g - 3)) :
    let uv := bitExpWeightAt ((ℓ, (P₀, g)), (w, (strictLt, negIdxOpt))) j
    let target : ℂ :=
      if (if strictLt then j < ℓ else j ≤ ℓ) then
        let base := Complex.exp (wExact * (2 : ℂ) ^ ((j : ℤ) - (ℓ : ℤ)))
        if negIdxOpt = j + 1 then -base else base
      else 1
    |((uv.1 : ℝ) - (2 : ℝ) ^ P₀ * target.re)| ≤ 5 / 8 ∧
    |((uv.2 : ℝ) - (2 : ℝ) ^ P₀ * target.im)| ≤ 5 / 8 := by
  intro uv target
  have hcond_eq : (if strictLt then decide (j < ℓ) else decide (j ≤ ℓ)) = true ↔
      (if strictLt then j < ℓ else j ≤ ℓ) := by
    cases strictLt <;> simp
  by_cases hact : (if strictLt then j < ℓ else j ≤ ℓ)
  · have hactb : (if strictLt then decide (j < ℓ) else decide (j ≤ ℓ)) = true := hcond_eq.mpr hact
    have hjle : j ≤ ℓ := by
      cases strictLt
      · simpa using hact
      · have hlt : j < ℓ := by simpa using hact
        omega
    set s := ℓ - j
    set B := P₀ + g
    have h2Bpos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
    have h2spos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
    have h2snat : 0 < 2 ^ s := by positivity
    set z : IntPair := (Int.fdiv w.1 ((2 ^ s : ℕ) : ℤ), Int.fdiv w.2 ((2 ^ s : ℕ) : ℤ))
    have hpow_eq : (2 : ℂ) ^ ((j : ℤ) - (ℓ : ℤ)) = ((((2 : ℝ) ^ s)⁻¹ : ℝ) : ℂ) := by
      have hsub : (j : ℤ) - (ℓ : ℤ) = -(s : ℤ) := by omega
      rw [hsub, zpow_neg, zpow_natCast, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat]
    have hz_shift : ‖roundedWeightOfPair B z - roundedWeightOfPair B w * (2 : ℂ) ^ ((j : ℤ) - (ℓ : ℤ))‖ ≤
        2 / (2 : ℝ) ^ B := by
      rw [hpow_eq]
      have hre : |(roundedWeightOfPair B z - roundedWeightOfPair B w * ((((2 : ℝ) ^ s)⁻¹ : ℝ) : ℂ)).re| ≤
          1 / (2 : ℝ) ^ B := by
        rw [Complex.sub_re, roundedWeightOfPair_re, Complex.mul_re, roundedWeightOfPair_re,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        have hf := abs_intFdiv_sub_div_le_one w.1 h2snat
        have heq : ((Int.fdiv w.1 ((2 ^ s : ℕ) : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ B -
            (w.1 : ℝ) / (2 : ℝ) ^ B * ((2 : ℝ) ^ s)⁻¹ =
            (((Int.fdiv w.1 ((2 ^ s : ℕ) : ℤ) : ℤ) : ℝ) - (w.1 : ℝ) / ((2 ^ s : ℕ) : ℝ)) / (2 : ℝ) ^ B := by
          push_cast; field_simp [ne_of_gt h2Bpos, ne_of_gt h2spos]
        dsimp only [z]; rw [heq, abs_div, abs_of_pos h2Bpos]
        exact div_le_div_of_nonneg_right hf (le_of_lt h2Bpos)
      have him : |(roundedWeightOfPair B z - roundedWeightOfPair B w * ((((2 : ℝ) ^ s)⁻¹ : ℝ) : ℂ)).im| ≤
          1 / (2 : ℝ) ^ B := by
        rw [Complex.sub_im, roundedWeightOfPair_im, Complex.mul_im, roundedWeightOfPair_im,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
        have hf := abs_intFdiv_sub_div_le_one w.2 h2snat
        have heq : ((Int.fdiv w.2 ((2 ^ s : ℕ) : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ B -
            (w.2 : ℝ) / (2 : ℝ) ^ B * ((2 : ℝ) ^ s)⁻¹ =
            (((Int.fdiv w.2 ((2 ^ s : ℕ) : ℤ) : ℤ) : ℝ) - (w.2 : ℝ) / ((2 ^ s : ℕ) : ℝ)) / (2 : ℝ) ^ B := by
          push_cast; field_simp [ne_of_gt h2Bpos, ne_of_gt h2spos]
        dsimp only [z]; rw [heq, abs_div, abs_of_pos h2Bpos]
        exact div_le_div_of_nonneg_right hf (le_of_lt h2Bpos)
      have hnorm := Complex.norm_le_abs_re_add_abs_im
        (roundedWeightOfPair B z - roundedWeightOfPair B w * ((((2 : ℝ) ^ s)⁻¹ : ℝ) : ℂ))
      have h2sum : (1 : ℝ) / (2 : ℝ) ^ B + 1 / (2 : ℝ) ^ B = 2 / (2 : ℝ) ^ B := by ring
      linarith
    have h2sinv_le1 : ((2 : ℝ) ^ s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have hz_err : ‖roundedWeightOfPair B z - wExact * (2 : ℂ) ^ ((j : ℤ) - (ℓ : ℤ))‖ ≤
        (E + 2) / (2 : ℝ) ^ B := by
      have hmul : ‖roundedWeightOfPair B w * (2 : ℂ) ^ ((j : ℤ) - (ℓ : ℤ)) -
          wExact * (2 : ℂ) ^ ((j : ℤ) - (ℓ : ℤ))‖ ≤ E / (2 : ℝ) ^ B := by
        rw [← sub_mul, norm_mul, hpow_eq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        calc ‖roundedWeightOfPair B w - wExact‖ * ((2 : ℝ) ^ s)⁻¹
            ≤ (E / (2 : ℝ) ^ B) * 1 := mul_le_mul hw_err h2sinv_le1 (by positivity) (by positivity)
          _ = E / (2 : ℝ) ^ B := mul_one _
      have htri := norm_sub_le_norm_sub_add_norm_sub (roundedWeightOfPair B z)
        (roundedWeightOfPair B w * (2 : ℂ) ^ ((j : ℤ) - (ℓ : ℤ)))
        (wExact * (2 : ℂ) ^ ((j : ℤ) - (ℓ : ℤ)))
      have hsum : 2 / (2 : ℝ) ^ B + E / (2 : ℝ) ^ B = (E + 2) / (2 : ℝ) ^ B := by ring
      linarith
    have hz_re_le : (z.1 : ℝ) / (2 : ℝ) ^ B ≤ max 0 R + 1 := by
      have hf := (abs_le.mp (abs_intFdiv_sub_div_le_one w.1 h2snat)).2
      have h1 : (z.1 : ℝ) / (2 : ℝ) ^ B ≤ ((w.1 : ℝ) / (2 : ℝ) ^ B) * ((2 : ℝ) ^ s)⁻¹ + 1 / (2 : ℝ) ^ B := by
        dsimp only [z]
        have hdiv := div_le_div_of_nonneg_right (show (Int.fdiv w.1 ((2 ^ s : ℕ) : ℤ) : ℝ) ≤
          (w.1 : ℝ) / ((2 ^ s : ℕ) : ℝ) + 1 by linarith) (le_of_lt h2Bpos)
        have hrhs : ((w.1 : ℝ) / ((2 ^ s : ℕ) : ℝ) + 1) / (2 : ℝ) ^ B =
            ((w.1 : ℝ) / (2 : ℝ) ^ B) * ((2 : ℝ) ^ s)⁻¹ + 1 / (2 : ℝ) ^ B := by
          push_cast; field_simp [ne_of_gt h2Bpos, ne_of_gt h2spos]
        linarith
      have hprod : ((w.1 : ℝ) / (2 : ℝ) ^ B) * ((2 : ℝ) ^ s)⁻¹ ≤ max 0 R := by
        calc ((w.1 : ℝ) / (2 : ℝ) ^ B) * ((2 : ℝ) ^ s)⁻¹
            ≤ (max 0 R) * ((2 : ℝ) ^ s)⁻¹ :=
              mul_le_mul_of_nonneg_right (le_trans hre_hat (le_max_right 0 R)) (by positivity)
          _ ≤ (max 0 R) * 1 := mul_le_mul_of_nonneg_left h2sinv_le1 (le_max_left 0 R)
          _ = max 0 R := mul_one _
      have h1B : 1 / (2 : ℝ) ^ B ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (le_of_lt h2Bpos)
      linarith
    have hwe_re_le : (wExact * (2 : ℂ) ^ ((j : ℤ) - (ℓ : ℤ))).re ≤ max 0 R + 1 := by
      rw [hpow_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      calc wExact.re * ((2 : ℝ) ^ s)⁻¹
          ≤ max 0 R * ((2 : ℝ) ^ s)⁻¹ :=
            mul_le_mul_of_nonneg_right (le_trans hre_exact (le_max_right 0 R)) (by positivity)
        _ ≤ max 0 R * 1 := mul_le_mul_of_nonneg_left h2sinv_le1 (le_max_left 0 R)
        _ ≤ max 0 R + 1 := by linarith
    have hexp_err : ‖roundedWeightOfPair B (cExpFixed B z) -
        Complex.exp (wExact * (2 : ℂ) ^ ((j : ℤ) - (ℓ : ℤ)))‖ ≤ (2 : ℝ) ^ (-((P₀ + 3 : ℕ) : ℤ)) := by
      have h1 := cExpFixed_err B z
      have h2 := norm_cexp_sub_cexp_le (roundedWeightOfPair B z) (wExact * (2 : ℂ) ^ ((j : ℤ) - (ℓ : ℤ)))
      rw [roundedWeightOfPair_re] at h2
      have hmax : max ((z.1 : ℝ) / (2 : ℝ) ^ B) (wExact * (2 : ℂ) ^ ((j : ℤ) - (ℓ : ℤ))).re ≤ max 0 R + 1 :=
        max_le hz_re_le hwe_re_le
      have hexp1 : Real.exp ((z.1 : ℝ) / (2 : ℝ) ^ B) ≤ Real.exp (max 0 R + 1) :=
        Real.exp_le_exp.mpr hz_re_le
      have hexp2 : Real.exp (max ((z.1 : ℝ) / (2 : ℝ) ^ B) (wExact * (2 : ℂ) ^ ((j : ℤ) - (ℓ : ℤ))).re) ≤
          Real.exp (max 0 R + 1) := Real.exp_le_exp.mpr hmax
      have hlip : ‖Complex.exp (roundedWeightOfPair B z) -
          Complex.exp (wExact * (2 : ℂ) ^ ((j : ℤ) - (ℓ : ℤ)))‖ ≤
          Real.exp (max 0 R + 1) * ((E + 2) / (2 : ℝ) ^ B) :=
        le_trans h2 (mul_le_mul hexp2 hz_err (norm_nonneg _) (by positivity))
      have htri := norm_sub_le_norm_sub_add_norm_sub (roundedWeightOfPair B (cExpFixed B z))
        (Complex.exp (roundedWeightOfPair B z)) (Complex.exp (wExact * (2 : ℂ) ^ ((j : ℤ) - (ℓ : ℤ))))
      have hcomb : (2 * Real.exp ((z.1 : ℝ) / (2 : ℝ) ^ B) + 5) / (2 : ℝ) ^ B +
          Real.exp (max 0 R + 1) * ((E + 2) / (2 : ℝ) ^ B) ≤
          (Real.exp (max 0 R + 1) * (E + 4) + 5) / (2 : ℝ) ^ B := by
        have hstep : (2 * Real.exp ((z.1 : ℝ) / (2 : ℝ) ^ B) + 5) + Real.exp (max 0 R + 1) * (E + 2) ≤
            Real.exp (max 0 R + 1) * (E + 4) + 5 := by linarith
        have hrw : (2 * Real.exp ((z.1 : ℝ) / (2 : ℝ) ^ B) + 5) / (2 : ℝ) ^ B +
            Real.exp (max 0 R + 1) * ((E + 2) / (2 : ℝ) ^ B) =
            ((2 * Real.exp ((z.1 : ℝ) / (2 : ℝ) ^ B) + 5) + Real.exp (max 0 R + 1) * (E + 2)) / (2 : ℝ) ^ B := by ring
        rw [hrw]; exact div_le_div_of_nonneg_right hstep (le_of_lt h2Bpos)
      have hpow_rhs : (2 : ℝ) ^ (g - 3) / (2 : ℝ) ^ B = (2 : ℝ) ^ (-((P₀ + 3 : ℕ) : ℤ)) := by
        rw [zpow_neg, zpow_natCast, show B = (P₀ + 3) + (g - 3) by omega, pow_add]
        field_simp [ne_of_gt (by positivity : (0 : ℝ) < (2 : ℝ) ^ (g - 3)),
          ne_of_gt (by positivity : (0 : ℝ) < (2 : ℝ) ^ (P₀ + 3))]
      calc ‖roundedWeightOfPair B (cExpFixed B z) - Complex.exp (wExact * (2 : ℂ) ^ ((j : ℤ) - (ℓ : ℤ)))‖
          ≤ (Real.exp (max 0 R + 1) * (E + 4) + 5) / (2 : ℝ) ^ B := by linarith
        _ ≤ (2 : ℝ) ^ (g - 3) / (2 : ℝ) ^ B := div_le_div_of_nonneg_right hbudget (le_of_lt h2Bpos)
        _ = (2 : ℝ) ^ (-((P₀ + 3 : ℕ) : ℤ)) := hpow_rhs
    have h58 := roundWeight_five_eighths P₀ g (cExpFixed B z)
      (Complex.exp (wExact * (2 : ℂ) ^ ((j : ℤ) - (ℓ : ℤ)))) hexp_err
    dsimp only [uv, target, bitExpWeightAt]
    simp only [hact, hactb, ↓reduceIte]
    by_cases hneg : negIdxOpt = j + 1
    · set b := Complex.exp (wExact * (2 : ℂ) ^ ((j : ℤ) - (ℓ : ℤ)))
      simp only [hneg, decide_true, ↓reduceIte, cNegFixed, Int.cast_neg, Complex.neg_re, Complex.neg_im]
      constructor
      · rw [show -((roundWeight g (cExpFixed (P₀ + g) z)).1 : ℝ) - (2 : ℝ) ^ P₀ * -b.re =
          -(((roundWeight g (cExpFixed (P₀ + g) z)).1 : ℝ) - (2 : ℝ) ^ P₀ * b.re) by ring, abs_neg]
        exact h58.1
      · rw [show -((roundWeight g (cExpFixed (P₀ + g) z)).2 : ℝ) - (2 : ℝ) ^ P₀ * -b.im =
          -(((roundWeight g (cExpFixed (P₀ + g) z)).2 : ℝ) - (2 : ℝ) ^ P₀ * b.im) by ring, abs_neg]
        exact h58.2.1
    · simp only [hneg, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨h58.1, h58.2.1⟩
  · have hactb : (if strictLt then decide (j < ℓ) else decide (j ≤ ℓ)) = false := by
      cases h : (if strictLt then decide (j < ℓ) else decide (j ≤ ℓ))
      · rfl
      · exact absurd (hcond_eq.mp h) hact
    dsimp only [uv, target, bitExpWeightAt]
    simp only [hact, hactb, Bool.false_eq_true, ↓reduceIte, Complex.one_re, Complex.one_im,
      mul_one, mul_zero, Nat.cast_pow, Nat.cast_ofNat, Int.cast_zero,
      sub_self, abs_zero]
    norm_num

/-- Padded version of `bitExpWeightAt`. -/
def bitExpWeightAtPad (cfg : BitExpCfg) (j : ℕ) (pad : List Bool) : IntPair :=
  let ℓ := cfg.1.1; let P₀ := cfg.1.2.1; let g := cfg.1.2.2
  let w := cfg.2.1; let strictLt := cfg.2.2.1; let negIdxOpt := cfg.2.2.2
  if (if strictLt then decide (j < ℓ) else decide (j ≤ ℓ)) then
    let s := ℓ - j
    let z : IntPair := (Int.fdiv w.1 ((2 ^ s : ℕ) : ℤ), Int.fdiv w.2 ((2 ^ s : ℕ) : ℤ))
    let e := roundWeightPad g (cExpFixedPad (P₀ + g) z pad) pad
    if decide (negIdxOpt = j + 1) then cNegFixed e else e
  else
    (((if decide (P₀ ≤ pad.length) then 2 ^ P₀ else 0 : ℕ) : ℤ), 0)

lemma bitExpWeightAtPad_eq {cfg : BitExpCfg} {j : ℕ} {pad : List Bool}
    (hpad : cfg.1.2.1 + cfg.1.2.2 + (expM cfg.2.1.1 (cfg.1.2.1 + cfg.1.2.2) + 1) ≤ pad.length) :
    bitExpWeightAtPad cfg j pad = bitExpWeightAt cfg j := by
  have hExpLe : expM (Int.fdiv cfg.2.1.1 ((2 ^ (cfg.1.1 - j) : ℕ) : ℤ)) (cfg.1.2.1 + cfg.1.2.2) ≤
      expM cfg.2.1.1 (cfg.1.2.1 + cfg.1.2.2) + 1 := by
    unfold expM
    have hdiv_le : (Int.fdiv cfg.2.1.1 ((2 ^ (cfg.1.1 - j) : ℕ) : ℤ)).natAbs ≤ cfg.2.1.1.natAbs + 1 := by
      have h1 := abs_intFdiv_sub_div_le_one cfg.2.1.1 (by positivity : 0 < 2 ^ (cfg.1.1 - j))
      have hle1 : |(cfg.2.1.1 : ℝ) / ((2 ^ (cfg.1.1 - j) : ℕ) : ℝ)| ≤ |(cfg.2.1.1 : ℝ)| := by
        rw [abs_div, abs_of_pos (show (0 : ℝ) < ((2 ^ (cfg.1.1 - j) : ℕ) : ℝ) by positivity)]
        exact div_le_self (abs_nonneg _) (by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ (cfg.1.1 - j)))
      have htri := abs_sub_abs_le_abs_sub ((Int.fdiv cfg.2.1.1 ((2 ^ (cfg.1.1 - j) : ℕ) : ℤ) : ℤ) : ℝ)
        ((cfg.2.1.1 : ℝ) / ((2 ^ (cfg.1.1 - j) : ℕ) : ℝ))
      have hR : ((Int.fdiv cfg.2.1.1 ((2 ^ (cfg.1.1 - j) : ℕ) : ℤ)).natAbs : ℝ) ≤ (cfg.2.1.1.natAbs : ℝ) + 1 := by
        have hc1 : ((Int.fdiv cfg.2.1.1 ((2 ^ (cfg.1.1 - j) : ℕ) : ℤ)).natAbs : ℝ) =
            |((Int.fdiv cfg.2.1.1 ((2 ^ (cfg.1.1 - j) : ℕ) : ℤ) : ℤ) : ℝ)| := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
        have hc2 : (cfg.2.1.1.natAbs : ℝ) = |(cfg.2.1.1 : ℝ)| := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
        linarith
      exact_mod_cast hR
    set d := 2 ^ (cfg.1.2.1 + cfg.1.2.2)
    have hd : 0 < d := by positivity
    have hlt_mul : cfg.2.1.1.natAbs < (cfg.2.1.1.natAbs / d + 1) * d := by
      have := Nat.lt_div_mul_add (a := cfg.2.1.1.natAbs) hd
      rw [add_mul, one_mul]; omega
    have hdiv2 : (Int.fdiv cfg.2.1.1 ((2 ^ (cfg.1.1 - j) : ℕ) : ℤ)).natAbs / d ≤
        cfg.2.1.1.natAbs / d + 1 :=
      Nat.div_le_of_le_mul (by rw [mul_comm]; omega)
    omega
  unfold bitExpWeightAtPad bitExpWeightAt
  dsimp only
  by_cases hact : (if cfg.2.2.1 then decide (j < cfg.1.1) else decide (j ≤ cfg.1.1)) = true
  · simp only [hact, ↓reduceIte]
    rw [cExpFixedPad_eq (by dsimp only; omega), roundWeightPad_eq (by omega)]
  · simp only [hact, Bool.false_eq_true, ↓reduceIte]
    have hP0 : cfg.1.2.1 ≤ pad.length := by omega
    simp [hP0]

private noncomputable def ptmBitExpWeightAtPadRaw :
    PTM2 (pairBitEnc (pairBitEnc bitExpCfgEnc natEnc) boolListBitEnc) intPairEnc
      (fun p => bitExpWeightAtPad p.1.1 p.1.2 p.2) :=
  let pe := pairBitEnc (pairBitEnc bitExpCfgEnc natEnc) boolListBitEnc
  let mIn := PTM2.fst (pairBitEnc bitExpCfgEnc natEnc) boolListBitEnc
  let mPad := PTM2.snd (pairBitEnc bitExpCfgEnc natEnc) boolListBitEnc
  let mCfg := mIn.comp (PTM2.fst bitExpCfgEnc natEnc)
  let mJ := mIn.comp (PTM2.snd bitExpCfgEnc natEnc)
  let mC1 := mCfg.comp (PTM2.fst nat3Enc (pairBitEnc intPairEnc (pairBitEnc boolBitEnc natEnc)))
  let mC2 := mCfg.comp (PTM2.snd nat3Enc (pairBitEnc intPairEnc (pairBitEnc boolBitEnc natEnc)))
  let mL := mC1.comp (PTM2.fst natEnc nat2Enc)
  let mP0 := (mC1.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.fst natEnc natEnc)
  let mG := (mC1.comp (PTM2.snd natEnc nat2Enc)).comp (PTM2.snd natEnc natEnc)
  let mW := mC2.comp (PTM2.fst intPairEnc (pairBitEnc boolBitEnc natEnc))
  let mW1 := mW.comp (PTM2.fst intBitEnc intBitEnc)
  let mW2 := mW.comp (PTM2.snd intBitEnc intBitEnc)
  let mStrict := (mC2.comp (PTM2.snd intPairEnc (pairBitEnc boolBitEnc natEnc))).comp (PTM2.fst boolBitEnc natEnc)
  let mNeg := (mC2.comp (PTM2.snd intPairEnc (pairBitEnc boolBitEnc natEnc))).comp (PTM2.snd boolBitEnc natEnc)
  let mAct := mStrict.cond ((mJ.pair mL).comp PTM2.natLt) ((mJ.pair mL).comp PTM2.natLe)
  let mS := (mL.pair mJ).comp PTM2.natSub
  let mZ := ((mW1.pair mS).comp PTM2.intShiftR).pair ((mW2.pair mS).comp PTM2.intShiftR)
  let mB := (mP0.pair mG).comp PTM2.natAdd
  let mExp := ((mB.pair mZ).pair mPad).comp ptmCExpFixedPad
  let mE := ((mG.pair mExp).pair mPad).comp ptmRoundWeightPad
  let mActVal := ((mNeg.pair (mJ.comp (PTM2.addConst 1))).comp PTM2.natEq).cond (mE.comp ptmCNegFixed) mE
  let mOne := (((mP0.pair mPad).comp ptmTwoPowPad).comp PTM2.natToInt).pair (PTM2.const pe intBitEnc 0)
  (mAct.cond mActVal mOne).weaken (fun _ => rfl)

noncomputable def tmBitExpWeightAtPad := ptmBitExpWeightAtPadRaw.spec
lemma polyTM2_bitExpWeightAtPad : PolyTM2 tmBitExpWeightAtPad := ptmBitExpWeightAtPadRaw.poly
attribute [irreducible] tmBitExpWeightAtPad
noncomputable def ptmBitExpWeightAtPad :
    PTM2 (pairBitEnc (pairBitEnc bitExpCfgEnc natEnc) boolListBitEnc) intPairEnc
      (fun p => bitExpWeightAtPad p.1.1 p.1.2 p.2) :=
  ⟨tmBitExpWeightAtPad, polyTM2_bitExpWeightAtPad⟩

/-- Padded bitwise weight list: agrees with `bitExpWeightsList cfg M` whenever `M ≤ pad.length`
and `P₀ + g + (expM w.1 (P₀ + g) + 1) ≤ pad.length`. -/
def bitExpWeightsListPad (cfg : BitExpCfg) (M : ℕ) (pad : List Bool) : List IntPair :=
  if decide (M ≤ pad.length) then (List.range M).map (fun j => bitExpWeightAtPad cfg j pad) else []

lemma bitExpWeightsListPad_eq {cfg : BitExpCfg} {M : ℕ} {pad : List Bool}
    (hM : M ≤ pad.length)
    (hpad : cfg.1.2.1 + cfg.1.2.2 + (expM cfg.2.1.1 (cfg.1.2.1 + cfg.1.2.2) + 1) ≤ pad.length) :
    bitExpWeightsListPad cfg M pad = bitExpWeightsList cfg M := by
  unfold bitExpWeightsListPad bitExpWeightsList
  simp only [hM, decide_true, ↓reduceIte]
  exact List.map_congr_left fun j _ => bitExpWeightAtPad_eq hpad

private abbrev BitExpLoopSt := (BitExpCfg × List Bool) × (ℕ × List IntPair)
private abbrev bitExpLoopStEnc : BitExpLoopSt → List Bool :=
  pairBitEnc (pairBitEnc bitExpCfgEnc boolListBitEnc) (pairBitEnc natEnc intPairListEnc)

private def bitExpLoopStep (s : BitExpLoopSt) : BitExpLoopSt ⊕ List IntPair :=
  let cfg := s.1.1; let pad := s.1.2; let rem := s.2.1; let acc := s.2.2
  if decide (rem = 0) || decide (pad.length < rem) then
    Sum.inr acc
  else
    let j := rem - 1
    Sum.inl ((cfg, pad), (j, bitExpWeightAtPad cfg j pad :: acc))

private def bitExpLoopFinal (s : BitExpLoopSt) : List IntPair :=
  if decide (s.2.1 ≤ s.1.2.length) then
    (List.range s.2.1).map (fun j => bitExpWeightAtPad s.1.1 j s.1.2) ++ s.2.2
  else s.2.2

private noncomputable def ptmBitExpLoopStep :
    PTM2 bitExpLoopStEnc (sumBitEnc bitExpLoopStEnc intPairListEnc) bitExpLoopStep :=
  let mSt1 := PTM2.fst (pairBitEnc bitExpCfgEnc boolListBitEnc) (pairBitEnc natEnc intPairListEnc)
  let mSt2 := PTM2.snd (pairBitEnc bitExpCfgEnc boolListBitEnc) (pairBitEnc natEnc intPairListEnc)
  let mCfg := mSt1.comp (PTM2.fst bitExpCfgEnc boolListBitEnc)
  let mPad := mSt1.comp (PTM2.snd bitExpCfgEnc boolListBitEnc)
  let mRem := mSt2.comp (PTM2.fst natEnc intPairListEnc)
  let mAcc := mSt2.comp (PTM2.snd natEnc intPairListEnc)
  let mPadLen := mPad.comp (PTM2.listLength boolBitEnc false)
  let mDone := ((mRem.comp PTM2.isZero).pair ((mPadLen.pair mRem).comp PTM2.natLt)).comp PTM2.boolOr
  let mJ := mRem.comp (PTM2.subConst 1)
  let mElem := ((mCfg.pair mJ).pair mPad).comp ptmBitExpWeightAtPad
  let mNext := (mSt1.pair (mJ.pair ((mElem.pair mAcc).comp (PTM2.listCons intPairEnc)))).comp
    (PTM2.inl bitExpLoopStEnc intPairListEnc)
  let mOut := mAcc.comp (PTM2.inr bitExpLoopStEnc intPairListEnc)
  (mDone.cond mOut mNext).weaken (fun _ => rfl)

private lemma intPairListEnc_append_len (xs ys : List IntPair) :
    (intPairListEnc (xs ++ ys)).length = (intPairListEnc xs).length + (intPairListEnc ys).length := by
  induction xs with
  | nil => simp [intPairListEnc, listBitEnc_nil_len]
  | cons a t ih =>
    simp only [List.cons_append, intPairListEnc, listBitEnc_cons_len] at ih ⊢; omega

private lemma intPairListEnc_map_len_le {α : Type} (l : List α) (f : α → IntPair) (M : ℕ)
    (hf : ∀ x ∈ l, (intPairEnc (f x)).length ≤ M) :
    (intPairListEnc (l.map f)).length ≤ l.length * (2 * M + 2) := by
  induction l with
  | nil => simp [intPairListEnc, listBitEnc_nil_len]
  | cons a t ih =>
    simp only [List.map_cons, intPairListEnc, listBitEnc_cons_len, List.length_cons]
    have ha := hf a (by simp)
    have ht := ih (fun x hx => hf x (by simp [hx]))
    dsimp only [intPairListEnc] at ht
    have hmul : (t.length + 1) * (2 * M + 2) = t.length * (2 * M + 2) + (2 * M + 2) := by ring
    omega

private noncomputable def ptmBitExpLoop : PTM2 bitExpLoopStEnc intPairListEnc bitExpLoopFinal :=
  PTM2.loop bitExpLoopFinal ptmBitExpLoopStep
    (fun a x =>
      x.1 = a.1 ∧
      (if a.2.1 ≤ a.1.2.length then
        x.2.1 ≤ a.2.1 ∧
        (List.range x.2.1).map (fun j => bitExpWeightAtPad a.1.1 j a.1.2) ++ x.2.2 =
          (List.range a.2.1).map (fun j => bitExpWeightAtPad a.1.1 j a.1.2) ++ a.2.2 ∧
        (x.2.2 = (List.range' x.2.1 (a.2.1 - x.2.1)).map (fun j => bitExpWeightAtPad a.1.1 j a.1.2) ++ a.2.2)
       else x = a))
    (fun a x => if a.2.1 ≤ a.1.2.length then x.2.1 else 0)
    (fun a => by
      refine ⟨rfl, ?_⟩
      split_ifs with h
      · refine ⟨le_rfl, rfl, ?_⟩; simp
      · rfl)
    (fun a x hI => by
      rcases hI with ⟨hx1, hbody⟩
      unfold bitExpLoopStep
      dsimp only
      by_cases ha : a.2.1 ≤ a.1.2.length
      · simp only [ha, ↓reduceIte] at hbody
        rcases hbody with ⟨hxle, hinv, hacc⟩
        have hxpad : x.2.1 ≤ x.1.2.length := by rw [hx1]; omega
        have hnotlt : decide (x.1.2.length < x.2.1) = false := by simp; omega
        by_cases hz : x.2.1 = 0
        · simp only [hz, decide_true, Bool.true_or, ↓reduceIte]
          unfold bitExpLoopFinal; simp only [ha, decide_true, ↓reduceIte]
          rw [hz] at hinv; simpa using hinv
        · have hnotz : decide (x.2.1 = 0) = false := by simp [hz]
          simp only [hnotz, hnotlt, Bool.false_or]
          refine ⟨⟨hx1, ?_⟩, ?_⟩
          · simp only [ha, ↓reduceIte]
            refine ⟨by omega, ?_, ?_⟩
            · have hr : List.range x.2.1 = List.range (x.2.1 - 1) ++ [x.2.1 - 1] := by
                have hpos : x.2.1 = (x.2.1 - 1) + 1 := by omega
                conv_lhs => rw [hpos, List.range_succ]
              rw [hx1]
              rw [hr, List.map_append, List.map_singleton, List.append_assoc, List.singleton_append] at hinv
              exact hinv
            · have hr' : List.range' (x.2.1 - 1) (a.2.1 - (x.2.1 - 1)) =
                  (x.2.1 - 1) :: List.range' x.2.1 (a.2.1 - x.2.1) := by
                have h1 : a.2.1 - (x.2.1 - 1) = (a.2.1 - x.2.1) + 1 := by omega
                have h2 : (x.2.1 - 1) + 1 = x.2.1 := by omega
                rw [h1, List.range'_succ, h2]
              rw [hr', List.map_cons, List.cons_append, ← hacc, hx1]
          · simp only [ha, ↓reduceIte]; omega
      · simp only [ha, ↓reduceIte] at hbody; subst hbody
        have hlt : decide (x.1.2.length < x.2.1) = true := by simp; omega
        simp only [hlt, Bool.or_true, ↓reduceIte]
        unfold bitExpLoopFinal; simp [ha])
    (⟨2, 1, fun a => by
      rw [pow_one]
      split_ifs with h
      · have hpad : a.1.2.length ≤ (bitExpLoopStEnc a).length := by
          unfold bitExpLoopStEnc
          rw [pairBitEnc_length, pairBitEnc_length, boolListBitEnc_len_quad]; omega
        omega
      · omega⟩)
    (by
      rcases polyTM2_bitExpWeightAtPad with ⟨Ce, de, hCe⟩
      refine ⟨100 * (Ce + 4) * 8 ^ de + 100, de + 3, fun a x hI => ?_⟩
      set L := (bitExpLoopStEnc a).length + 1
      have hL1 : 1 ≤ L := by omega
      have hLpow : ∀ k ≤ de + 3, L ^ k ≤ L ^ (de + 3) := fun k hk => Nat.pow_le_pow_right hL1 hk
      rcases hI with ⟨hx1, hbody⟩
      by_cases ha : a.2.1 ≤ a.1.2.length
      · simp only [ha, ↓reduceIte] at hbody
        rcases hbody with ⟨hxle, _, hacc⟩
        have hEncA1 : (bitExpLoopStEnc a).length = 2 * (pairBitEnc bitExpCfgEnc boolListBitEnc a.1).length + 2 +
            (pairBitEnc natEnc intPairListEnc a.2).length := pairBitEnc_length _ _ _
        have hEncA2 : (pairBitEnc bitExpCfgEnc boolListBitEnc a.1).length =
            2 * (bitExpCfgEnc a.1.1).length + 2 + (boolListBitEnc a.1.2).length := pairBitEnc_length _ _ _
        have hEncA3 : (pairBitEnc natEnc intPairListEnc a.2).length =
            2 * (natEnc a.2.1).length + 2 + (intPairListEnc a.2.2).length := pairBitEnc_length _ _ _
        have hpadL : a.1.2.length ≤ L := by
          have := boolListBitEnc_len_quad a.1.2; omega
        have helem : ∀ j ∈ List.range' x.2.1 (a.2.1 - x.2.1),
            (intPairEnc (bitExpWeightAtPad a.1.1 j a.1.2)).length ≤ Ce * (8 * L) ^ de := by
          intro j hj
          have hjlt : j < a.2.1 := by
            simp only [List.mem_range'] at hj; omega
          have hjlen : (natEnc j).length ≤ L := le_trans (natEnc_length_le_self j) (by omega)
          have hargL : (pairBitEnc (pairBitEnc bitExpCfgEnc natEnc) boolListBitEnc ((a.1.1, j), a.1.2)).length + 1 ≤
              8 * L := by
            rw [pairBitEnc_length, pairBitEnc_length]; dsimp only; omega
          have hsp := (hCe ((a.1.1, j), a.1.2)).2
          have hout := tm2Spec_output_length_le_spaceOf tmBitExpWeightAtPad ((a.1.1, j), a.1.2)
          have hpow := Nat.pow_le_pow_left hargL de
          exact le_trans hout (le_trans hsp (Nat.mul_le_mul_left Ce hpow))
        have hmapL := intPairListEnc_map_len_le (List.range' x.2.1 (a.2.1 - x.2.1))
          (fun j => bitExpWeightAtPad a.1.1 j a.1.2) (Ce * (8 * L) ^ de) helem
        rw [List.length_range'] at hmapL
        have haccL : (intPairListEnc x.2.2).length ≤ L * (2 * (Ce * (8 * L) ^ de) + 2) + L := by
          rw [hacc, intPairListEnc_append_len]
          have hle1 : (a.2.1 - x.2.1) * (2 * (Ce * (8 * L) ^ de) + 2) ≤ L * (2 * (Ce * (8 * L) ^ de) + 2) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        have hx21L : (natEnc x.2.1).length ≤ L := le_trans (natEnc_length_le_self _) (by omega)
        have htot : (bitExpLoopStEnc x).length + 1 ≤ 4 * L + 2 * (intPairListEnc x.2.2).length + 10 := by
          have hEncX1 : (bitExpLoopStEnc x).length = 2 * (pairBitEnc bitExpCfgEnc boolListBitEnc x.1).length + 2 +
              (pairBitEnc natEnc intPairListEnc x.2).length := pairBitEnc_length _ _ _
          have hEncX3 : (pairBitEnc natEnc intPairListEnc x.2).length =
              2 * (natEnc x.2.1).length + 2 + (intPairListEnc x.2.2).length := pairBitEnc_length _ _ _
          rw [hx1] at hEncX1; omega
        have h8L : (8 * L) ^ de = 8 ^ de * L ^ de := Nat.mul_pow 8 L de
        have hL_de1 : L * L ^ de ≤ L ^ (de + 3) := by
          rw [← pow_succ']; exact hLpow (de + 1) (by omega)
        have hL1p : L ≤ L ^ (de + 3) := by simpa only [pow_one] using hLpow 1 (by omega)
        have hL1c : 1 ≤ L ^ (de + 3) := one_le_pow₀ hL1
        have hmul_bd : L * (Ce * (8 * L) ^ de) ≤ Ce * 8 ^ de * L ^ (de + 3) := by
          rw [h8L]
          calc L * (Ce * (8 ^ de * L ^ de)) = (Ce * 8 ^ de) * (L * L ^ de) := by ring
            _ ≤ (Ce * 8 ^ de) * L ^ (de + 3) := Nat.mul_le_mul_left _ hL_de1
        have hL2 : L * 2 ≤ 2 * L ^ (de + 3) := by omega
        have hKeq : (100 * (Ce + 4) * 8 ^ de + 100) * L ^ (de + 3) =
            100 * (Ce * 8 ^ de * L ^ (de + 3)) + 400 * (8 ^ de * L ^ (de + 3)) + 100 * L ^ (de + 3) := by ring
        have h1_8 : 1 ≤ 8 ^ de := one_le_pow₀ (by decide)
        have h8ge : L ^ (de + 3) ≤ 8 ^ de * L ^ (de + 3) := Nat.le_mul_of_pos_left _ h1_8
        have haccL' : (intPairListEnc x.2.2).length ≤ 2 * (Ce * 8 ^ de * L ^ (de + 3)) + 3 * L ^ (de + 3) := by
          have : L * (2 * (Ce * (8 * L) ^ de) + 2) = 2 * (L * (Ce * (8 * L) ^ de)) + L * 2 := by ring
          omega
        omega
      · simp only [ha, ↓reduceIte] at hbody; subst hbody
        have hL1p : L ≤ L ^ (de + 3) := by simpa only [pow_one] using hLpow 1 (by omega)
        have h1_8 : 1 ≤ 8 ^ de := one_le_pow₀ (by decide)
        have hKge : 1 ≤ 100 * (Ce + 4) * 8 ^ de + 100 := by omega
        have := Nat.mul_le_mul hKge hL1p; omega)

private noncomputable def ptmBitExpWeightsListPadRaw :
    PTM2 (pairBitEnc (pairBitEnc bitExpCfgEnc natEnc) boolListBitEnc) intPairListEnc
      (fun p => bitExpWeightsListPad p.1.1 p.1.2 p.2) :=
  let pe := pairBitEnc (pairBitEnc bitExpCfgEnc natEnc) boolListBitEnc
  let mIn := PTM2.fst (pairBitEnc bitExpCfgEnc natEnc) boolListBitEnc
  let mPad := PTM2.snd (pairBitEnc bitExpCfgEnc natEnc) boolListBitEnc
  let mCfg := mIn.comp (PTM2.fst bitExpCfgEnc natEnc)
  let mM := mIn.comp (PTM2.snd bitExpCfgEnc natEnc)
  let mInit := (mCfg.pair mPad).pair (mM.pair (PTM2.listNil pe intPairEnc))
  (mInit.comp ptmBitExpLoop).weaken (fun p => by
    unfold bitExpLoopFinal bitExpWeightsListPad; dsimp only; simp)

noncomputable def tmBitExpWeightsListPad := ptmBitExpWeightsListPadRaw.spec
lemma polyTM2_bitExpWeightsListPad : PolyTM2 tmBitExpWeightsListPad := ptmBitExpWeightsListPadRaw.poly
attribute [irreducible] tmBitExpWeightsListPad
noncomputable def ptmBitExpWeightsListPad :
    PTM2 (pairBitEnc (pairBitEnc bitExpCfgEnc natEnc) boolListBitEnc) intPairListEnc
      (fun p => bitExpWeightsListPad p.1.1 p.1.2 p.2) :=
  ⟨tmBitExpWeightsListPad, polyTM2_bitExpWeightsListPad⟩

end PrimeDirichletTM2.TM2.BTNEngine
