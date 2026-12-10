import PrimeDirichletTM2.BTNEngine.QuadWeightsCore

/-!
# Complex Fixed-Point Arithmetic & Canonical Quadrature Index Bijections

Second half of the shared foundation for `QuadPhaseEvalTM2`, `QuadLogEvalTM2`, and
`QuadratureMachine`:
1. **Complex fixed-point arithmetic (`IntPair = ℤ × ℤ` at scale `2^B`)**: `cMulFixed`,
   `cScaleFixed`, `cNegFixed`, `cExpFixed`, `cInvFixed`, `roundWeight`, with certified error
   bounds (including the exact `5/8` coordinate rounding bound matching `matrixChain_driver_tm2`)
   and `[irreducible]` `PTM2` realizations.
2. **Canonical quadrature index bijections & `PolyTM2` flat-index decoders**:
   `PhaseTupleRaw`, `LogTupleRaw`, `QuadTupleRaw`, `phaseTupleEquivIdx`, `logTupleEquivIdx`,
   `quadTupleEquivIdx`, `tmPhaseTupleCard`, `tmLogTupleCard`, `tmQuadTupleCard`,
   `tmPhaseTupleRawOfIdx`, `tmLogTupleRawOfIdx`, `tmQuadTupleRawOfIdx`.
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines
open PrimeDirichletTM2.TM2.ArithSubroutines
open PrimeDirichletTM2.TM2.ArithSubroutines.Transcendentals
open PrimeDirichletTM2.QuadratureMath

namespace PrimeDirichletTM2.TM2.BTNEngine

set_option Elab.async false

/-! ## Section 1: Complex Fixed-Point Arithmetic (`IntPair` at Scale `2^B`) & `5/8` Rounding -/

lemma roundedWeightOfPair_re (B : ℕ) (uv : IntPair) :
    (roundedWeightOfPair B uv).re = (uv.1 : ℝ) / (2 : ℝ) ^ B := by
  unfold roundedWeightOfPair
  rw [show ((2 : ℝ) ^ B : ℂ) = (((2 : ℝ) ^ B : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_re]
  simp

lemma roundedWeightOfPair_im (B : ℕ) (uv : IntPair) :
    (roundedWeightOfPair B uv).im = (uv.2 : ℝ) / (2 : ℝ) ^ B := by
  unfold roundedWeightOfPair
  rw [show ((2 : ℝ) ^ B : ℂ) = (((2 : ℝ) ^ B : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_im]
  simp

lemma norm_roundedWeightOfPair_sub_le (B : ℕ) (uv : IntPair) (w : ℂ)
    (hre : |(uv.1 : ℝ) - (2 : ℝ) ^ B * w.re| ≤ 5 / 8)
    (him : |(uv.2 : ℝ) - (2 : ℝ) ^ B * w.im| ≤ 5 / 8) :
    ‖roundedWeightOfPair B uv - w‖ ≤ (2 : ℝ) ^ (-(B : ℤ)) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have hre_err : (roundedWeightOfPair B uv - w).re = ((uv.1 : ℝ) - (2 : ℝ) ^ B * w.re) / (2 : ℝ) ^ B := by
    rw [Complex.sub_re, roundedWeightOfPair_re]; field_simp
  have him_err : (roundedWeightOfPair B uv - w).im = ((uv.2 : ℝ) - (2 : ℝ) ^ B * w.im) / (2 : ℝ) ^ B := by
    rw [Complex.sub_im, roundedWeightOfPair_im]; field_simp
  have hns : ‖roundedWeightOfPair B uv - w‖ ^ 2 =
      (roundedWeightOfPair B uv - w).re ^ 2 + (roundedWeightOfPair B uv - w).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hsq : ‖roundedWeightOfPair B uv - w‖ ^ 2 ≤ ((2 : ℝ) ^ (-(B : ℤ))) ^ 2 := by
    rw [hns, hre_err, him_err, div_pow, div_pow, ← add_div, zpow_neg, zpow_natCast, inv_pow, div_eq_mul_inv]
    have hu2 : ((uv.1 : ℝ) - (2 : ℝ) ^ B * w.re) ^ 2 ≤ (5 / 8) ^ 2 := by nlinarith [abs_le.mp hre]
    have hv2 : ((uv.2 : ℝ) - (2 : ℝ) ^ B * w.im) ^ 2 ≤ (5 / 8) ^ 2 := by nlinarith [abs_le.mp him]
    have hinv_nn : (0 : ℝ) ≤ (((2 : ℝ) ^ B) ^ 2)⁻¹ := by positivity
    nlinarith
  have hrhs : (0 : ℝ) ≤ (2 : ℝ) ^ (-(B : ℤ)) := by positivity
  nlinarith [norm_nonneg (roundedWeightOfPair B uv - w)]

/-- Fixed-point complex multiplication at scale `2^B`. -/
def cMulFixed (B : ℕ) (a b : IntPair) : IntPair :=
  (Int.fdiv (a.1 * b.1 - a.2 * b.2) ((2 ^ B : ℕ) : ℤ),
   Int.fdiv (a.1 * b.2 + a.2 * b.1) ((2 ^ B : ℕ) : ℤ))

/-- Fixed-point real-times-complex scaling at scale `2^B`. -/
def cScaleFixed (B : ℕ) (r : ℤ) (a : IntPair) : IntPair :=
  (Int.fdiv (r * a.1) ((2 ^ B : ℕ) : ℤ), Int.fdiv (r * a.2) ((2 ^ B : ℕ) : ℤ))

/-- Fixed-point complex negation. -/
def cNegFixed (a : IntPair) : IntPair := (-a.1, -a.2)

/-- Fixed-point complex exponential `exp((z.1 + i z.2) / 2^B)` at scale `2^B`. -/
def cExpFixed (B : ℕ) (z : IntPair) : IntPair :=
  cScaleFixed B (expFixed z.1 B) (sinCosFixed z.2 B)

/-- Fixed-point complex reciprocal `((z.1 + i z.2) / 2^B)⁻¹` at scale `2^B`. -/
def cInvFixed (B : ℕ) (z : IntPair) : IntPair :=
  let d := z.1 * z.1 + z.2 * z.2
  if d = 0 then (0, 0)
  else
    let s : ℤ := ((2 ^ (2 * B) : ℕ) : ℤ)
    (Int.fdiv (z.1 * s) d, Int.fdiv (-z.2 * s) d)

/-- Round a complex fixed-point value down by `g` bits via deterministic half-upward rounding. -/
def roundWeight (g : ℕ) (uv : IntPair) : IntPair :=
  (roundHalfUp uv.1 g, roundHalfUp uv.2 g)

lemma cMulFixed_err (B : ℕ) (a b : IntPair) :
    ‖roundedWeightOfPair B (cMulFixed B a b) - roundedWeightOfPair B a * roundedWeightOfPair B b‖ ≤
      2 / (2 : ℝ) ^ B := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have h2nat : 0 < 2 ^ B := by positivity
  have hre : |(roundedWeightOfPair B (cMulFixed B a b) - roundedWeightOfPair B a * roundedWeightOfPair B b).re| ≤
      1 / (2 : ℝ) ^ B := by
    rw [Complex.sub_re, roundedWeightOfPair_re, Complex.mul_re, roundedWeightOfPair_re, roundedWeightOfPair_im,
      roundedWeightOfPair_re, roundedWeightOfPair_im]
    have h1 := abs_intFdiv_sub_div_le_one (a.1 * b.1 - a.2 * b.2) h2nat
    have heq : ((Int.fdiv (a.1 * b.1 - a.2 * b.2) ((2 ^ B : ℕ) : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ B -
        ((a.1 : ℝ) / (2 : ℝ) ^ B * ((b.1 : ℝ) / (2 : ℝ) ^ B) - (a.2 : ℝ) / (2 : ℝ) ^ B * ((b.2 : ℝ) / (2 : ℝ) ^ B)) =
        (((Int.fdiv (a.1 * b.1 - a.2 * b.2) ((2 ^ B : ℕ) : ℤ) : ℤ) : ℝ) -
          (((a.1 * b.1 - a.2 * b.2 : ℤ) : ℝ) / ((2 ^ B : ℕ) : ℝ))) / (2 : ℝ) ^ B := by
      push_cast; field_simp [ne_of_gt h2pos]
    dsimp only [cMulFixed]; rw [heq, abs_div, abs_of_pos h2pos]
    exact div_le_div_of_nonneg_right h1 (le_of_lt h2pos)
  have him : |(roundedWeightOfPair B (cMulFixed B a b) - roundedWeightOfPair B a * roundedWeightOfPair B b).im| ≤
      1 / (2 : ℝ) ^ B := by
    rw [Complex.sub_im, roundedWeightOfPair_im, Complex.mul_im, roundedWeightOfPair_re, roundedWeightOfPair_im,
      roundedWeightOfPair_re, roundedWeightOfPair_im]
    have h1 := abs_intFdiv_sub_div_le_one (a.1 * b.2 + a.2 * b.1) h2nat
    have heq : ((Int.fdiv (a.1 * b.2 + a.2 * b.1) ((2 ^ B : ℕ) : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ B -
        ((a.1 : ℝ) / (2 : ℝ) ^ B * ((b.2 : ℝ) / (2 : ℝ) ^ B) + (a.2 : ℝ) / (2 : ℝ) ^ B * ((b.1 : ℝ) / (2 : ℝ) ^ B)) =
        (((Int.fdiv (a.1 * b.2 + a.2 * b.1) ((2 ^ B : ℕ) : ℤ) : ℤ) : ℝ) -
          (((a.1 * b.2 + a.2 * b.1 : ℤ) : ℝ) / ((2 ^ B : ℕ) : ℝ))) / (2 : ℝ) ^ B := by
      push_cast; field_simp [ne_of_gt h2pos]
    dsimp only [cMulFixed]; rw [heq, abs_div, abs_of_pos h2pos]
    exact div_le_div_of_nonneg_right h1 (le_of_lt h2pos)
  have hnorm := Complex.norm_le_abs_re_add_abs_im (roundedWeightOfPair B (cMulFixed B a b) -
    roundedWeightOfPair B a * roundedWeightOfPair B b)
  have h2sum : (1 : ℝ) / (2 : ℝ) ^ B + 1 / (2 : ℝ) ^ B = 2 / (2 : ℝ) ^ B := by ring
  linarith

lemma cScaleFixed_err (B : ℕ) (r : ℤ) (a : IntPair) :
    ‖roundedWeightOfPair B (cScaleFixed B r a) - (((r : ℝ) / (2 : ℝ) ^ B : ℝ) : ℂ) * roundedWeightOfPair B a‖ ≤
      2 / (2 : ℝ) ^ B := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have h2nat : 0 < 2 ^ B := by positivity
  have hre : |(roundedWeightOfPair B (cScaleFixed B r a) -
      (((r : ℝ) / (2 : ℝ) ^ B : ℝ) : ℂ) * roundedWeightOfPair B a).re| ≤ 1 / (2 : ℝ) ^ B := by
    rw [Complex.sub_re, roundedWeightOfPair_re, Complex.re_ofReal_mul, roundedWeightOfPair_re]
    have h1 := abs_intFdiv_sub_div_le_one (r * a.1) h2nat
    have heq : ((Int.fdiv (r * a.1) ((2 ^ B : ℕ) : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ B -
        (r : ℝ) / (2 : ℝ) ^ B * ((a.1 : ℝ) / (2 : ℝ) ^ B) =
        (((Int.fdiv (r * a.1) ((2 ^ B : ℕ) : ℤ) : ℤ) : ℝ) -
          (((r * a.1 : ℤ) : ℝ) / ((2 ^ B : ℕ) : ℝ))) / (2 : ℝ) ^ B := by
      push_cast; field_simp [ne_of_gt h2pos]
    dsimp only [cScaleFixed]; rw [heq, abs_div, abs_of_pos h2pos]
    exact div_le_div_of_nonneg_right h1 (le_of_lt h2pos)
  have him : |(roundedWeightOfPair B (cScaleFixed B r a) -
      (((r : ℝ) / (2 : ℝ) ^ B : ℝ) : ℂ) * roundedWeightOfPair B a).im| ≤ 1 / (2 : ℝ) ^ B := by
    rw [Complex.sub_im, roundedWeightOfPair_im, Complex.im_ofReal_mul, roundedWeightOfPair_im]
    have h1 := abs_intFdiv_sub_div_le_one (r * a.2) h2nat
    have heq : ((Int.fdiv (r * a.2) ((2 ^ B : ℕ) : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ B -
        (r : ℝ) / (2 : ℝ) ^ B * ((a.2 : ℝ) / (2 : ℝ) ^ B) =
        (((Int.fdiv (r * a.2) ((2 ^ B : ℕ) : ℤ) : ℤ) : ℝ) -
          (((r * a.2 : ℤ) : ℝ) / ((2 ^ B : ℕ) : ℝ))) / (2 : ℝ) ^ B := by
      push_cast; field_simp [ne_of_gt h2pos]
    dsimp only [cScaleFixed]; rw [heq, abs_div, abs_of_pos h2pos]
    exact div_le_div_of_nonneg_right h1 (le_of_lt h2pos)
  have hnorm := Complex.norm_le_abs_re_add_abs_im (roundedWeightOfPair B (cScaleFixed B r a) -
    (((r : ℝ) / (2 : ℝ) ^ B : ℝ) : ℂ) * roundedWeightOfPair B a)
  have h2sum : (1 : ℝ) / (2 : ℝ) ^ B + 1 / (2 : ℝ) ^ B = 2 / (2 : ℝ) ^ B := by ring
  linarith

lemma roundedWeightOfPair_cNeg (B : ℕ) (a : IntPair) :
    roundedWeightOfPair B (cNegFixed a) = -roundedWeightOfPair B a := by
  unfold roundedWeightOfPair cNegFixed; push_cast; ring

/-- Complex exponential Lipschitz bound on any segment: `‖exp w₁ - exp w₂‖ ≤ exp(max w₁.re w₂.re) * ‖w₁ - w₂‖`. -/
lemma norm_cexp_sub_cexp_le (w₁ w₂ : ℂ) :
    ‖Complex.exp w₁ - Complex.exp w₂‖ ≤ Real.exp (max w₁.re w₂.re) * ‖w₁ - w₂‖ := by
  let S : Set ℂ := {z : ℂ | z.re ≤ max w₁.re w₂.re}
  have hconv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    change (a • x + b • y).re ≤ max w₁.re w₂.re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have hx' : x.re ≤ max w₁.re w₂.re := hx
    have hy' : y.re ≤ max w₁.re w₂.re := hy
    calc a * x.re + b * y.re
        ≤ a * max w₁.re w₂.re + b * max w₁.re w₂.re :=
          add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)
      _ = (a + b) * max w₁.re w₂.re := by ring
      _ = max w₁.re w₂.re := by rw [hab, one_mul]
  have hdiff : ∀ z ∈ S, HasDerivWithinAt Complex.exp (Complex.exp z) S z := fun z _ =>
    (Complex.hasDerivAt_exp z).hasDerivWithinAt
  have hbd : ∀ z ∈ S, ‖Complex.exp z‖ ≤ Real.exp (max w₁.re w₂.re) := fun z hz => by
    rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr hz
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hdiff hbd hconv
    (show w₂ ∈ S from le_max_right w₁.re w₂.re) (show w₁ ∈ S from le_max_left w₁.re w₂.re)
  simpa only [sub_eq_add_neg] using h

lemma cExpFixed_err (B : ℕ) (z : IntPair) :
    ‖roundedWeightOfPair B (cExpFixed B z) - Complex.exp (roundedWeightOfPair B z)‖ ≤
      (2 * Real.exp ((z.1 : ℝ) / (2 : ℝ) ^ B) + 5) / (2 : ℝ) ^ B := by
  set x : ℝ := (z.1 : ℝ) / (2 : ℝ) ^ B
  set y : ℝ := (z.2 : ℝ) / (2 : ℝ) ^ B
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have h2inv : (2 : ℝ) ^ (-(B : ℤ)) = 1 / (2 : ℝ) ^ B := by rw [zpow_neg, zpow_natCast, one_div]
  have hexp_eq : Complex.exp (roundedWeightOfPair B z) =
      (Real.exp x : ℂ) * ((Real.cos y : ℂ) + (Real.sin y : ℂ) * Complex.I) := by
    have hz : roundedWeightOfPair B z = (x : ℂ) + (y : ℂ) * Complex.I := by
      apply Complex.ext
      · rw [roundedWeightOfPair_re]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, x]
      · rw [roundedWeightOfPair_im]
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add, y]
    rw [hz, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin]
  have h1 := cScaleFixed_err B (expFixed z.1 B) (sinCosFixed z.2 B)
  have hE : |(expFixed z.1 B : ℝ) / (2 : ℝ) ^ B - Real.exp x| ≤ 1 / (2 : ℝ) ^ B := by
    simpa only [x, h2inv] using expFixed_spec z.1 B
  have hC : |((sinCosFixed z.2 B).1 : ℝ) / (2 : ℝ) ^ B - Real.cos y| ≤ 1 / (2 : ℝ) ^ B := by
    simpa only [y, h2inv] using sinCosFixed_cos_spec z.2 B
  have hS : |((sinCosFixed z.2 B).2 : ℝ) / (2 : ℝ) ^ B - Real.sin y| ≤ 1 / (2 : ℝ) ^ B := by
    simpa only [y, h2inv] using sinCosFixed_sin_spec z.2 B
  set er : ℝ := (expFixed z.1 B : ℝ) / (2 : ℝ) ^ B
  set sc : ℂ := roundedWeightOfPair B (sinCosFixed z.2 B)
  set unit : ℂ := (Real.cos y : ℂ) + (Real.sin y : ℂ) * Complex.I
  have hunit_norm : ‖unit‖ = 1 := by
    have hu : unit = Complex.exp ((y : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I]; simp [unit, Complex.ofReal_cos, Complex.ofReal_sin]
    rw [hu, Complex.norm_exp_ofReal_mul_I]
  have hsc_err : ‖sc - unit‖ ≤ 2 / (2 : ℝ) ^ B := by
    have hre : (sc - unit).re = ((sinCosFixed z.2 B).1 : ℝ) / (2 : ℝ) ^ B - Real.cos y := by
      simp [sc, unit, roundedWeightOfPair_re, Complex.cos_ofReal_re]
    have him : (sc - unit).im = ((sinCosFixed z.2 B).2 : ℝ) / (2 : ℝ) ^ B - Real.sin y := by
      simp [sc, unit, roundedWeightOfPair_im, Complex.sin_ofReal_re]
    have hnorm := Complex.norm_le_abs_re_add_abs_im (sc - unit)
    have h2sum : (1 : ℝ) / (2 : ℝ) ^ B + 1 / (2 : ℝ) ^ B = 2 / (2 : ℝ) ^ B := by ring
    rw [hre, him] at hnorm; linarith
  have her_le : |er| ≤ Real.exp x + 1 := by
    have hle1 : 1 / (2 : ℝ) ^ B ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (le_of_lt h2pos)
    have ht := abs_sub_abs_le_abs_sub er (Real.exp x)
    rw [abs_of_pos (Real.exp_pos x)] at ht; linarith
  have hprod_err : ‖(er : ℂ) * sc - (Real.exp x : ℂ) * unit‖ ≤ (2 * Real.exp x + 3) / (2 : ℝ) ^ B := by
    have hsplit : (er : ℂ) * sc - (Real.exp x : ℂ) * unit =
        (er : ℂ) * (sc - unit) + ((er - Real.exp x : ℝ) : ℂ) * unit := by push_cast; ring
    rw [hsplit]
    calc ‖(er : ℂ) * (sc - unit) + ((er - Real.exp x : ℝ) : ℂ) * unit‖
        ≤ ‖(er : ℂ) * (sc - unit)‖ + ‖((er - Real.exp x : ℝ) : ℂ) * unit‖ := norm_add_le _ _
      _ = |er| * ‖sc - unit‖ + |er - Real.exp x| * ‖unit‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ (Real.exp x + 1) * (2 / (2 : ℝ) ^ B) + (1 / (2 : ℝ) ^ B) * 1 := by
          rw [hunit_norm]
          exact add_le_add (mul_le_mul her_le hsc_err (norm_nonneg _) (by positivity))
            (by linarith)
      _ = (2 * Real.exp x + 3) / (2 : ℝ) ^ B := by ring
  rw [hexp_eq]
  have htri := norm_sub_le_norm_sub_add_norm_sub (roundedWeightOfPair B (cExpFixed B z))
    ((er : ℂ) * sc) ((Real.exp x : ℂ) * unit)
  have hsum5 : 2 / (2 : ℝ) ^ B + (2 * Real.exp x + 3) / (2 : ℝ) ^ B = (2 * Real.exp x + 5) / (2 : ℝ) ^ B := by ring
  dsimp only [cExpFixed] at htri ⊢
  linarith [h1, hprod_err]

lemma cInvFixed_err (B : ℕ) (z : IntPair) (hz : z.1 * z.1 + z.2 * z.2 ≠ 0) :
    ‖roundedWeightOfPair B (cInvFixed B z) - (roundedWeightOfPair B z)⁻¹‖ ≤ 2 / (2 : ℝ) ^ B := by
  set d : ℤ := z.1 * z.1 + z.2 * z.2
  have hd_pos : (0 : ℤ) < d := by
    have h1 : 0 ≤ z.1 * z.1 := mul_self_nonneg z.1
    have h2 : 0 ≤ z.2 * z.2 := mul_self_nonneg z.2
    omega
  have hd_nat : 0 < d.natAbs := Int.natAbs_pos.mpr (ne_of_gt hd_pos)
  have hd_eq : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg (le_of_lt hd_pos)
  have hdR_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hcast : ((d.natAbs : ℕ) : ℝ) = (d : ℝ) := by rw [← Int.cast_natCast, hd_eq]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  set s : ℤ := ((2 ^ (2 * B) : ℕ) : ℤ)
  have hsR : (s : ℝ) = (2 : ℝ) ^ B * (2 : ℝ) ^ B := by
    dsimp only [s]; push_cast; rw [two_mul, pow_add]
  have hinv_re : ((roundedWeightOfPair B z)⁻¹).re = (z.1 : ℝ) * (2 : ℝ) ^ B / (d : ℝ) := by
    rw [Complex.inv_re, roundedWeightOfPair_re, Complex.normSq_apply, roundedWeightOfPair_re, roundedWeightOfPair_im]
    have hdR : (d : ℝ) = (z.1 : ℝ) * (z.1 : ℝ) + (z.2 : ℝ) * (z.2 : ℝ) := by dsimp only [d]; push_cast; rfl
    rw [hdR]; field_simp [ne_of_gt h2pos, ne_of_gt (by rw [← hdR]; exact hdR_pos : (0 : ℝ) < (z.1 : ℝ) * (z.1 : ℝ) + (z.2 : ℝ) * (z.2 : ℝ))]
  have hinv_im : ((roundedWeightOfPair B z)⁻¹).im = -(z.2 : ℝ) * (2 : ℝ) ^ B / (d : ℝ) := by
    rw [Complex.inv_im, roundedWeightOfPair_im, Complex.normSq_apply, roundedWeightOfPair_re, roundedWeightOfPair_im]
    have hdR : (d : ℝ) = (z.1 : ℝ) * (z.1 : ℝ) + (z.2 : ℝ) * (z.2 : ℝ) := by dsimp only [d]; push_cast; rfl
    rw [hdR]; field_simp [ne_of_gt h2pos, ne_of_gt (by rw [← hdR]; exact hdR_pos : (0 : ℝ) < (z.1 : ℝ) * (z.1 : ℝ) + (z.2 : ℝ) * (z.2 : ℝ))]
  have hre : |(roundedWeightOfPair B (cInvFixed B z) - (roundedWeightOfPair B z)⁻¹).re| ≤ 1 / (2 : ℝ) ^ B := by
    rw [Complex.sub_re, roundedWeightOfPair_re, hinv_re]
    unfold cInvFixed; simp only [show z.1 * z.1 + z.2 * z.2 ≠ 0 from hz, ↓reduceIte]
    have h1 := abs_intFdiv_sub_div_le_one (z.1 * s) hd_nat
    rw [hd_eq, hcast] at h1
    have heq : ((Int.fdiv (z.1 * s) d : ℤ) : ℝ) / (2 : ℝ) ^ B - (z.1 : ℝ) * (2 : ℝ) ^ B / (d : ℝ) =
        (((Int.fdiv (z.1 * s) d : ℤ) : ℝ) - ((z.1 * s : ℤ) : ℝ) / (d : ℝ)) / (2 : ℝ) ^ B := by
      rw [Int.cast_mul, hsR]; field_simp [ne_of_gt h2pos, ne_of_gt hdR_pos]
    change |((Int.fdiv (z.1 * s) d : ℤ) : ℝ) / (2 : ℝ) ^ B - (z.1 : ℝ) * (2 : ℝ) ^ B / (d : ℝ)| ≤ _
    rw [heq, abs_div, abs_of_pos h2pos]; exact div_le_div_of_nonneg_right h1 (le_of_lt h2pos)
  have him : |(roundedWeightOfPair B (cInvFixed B z) - (roundedWeightOfPair B z)⁻¹).im| ≤ 1 / (2 : ℝ) ^ B := by
    rw [Complex.sub_im, roundedWeightOfPair_im, hinv_im]
    unfold cInvFixed; simp only [show z.1 * z.1 + z.2 * z.2 ≠ 0 from hz, ↓reduceIte]
    have h1 := abs_intFdiv_sub_div_le_one (-z.2 * s) hd_nat
    rw [hd_eq, hcast] at h1
    have heq : ((Int.fdiv (-z.2 * s) d : ℤ) : ℝ) / (2 : ℝ) ^ B - -(z.2 : ℝ) * (2 : ℝ) ^ B / (d : ℝ) =
        (((Int.fdiv (-z.2 * s) d : ℤ) : ℝ) - ((-z.2 * s : ℤ) : ℝ) / (d : ℝ)) / (2 : ℝ) ^ B := by
      rw [Int.cast_mul, Int.cast_neg, hsR]; field_simp [ne_of_gt h2pos, ne_of_gt hdR_pos]
    change |((Int.fdiv (-z.2 * s) d : ℤ) : ℝ) / (2 : ℝ) ^ B - -(z.2 : ℝ) * (2 : ℝ) ^ B / (d : ℝ)| ≤ _
    rw [heq, abs_div, abs_of_pos h2pos]; exact div_le_div_of_nonneg_right h1 (le_of_lt h2pos)
  have hnorm := Complex.norm_le_abs_re_add_abs_im (roundedWeightOfPair B (cInvFixed B z) - (roundedWeightOfPair B z)⁻¹)
  have h2sum : (1 : ℝ) / (2 : ℝ) ^ B + 1 / (2 : ℝ) ^ B = 2 / (2 : ℝ) ^ B := by ring
  linarith

/-- If `roundedWeightOfPair (P + g) uv` approximates `w` within `2^(-(P + 3))`, then
`roundWeight g uv` satisfies the exact `5/8` coordinate rounding bound of `matrixChain_driver_tm2`
and `‖roundedWeightOfPair P (roundWeight g uv) - w‖ ≤ 2^(-P)`. -/
theorem roundWeight_five_eighths (P g : ℕ) (uv : IntPair) (w : ℂ)
    (h : ‖roundedWeightOfPair (P + g) uv - w‖ ≤ (2 : ℝ) ^ (-((P + 3 : ℕ) : ℤ))) :
    |((roundWeight g uv).1 : ℝ) - (2 : ℝ) ^ P * w.re| ≤ 5 / 8 ∧
    |((roundWeight g uv).2 : ℝ) - (2 : ℝ) ^ P * w.im| ≤ 5 / 8 ∧
    ‖roundedWeightOfPair P (roundWeight g uv) - w‖ ≤ (2 : ℝ) ^ (-(P : ℤ)) := by
  have h2P : (0 : ℝ) < (2 : ℝ) ^ P := by positivity
  have h2g : (0 : ℝ) < (2 : ℝ) ^ g := by positivity
  have hre0 : |(uv.1 : ℝ) / (2 : ℝ) ^ (P + g) - w.re| ≤ (2 : ℝ) ^ (-((P + 3 : ℕ) : ℤ)) := by
    have h1 := le_trans (Complex.abs_re_le_norm (roundedWeightOfPair (P + g) uv - w)) h
    rwa [Complex.sub_re, roundedWeightOfPair_re] at h1
  have him0 : |(uv.2 : ℝ) / (2 : ℝ) ^ (P + g) - w.im| ≤ (2 : ℝ) ^ (-((P + 3 : ℕ) : ℤ)) := by
    have h1 := le_trans (Complex.abs_im_le_norm (roundedWeightOfPair (P + g) uv - w)) h
    rwa [Complex.sub_im, roundedWeightOfPair_im] at h1
  have hcoord : ∀ (u : ℤ) (r : ℝ), |(u : ℝ) / (2 : ℝ) ^ (P + g) - r| ≤ (2 : ℝ) ^ (-((P + 3 : ℕ) : ℤ)) →
      |(roundHalfUp u g : ℝ) - (2 : ℝ) ^ P * r| ≤ 5 / 8 := by
    intro u r hr
    have hmul : |(u : ℝ) / (2 : ℝ) ^ g - (2 : ℝ) ^ P * r| ≤ 1 / 8 := by
      have heq : (u : ℝ) / (2 : ℝ) ^ g - (2 : ℝ) ^ P * r =
          (2 : ℝ) ^ P * ((u : ℝ) / (2 : ℝ) ^ (P + g) - r) := by
        rw [pow_add]; field_simp [ne_of_gt h2P, ne_of_gt h2g]
      rw [heq, abs_mul, abs_of_pos h2P]
      calc (2 : ℝ) ^ P * |(u : ℝ) / (2 : ℝ) ^ (P + g) - r|
          ≤ (2 : ℝ) ^ P * (2 : ℝ) ^ (-((P + 3 : ℕ) : ℤ)) := mul_le_mul_of_nonneg_left hr (le_of_lt h2P)
        _ = 1 / 8 := by
            rw [zpow_neg, zpow_natCast, pow_add]; norm_num; field_simp [ne_of_gt h2P]
    have hrh := roundHalfUp_abs_sub_le u g
    have htri := abs_sub_le (roundHalfUp u g : ℝ) ((u : ℝ) / (2 : ℝ) ^ g) ((2 : ℝ) ^ P * r)
    linarith
  have h1 := hcoord uv.1 w.re hre0
  have h2 := hcoord uv.2 w.im him0
  exact ⟨h1, h2, norm_roundedWeightOfPair_sub_le P (roundWeight g uv) w h1 h2⟩

/-! ### `PTM2` Realizations of Complex Fixed-Point Operations -/

private noncomputable def ptmCMulFixedRaw :
    PTM2 (pairBitEnc natEnc (pairBitEnc intPairEnc intPairEnc)) intPairEnc
      (fun p => cMulFixed p.1 p.2.1 p.2.2) :=
  let pe2 := pairBitEnc intPairEnc intPairEnc
  let mB := PTM2.fst natEnc pe2
  let mAB := PTM2.snd natEnc pe2
  let mA := mAB.comp (PTM2.fst intPairEnc intPairEnc)
  let mB' := mAB.comp (PTM2.snd intPairEnc intPairEnc)
  let mA1 := mA.comp (PTM2.fst intBitEnc intBitEnc)
  let mA2 := mA.comp (PTM2.snd intBitEnc intBitEnc)
  let mB1 := mB'.comp (PTM2.fst intBitEnc intBitEnc)
  let mB2 := mB'.comp (PTM2.snd intBitEnc intBitEnc)
  let mReNum := (((mA1.pair mB1).comp PTM2.intMul).pair ((mA2.pair mB2).comp PTM2.intMul)).comp PTM2.intSub
  let mImNum := (((mA1.pair mB2).comp PTM2.intMul).pair ((mA2.pair mB1).comp PTM2.intMul)).comp PTM2.intAdd
  (((mReNum.pair mB).comp PTM2.intShiftR).pair ((mImNum.pair mB).comp PTM2.intShiftR)).weaken (fun _ => rfl)

noncomputable def tmCMulFixed := ptmCMulFixedRaw.spec
lemma polyTM2_cMulFixed : PolyTM2 tmCMulFixed := ptmCMulFixedRaw.poly
attribute [irreducible] tmCMulFixed
noncomputable def ptmCMulFixed :
    PTM2 (pairBitEnc natEnc (pairBitEnc intPairEnc intPairEnc)) intPairEnc
      (fun p => cMulFixed p.1 p.2.1 p.2.2) :=
  ⟨tmCMulFixed, polyTM2_cMulFixed⟩

private noncomputable def ptmCScaleFixedRaw :
    PTM2 (pairBitEnc natEnc (pairBitEnc intBitEnc intPairEnc)) intPairEnc
      (fun p => cScaleFixed p.1 p.2.1 p.2.2) :=
  let pe2 := pairBitEnc intBitEnc intPairEnc
  let mB := PTM2.fst natEnc pe2
  let mRA := PTM2.snd natEnc pe2
  let mR := mRA.comp (PTM2.fst intBitEnc intPairEnc)
  let mA := mRA.comp (PTM2.snd intBitEnc intPairEnc)
  let mA1 := mA.comp (PTM2.fst intBitEnc intBitEnc)
  let mA2 := mA.comp (PTM2.snd intBitEnc intBitEnc)
  ((((mR.pair mA1).pair mB).comp PTM2.intScaleMul).pair
   (((mR.pair mA2).pair mB).comp PTM2.intScaleMul)).weaken (fun _ => rfl)

noncomputable def tmCScaleFixed := ptmCScaleFixedRaw.spec
lemma polyTM2_cScaleFixed : PolyTM2 tmCScaleFixed := ptmCScaleFixedRaw.poly
attribute [irreducible] tmCScaleFixed
noncomputable def ptmCScaleFixed :
    PTM2 (pairBitEnc natEnc (pairBitEnc intBitEnc intPairEnc)) intPairEnc
      (fun p => cScaleFixed p.1 p.2.1 p.2.2) :=
  ⟨tmCScaleFixed, polyTM2_cScaleFixed⟩

private noncomputable def ptmCNegFixedRaw : PTM2 intPairEnc intPairEnc cNegFixed :=
  (((PTM2.fst intBitEnc intBitEnc).comp PTM2.intNeg).pair
   ((PTM2.snd intBitEnc intBitEnc).comp PTM2.intNeg)).weaken (fun _ => rfl)

noncomputable def tmCNegFixed := ptmCNegFixedRaw.spec
lemma polyTM2_cNegFixed : PolyTM2 tmCNegFixed := ptmCNegFixedRaw.poly
attribute [irreducible] tmCNegFixed
noncomputable def ptmCNegFixed : PTM2 intPairEnc intPairEnc cNegFixed := ⟨tmCNegFixed, polyTM2_cNegFixed⟩

/-- Padded `cExpFixed`: agrees with `cExpFixed B z` whenever `B + expM z.1 B ≤ pad.length`. -/
def cExpFixedPad (B : ℕ) (z : IntPair) (pad : List Bool) : IntPair :=
  cScaleFixed B (expFixedPad z.1 B pad) (if decide (B ≤ pad.length) then sinCosFixed z.2 B else (0, 0))

lemma cExpFixedPad_eq {B : ℕ} {z : IntPair} {pad : List Bool}
    (h : B + expM z.1 B ≤ pad.length) :
    cExpFixedPad B z pad = cExpFixed B z := by
  unfold cExpFixedPad cExpFixed expFixedPad
  have hB : B ≤ pad.length := by omega
  simp [h, hB]

private noncomputable def ptmCExpFixedPadRaw :
    PTM2 (pairBitEnc (pairBitEnc natEnc intPairEnc) boolListBitEnc) intPairEnc
      (fun p => cExpFixedPad p.1.1 p.1.2 p.2) :=
  let mIn := PTM2.fst (pairBitEnc natEnc intPairEnc) boolListBitEnc
  let mPad := PTM2.snd (pairBitEnc natEnc intPairEnc) boolListBitEnc
  let mB := mIn.comp (PTM2.fst natEnc intPairEnc)
  let mZ := mIn.comp (PTM2.snd natEnc intPairEnc)
  let mZ1 := mZ.comp (PTM2.fst intBitEnc intBitEnc)
  let mZ2 := mZ.comp (PTM2.snd intBitEnc intBitEnc)
  let mE := ((mZ1.pair mB).pair mPad).comp ptmExpFixedPad
  let mSC := ((mZ2.pair mB).pair mPad).comp ptmSinCosFixedPad
  ((mB.pair (mE.pair mSC)).comp ptmCScaleFixed).weaken (fun _ => rfl)

noncomputable def tmCExpFixedPad := ptmCExpFixedPadRaw.spec
lemma polyTM2_cExpFixedPad : PolyTM2 tmCExpFixedPad := ptmCExpFixedPadRaw.poly
attribute [irreducible] tmCExpFixedPad
noncomputable def ptmCExpFixedPad :
    PTM2 (pairBitEnc (pairBitEnc natEnc intPairEnc) boolListBitEnc) intPairEnc
      (fun p => cExpFixedPad p.1.1 p.1.2 p.2) :=
  ⟨tmCExpFixedPad, polyTM2_cExpFixedPad⟩

/-- Padded `cInvFixed`: agrees with `cInvFixed B z` whenever `2 * B ≤ pad.length`. -/
def cInvFixedPad (B : ℕ) (z : IntPair) (pad : List Bool) : IntPair :=
  let d := z.1 * z.1 + z.2 * z.2
  if decide (d.natAbs = 0) then (0, 0)
  else
    let s : ℤ := ((if decide (2 * B ≤ pad.length) then 2 ^ (2 * B) else 0 : ℕ) : ℤ)
    (Int.fdiv (z.1 * s) d, Int.fdiv (-z.2 * s) d)

lemma cInvFixedPad_eq {B : ℕ} {z : IntPair} {pad : List Bool} (h : 2 * B ≤ pad.length) :
    cInvFixedPad B z pad = cInvFixed B z := by
  unfold cInvFixedPad cInvFixed
  by_cases hd : z.1 * z.1 + z.2 * z.2 = 0
  · simp [hd]
  · have hna : (z.1 * z.1 + z.2 * z.2).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hd
    simp [hd, hna, h]

private noncomputable def ptmCInvFixedPadRaw :
    PTM2 (pairBitEnc (pairBitEnc natEnc intPairEnc) boolListBitEnc) intPairEnc
      (fun p => cInvFixedPad p.1.1 p.1.2 p.2) :=
  let pe := pairBitEnc (pairBitEnc natEnc intPairEnc) boolListBitEnc
  let mIn := PTM2.fst (pairBitEnc natEnc intPairEnc) boolListBitEnc
  let mPad := PTM2.snd (pairBitEnc natEnc intPairEnc) boolListBitEnc
  let mB := mIn.comp (PTM2.fst natEnc intPairEnc)
  let mZ := mIn.comp (PTM2.snd natEnc intPairEnc)
  let mZ1 := mZ.comp (PTM2.fst intBitEnc intBitEnc)
  let mZ2 := mZ.comp (PTM2.snd intBitEnc intBitEnc)
  let mD := (((mZ1.pair mZ1).comp PTM2.intMul).pair ((mZ2.pair mZ2).comp PTM2.intMul)).comp PTM2.intAdd
  let mS := ((((mB.comp PTM2.natShiftL1).pair mPad).comp ptmTwoPowPad)).comp PTM2.natToInt
  let mRe := (((mZ1.pair mS).comp PTM2.intMul).pair mD).comp PTM2.intDivFloor
  let mIm := ((((mZ2.comp PTM2.intNeg).pair mS).comp PTM2.intMul).pair mD).comp PTM2.intDivFloor
  (((mD.comp PTM2.intNatAbs).comp PTM2.isZero).cond (PTM2.const pe intPairEnc (0, 0)) (mRe.pair mIm)).weaken (fun _ => rfl)

noncomputable def tmCInvFixedPad := ptmCInvFixedPadRaw.spec
lemma polyTM2_cInvFixedPad : PolyTM2 tmCInvFixedPad := ptmCInvFixedPadRaw.poly
attribute [irreducible] tmCInvFixedPad
noncomputable def ptmCInvFixedPad :
    PTM2 (pairBitEnc (pairBitEnc natEnc intPairEnc) boolListBitEnc) intPairEnc
      (fun p => cInvFixedPad p.1.1 p.1.2 p.2) :=
  ⟨tmCInvFixedPad, polyTM2_cInvFixedPad⟩

/-- Padded `roundWeight`: agrees with `roundWeight g uv` whenever `g ≤ pad.length`. -/
def roundWeightPad (g : ℕ) (uv : IntPair) (pad : List Bool) : IntPair :=
  (if decide (g ≤ pad.length) then roundHalfUp uv.1 g else 0,
   if decide (g ≤ pad.length) then roundHalfUp uv.2 g else 0)

lemma roundWeightPad_eq {g : ℕ} {uv : IntPair} {pad : List Bool} (h : g ≤ pad.length) :
    roundWeightPad g uv pad = roundWeight g uv := by
  unfold roundWeightPad roundWeight; simp [h]

private noncomputable def ptmRoundWeightPadRaw :
    PTM2 (pairBitEnc (pairBitEnc natEnc intPairEnc) boolListBitEnc) intPairEnc
      (fun p => roundWeightPad p.1.1 p.1.2 p.2) :=
  let mIn := PTM2.fst (pairBitEnc natEnc intPairEnc) boolListBitEnc
  let mPad := PTM2.snd (pairBitEnc natEnc intPairEnc) boolListBitEnc
  let mG := mIn.comp (PTM2.fst natEnc intPairEnc)
  let mUV := mIn.comp (PTM2.snd natEnc intPairEnc)
  let mU := mUV.comp (PTM2.fst intBitEnc intBitEnc)
  let mV := mUV.comp (PTM2.snd intBitEnc intBitEnc)
  ((((mU.pair mG).pair mPad).comp ptmRoundHalfUpPad).pair
   (((mV.pair mG).pair mPad).comp ptmRoundHalfUpPad)).weaken (fun _ => rfl)

noncomputable def tmRoundWeightPad := ptmRoundWeightPadRaw.spec
lemma polyTM2_roundWeightPad : PolyTM2 tmRoundWeightPad := ptmRoundWeightPadRaw.poly
attribute [irreducible] tmRoundWeightPad
noncomputable def ptmRoundWeightPad :
    PTM2 (pairBitEnc (pairBitEnc natEnc intPairEnc) boolListBitEnc) intPairEnc
      (fun p => roundWeightPad p.1.1 p.1.2 p.2) :=
  ⟨tmRoundWeightPad, polyTM2_roundWeightPad⟩

/-! ## Section 2: Canonical Quadrature Index Bijections & `PolyTM2` Decoders -/

/-- Canonical raw encoding `(n₁, (kOptNat, ν₁))` of `PhaseTuple ℓ_d P₁` (`kOptNat = 0 ↔ none`,
`kOptNat = k + 1 ↔ some ⟨k, _⟩`). -/
abbrev PhaseTupleRaw := ℕ × (ℕ × ℕ)
abbrev phaseTupleRawEnc : PhaseTupleRaw → List Bool := nat3Enc

/-- Canonical raw encoding `(n, ν)` of `LogTuple P₁`. -/
abbrev LogTupleRaw := ℕ × ℕ
abbrev logTupleRawEnc : LogTupleRaw → List Bool := nat2Enc

/-- Canonical raw encoding of `QuadTuple ℓ_d P₁`. -/
abbrev QuadTupleRaw := PhaseTupleRaw × (LogTupleRaw × LogTupleRaw)
abbrev quadTupleRawEnc : QuadTupleRaw → List Bool :=
  pairBitEnc phaseTupleRawEnc (pairBitEnc logTupleRawEnc logTupleRawEnc)

def phaseTupleCard (ℓ_d P₁ : ℕ) : ℕ := cauchyL1 P₁ * ((ℓ_d + 2) * laplaceL0 P₁)
def logTupleCard (P₁ : ℕ) : ℕ := cauchyL1 P₁ * laplaceL0 P₁
def quadTupleCard (ℓ_d P₁ : ℕ) : ℕ := phaseTupleCard ℓ_d P₁ * (logTupleCard P₁ * logTupleCard P₁)

lemma phaseTupleCard_eq (ℓ_d P₁ : ℕ) : phaseTupleCard ℓ_d P₁ = Fintype.card (PhaseTuple ℓ_d P₁) := by
  simp [phaseTupleCard, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]

lemma logTupleCard_eq (P₁ : ℕ) : logTupleCard P₁ = Fintype.card (LogTuple P₁) := by
  simp [logTupleCard, Fintype.card_prod, Fintype.card_fin]

lemma quadTupleCard_eq (ℓ_d P₁ : ℕ) : quadTupleCard ℓ_d P₁ = Fintype.card (QuadTuple ℓ_d P₁) := by
  simp [quadTupleCard, phaseTupleCard_eq, logTupleCard_eq, Fintype.card_prod]

def phaseTupleToRaw {ℓ_d P₁ : ℕ} (σ : PhaseTuple ℓ_d P₁) : PhaseTupleRaw :=
  (σ.1.val, (match σ.2.1 with | none => 0 | some k => k.val + 1, σ.2.2.val))

def logTupleToRaw {P₁ : ℕ} (σ : LogTuple P₁) : LogTupleRaw := (σ.1.val, σ.2.val)

def quadTupleToRaw {ℓ_d P₁ : ℕ} (σ : QuadTuple ℓ_d P₁) : QuadTupleRaw :=
  (phaseTupleToRaw σ.1, (logTupleToRaw σ.2.1, logTupleToRaw σ.2.2))

def phaseTupleRawOfIdx (ℓ_d P₁ idx : ℕ) : PhaseTupleRaw :=
  let L0 := laplaceL0 P₁
  let stride := (ℓ_d + 2) * L0
  let n₁ := idx / stride
  let rem := idx % stride
  (n₁, (rem / L0, rem % L0))

def logTupleRawOfIdx (P₁ idx : ℕ) : LogTupleRaw :=
  let L0 := laplaceL0 P₁
  (idx / L0, idx % L0)

def quadTupleRawOfIdx (ℓ_d P₁ idx : ℕ) : QuadTupleRaw :=
  let Clog := logTupleCard P₁
  let stride := Clog * Clog
  let idx1 := idx / stride
  let rem := idx % stride
  (phaseTupleRawOfIdx ℓ_d P₁ idx1, (logTupleRawOfIdx P₁ (rem / Clog), logTupleRawOfIdx P₁ (rem % Clog)))

private def optFinOfNat (n : ℕ) : (k : ℕ) → k < n + 2 → Option (Fin (n + 1))
  | 0, _ => none
  | m + 1, hk => some ⟨m, by omega⟩

private def natOfOptFin {n : ℕ} : Option (Fin (n + 1)) → ℕ
  | none => 0
  | some k => k.val + 1

private lemma natOfOptFin_optFinOfNat {n k : ℕ} (hk : k < n + 2) :
    natOfOptFin (optFinOfNat n k hk) = k := by
  cases k <;> rfl

private lemma optFinOfNat_natOfOptFin {n : ℕ} (o : Option (Fin (n + 1))) (hk : natOfOptFin o < n + 2) :
    optFinOfNat n (natOfOptFin o) hk = o := by
  cases o with
  | none => rfl
  | some k => rfl

def idxOfPhaseTuple {ℓ_d P₁ : ℕ} (σ : PhaseTuple ℓ_d P₁) : Fin (phaseTupleCard ℓ_d P₁) :=
  let L0 := laplaceL0 P₁
  let kNat := natOfOptFin σ.2.1
  have hk : kNat < ℓ_d + 2 := by
    cases h : σ.2.1 with
    | none => simp [kNat, natOfOptFin, h]
    | some k => simp [kNat, natOfOptFin, h]; omega
  ⟨σ.1.val * ((ℓ_d + 2) * L0) + (kNat * L0 + σ.2.2.val), by
    have h1 : kNat * L0 + σ.2.2.val < (ℓ_d + 2) * L0 := by
      have h2 := σ.2.2.isLt
      have h3 : kNat + 1 ≤ ℓ_d + 2 := hk
      have h4 : (kNat + 1) * L0 ≤ (ℓ_d + 2) * L0 := Nat.mul_le_mul_right L0 h3
      have h5 : (kNat + 1) * L0 = kNat * L0 + L0 := by ring
      omega
    have h6 : σ.1.val + 1 ≤ cauchyL1 P₁ := σ.1.isLt
    have h7 : (σ.1.val + 1) * ((ℓ_d + 2) * L0) ≤ cauchyL1 P₁ * ((ℓ_d + 2) * L0) :=
      Nat.mul_le_mul_right _ h6
    have h8 : (σ.1.val + 1) * ((ℓ_d + 2) * L0) = σ.1.val * ((ℓ_d + 2) * L0) + (ℓ_d + 2) * L0 := by ring
    unfold phaseTupleCard; dsimp only [L0] at *; omega⟩

def phaseTupleOfIdx (ℓ_d P₁ : ℕ) (idx : Fin (phaseTupleCard ℓ_d P₁)) : PhaseTuple ℓ_d P₁ :=
  let L0 := laplaceL0 P₁
  let stride := (ℓ_d + 2) * L0
  have hL0 : 0 < L0 := by
    by_contra h0; have h0' : laplaceL0 P₁ = 0 := by dsimp only [L0] at h0; omega
    have hlt := idx.isLt; unfold phaseTupleCard at hlt; simp [h0'] at hlt
  have hst : 0 < stride := Nat.mul_pos (by omega) hL0
  let n₁ := idx.val / stride
  let rem := idx.val % stride
  let kNat := rem / L0
  let ν₁ := rem % L0
  have hn₁ : n₁ < cauchyL1 P₁ := (Nat.div_lt_iff_lt_mul hst).mpr (by simpa [phaseTupleCard, stride, L0] using idx.isLt)
  have hkNat : kNat < ℓ_d + 2 := (Nat.div_lt_iff_lt_mul hL0).mpr (Nat.mod_lt idx.val hst)
  (⟨n₁, hn₁⟩, optFinOfNat ℓ_d kNat hkNat, ⟨ν₁, Nat.mod_lt rem hL0⟩)

lemma phaseTupleToRaw_ofIdx (ℓ_d P₁ : ℕ) (idx : Fin (phaseTupleCard ℓ_d P₁)) :
    phaseTupleToRaw (phaseTupleOfIdx ℓ_d P₁ idx) = phaseTupleRawOfIdx ℓ_d P₁ idx.val := by
  unfold phaseTupleToRaw phaseTupleOfIdx phaseTupleRawOfIdx; dsimp only
  exact Prod.ext rfl (Prod.ext (natOfOptFin_optFinOfNat _) rfl)

/-- Explicit equivalence between `Fin (phaseTupleCard ℓ_d P₁)` and `PhaseTuple ℓ_d P₁`. -/
def phaseTupleEquivIdx (ℓ_d P₁ : ℕ) : Fin (phaseTupleCard ℓ_d P₁) ≃ PhaseTuple ℓ_d P₁ where
  toFun := phaseTupleOfIdx ℓ_d P₁
  invFun := idxOfPhaseTuple
  left_inv idx := by
    ext
    unfold idxOfPhaseTuple phaseTupleOfIdx; dsimp only
    rw [natOfOptFin_optFinOfNat]
    have h1 := Nat.div_add_mod (idx.val % ((ℓ_d + 2) * laplaceL0 P₁)) (laplaceL0 P₁)
    have h2 := Nat.div_add_mod idx.val ((ℓ_d + 2) * laplaceL0 P₁)
    nlinarith
  right_inv σ := by
    have hL0 : 0 < laplaceL0 P₁ := by have := σ.2.2.isLt; omega
    have hst : 0 < (ℓ_d + 2) * laplaceL0 P₁ := Nat.mul_pos (by omega) hL0
    set kNat := natOfOptFin σ.2.1
    have hk : kNat < ℓ_d + 2 := by cases h : σ.2.1 <;> simp [kNat, natOfOptFin, h]; omega
    have hrem_lt : kNat * laplaceL0 P₁ + σ.2.2.val < (ℓ_d + 2) * laplaceL0 P₁ := by
      have h2 := σ.2.2.isLt
      have h3 : (kNat + 1) * laplaceL0 P₁ ≤ (ℓ_d + 2) * laplaceL0 P₁ := Nat.mul_le_mul_right _ hk
      have h4 : (kNat + 1) * laplaceL0 P₁ = kNat * laplaceL0 P₁ + laplaceL0 P₁ := by ring
      omega
    have hdiv1 : (σ.1.val * ((ℓ_d + 2) * laplaceL0 P₁) + (kNat * laplaceL0 P₁ + σ.2.2.val)) /
        ((ℓ_d + 2) * laplaceL0 P₁) = σ.1.val := by
      rw [Nat.mul_comm σ.1.val, Nat.mul_add_div hst, Nat.div_eq_of_lt hrem_lt, add_zero]
    have hmod1 : (σ.1.val * ((ℓ_d + 2) * laplaceL0 P₁) + (kNat * laplaceL0 P₁ + σ.2.2.val)) %
        ((ℓ_d + 2) * laplaceL0 P₁) = kNat * laplaceL0 P₁ + σ.2.2.val := by
      rw [Nat.mul_comm σ.1.val, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
    have hdiv2 : (kNat * laplaceL0 P₁ + σ.2.2.val) / laplaceL0 P₁ = kNat := by
      rw [Nat.mul_comm kNat, Nat.mul_add_div hL0, Nat.div_eq_of_lt σ.2.2.isLt, add_zero]
    have hmod2 : (kNat * laplaceL0 P₁ + σ.2.2.val) % laplaceL0 P₁ = σ.2.2.val := by
      rw [Nat.mul_comm kNat, Nat.mul_add_mod, Nat.mod_eq_of_lt σ.2.2.isLt]
    unfold phaseTupleOfIdx idxOfPhaseTuple
    refine Prod.ext (Fin.ext ?_) (Prod.ext ?_ (Fin.ext ?_))
    · simpa [kNat] using hdiv1
    · dsimp only
      have hq : ((σ.1.val * ((ℓ_d + 2) * laplaceL0 P₁) + (natOfOptFin σ.2.1 * laplaceL0 P₁ + σ.2.2.val)) %
          ((ℓ_d + 2) * laplaceL0 P₁)) / laplaceL0 P₁ = natOfOptFin σ.2.1 := by
        change ((σ.1.val * ((ℓ_d + 2) * laplaceL0 P₁) + (kNat * laplaceL0 P₁ + σ.2.2.val)) %
          ((ℓ_d + 2) * laplaceL0 P₁)) / laplaceL0 P₁ = kNat
        rw [hmod1, hdiv2]
      have hopt : ∀ (a : ℕ) (ha : a < ℓ_d + 2) (h : a = natOfOptFin σ.2.1),
          optFinOfNat ℓ_d a ha = σ.2.1 := by
        intro a ha h; subst h; exact optFinOfNat_natOfOptFin σ.2.1 ha
      exact hopt _ _ hq
    · dsimp only
      change ((σ.1.val * ((ℓ_d + 2) * laplaceL0 P₁) + (kNat * laplaceL0 P₁ + σ.2.2.val)) %
          ((ℓ_d + 2) * laplaceL0 P₁)) % laplaceL0 P₁ = σ.2.2.val
      rw [hmod1, hmod2]

def idxOfLogTuple {P₁ : ℕ} (σ : LogTuple P₁) : Fin (logTupleCard P₁) :=
  ⟨σ.1.val * laplaceL0 P₁ + σ.2.val, by
    have h1 : σ.1.val + 1 ≤ cauchyL1 P₁ := σ.1.isLt
    have h2 : (σ.1.val + 1) * laplaceL0 P₁ ≤ cauchyL1 P₁ * laplaceL0 P₁ := Nat.mul_le_mul_right _ h1
    have h3 : (σ.1.val + 1) * laplaceL0 P₁ = σ.1.val * laplaceL0 P₁ + laplaceL0 P₁ := by ring
    have h4 := σ.2.isLt; unfold logTupleCard; omega⟩

def logTupleOfIdx (P₁ : ℕ) (idx : Fin (logTupleCard P₁)) : LogTuple P₁ :=
  have hL0 : 0 < laplaceL0 P₁ := by
    by_contra h0; have : laplaceL0 P₁ = 0 := by omega
    have hlt := idx.isLt; unfold logTupleCard at hlt; simp [this] at hlt
  (⟨idx.val / laplaceL0 P₁, (Nat.div_lt_iff_lt_mul hL0).mpr (by simpa [logTupleCard] using idx.isLt)⟩,
   ⟨idx.val % laplaceL0 P₁, Nat.mod_lt idx.val hL0⟩)

lemma logTupleToRaw_ofIdx (P₁ : ℕ) (idx : Fin (logTupleCard P₁)) :
    logTupleToRaw (logTupleOfIdx P₁ idx) = logTupleRawOfIdx P₁ idx.val := rfl

/-- Explicit equivalence between `Fin (logTupleCard P₁)` and `LogTuple P₁`. -/
def logTupleEquivIdx (P₁ : ℕ) : Fin (logTupleCard P₁) ≃ LogTuple P₁ where
  toFun := logTupleOfIdx P₁
  invFun := idxOfLogTuple
  left_inv idx := by
    ext; unfold idxOfLogTuple logTupleOfIdx; dsimp only
    have := Nat.div_add_mod idx.val (laplaceL0 P₁); nlinarith
  right_inv σ := by
    have hL0 : 0 < laplaceL0 P₁ := by have := σ.2.isLt; omega
    rcases σ with ⟨n, ν⟩; unfold logTupleOfIdx idxOfLogTuple
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · dsimp only; rw [Nat.mul_comm n.val, Nat.mul_add_div hL0, Nat.div_eq_of_lt ν.isLt, add_zero]
    · dsimp only; rw [Nat.mul_comm n.val, Nat.mul_add_mod, Nat.mod_eq_of_lt ν.isLt]

def idxOfQuadTuple {ℓ_d P₁ : ℕ} (σ : QuadTuple ℓ_d P₁) : Fin (quadTupleCard ℓ_d P₁) :=
  let Clog := logTupleCard P₁
  let i1 := (idxOfPhaseTuple σ.1).val
  let i2 := (idxOfLogTuple σ.2.1).val
  let i3 := (idxOfLogTuple σ.2.2).val
  ⟨i1 * (Clog * Clog) + (i2 * Clog + i3), by
    have h1 := (idxOfPhaseTuple σ.1).isLt
    have h2 := (idxOfLogTuple σ.2.1).isLt
    have h3 := (idxOfLogTuple σ.2.2).isLt
    have hrem : i2 * Clog + i3 < Clog * Clog := by
      have ha : (i2 + 1) * Clog ≤ Clog * Clog := Nat.mul_le_mul_right _ h2
      have hb : (i2 + 1) * Clog = i2 * Clog + Clog := by ring
      omega
    have hc : (i1 + 1) * (Clog * Clog) ≤ phaseTupleCard ℓ_d P₁ * (Clog * Clog) := Nat.mul_le_mul_right _ h1
    have hd : (i1 + 1) * (Clog * Clog) = i1 * (Clog * Clog) + Clog * Clog := by ring
    unfold quadTupleCard; dsimp only [Clog] at *; omega⟩

def quadTupleOfIdx (ℓ_d P₁ : ℕ) (idx : Fin (quadTupleCard ℓ_d P₁)) : QuadTuple ℓ_d P₁ :=
  let Clog := logTupleCard P₁
  have hC : 0 < Clog := by
    by_contra h0; have h0' : logTupleCard P₁ = 0 := by dsimp only [Clog] at h0; omega
    have hlt := idx.isLt; unfold quadTupleCard at hlt; simp [h0'] at hlt
  have hC2 : 0 < Clog * Clog := Nat.mul_pos hC hC
  let i1 : Fin (phaseTupleCard ℓ_d P₁) :=
    ⟨idx.val / (Clog * Clog), (Nat.div_lt_iff_lt_mul hC2).mpr (by simpa [quadTupleCard, Clog] using idx.isLt)⟩
  let rem := idx.val % (Clog * Clog)
  let i2 : Fin Clog := ⟨rem / Clog, (Nat.div_lt_iff_lt_mul hC).mpr (Nat.mod_lt idx.val hC2)⟩
  let i3 : Fin Clog := ⟨rem % Clog, Nat.mod_lt rem hC⟩
  (phaseTupleOfIdx ℓ_d P₁ i1, logTupleOfIdx P₁ i2, logTupleOfIdx P₁ i3)

lemma quadTupleToRaw_ofIdx (ℓ_d P₁ : ℕ) (idx : Fin (quadTupleCard ℓ_d P₁)) :
    quadTupleToRaw (quadTupleOfIdx ℓ_d P₁ idx) = quadTupleRawOfIdx ℓ_d P₁ idx.val := by
  unfold quadTupleToRaw quadTupleOfIdx quadTupleRawOfIdx
  exact Prod.ext (phaseTupleToRaw_ofIdx ℓ_d P₁ _) rfl

/-- Explicit equivalence between `Fin (quadTupleCard ℓ_d P₁)` and `QuadTuple ℓ_d P₁`. -/
def quadTupleEquivIdx (ℓ_d P₁ : ℕ) : Fin (quadTupleCard ℓ_d P₁) ≃ QuadTuple ℓ_d P₁ where
  toFun := quadTupleOfIdx ℓ_d P₁
  invFun := idxOfQuadTuple
  left_inv idx := by
    ext; unfold idxOfQuadTuple quadTupleOfIdx; dsimp only
    have hp : ∀ x, idxOfPhaseTuple (phaseTupleOfIdx ℓ_d P₁ x) = x := (phaseTupleEquivIdx ℓ_d P₁).left_inv
    have hl : ∀ x, idxOfLogTuple (logTupleOfIdx P₁ x) = x := (logTupleEquivIdx P₁).left_inv
    rw [hp, hl, hl]
    dsimp only
    have h1 := Nat.div_add_mod (idx.val % (logTupleCard P₁ * logTupleCard P₁)) (logTupleCard P₁)
    have h2 := Nat.div_add_mod idx.val (logTupleCard P₁ * logTupleCard P₁)
    nlinarith
  right_inv σ := by
    have hC : 0 < logTupleCard P₁ := by have := (idxOfLogTuple σ.2.1).isLt; omega
    have hC2 : 0 < logTupleCard P₁ * logTupleCard P₁ := Nat.mul_pos hC hC
    set Clog := logTupleCard P₁
    set i1 := idxOfPhaseTuple σ.1; set i2 := idxOfLogTuple σ.2.1; set i3 := idxOfLogTuple σ.2.2
    have hrem : i2.val * Clog + i3.val < Clog * Clog := by
      have ha : (i2.val + 1) * Clog ≤ Clog * Clog := Nat.mul_le_mul_right _ i2.isLt
      have hb : (i2.val + 1) * Clog = i2.val * Clog + Clog := by ring
      have hc := i3.isLt; omega
    have hdiv1 : (i1.val * (Clog * Clog) + (i2.val * Clog + i3.val)) / (Clog * Clog) = i1.val := by
      rw [Nat.mul_comm i1.val, Nat.mul_add_div hC2, Nat.div_eq_of_lt hrem, add_zero]
    have hmod1 : (i1.val * (Clog * Clog) + (i2.val * Clog + i3.val)) % (Clog * Clog) = i2.val * Clog + i3.val := by
      rw [Nat.mul_comm i1.val, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
    have hdiv2 : (i2.val * Clog + i3.val) / Clog = i2.val := by
      rw [Nat.mul_comm i2.val, Nat.mul_add_div hC, Nat.div_eq_of_lt i3.isLt, add_zero]
    have hmod2 : (i2.val * Clog + i3.val) % Clog = i3.val := by
      rw [Nat.mul_comm i2.val, Nat.mul_add_mod, Nat.mod_eq_of_lt i3.isLt]
    rcases σ with ⟨σ₁, σ₂, σ₃⟩; unfold quadTupleOfIdx idxOfQuadTuple; dsimp only
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · refine Eq.trans (congrArg (phaseTupleOfIdx ℓ_d P₁) (Fin.ext ?_)) ((phaseTupleEquivIdx ℓ_d P₁).right_inv σ₁)
      exact hdiv1
    · refine Eq.trans (congrArg (logTupleOfIdx P₁) (Fin.ext ?_)) ((logTupleEquivIdx P₁).right_inv σ₂)
      dsimp only; change ((i1.val * (Clog * Clog) + (i2.val * Clog + i3.val)) % (Clog * Clog)) / Clog = i2.val
      rw [hmod1, hdiv2]
    · refine Eq.trans (congrArg (logTupleOfIdx P₁) (Fin.ext ?_)) ((logTupleEquivIdx P₁).right_inv σ₃)
      dsimp only; change ((i1.val * (Clog * Clog) + (i2.val * Clog + i3.val)) % (Clog * Clog)) % Clog = i3.val
      rw [hmod1, hmod2]

/-! ### `PolyTM2` Flat-Index Decoders -/

private noncomputable def ptmLaplaceL0 : PTM2 natEnc natEnc laplaceL0 :=
  ((((PTM2.const natEnc natEnc 4).pair ((PTM2.id natEnc).pair (PTM2.id natEnc) |>.comp PTM2.natMul)).comp
    PTM2.natMul)).weaken (fun P => by dsimp only [id]; unfold laplaceL0; ring)

private noncomputable def ptmCauchyL1 : PTM2 natEnc natEnc cauchyL1 :=
  (((PTM2.const natEnc natEnc 24).pair (PTM2.id natEnc)).comp PTM2.natMul).weaken (fun _ => rfl)

private noncomputable def ptmPhaseTupleCard : PTM2 nat2Enc natEnc (fun p => phaseTupleCard p.1 p.2) :=
  let mL := PTM2.fst natEnc natEnc; let mP := PTM2.snd natEnc natEnc
  (((mP.comp ptmCauchyL1).pair
    (((mL.comp (PTM2.addConst 2)).pair (mP.comp ptmLaplaceL0)).comp PTM2.natMul)).comp PTM2.natMul).weaken
    (fun _ => rfl)

noncomputable def tmPhaseTupleCard := ptmPhaseTupleCard.spec
theorem polyTM2_phaseTupleCard : PolyTM2 tmPhaseTupleCard := ptmPhaseTupleCard.poly
attribute [irreducible] tmPhaseTupleCard

private noncomputable def ptmLogTupleCard : PTM2 natEnc natEnc logTupleCard :=
  ((ptmCauchyL1.pair ptmLaplaceL0).comp PTM2.natMul).weaken (fun _ => rfl)

noncomputable def tmLogTupleCard := ptmLogTupleCard.spec
theorem polyTM2_logTupleCard : PolyTM2 tmLogTupleCard := ptmLogTupleCard.poly
attribute [irreducible] tmLogTupleCard

private noncomputable def ptmQuadTupleCard : PTM2 nat2Enc natEnc (fun p => quadTupleCard p.1 p.2) :=
  let mClog := (PTM2.snd natEnc natEnc).comp (PTM2.mk tmLogTupleCard polyTM2_logTupleCard)
  (((PTM2.mk tmPhaseTupleCard polyTM2_phaseTupleCard).pair ((mClog.pair mClog).comp PTM2.natMul)).comp PTM2.natMul).weaken
    (fun _ => rfl)

noncomputable def tmQuadTupleCard := ptmQuadTupleCard.spec
theorem polyTM2_quadTupleCard : PolyTM2 tmQuadTupleCard := ptmQuadTupleCard.poly
attribute [irreducible] tmQuadTupleCard

private noncomputable def ptmPhaseTupleRawOfIdx :
    PTM2 nat3Enc phaseTupleRawEnc (fun p => phaseTupleRawOfIdx p.1 p.2.1 p.2.2) :=
  let mLd := PTM2.fst natEnc nat2Enc
  let mP := (PTM2.snd natEnc nat2Enc).comp (PTM2.fst natEnc natEnc)
  let mIdx := (PTM2.snd natEnc nat2Enc).comp (PTM2.snd natEnc natEnc)
  let mL0 := mP.comp ptmLaplaceL0
  let mStride := ((mLd.comp (PTM2.addConst 2)).pair mL0).comp PTM2.natMul
  let mN1 := (mIdx.pair mStride).comp PTM2.natDiv
  let mRem := (mIdx.pair mStride).comp PTM2.natMod
  (mN1.pair (((mRem.pair mL0).comp PTM2.natDiv).pair ((mRem.pair mL0).comp PTM2.natMod))).weaken (fun _ => rfl)

/-- `PolyTM2` flat-index decoder `(ℓ_d, (P₁, idx)) ↦ phaseTupleRawOfIdx ℓ_d P₁ idx`. -/
noncomputable def tmPhaseTupleRawOfIdx :
    TM2Spec nat3Enc phaseTupleRawEnc (fun p => phaseTupleRawOfIdx p.1 p.2.1 p.2.2) :=
  ptmPhaseTupleRawOfIdx.spec
theorem polyTM2_phaseTupleRawOfIdx : PolyTM2 tmPhaseTupleRawOfIdx := ptmPhaseTupleRawOfIdx.poly
attribute [irreducible] tmPhaseTupleRawOfIdx

private noncomputable def ptmLogTupleRawOfIdx :
    PTM2 nat2Enc logTupleRawEnc (fun p => logTupleRawOfIdx p.1 p.2) :=
  let mP := PTM2.fst natEnc natEnc; let mIdx := PTM2.snd natEnc natEnc
  let mL0 := mP.comp ptmLaplaceL0
  (((mIdx.pair mL0).comp PTM2.natDiv).pair ((mIdx.pair mL0).comp PTM2.natMod)).weaken (fun _ => rfl)

/-- `PolyTM2` flat-index decoder `(P₁, idx) ↦ logTupleRawOfIdx P₁ idx`. -/
noncomputable def tmLogTupleRawOfIdx :
    TM2Spec nat2Enc logTupleRawEnc (fun p => logTupleRawOfIdx p.1 p.2) :=
  ptmLogTupleRawOfIdx.spec
theorem polyTM2_logTupleRawOfIdx : PolyTM2 tmLogTupleRawOfIdx := ptmLogTupleRawOfIdx.poly
attribute [irreducible] tmLogTupleRawOfIdx

private noncomputable def ptmQuadTupleRawOfIdx :
    PTM2 nat3Enc quadTupleRawEnc (fun p => quadTupleRawOfIdx p.1 p.2.1 p.2.2) :=
  let mLd := PTM2.fst natEnc nat2Enc
  let mP := (PTM2.snd natEnc nat2Enc).comp (PTM2.fst natEnc natEnc)
  let mIdx := (PTM2.snd natEnc nat2Enc).comp (PTM2.snd natEnc natEnc)
  let mClog := mP.comp ⟨tmLogTupleCard, polyTM2_logTupleCard⟩
  let mStride := (mClog.pair mClog).comp PTM2.natMul
  let mIdx1 := (mIdx.pair mStride).comp PTM2.natDiv
  let mRem := (mIdx.pair mStride).comp PTM2.natMod
  let m1 := (mLd.pair (mP.pair mIdx1)).comp ⟨tmPhaseTupleRawOfIdx, polyTM2_phaseTupleRawOfIdx⟩
  let m2 := (mP.pair ((mRem.pair mClog).comp PTM2.natDiv)).comp ⟨tmLogTupleRawOfIdx, polyTM2_logTupleRawOfIdx⟩
  let m3 := (mP.pair ((mRem.pair mClog).comp PTM2.natMod)).comp ⟨tmLogTupleRawOfIdx, polyTM2_logTupleRawOfIdx⟩
  (m1.pair (m2.pair m3)).weaken (fun _ => rfl)

/-- `PolyTM2` flat-index decoder `(ℓ_d, (P₁, idx)) ↦ quadTupleRawOfIdx ℓ_d P₁ idx`. -/
noncomputable def tmQuadTupleRawOfIdx :
    TM2Spec nat3Enc quadTupleRawEnc (fun p => quadTupleRawOfIdx p.1 p.2.1 p.2.2) :=
  ptmQuadTupleRawOfIdx.spec
theorem polyTM2_quadTupleRawOfIdx : PolyTM2 tmQuadTupleRawOfIdx := ptmQuadTupleRawOfIdx.poly
attribute [irreducible] tmQuadTupleRawOfIdx

end PrimeDirichletTM2.TM2.BTNEngine
