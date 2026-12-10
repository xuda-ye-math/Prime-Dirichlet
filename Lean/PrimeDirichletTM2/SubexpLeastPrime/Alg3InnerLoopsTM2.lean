import PrimeDirichletTM2.SubexpLeastPrime.Alg3CoreTM2

/-!
# Algorithm 3 Inner Loops: Exponential Doubling and Binary Search (`Alg3InnerLoopsTM2`)

Implements the two inner loops of Paper Algorithm 3 (`Section 6`) on genuine `Turing.FinTM2`
machines, parameterized by `hL : Model.UnconditionalLinnik5` and `O : PiJEvalOracleTM2`:

1. Uniform `tmEvalF30` time/space bounds (`evalF30_uniform_bounds`) for every query `T ≤ 2 p(N, k)`.
2. Pre-test exponential doubling (`tmAlg3Double`): given `(T₀, N, k, F₀)` with `F₀ = F_{30}(T₀ - 1)`,
   doubles `T ← 2 * T` while `F_{30}(T) ≤ F₀` until finding `T_end ≤ 2 p(N, k)` with
   `F_{30}(T_end) > F₀` in `O(M)` evaluations of `tmEvalF30 O`.
3. Exact binary search (`tmAlg3BinSearch`): bisects `[lo, hi]` to locate the exact smallest
   `m* ∈ [lo, hi]` with `F_{30}(m*) > F₀` in `O(M)` evaluations of `tmEvalF30 O`.
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory PrimeDirichletTM2.QuadratureMath
open PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines PrimeDirichletTM2.TM2.BTNEngine

namespace PrimeDirichletTM2.TM2.SubexpLeastPrime

set_option Elab.async false

/-! ## Section 1: Pure-Math Bit-Length & `F_{30}` Monotonicity Helpers -/

/-- Convenience two-branch wrapper around `ArithSubroutines.cond_ts`. -/
lemma cond_ts_both {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {p : α → Bool} {f g : α → β}
    (Mt : TM2Spec ea boolBitEnc p) (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec ea eb g) (a : α)
    {tT sT t₁ s₁ t₂ s₂ : ℕ}
    (hT : Mt.timeOf a ≤ tT ∧ Mt.spaceOf a ≤ sT)
    (h₁ : M₁.timeOf a ≤ t₁ ∧ M₁.spaceOf a ≤ s₁)
    (h₂ : M₂.timeOf a ≤ t₂ ∧ M₂.spaceOf a ≤ s₂) :
    (TM2Spec.cond Mt M₁ M₂).timeOf a ≤
      2 * tT + 2 * (t₁ + t₂) + 6 * (ea a).length + 4 * (eb (if p a then f a else g a)).length + 20 ∧
    (TM2Spec.cond Mt M₁ M₂).spaceOf a ≤
      sT + (s₁ + s₂) + 3 * (ea a).length + 2 * (eb (if p a then f a else g a)).length + 1 :=
  ArithSubroutines.cond_ts Mt M₁ M₂ a hT
    ⟨by split_ifs <;> omega, by split_ifs <;> omega⟩

/-- Upper bit-length parameter for all queries `T ≤ 2 * p(N, k)` under Linnik constant `C₀`. -/
def apMMax (C₀ : ℕ) (x : APInput) : ℕ :=
  6 * x.M + (natEnc (2 * C₀ + 2)).length + 10

lemma two_le_apM (x : APInput) : 2 ≤ x.M := by
  unfold APInput.M bitLen
  have h1 : 1 ≤ Nat.log 2 x.N := Nat.le_log_of_pow_le (by decide) (by simpa using x.hN)
  omega

lemma apMMax_ge (C₀ : ℕ) (x : APInput) : 10 ≤ apMMax C₀ x ∧ x.M ≤ apMMax C₀ x := by
  unfold apMMax; omega

lemma natEnc_len_le_of_lt_pow {a e : ℕ} (h : a < 2 ^ e) : (natEnc a).length ≤ e := by
  by_cases ha : a = 0
  · rw [ha, natEnc_length_zero]; omega
  · have hlog := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) ha).mpr h
    have hle := natEnc_length_le_log2_add_one a
    omega

lemma natEnc_len_le_apMMax {C₀ : ℕ}
    (hC₀ : ∀ N k (hN : 2 ≤ N) (_hk1 : 1 ≤ k) (_hkN : k < N) (hcop : Nat.Coprime k N),
      leastPrimeAP N k hN hcop ≤ C₀ * N ^ 5)
    {x : APInput} {T : ℕ} (hT : T ≤ 2 * leastPrimeOfInput x) :
    (natEnc T).length ≤ 5 * x.M + (natEnc (2 * C₀ + 2)).length + 1 := by
  have hp_le : leastPrimeOfInput x ≤ C₀ * x.N ^ 5 := hC₀ x.N x.k x.hN x.hk1 x.hkN x.hcop
  have hN_lt : x.N < 2 ^ x.M := lt_two_pow_bitLen x.N
  have hC_lt : 2 * C₀ + 2 < 2 ^ (natEnc (2 * C₀ + 2)).length := lt_two_pow_natEnc_length (2 * C₀ + 2)
  have hT_lt : T < 2 ^ (5 * x.M + (natEnc (2 * C₀ + 2)).length + 1) := by
    have hpow5 : x.N ^ 5 < 2 ^ (5 * x.M) := by
      calc x.N ^ 5 < (2 ^ x.M) ^ 5 := Nat.pow_lt_pow_left hN_lt (by decide)
        _ = 2 ^ (5 * x.M) := by rw [← pow_mul, mul_comm]
    have hmul : 2 * (C₀ * x.N ^ 5) < 2 ^ (natEnc (2 * C₀ + 2)).length * 2 ^ (5 * x.M) := by
      have h1 : 2 * C₀ < 2 ^ (natEnc (2 * C₀ + 2)).length := by omega
      calc 2 * (C₀ * x.N ^ 5) = (2 * C₀) * x.N ^ 5 := by ring
        _ ≤ (2 * C₀) * 2 ^ (5 * x.M) := Nat.mul_le_mul_left _ (le_of_lt hpow5)
        _ < 2 ^ (natEnc (2 * C₀ + 2)).length * 2 ^ (5 * x.M) :=
            Nat.mul_lt_mul_of_pos_right h1 (pow_pos (by decide) _)
    calc T ≤ 2 * (C₀ * x.N ^ 5) := by omega
      _ < 2 ^ (natEnc (2 * C₀ + 2)).length * 2 ^ (5 * x.M) := hmul
      _ = 2 ^ ((natEnc (2 * C₀ + 2)).length + 5 * x.M) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (5 * x.M + (natEnc (2 * C₀ + 2)).length + 1) :=
          Nat.pow_le_pow_right (by decide) (by omega)
  exact natEnc_len_le_of_lt_pow hT_lt

lemma f30Query_M_T_le_apMMax {C₀ : ℕ}
    (hC₀ : ∀ N k (hN : 2 ≤ N) (_hk1 : 1 ≤ k) (_hkN : k < N) (hcop : Nat.Coprime k N),
      leastPrimeAP N k hN hcop ≤ C₀ * N ^ 5)
    {x : APInput} {T : ℕ} (hT : T ≤ 2 * leastPrimeOfInput x) :
    let q : F30Query := ⟨T, x.N, x.k, by have := x.hN; omega, x.hkN⟩
    2 ≤ q.M_T ∧ q.M_T ≤ apMMax C₀ x := by
  intro q
  have hTL := natEnc_len_le_apMMax hC₀ hT
  have hNL : (natEnc x.N).length ≤ x.M := natEnc_length_le_log2_add_one x.N
  unfold F30Query.M_T apMMax
  dsimp only [q]
  omega

lemma f30RawFn_len_le_apMMax {C₀ : ℕ}
    (hC₀ : ∀ N k (hN : 2 ≤ N) (_hk1 : 1 ≤ k) (_hkN : k < N) (hcop : Nat.Coprime k N),
      leastPrimeAP N k hN hcop ≤ C₀ * N ^ 5)
    {x : APInput} {T : ℕ} (hT : T ≤ 2 * leastPrimeOfInput x) :
    (rawRatEnc (f30RawFn T x.N x.k)).length ≤ 300 * apMMax C₀ x := by
  have hraw := rawRat_len_le (T := T) (N := x.N) (k := x.k)
  have hq := f30Query_M_T_le_apMMax hC₀ hT
  have hM10 := (apMMax_ge C₀ x).1
  change (rawRatEnc (f30RawFn T x.N x.k)).length ≤ 200 * (max (natEnc x.N).length (natEnc T).length + 2) + 120 at hraw
  change 2 ≤ max (natEnc x.N).length (natEnc T).length + 2 ∧
    max (natEnc x.N).length (natEnc T).length + 2 ≤ apMMax C₀ x at hq
  omega

lemma F30_rat_gt_of_prime_in {T₀ T N k p : ℕ} (hT0 : 2 ≤ T₀) (hp_lo : T₀ ≤ p) (hp_hi : p ≤ T)
    (hp : p.Prime) (hmod : p ≡ k [MOD N]) :
    F30_rat (T₀ - 1) N k < F30_rat T N k := by
  have h1 : F30_rat (T₀ - 1) N k ≤ F30_rat (p - 1) N k := F30_rat_mono N k (by omega)
  have h2 : F30_rat p N k - F30_rat (p - 1) N k = 1 := F30_rat_jump_prime hp hmod
  have h3 : F30_rat p N k ≤ F30_rat T N k := F30_rat_mono N k hp_hi
  linarith

lemma F30_rat_one (N k : ℕ) : F30_rat 1 N k = 0 := by
  rw [F30_rat_eq_sum_primePow]
  have hemp : Finset.Icc 2 1 = ∅ := by ext x; simp
  rw [hemp]; simp

lemma nat_log2_le_apMMax {C₀ : ℕ}
    (hC₀ : ∀ N k (hN : 2 ≤ N) (_hk1 : 1 ≤ k) (_hkN : k < N) (hcop : Nat.Coprime k N),
      leastPrimeAP N k hN hcop ≤ C₀ * N ^ 5)
    (x : APInput) :
    Nat.log 2 (2 * leastPrimeOfInput x) + 1 ≤ apMMax C₀ x := by
  have hTL := natEnc_len_le_apMMax hC₀ (x := x) (T := 2 * leastPrimeOfInput x) le_rfl
  have hp_spec := Nat.find_spec (exists_prime_modEq x.N x.k x.hN x.hcop)
  have hpos : 2 * leastPrimeOfInput x ≠ 0 := by
    have := hp_spec.1.two_le; unfold leastPrimeOfInput leastPrimeAP; omega
  have hlen := natEnc_length_eq_log2_add_one hpos
  unfold apMMax; omega

/-! ## Section 2: Uniform `tmEvalF30` Cost Package under `UnconditionalLinnik5` -/

/-- Canonical `F30Query` from `(x : APInput, T : ℕ)`. -/
def mkF30Query (x : APInput) (T : ℕ) : F30Query :=
  ⟨T, x.N, x.k, by have := x.hN; omega, x.hkN⟩

/-- Packaged uniform `tmEvalF30` time/space bounds valid for every `x : APInput` and every
query `T ≤ 2 * p(N, k)`. -/
structure EvalF30Uniform (hL : Model.UnconditionalLinnik5) (O : PiJEvalOracleTM2) where
  C_eval : ℝ
  hC_eval : 0 < C_eval
  C_sp : ℕ
  d_sp : ℕ
  hC_sp : 1 ≤ C_sp
  hBound : ∀ (x : APInput) (T : ℕ), T ≤ 2 * leastPrimeOfInput x →
    ((tmEvalF30 O).timeOf (mkF30Query x T) : ℝ) ≤
      (2 : ℝ) ^ (C_eval * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
    (tmEvalF30 O).spaceOf (mkF30Query x T) ≤ C_sp * (apMMax (Classical.choose hL) x) ^ d_sp

private theorem evalF30_uniform_exists (hL : Model.UnconditionalLinnik5) (O : PiJEvalOracleTM2) :
    ∃ (C_eval : ℝ), 0 < C_eval ∧ ∃ (C_sp d_sp : ℕ), 1 ≤ C_sp ∧
      ∀ (x : APInput) (T : ℕ), T ≤ 2 * leastPrimeOfInput x →
        ((tmEvalF30 O).timeOf (mkF30Query x T) : ℝ) ≤
          (2 : ℝ) ^ (C_eval * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ))) ∧
        (tmEvalF30 O).spaceOf (mkF30Query x T) ≤ C_sp * (apMMax (Classical.choose hL) x) ^ d_sp := by
  let C₀ := Classical.choose hL
  have hC₀ := Classical.choose_spec hL
  obtain ⟨C_F, d_F, hCF1, hF⟩ := tmEvalF30_cost O
  obtain ⟨C_eval, hCe, hAbs⟩ := subexp_time_absorb C_F d_F O.c_t O.hc_pos 6 ((natEnc (2 * C₀ + 2)).length + 10)
  refine ⟨C_eval, hCe, C_F, d_F, hCF1, fun x T hT => ?_⟩
  have hqM := f30Query_M_T_le_apMMax hC₀.2 hT
  have hcost := hF (mkF30Query x T)
  have hqLe : (mkF30Query x T).M_T ≤ 6 * x.M + ((natEnc (2 * C₀ + 2)).length + 10) := by
    have h : (mkF30Query x T).M_T ≤ apMMax C₀ x := hqM.2
    unfold apMMax at h; omega
  exact ⟨le_trans hcost.1 (hAbs x.M (mkF30Query x T).M_T (two_le_apM x) hqM.1 hqLe),
         le_trans hcost.2 (Nat.mul_le_mul_left C_F (Nat.pow_le_pow_left hqM.2 d_F))⟩

noncomputable def evalF30Uniform (hL : Model.UnconditionalLinnik5) (O : PiJEvalOracleTM2) :
    EvalF30Uniform hL O :=
  let h1 := evalF30_uniform_exists hL O
  let h2 := (Classical.choose_spec h1).2
  let h3 := Classical.choose_spec h2
  ⟨Classical.choose h1, (Classical.choose_spec h1).1,
   Classical.choose h2, Classical.choose h3, (Classical.choose_spec h3).1, (Classical.choose_spec h3).2⟩

/-- Natural-number upper bound on a single `tmEvalF30 O` call at `x : APInput`. -/
noncomputable def evalTimeNat (C_eval : ℝ) (x : APInput) : ℕ :=
  ⌈(2 : ℝ) ^ (C_eval * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ)))⌉₊ + 1

lemma tmEvalF30_timeOf_le_evalTimeNat {hL : Model.UnconditionalLinnik5} {O : PiJEvalOracleTM2}
    (U : EvalF30Uniform hL O) {x : APInput} {T : ℕ} (hT : T ≤ 2 * leastPrimeOfInput x) :
    (tmEvalF30 O).timeOf (mkF30Query x T) ≤ evalTimeNat U.C_eval x := by
  have h1 := (U.hBound x T hT).1
  have h2 : ((tmEvalF30 O).timeOf (mkF30Query x T) : ℝ) ≤
      (⌈(2 : ℝ) ^ (U.C_eval * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ)))⌉₊ : ℝ) :=
    le_trans h1 (Nat.le_ceil _)
  have h3 : (tmEvalF30 O).timeOf (mkF30Query x T) ≤
      ⌈(2 : ℝ) ^ (U.C_eval * (x.M : ℝ) / Real.sqrt (Real.log (x.M : ℝ)))⌉₊ :=
    Nat.cast_le.mp h2
  unfold evalTimeNat; omega

/-! ## Section 3: Pre-Test Exponential Doubling (`tmAlg3Double`) -/

/-- State of Algorithm 3's pre-test exponential doubling loop. -/
structure DoubleSt (C₀ : ℕ) where
  x : APInput
  T₀ : ℕ
  T : ℕ
  F₀ : RawRat
  hT0 : 2 ≤ T₀
  hT0_le : T₀ ≤ leastPrimeOfInput x
  hT_ge : T₀ ≤ T
  hT_le : T ≤ 2 * leastPrimeOfInput x
  hF0_pos : 0 < F₀.2
  hF0_val : rawRatVal F₀ = F30_rat (T₀ - 1) x.N x.k
  hF0_len : (rawRatEnc F₀).length ≤ 300 * apMMax C₀ x

/-- Binary encoding of `DoubleSt`: `((T, (N, k)), F₀)` so `fst` is directly `f30QueryEnc`. -/
def doubleStEnc {C₀ : ℕ} (s : DoubleSt C₀) : List Bool :=
  pairBitEnc (pairBitEnc natEnc nat2Enc) rawRatEnc ((s.T, (s.x.N, s.x.k)), s.F₀)

lemma doubleStEnc_len {C₀ : ℕ}
    (hC₀ : ∀ N k (hN : 2 ≤ N) (_hk1 : 1 ≤ k) (_hkN : k < N) (hcop : Nat.Coprime k N),
      leastPrimeAP N k hN hcop ≤ C₀ * N ^ 5)
    (s : DoubleSt C₀) :
    (doubleStEnc s).length ≤ 400 * apMMax C₀ s.x := by
  have hTL := natEnc_len_le_apMMax hC₀ s.hT_le
  have hNL : (natEnc s.x.N).length ≤ s.x.M := natEnc_length_le_log2_add_one s.x.N
  have hkL : (natEnc s.x.k).length ≤ s.x.M := le_trans (natEnc_length_mono (le_of_lt s.x.hkN)) hNL
  have hF0 := s.hF0_len
  have hM10 := (apMMax_ge C₀ s.x).1
  unfold doubleStEnc
  rw [pairBitEnc_length, pairBitEnc_length, BTNEngine.nat2Enc_len]
  dsimp only
  unfold apMMax at hF0 hM10 ⊢
  omega

def doubleNext {C₀ : ℕ} (s : DoubleSt C₀)
    (h : rawRatLeBool (f30RawFn s.T s.x.N s.x.k) s.F₀ = true) : DoubleSt C₀ where
  x := s.x
  T₀ := s.T₀
  T := 2 * s.T
  F₀ := s.F₀
  hT0 := s.hT0
  hT0_le := s.hT0_le
  hT_ge := by have := s.hT_ge; omega
  hT_le := by
    have hle : F30_rat s.T s.x.N s.x.k ≤ F30_rat (s.T₀ - 1) s.x.N s.x.k := by
      have h1 := (rawRatLeBool_iff (f30RawFn_pos s.T s.x.N s.x.k) s.hF0_pos).mp h
      rwa [f30RawFn_val, s.hF0_val] at h1
    have hp_spec := Nat.find_spec (exists_prime_modEq s.x.N s.x.k s.x.hN s.x.hcop)
    have hgt : F30_rat (s.T₀ - 1) s.x.N s.x.k < F30_rat (leastPrimeOfInput s.x) s.x.N s.x.k :=
      F30_rat_gt_of_prime_in s.hT0 s.hT0_le le_rfl hp_spec.1 hp_spec.2
    have hlt : s.T < leastPrimeOfInput s.x := by
      by_contra hge
      push Not at hge
      have hm := F30_rat_mono s.x.N s.x.k hge
      linarith
    omega
  hF0_pos := s.hF0_pos
  hF0_val := s.hF0_val
  hF0_len := s.hF0_len

noncomputable def doubleMeas {C₀ : ℕ} (s : DoubleSt C₀) : ℕ :=
  Nat.log 2 (2 * leastPrimeOfInput s.x) + 1 - Nat.log 2 s.T

lemma doubleMeas_lt {C₀ : ℕ} (s : DoubleSt C₀)
    (h : rawRatLeBool (f30RawFn s.T s.x.N s.x.k) s.F₀ = true) :
    doubleMeas (doubleNext s h) < doubleMeas s := by
  have hT_pos : s.T ≠ 0 := by have := s.hT0; have := s.hT_ge; omega
  have h2T_le : 2 * s.T ≤ 2 * leastPrimeOfInput s.x := (doubleNext s h).hT_le
  have hlog_mul : Nat.log 2 (2 * s.T) = Nat.log 2 s.T + 1 := by
    rw [mul_comm]; exact Nat.log_mul_base (by decide) hT_pos
  have hlog_le : Nat.log 2 (2 * s.T) ≤ Nat.log 2 (2 * leastPrimeOfInput s.x) :=
    Nat.log_mono_right h2T_le
  unfold doubleMeas doubleNext; dsimp only
  omega

noncomputable def doubleStepFn {C₀ : ℕ} (s : DoubleSt C₀) : DoubleSt C₀ ⊕ ℕ :=
  if h : rawRatLeBool (f30RawFn s.T s.x.N s.x.k) s.F₀ = true then .inl (doubleNext s h) else .inr s.T

noncomputable def doubleFinal {C₀ : ℕ} (s : DoubleSt C₀) : ℕ :=
  if h : rawRatLeBool (f30RawFn s.T s.x.N s.x.k) s.F₀ = true then
    doubleFinal (doubleNext s h)
  else s.T
termination_by doubleMeas s
decreasing_by exact doubleMeas_lt s h

lemma doubleFinal_spec {C₀ : ℕ} (s : DoubleSt C₀) :
    s.T ≤ doubleFinal s ∧ doubleFinal s ≤ 2 * leastPrimeOfInput s.x ∧
    F30_rat (s.T₀ - 1) s.x.N s.x.k < F30_rat (doubleFinal s) s.x.N s.x.k := by
  unfold doubleFinal
  split_ifs with h
  · have ih := doubleFinal_spec (doubleNext s h)
    refine ⟨le_trans (by dsimp [doubleNext]; omega) ih.1, ih.2.1, ih.2.2⟩
  · refine ⟨le_rfl, s.hT_le, ?_⟩
    have hnot : ¬ (rawRatVal (f30RawFn s.T s.x.N s.x.k) ≤ rawRatVal s.F₀) := by
      intro hle
      exact h ((rawRatLeBool_iff (f30RawFn_pos s.T s.x.N s.x.k) s.hF0_pos).mpr hle)
    rw [f30RawFn_val, s.hF0_val] at hnot
    exact lt_of_not_ge hnot
termination_by doubleMeas s
decreasing_by exact doubleMeas_lt s h

lemma doubleFinal_eq_next {C₀ : ℕ} (s : DoubleSt C₀)
    (h : rawRatLeBool (f30RawFn s.T s.x.N s.x.k) s.F₀ = true) :
    doubleFinal (doubleNext s h) = doubleFinal s := by
  conv_rhs => unfold doubleFinal
  simp [h]

lemma doubleFinal_eq_halt {C₀ : ℕ} (s : DoubleSt C₀)
    (h : rawRatLeBool (f30RawFn s.T s.x.N s.x.k) s.F₀ ≠ true) :
    s.T = doubleFinal s := by
  conv_rhs => unfold doubleFinal
  simp [h]
private abbrev DoubleRaw := (ℕ × (ℕ × ℕ)) × RawRat
private abbrev doubleRawEnc : DoubleRaw → List Bool :=
  pairBitEnc (pairBitEnc natEnc nat2Enc) rawRatEnc

private noncomputable def ptmDoubleNextRaw :
    PTM2 doubleRawEnc (sumBitEnc doubleRawEnc natEnc) (fun r => .inl ((2 * r.1.1, r.1.2), r.2)) :=
  let mQ := PTM2.fst (pairBitEnc natEnc nat2Enc) rawRatEnc
  let mT := mQ.comp (PTM2.fst natEnc nat2Enc)
  let mNK := mQ.comp (PTM2.snd natEnc nat2Enc)
  let mF := PTM2.snd (pairBitEnc natEnc nat2Enc) rawRatEnc
  (((mT.comp PTM2.natShiftL1).pair mNK).pair mF).comp (PTM2.inl doubleRawEnc natEnc)
attribute [irreducible] ptmDoubleNextRaw

private noncomputable def ptmDoubleHaltRaw :
    PTM2 doubleRawEnc (sumBitEnc doubleRawEnc natEnc) (fun r => .inr r.1.1) :=
  let mQ := PTM2.fst (pairBitEnc natEnc nat2Enc) rawRatEnc
  (mQ.comp (PTM2.fst natEnc nat2Enc)).comp (PTM2.inr doubleRawEnc natEnc)
attribute [irreducible] ptmDoubleHaltRaw

private noncomputable def tmDoubleStep {C₀ : ℕ} (O : PiJEvalOracleTM2) :
    TM2Spec (doubleStEnc (C₀ := C₀)) (sumBitEnc (doubleStEnc (C₀ := C₀)) natEnc) doubleStepFn :=
  let toQ : DoubleSt C₀ → F30Query := fun s => mkF30Query s.x s.T
  let mQ : TM2Spec doubleStEnc f30QueryEnc toQ :=
    tmReencOut (tmComap (TM2Spec.fst (pairBitEnc natEnc nat2Enc) rawRatEnc)
      (fun s : DoubleSt C₀ => ((s.T, (s.x.N, s.x.k)), s.F₀)) (fun _ => rfl))
      toQ (fun _ => rfl)
  let mF0 : TM2Spec doubleStEnc rawRatEnc (fun s : DoubleSt C₀ => s.F₀) :=
    tmComap (TM2Spec.snd (pairBitEnc natEnc nat2Enc) rawRatEnc)
      (fun s : DoubleSt C₀ => ((s.T, (s.x.N, s.x.k)), s.F₀)) (fun _ => rfl)
  let mEval := TM2Spec.comp mQ (tmEvalF30 O)
  let mTest := TM2Spec.comp (TM2Spec.pair mEval mF0) ptmRawRatLe.spec
  let mNext := tmComap ptmDoubleNextRaw.spec (fun s : DoubleSt C₀ => ((s.T, (s.x.N, s.x.k)), s.F₀)) (fun _ => rfl)
  let mHalt := tmComap ptmDoubleHaltRaw.spec (fun s : DoubleSt C₀ => ((s.T, (s.x.N, s.x.k)), s.F₀)) (fun _ => rfl)
  tmReencOut (TM2Spec.cond mTest mNext mHalt) doubleStepFn (fun s => by
    dsimp only [doubleStepFn, doubleNext, toQ, mkF30Query]
    by_cases h : rawRatLeBool (f30RawFn s.T s.x.N s.x.k) s.F₀ = true
    · simp [h, sumBitEnc, doubleStEnc, doubleRawEnc]
    · simp [h, sumBitEnc])
attribute [irreducible] tmDoubleStep

private lemma tmDoubleStep_cost (hL : Model.UnconditionalLinnik5) (O : PiJEvalOracleTM2) :
    ∃ (C d : ℕ), 1 ≤ C ∧ ∀ s : DoubleSt (Classical.choose hL),
      (tmDoubleStep O).timeOf s ≤
        16 * evalTimeNat (evalF30Uniform hL O).C_eval s.x + C * (apMMax (Classical.choose hL) s.x) ^ d ∧
      (tmDoubleStep O).spaceOf s ≤
        C * (apMMax (Classical.choose hL) s.x) ^ d := by
  let C₀ := Classical.choose hL
  have hC₀ := Classical.choose_spec hL
  let U := evalF30Uniform hL O
  obtain ⟨Cle, dle, hLe⟩ := ptmRawRatLe.poly
  obtain ⟨Cn, dn, hNext⟩ := ptmDoubleNextRaw.poly
  obtain ⟨Ch, dh, hHalt⟩ := ptmDoubleHaltRaw.poly
  let D := max (max U.d_sp dle) (max dn dh) + 2
  let C := 10 ^ 6 * (U.C_sp + Cle * 2000 ^ D + Cn * 2000 ^ D + Ch * 2000 ^ D + 1000)
  refine ⟨C, D, Nat.mul_pos (by decide) (by omega), fun s => ?_⟩
  set M := apMMax C₀ s.x
  have hM10 : 10 ≤ M := (apMMax_ge C₀ s.x).1
  have hM1 : 1 ≤ M := by omega
  have hSL : (doubleStEnc s).length ≤ 400 * M := doubleStEnc_len hC₀.2 s
  have hFL : (rawRatEnc (f30RawFn s.T s.x.N s.x.k)).length ≤ 300 * M := f30RawFn_len_le_apMMax hC₀.2 s.hT_le
  have hF0L : (rawRatEnc s.F₀).length ≤ 300 * M := s.hF0_len
  have hQL : (f30QueryEnc ⟨s.T, s.x.N, s.x.k, by have := s.x.hN; omega, s.x.hkN⟩).length ≤ 400 * M := by
    have h1 : (pairBitEnc (pairBitEnc natEnc nat2Enc) rawRatEnc ((s.T, (s.x.N, s.x.k)), s.F₀)).length =
        2 * (pairBitEnc natEnc nat2Enc (s.T, (s.x.N, s.x.k))).length + 2 + (rawRatEnc s.F₀).length :=
      pairBitEnc_length _ _ _
    change (pairBitEnc natEnc nat2Enc (s.T, (s.x.N, s.x.k))).length ≤ 400 * M
    unfold doubleStEnc at hSL; omega
  have hPow : ∀ (L deg : ℕ), L + 1 ≤ 2000 * M → deg ≤ D → (L + 1) ^ deg ≤ 2000 ^ D * M ^ D := fun L deg hL hdeg => by
    calc (L + 1) ^ deg ≤ (2000 * M) ^ deg := Nat.pow_le_pow_left hL deg
      _ ≤ (2000 * M) ^ D := Nat.pow_le_pow_right (by omega) hdeg
      _ = 2000 ^ D * M ^ D := mul_pow 2000 M D
  have hLeB := hLe (f30RawFn s.T s.x.N s.x.k, s.F₀)
  have hLeP : (pairBitEnc rawRatEnc rawRatEnc (f30RawFn s.T s.x.N s.x.k, s.F₀)).length + 1 ≤ 2000 * M := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hLePow := hPow _ dle hLeP (by dsimp only [D]; omega)
  have hNextB := hNext ((s.T, (s.x.N, s.x.k)), s.F₀)
  have hNextPow := hPow (doubleRawEnc ((s.T, (s.x.N, s.x.k)), s.F₀)).length dn (by change (doubleStEnc s).length + 1 ≤ 2000 * M; omega) (by dsimp only [D]; omega)
  have hHaltB := hHalt ((s.T, (s.x.N, s.x.k)), s.F₀)
  have hHaltPow := hPow (doubleRawEnc ((s.T, (s.x.N, s.x.k)), s.F₀)).length dh (by change (doubleStEnc s).length + 1 ≤ 2000 * M; omega) (by dsimp only [D]; omega)
  have hEvalT := tmEvalF30_timeOf_le_evalTimeNat U s.hT_le
  have hEvalS := (U.hBound s.x s.T s.hT_le).2
  have hUsp : U.C_sp * M ^ U.d_sp ≤ U.C_sp * M ^ D :=
    Nat.mul_le_mul_left U.C_sp (Nat.pow_le_pow_right hM1 (by dsimp only [D]; omega))
  have hMD : M ≤ M ^ D := by simpa [pow_one] using Nat.pow_le_pow_right hM1 (show 1 ≤ D by dsimp only [D]; omega)
  have hOutL : (sumBitEnc doubleRawEnc natEnc (if rawRatLeBool (f30RawFn s.T s.x.N s.x.k) s.F₀ then
      .inl ((2 * s.T, (s.x.N, s.x.k)), s.F₀) else .inr s.T)).length ≤ 500 * M := by
    split_ifs
    · simp only [sumBitEnc, List.length_cons, doubleRawEnc]
      rw [pairBitEnc_length, pairBitEnc_length, BTNEngine.nat2Enc_len]; dsimp only
      have h2TL : (natEnc (2 * s.T)).length ≤ (natEnc s.T).length + 2 := by
        have := natEnc_length_mul_le 2 s.T
        have h2 : (natEnc 2).length = 2 := by decide
        omega
      have hNL : (natEnc s.x.N).length ≤ s.x.M := natEnc_length_le_log2_add_one s.x.N
      have hkL : (natEnc s.x.k).length ≤ s.x.M := le_trans (natEnc_length_mono (le_of_lt s.x.hkN)) hNL
      have hTL := natEnc_len_le_apMMax hC₀.2 s.hT_le
      unfold M apMMax at hF0L hM10 ⊢; dsimp only [C₀] at *; omega
    · simp only [sumBitEnc, List.length_cons]
      have hTL := natEnc_len_le_apMMax hC₀.2 s.hT_le
      unfold M apMMax; dsimp only [C₀] at *; omega
  unfold tmDoubleStep
  rw [tmReencOut_timeOf, tmReencOut_spaceOf]
  have hFstTS : (tmComap (TM2Spec.fst (pairBitEnc natEnc nat2Enc) rawRatEnc)
      (fun s : DoubleSt C₀ => ((s.T, (s.x.N, s.x.k)), s.F₀)) (fun _ => rfl)).timeOf s ≤ 3200 * M + 10 ∧
      (tmComap (TM2Spec.fst (pairBitEnc natEnc nat2Enc) rawRatEnc)
      (fun s : DoubleSt C₀ => ((s.T, (s.x.N, s.x.k)), s.F₀)) (fun _ => rfl)).spaceOf s ≤ 800 * M + 4 := by
    rw [tmComap_timeOf, tmComap_spaceOf]
    have ht := tm2Spec_fst_timeOf (pairBitEnc natEnc nat2Enc) rawRatEnc ((s.T, (s.x.N, s.x.k)), s.F₀)
    have hs := tm2Spec_fst_spaceOf (pairBitEnc natEnc nat2Enc) rawRatEnc ((s.T, (s.x.N, s.x.k)), s.F₀)
    change (doubleStEnc s).length ≤ 400 * M at hSL
    unfold doubleStEnc at hSL; rw [pairBitEnc_length] at hSL; dsimp only at ht hs hSL; omega
  have hSndTS : (tmComap (TM2Spec.snd (pairBitEnc natEnc nat2Enc) rawRatEnc)
      (fun s : DoubleSt C₀ => ((s.T, (s.x.N, s.x.k)), s.F₀)) (fun _ => rfl)).timeOf s ≤ 3200 * M + 10 ∧
      (tmComap (TM2Spec.snd (pairBitEnc natEnc nat2Enc) rawRatEnc)
      (fun s : DoubleSt C₀ => ((s.T, (s.x.N, s.x.k)), s.F₀)) (fun _ => rfl)).spaceOf s ≤ 1200 * M + 4 := by
    rw [tmComap_timeOf, tmComap_spaceOf]
    have ht := tm2Spec_snd_timeOf (pairBitEnc natEnc nat2Enc) rawRatEnc ((s.T, (s.x.N, s.x.k)), s.F₀)
    have hs := tm2Spec_snd_spaceOf (pairBitEnc natEnc nat2Enc) rawRatEnc ((s.T, (s.x.N, s.x.k)), s.F₀)
    change (doubleStEnc s).length ≤ 400 * M at hSL
    unfold doubleStEnc at hSL; rw [pairBitEnc_length] at hSL; dsimp only at ht hs hSL; omega
  have hEvalTS := ArithSubroutines.comp_ts
    (tmReencOut (tmComap (TM2Spec.fst (pairBitEnc natEnc nat2Enc) rawRatEnc)
      (fun s : DoubleSt C₀ => ((s.T, (s.x.N, s.x.k)), s.F₀)) (fun _ => rfl))
      (fun s : DoubleSt C₀ => mkF30Query s.x s.T) (fun _ => rfl))
    (tmEvalF30 O) s
    (by dsimp only [tmReencOut]; exact hFstTS)
    ⟨hEvalT, le_trans hEvalS hUsp⟩
  have hPairTS := ArithSubroutines.pair_ts _ _ s hEvalTS hSndTS
  have hTestTS := ArithSubroutines.comp_ts _ ptmRawRatLe.spec s hPairTS
    ⟨le_trans hLeB.1 (Nat.mul_le_mul_left Cle hLePow), le_trans hLeB.2 (Nat.mul_le_mul_left Cle hLePow)⟩
  have hCondTS := cond_ts_both _
    (tmComap ptmDoubleNextRaw.spec (fun s : DoubleSt C₀ => ((s.T, (s.x.N, s.x.k)), s.F₀)) (fun _ => rfl))
    (tmComap ptmDoubleHaltRaw.spec (fun s : DoubleSt C₀ => ((s.T, (s.x.N, s.x.k)), s.F₀)) (fun _ => rfl))
    s hTestTS
    (by rw [tmComap_timeOf, tmComap_spaceOf]; exact ⟨le_trans hNextB.1 (Nat.mul_le_mul_left Cn hNextPow), le_trans hNextB.2 (Nat.mul_le_mul_left Cn hNextPow)⟩)
    (by rw [tmComap_timeOf, tmComap_spaceOf]; exact ⟨le_trans hHaltB.1 (Nat.mul_le_mul_left Ch hHaltPow), le_trans hHaltB.2 (Nat.mul_le_mul_left Ch hHaltPow)⟩)
  have hCM : C * M ^ D = 10 ^ 6 * (U.C_sp * M ^ D) + 10 ^ 6 * (Cle * (2000 ^ D * M ^ D)) +
      10 ^ 6 * (Cn * (2000 ^ D * M ^ D)) + 10 ^ 6 * (Ch * (2000 ^ D * M ^ D)) + 10 ^ 9 * M ^ D := by
    dsimp only [C]; ring
  have hPairFL : (pairBitEnc rawRatEnc rawRatEnc (f30RawFn s.T s.x.N s.x.k, s.F₀)).length ≤ 1000 * M := by
    rw [pairBitEnc_length]; dsimp only; omega
  dsimp only [mkF30Query] at hTestTS hPairTS hCondTS hEvalTS
  dsimp only [doubleStEnc, doubleRawEnc, boolBitEnc, List.length_singleton] at hSL hOutL hCondTS ⊢
  by_cases hbr : rawRatLeBool (f30RawFn s.T s.x.N s.x.k) s.F₀ = true
  · simp only [hbr, ↓reduceIte] at hOutL hCondTS
    change _ ≤ 16 * evalTimeNat U.C_eval s.x + C * M ^ D ∧ _ ≤ C * M ^ D
    exact ⟨le_trans hCondTS.1 (by omega), le_trans hCondTS.2 (by omega)⟩
  · simp only [hbr, Bool.false_eq_true, ↓reduceIte] at hOutL hCondTS
    change _ ≤ 16 * evalTimeNat U.C_eval s.x + C * M ^ D ∧ _ ≤ C * M ^ D
    exact ⟨le_trans hCondTS.1 (by omega), le_trans hCondTS.2 (by omega)⟩

/-- Pre-test exponential doubling loop of Paper Algorithm 3 on `FinTM2`. -/
noncomputable def tmAlg3Double (hL : Model.UnconditionalLinnik5) (O : PiJEvalOracleTM2) :
    TM2Spec (doubleStEnc (C₀ := Classical.choose hL)) natEnc doubleFinal :=
  let C₀ := Classical.choose hL
  let U := evalF30Uniform hL O
  let hS := tmDoubleStep_cost hL O
  let Cs := Classical.choose hS
  let ds := Classical.choose (Classical.choose_spec hS)
  let tStep := fun s : DoubleSt C₀ =>
    4 * (16 * evalTimeNat U.C_eval s.x + Cs * (apMMax C₀ s.x) ^ ds) + 10000 * apMMax C₀ s.x + 100
  let sStep := fun s : DoubleSt C₀ =>
    Cs * (apMMax C₀ s.x) ^ ds + 2000 * apMMax C₀ s.x + 100
  tmLoopBounded doubleFinal (tmDoubleStep O)
    (fun s => (apMMax C₀ s.x + 2) * tStep s)
    (fun s => sStep s)
    (fun s0 => by
      have hC₀ := Classical.choose_spec hL
      have hS_spec := (Classical.choose_spec (Classical.choose_spec hS)).2
      refine loopTrace_of_measure_le
        (fun s : DoubleSt C₀ => s.x = s0.x)
        doubleMeas doubleFinal
        (apMMax C₀ s0.x + 2) (tStep s0) (sStep s0)
        (fun s hsx => by
          have hstep := hS_spec s
          have hSL := doubleStEnc_len hC₀.2 s
          have hOutL : (natEnc s.T).length ≤ apMMax C₀ s.x := by
            have := natEnc_len_le_apMMax hC₀.2 s.hT_le; unfold apMMax; dsimp only [C₀]; omega
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [doubleStepFn, tStep, U, C₀, Cs, ds] at hstep hSL hOutL ⊢
            split_ifs with h <;> dsimp only
            · have hNL : (doubleStEnc (doubleNext s h)).length ≤ 400 * apMMax (Classical.choose hL) s.x :=
                doubleStEnc_len hC₀.2 (doubleNext s h)
              rw [hsx] at hstep hSL hNL; omega
            · rw [hsx] at hstep hSL hOutL; omega
          · dsimp only [doubleStepFn, sStep, U, C₀, Cs, ds] at hstep hSL hOutL ⊢
            split_ifs with h <;> dsimp only
            · have hNL : (doubleStEnc (doubleNext s h)).length ≤ 400 * apMMax (Classical.choose hL) s.x :=
                doubleStEnc_len hC₀.2 (doubleNext s h)
              rw [hsx] at hstep hSL hNL; omega
            · rw [hsx] at hstep hSL hOutL; omega
          · dsimp only [doubleStepFn]
            split_ifs with h
            · exact ⟨hsx, doubleFinal_eq_next s h, doubleMeas_lt s h⟩
            · exact doubleFinal_eq_halt s h)
        s0 rfl
        (by
          have hlog := nat_log2_le_apMMax hC₀.2 s0.x
          unfold doubleMeas; dsimp only [C₀]; omega))
attribute [irreducible] tmAlg3Double

theorem tmAlg3Double_cost (hL : Model.UnconditionalLinnik5) (O : PiJEvalOracleTM2) :
    ∃ (C d : ℕ), 1 ≤ C ∧ ∀ s : DoubleSt (Classical.choose hL),
      (tmAlg3Double hL O).timeOf s ≤
        C * (apMMax (Classical.choose hL) s.x) ^ d * evalTimeNat (evalF30Uniform hL O).C_eval s.x ∧
      (tmAlg3Double hL O).spaceOf s ≤
        C * (apMMax (Classical.choose hL) s.x) ^ d := by
  let C₀ := Classical.choose hL
  have hC₀ := Classical.choose_spec hL
  let U := evalF30Uniform hL O
  let hS := tmDoubleStep_cost hL O
  let Cs := Classical.choose hS
  let ds := Classical.choose (Classical.choose_spec hS)
  let D := ds + 3
  let C := 1000 * (Cs + 10000)
  refine ⟨C, D, Nat.mul_pos (by decide) (by omega), fun s => ?_⟩
  set M := apMMax (Classical.choose hL) s.x
  set E := evalTimeNat (evalF30Uniform hL O).C_eval s.x
  have hM10 : 10 ≤ M := (apMMax_ge (Classical.choose hL) s.x).1
  have hSL : (doubleStEnc s).length ≤ 400 * M := doubleStEnc_len hC₀.2 s
  have hFinL : (natEnc (doubleFinal s)).length ≤ M := by
    have := natEnc_len_le_apMMax hC₀.2 (doubleFinal_spec s).2.1
    unfold M apMMax; omega
  have hE1 : 1 ≤ E := by dsimp only [E]; unfold evalTimeNat; omega
  have hMds : M ^ ds * M ≤ M ^ D := by
    have h1 : M ^ ds * M = M ^ (ds + 1) := (pow_succ M ds).symm
    rw [h1]; exact Nat.pow_le_pow_right (by omega) (by dsimp only [D]; omega)
  have hM2 : M * M ≤ M ^ D := by
    have h1 : M * M = M ^ 2 := (sq M).symm
    rw [h1]; exact Nat.pow_le_pow_right (by omega) (by dsimp only [D]; omega)
  have hM1 : M ≤ M ^ D := by
    have h1 : 1 ≤ D := by dsimp only [D]; omega
    simpa [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ M) h1
  have hMds_le : M ^ ds ≤ M ^ D := Nat.pow_le_pow_right (by omega) (by dsimp only [D]; omega)
  have h1MD : 1 ≤ M ^ D := Nat.one_le_pow _ _ (by omega)
  have hM2E : (M + 2) * (64 * E + 4 * (Cs * M ^ ds) + 10000 * M + 100) ≤
      (8 * Cs + 21000) * M ^ D * E := by
    have hM2_le : M + 2 ≤ 2 * M := by omega
    have h1 : (M + 2) * E ≤ 2 * M ^ D * E := Nat.mul_le_mul_right E (by omega)
    have h2 : (M + 2) * (Cs * M ^ ds) ≤ 2 * Cs * M ^ D * E := by
      have ha : (M + 2) * (Cs * M ^ ds) ≤ 2 * Cs * M ^ D := by
        calc (M + 2) * (Cs * M ^ ds) ≤ (2 * M) * (Cs * M ^ ds) := Nat.mul_le_mul_right _ hM2_le
          _ = 2 * Cs * (M ^ ds * M) := by ring
          _ ≤ 2 * Cs * M ^ D := Nat.mul_le_mul_left _ hMds
      exact le_trans ha (Nat.le_mul_of_pos_right _ hE1)
    have h3 : (M + 2) * M ≤ 2 * M ^ D * E := by
      have ha : (M + 2) * M ≤ 2 * M ^ D := by nlinarith
      exact le_trans ha (Nat.le_mul_of_pos_right _ hE1)
    have h4 : (M + 2) * 100 ≤ 200 * M ^ D * E := by
      have ha : (M + 2) * 100 ≤ 200 * M ^ D := by omega
      exact le_trans ha (Nat.le_mul_of_pos_right _ hE1)
    nlinarith
  have h1000 : C * M ^ D = 1000 * (Cs * M ^ D) + 10 ^ 7 * M ^ D := by dsimp only [C]; ring
  have h1000E : C * M ^ D * E = 1000 * (Cs * M ^ D * E) + 10 ^ 7 * (M ^ D * E) := by rw [h1000]; ring
  unfold tmAlg3Double
  dsimp only [tmLoopBounded, TM2Spec.weaken]
  change 4 * (doubleStEnc s).length +
      (M + 2) * (4 * (16 * E + Cs * M ^ ds) + 10000 * M + 100) +
      4 * (natEnc (doubleFinal s)).length + 14 ≤ C * M ^ D * E ∧
    max (Cs * M ^ ds + 2000 * M + 100) (max (doubleStEnc s).length (natEnc (doubleFinal s)).length) + 1 +
      (doubleStEnc s).length + (natEnc (doubleFinal s)).length ≤ C * M ^ D
  have h4SL : 4 * (doubleStEnc s).length + 4 * (natEnc (doubleFinal s)).length + 14 ≤ 10000 * (M ^ D * E) := by
    have : 4 * (doubleStEnc s).length + 4 * (natEnc (doubleFinal s)).length + 14 ≤ 10000 * M ^ D := by omega
    exact le_trans this (Nat.mul_le_mul_left 10000 (Nat.le_mul_of_pos_right (M ^ D) hE1))
  constructor
  · have hEq : 4 * (16 * E + Cs * M ^ ds) + 10000 * M + 100 = 64 * E + 4 * (Cs * M ^ ds) + 10000 * M + 100 := by ring
    rw [hEq]
    have h8 : (8 * Cs + 21000) * M ^ D * E = 8 * (Cs * M ^ D * E) + 21000 * (M ^ D * E) := by ring
    omega
  · have : Cs * M ^ ds ≤ Cs * M ^ D := Nat.mul_le_mul_left Cs hMds_le
    omega

/-! ## Section 4: Exact Binary Search (`tmAlg3BinSearch`) -/

/-- State of Algorithm 3's binary search loop locating the least `m* ∈ [lo, hi]` with `F_{30}(m*) > F₀`. -/
structure BinSt (C₀ : ℕ) where
  x : APInput
  T₀ : ℕ
  lo : ℕ
  hi : ℕ
  F₀ : RawRat
  hT0 : 2 ≤ T₀
  hlo_ge : T₀ ≤ lo
  hlo_le : lo ≤ hi
  hhi_le : hi ≤ 2 * leastPrimeOfInput x
  hF0_pos : 0 < F₀.2
  hF0_val : rawRatVal F₀ = F30_rat (T₀ - 1) x.N x.k
  hF0_len : (rawRatEnc F₀).length ≤ 300 * apMMax C₀ x
  hlo_sat : F30_rat (lo - 1) x.N x.k ≤ F30_rat (T₀ - 1) x.N x.k
  hhi_sat : F30_rat (T₀ - 1) x.N x.k < F30_rat hi x.N x.k

def binStEnc {C₀ : ℕ} (s : BinSt C₀) : List Bool :=
  pairBitEnc nat2Enc (pairBitEnc nat2Enc rawRatEnc) ((s.lo, s.hi), ((s.x.N, s.x.k), s.F₀))

lemma binStEnc_len {C₀ : ℕ}
    (hC₀ : ∀ N k (hN : 2 ≤ N) (_hk1 : 1 ≤ k) (_hkN : k < N) (hcop : Nat.Coprime k N),
      leastPrimeAP N k hN hcop ≤ C₀ * N ^ 5)
    (s : BinSt C₀) :
    (binStEnc s).length ≤ 400 * apMMax C₀ s.x := by
  have hloL := natEnc_len_le_apMMax hC₀ (le_trans s.hlo_le s.hhi_le)
  have hhiL := natEnc_len_le_apMMax hC₀ s.hhi_le
  have hNL : (natEnc s.x.N).length ≤ s.x.M := natEnc_length_le_log2_add_one s.x.N
  have hkL : (natEnc s.x.k).length ≤ s.x.M := le_trans (natEnc_length_mono (le_of_lt s.x.hkN)) hNL
  have hF0 := s.hF0_len
  have hM10 := (apMMax_ge C₀ s.x).1
  unfold binStEnc
  rw [pairBitEnc_length, BTNEngine.nat2Enc_len, pairBitEnc_length, BTNEngine.nat2Enc_len]
  dsimp only
  unfold apMMax at hF0 hM10 ⊢
  omega

def binMeas {C₀ : ℕ} (s : BinSt C₀) : ℕ :=
  if s.hi ≤ s.lo then 0 else Nat.log 2 (s.hi - s.lo) + 1

private lemma binMeas_lt_of_le_half {d d' : ℕ} (_hd : 1 ≤ d) (h : d' ≤ d / 2) :
    (if d' = 0 then 0 else Nat.log 2 d' + 1) < Nat.log 2 d + 1 := by
  split_ifs with h0
  · omega
  · have h2d' : d' * 2 ≤ d := by omega
    have hlog : Nat.log 2 d' + 1 = Nat.log 2 (d' * 2) := (Nat.log_mul_base (by decide) h0).symm
    have hmono : Nat.log 2 (d' * 2) ≤ Nat.log 2 d := Nat.log_mono_right h2d'
    omega

def binNextRight {C₀ : ℕ} (s : BinSt C₀) (hlt : ¬ (s.hi ≤ s.lo))
    (hle : rawRatLeBool (f30RawFn ((s.lo + s.hi) / 2) s.x.N s.x.k) s.F₀ = true) : BinSt C₀ where
  x := s.x; T₀ := s.T₀; lo := (s.lo + s.hi) / 2 + 1; hi := s.hi; F₀ := s.F₀
  hT0 := s.hT0
  hlo_ge := by have := s.hlo_ge; omega
  hlo_le := by omega
  hhi_le := s.hhi_le
  hF0_pos := s.hF0_pos; hF0_val := s.hF0_val; hF0_len := s.hF0_len
  hlo_sat := by
    have h1 := (rawRatLeBool_iff (f30RawFn_pos ((s.lo + s.hi) / 2) s.x.N s.x.k) s.hF0_pos).mp hle
    rw [f30RawFn_val, s.hF0_val] at h1
    simpa using h1
  hhi_sat := s.hhi_sat

def binNextLeft {C₀ : ℕ} (s : BinSt C₀) (hlt : ¬ (s.hi ≤ s.lo))
    (hgt : rawRatLeBool (f30RawFn ((s.lo + s.hi) / 2) s.x.N s.x.k) s.F₀ ≠ true) : BinSt C₀ where
  x := s.x; T₀ := s.T₀; lo := s.lo; hi := (s.lo + s.hi) / 2; F₀ := s.F₀
  hT0 := s.hT0
  hlo_ge := s.hlo_ge
  hlo_le := by omega
  hhi_le := by have := s.hhi_le; omega
  hF0_pos := s.hF0_pos; hF0_val := s.hF0_val; hF0_len := s.hF0_len
  hlo_sat := s.hlo_sat
  hhi_sat := by
    have hnot : ¬ (rawRatVal (f30RawFn ((s.lo + s.hi) / 2) s.x.N s.x.k) ≤ rawRatVal s.F₀) := by
      intro h1; exact hgt ((rawRatLeBool_iff (f30RawFn_pos _ _ _) s.hF0_pos).mpr h1)
    rw [f30RawFn_val, s.hF0_val] at hnot
    exact lt_of_not_ge hnot

lemma binMeas_lt_right {C₀ : ℕ} (s : BinSt C₀) (hlt : ¬ (s.hi ≤ s.lo))
    (hle : rawRatLeBool (f30RawFn ((s.lo + s.hi) / 2) s.x.N s.x.k) s.F₀ = true) :
    binMeas (binNextRight s hlt hle) < binMeas s := by
  unfold binMeas binNextRight; dsimp only
  simp only [hlt, ↓reduceIte]
  have h1 := binMeas_lt_of_le_half (d := s.hi - s.lo) (d' := s.hi - ((s.lo + s.hi) / 2 + 1)) (by omega) (by omega)
  by_cases h0 : s.hi ≤ (s.lo + s.hi) / 2 + 1
  · simp [h0]
  · have hne : s.hi - ((s.lo + s.hi) / 2 + 1) ≠ 0 := by omega
    simp only [h0, ↓reduceIte, hne] at h1 ⊢; exact h1

lemma binMeas_lt_left {C₀ : ℕ} (s : BinSt C₀) (hlt : ¬ (s.hi ≤ s.lo))
    (hgt : rawRatLeBool (f30RawFn ((s.lo + s.hi) / 2) s.x.N s.x.k) s.F₀ ≠ true) :
    binMeas (binNextLeft s hlt hgt) < binMeas s := by
  unfold binMeas binNextLeft; dsimp only
  simp only [hlt, ↓reduceIte]
  have h1 := binMeas_lt_of_le_half (d := s.hi - s.lo) (d' := (s.lo + s.hi) / 2 - s.lo) (by omega) (by omega)
  by_cases h0 : (s.lo + s.hi) / 2 ≤ s.lo
  · simp [h0]
  · have hne : (s.lo + s.hi) / 2 - s.lo ≠ 0 := by omega
    simp only [h0, ↓reduceIte, hne] at h1 ⊢; exact h1

noncomputable def binStepFn {C₀ : ℕ} (s : BinSt C₀) : BinSt C₀ ⊕ ℕ :=
  if hlt : s.hi ≤ s.lo then .inr s.lo
  else if hle : rawRatLeBool (f30RawFn ((s.lo + s.hi) / 2) s.x.N s.x.k) s.F₀ = true then
    .inl (binNextRight s hlt hle)
  else
    .inl (binNextLeft s hlt hle)

noncomputable def binFinal {C₀ : ℕ} (s : BinSt C₀) : ℕ :=
  if hlt : s.hi ≤ s.lo then s.lo
  else if hle : rawRatLeBool (f30RawFn ((s.lo + s.hi) / 2) s.x.N s.x.k) s.F₀ = true then
    binFinal (binNextRight s hlt hle)
  else
    binFinal (binNextLeft s hlt hle)
termination_by binMeas s
decreasing_by
  · exact binMeas_lt_right s hlt hle
  · exact binMeas_lt_left s hlt hle

lemma binFinal_spec {C₀ : ℕ} (s : BinSt C₀) :
    s.lo ≤ binFinal s ∧ binFinal s ≤ s.hi ∧
    F30_rat (binFinal s - 1) s.x.N s.x.k ≤ F30_rat (s.T₀ - 1) s.x.N s.x.k ∧
    F30_rat (s.T₀ - 1) s.x.N s.x.k < F30_rat (binFinal s) s.x.N s.x.k := by
  unfold binFinal
  split_ifs with hlt hle
  · have heq : s.lo = s.hi := by have := s.hlo_le; omega
    refine ⟨le_rfl, s.hlo_le, s.hlo_sat, heq ▸ s.hhi_sat⟩
  · have ih := binFinal_spec (binNextRight s hlt hle)
    exact ⟨le_trans (by dsimp [binNextRight]; omega) ih.1, ih.2.1, ih.2.2.1, ih.2.2.2⟩
  · have ih := binFinal_spec (binNextLeft s hlt hle)
    exact ⟨ih.1, le_trans ih.2.1 (by dsimp [binNextLeft]; omega), ih.2.2.1, ih.2.2.2⟩
termination_by binMeas s
decreasing_by
  · exact binMeas_lt_right s hlt hle
  · exact binMeas_lt_left s hlt hle

lemma binFinal_eq_done {C₀ : ℕ} (s : BinSt C₀) (hlt : s.hi ≤ s.lo) :
    s.lo = binFinal s := by
  conv_rhs => unfold binFinal
  simp [hlt]

lemma binFinal_eq_right {C₀ : ℕ} (s : BinSt C₀) (hlt : ¬ (s.hi ≤ s.lo))
    (hle : rawRatLeBool (f30RawFn ((s.lo + s.hi) / 2) s.x.N s.x.k) s.F₀ = true) :
    binFinal (binNextRight s hlt hle) = binFinal s := by
  conv_rhs => unfold binFinal
  simp [hlt, hle]

lemma binFinal_eq_left {C₀ : ℕ} (s : BinSt C₀) (hlt : ¬ (s.hi ≤ s.lo))
    (hle : rawRatLeBool (f30RawFn ((s.lo + s.hi) / 2) s.x.N s.x.k) s.F₀ ≠ true) :
    binFinal (binNextLeft s hlt hle) = binFinal s := by
  conv_rhs => unfold binFinal
  simp [hlt, hle]

private abbrev BinRaw := (ℕ × ℕ) × ((ℕ × ℕ) × RawRat)
private abbrev binRawEnc : BinRaw → List Bool :=
  pairBitEnc nat2Enc (pairBitEnc nat2Enc rawRatEnc)

private noncomputable def ptmBinIsDone : PTM2 binRawEnc boolBitEnc (fun r => decide (r.1.2 ≤ r.1.1)) :=
  let mLH := PTM2.fst nat2Enc (pairBitEnc nat2Enc rawRatEnc)
  ((mLH.comp (PTM2.snd natEnc natEnc)).pair (mLH.comp (PTM2.fst natEnc natEnc))).comp PTM2.natLe
attribute [irreducible] ptmBinIsDone

private noncomputable def ptmBinHalt : PTM2 binRawEnc (sumBitEnc binRawEnc natEnc) (fun r => .inr r.1.1) :=
  ((PTM2.fst nat2Enc (pairBitEnc nat2Enc rawRatEnc)).comp (PTM2.fst natEnc natEnc)).comp
    (PTM2.inr binRawEnc natEnc)
attribute [irreducible] ptmBinHalt

private noncomputable def ptmBinToQuery :
    PTM2 binRawEnc (pairBitEnc natEnc nat2Enc) (fun r => ((r.1.1 + r.1.2) / 2, r.2.1)) :=
  let mMid := ((PTM2.fst nat2Enc (pairBitEnc nat2Enc rawRatEnc)).comp PTM2.natAdd).comp PTM2.natShiftR1
  let mNK := (PTM2.snd nat2Enc (pairBitEnc nat2Enc rawRatEnc)).comp (PTM2.fst nat2Enc rawRatEnc)
  mMid.pair mNK
attribute [irreducible] ptmBinToQuery

private noncomputable def ptmBinRight :
    PTM2 binRawEnc (sumBitEnc binRawEnc natEnc) (fun r => .inl (((r.1.1 + r.1.2) / 2 + 1, r.1.2), r.2)) :=
  let mLH := PTM2.fst nat2Enc (pairBitEnc nat2Enc rawRatEnc)
  let mMid1 := ((mLH.comp PTM2.natAdd).comp PTM2.natShiftR1).comp (PTM2.addConst 1)
  let mHi := mLH.comp (PTM2.snd natEnc natEnc)
  let mRest := PTM2.snd nat2Enc (pairBitEnc nat2Enc rawRatEnc)
  ((mMid1.pair mHi).pair mRest).comp (PTM2.inl binRawEnc natEnc)
attribute [irreducible] ptmBinRight

private noncomputable def ptmBinLeft :
    PTM2 binRawEnc (sumBitEnc binRawEnc natEnc) (fun r => .inl ((r.1.1, (r.1.1 + r.1.2) / 2), r.2)) :=
  let mLH := PTM2.fst nat2Enc (pairBitEnc nat2Enc rawRatEnc)
  let mLo := mLH.comp (PTM2.fst natEnc natEnc)
  let mMid := (mLH.comp PTM2.natAdd).comp PTM2.natShiftR1
  let mRest := PTM2.snd nat2Enc (pairBitEnc nat2Enc rawRatEnc)
  ((mLo.pair mMid).pair mRest).comp (PTM2.inl binRawEnc natEnc)
attribute [irreducible] ptmBinLeft

private noncomputable def ptmBinGetF0 : PTM2 binRawEnc rawRatEnc (fun r => r.2.2) :=
  (PTM2.snd nat2Enc (pairBitEnc nat2Enc rawRatEnc)).comp (PTM2.snd nat2Enc rawRatEnc)
attribute [irreducible] ptmBinGetF0

private noncomputable def tmBinStep {C₀ : ℕ} (O : PiJEvalOracleTM2) :
    TM2Spec (binStEnc (C₀ := C₀)) (sumBitEnc (binStEnc (C₀ := C₀)) natEnc) binStepFn :=
  let toRaw : BinSt C₀ → BinRaw := fun s => ((s.lo, s.hi), ((s.x.N, s.x.k), s.F₀))
  let toQ : BinSt C₀ → F30Query := fun s => mkF30Query s.x ((s.lo + s.hi) / 2)
  let mDone := tmComap ptmBinIsDone.spec toRaw (fun _ => rfl)
  let mHalt := tmComap ptmBinHalt.spec toRaw (fun _ => rfl)
  let mQ : TM2Spec binStEnc f30QueryEnc toQ :=
    tmReencOut (tmComap ptmBinToQuery.spec toRaw (fun _ => rfl)) toQ (fun _ => rfl)
  let mF0 := tmComap ptmBinGetF0.spec toRaw (fun _ => rfl)
  let mEval := TM2Spec.comp mQ (tmEvalF30 O)
  let mLe := TM2Spec.comp (TM2Spec.pair mEval mF0) ptmRawRatLe.spec
  let mRight := tmComap ptmBinRight.spec toRaw (fun _ => rfl)
  let mLeft := tmComap ptmBinLeft.spec toRaw (fun _ => rfl)
  let mInner := TM2Spec.cond mLe mRight mLeft
  tmReencOut (TM2Spec.cond mDone mHalt mInner) binStepFn (fun s => by
    dsimp only [binStepFn, binNextRight, binNextLeft, toRaw, toQ, mkF30Query]
    by_cases hlt : s.hi ≤ s.lo
    · simp [hlt, sumBitEnc]
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
      by_cases hle : rawRatLeBool (f30RawFn ((s.lo + s.hi) / 2) s.x.N s.x.k) s.F₀ = true
      · simp [hle, sumBitEnc, binStEnc, binRawEnc]
      · simp [hle, sumBitEnc, binStEnc, binRawEnc])
attribute [irreducible] tmBinStep

private lemma tmBinStep_cost (hL : Model.UnconditionalLinnik5) (O : PiJEvalOracleTM2) :
    ∃ (C d : ℕ), 1 ≤ C ∧ ∀ s : BinSt (Classical.choose hL),
      (tmBinStep O).timeOf s ≤
        32 * evalTimeNat (evalF30Uniform hL O).C_eval s.x + C * (apMMax (Classical.choose hL) s.x) ^ d ∧
      (tmBinStep O).spaceOf s ≤
        C * (apMMax (Classical.choose hL) s.x) ^ d := by
  let C₀ := Classical.choose hL
  have hC₀ := Classical.choose_spec hL
  let U := evalF30Uniform hL O
  obtain ⟨Cd, dd, hDone⟩ := ptmBinIsDone.poly
  obtain ⟨Ch, dh, hHalt⟩ := ptmBinHalt.poly
  obtain ⟨Cq, dq, hQ⟩ := ptmBinToQuery.poly
  obtain ⟨Cf, df, hF0⟩ := ptmBinGetF0.poly
  obtain ⟨Cle, dle, hLe⟩ := ptmRawRatLe.poly
  obtain ⟨Cr, dr, hR⟩ := ptmBinRight.poly
  obtain ⟨Cl, dl, hL'⟩ := ptmBinLeft.poly
  let D := max (max (max U.d_sp dd) (max dh dq)) (max (max df dle) (max dr dl)) + 2
  let K := (Cd + Ch + Cq + Cf + Cle + Cr + Cl + 10) * 2000 ^ D
  let C := 10 ^ 6 * (U.C_sp + K + 1000)
  refine ⟨C, D, Nat.mul_pos (by decide) (by omega), fun s => ?_⟩
  set M := apMMax C₀ s.x
  have hM10 : 10 ≤ M := (apMMax_ge C₀ s.x).1
  have hM1 : 1 ≤ M := by omega
  have hSL : (binStEnc s).length ≤ 400 * M := binStEnc_len hC₀.2 s
  have hMidLe : (s.lo + s.hi) / 2 ≤ 2 * leastPrimeOfInput s.x := by have := s.hlo_le; have := s.hhi_le; omega
  have hFL : (rawRatEnc (f30RawFn ((s.lo + s.hi) / 2) s.x.N s.x.k)).length ≤ 300 * M := f30RawFn_len_le_apMMax hC₀.2 hMidLe
  have hF0L : (rawRatEnc s.F₀).length ≤ 300 * M := s.hF0_len
  have hQL : (f30QueryEnc (mkF30Query s.x ((s.lo + s.hi) / 2))).length ≤ 400 * M := by
    have hML := natEnc_len_le_apMMax hC₀.2 hMidLe
    have hNL : (natEnc s.x.N).length ≤ s.x.M := natEnc_length_le_log2_add_one s.x.N
    have hkL : (natEnc s.x.k).length ≤ s.x.M := le_trans (natEnc_length_mono (le_of_lt s.x.hkN)) hNL
    unfold f30QueryEnc mkF30Query; rw [pairBitEnc_length, BTNEngine.nat2Enc_len]; dsimp only
    unfold M apMMax; dsimp only [C₀] at *; omega
  have hPow : ∀ (L deg : ℕ), L + 1 ≤ 2000 * M → deg ≤ D → (L + 1) ^ deg ≤ 2000 ^ D * M ^ D := fun L deg hL hdeg => by
    calc (L + 1) ^ deg ≤ (2000 * M) ^ deg := Nat.pow_le_pow_left hL deg
      _ ≤ (2000 * M) ^ D := Nat.pow_le_pow_right (by omega) hdeg
      _ = 2000 ^ D * M ^ D := mul_pow 2000 M D
  have hLeP : (pairBitEnc rawRatEnc rawRatEnc (f30RawFn ((s.lo + s.hi) / 2) s.x.N s.x.k, s.F₀)).length + 1 ≤ 2000 * M := by
    rw [pairBitEnc_length]; dsimp only; omega
  set raw : BinRaw := ((s.lo, s.hi), ((s.x.N, s.x.k), s.F₀))
  have hRawP : (binRawEnc raw).length + 1 ≤ 2000 * M := by change (binStEnc s).length + 1 ≤ 2000 * M; omega
  have hP1 := hPow _ dd hRawP (by dsimp only [D]; omega)
  have hP2 := hPow _ dh hRawP (by dsimp only [D]; omega)
  have hP3 := hPow _ dq hRawP (by dsimp only [D]; omega)
  have hP4 := hPow _ df hRawP (by dsimp only [D]; omega)
  have hP5 := hPow _ dle hLeP (by dsimp only [D]; omega)
  have hP6 := hPow _ dr hRawP (by dsimp only [D]; omega)
  have hP7 := hPow _ dl hRawP (by dsimp only [D]; omega)
  have hKM : K * M ^ D = Cd * (2000 ^ D * M ^ D) + Ch * (2000 ^ D * M ^ D) + Cq * (2000 ^ D * M ^ D) +
      Cf * (2000 ^ D * M ^ D) + Cle * (2000 ^ D * M ^ D) + Cr * (2000 ^ D * M ^ D) +
      Cl * (2000 ^ D * M ^ D) + 10 * (2000 ^ D * M ^ D) := by dsimp only [K]; ring
  have hEvalT := tmEvalF30_timeOf_le_evalTimeNat U hMidLe
  have hEvalS := (U.hBound s.x ((s.lo + s.hi) / 2) hMidLe).2
  have hUsp : U.C_sp * M ^ U.d_sp ≤ U.C_sp * M ^ D :=
    Nat.mul_le_mul_left U.C_sp (Nat.pow_le_pow_right hM1 (by dsimp only [D]; omega))
  have hMD : M ≤ M ^ D := by simpa [pow_one] using Nat.pow_le_pow_right hM1 (show 1 ≤ D by dsimp only [D]; omega)
  have hOutInner : (sumBitEnc binRawEnc natEnc (if rawRatLeBool (f30RawFn ((s.lo + s.hi) / 2) s.x.N s.x.k) s.F₀ then
      .inl (((s.lo + s.hi) / 2 + 1, s.hi), ((s.x.N, s.x.k), s.F₀))
      else .inl ((s.lo, (s.lo + s.hi) / 2), ((s.x.N, s.x.k), s.F₀)))).length ≤ 500 * M := by
    have hML := natEnc_len_le_apMMax hC₀.2 hMidLe
    have hML1 : (natEnc ((s.lo + s.hi) / 2 + 1)).length ≤ 5 * s.x.M + (natEnc (2 * C₀ + 2)).length + 2 := by
      have := natEnc_length_add_le ((s.lo + s.hi) / 2) 1
      have h1 : (natEnc 1).length = 1 := by decide
      dsimp only [C₀]; omega
    have hloL := natEnc_len_le_apMMax hC₀.2 (le_trans s.hlo_le s.hhi_le)
    have hhiL := natEnc_len_le_apMMax hC₀.2 s.hhi_le
    have hNL : (natEnc s.x.N).length ≤ s.x.M := natEnc_length_le_log2_add_one s.x.N
    have hkL : (natEnc s.x.k).length ≤ s.x.M := le_trans (natEnc_length_mono (le_of_lt s.x.hkN)) hNL
    split_ifs <;> (simp only [sumBitEnc, List.length_cons, binRawEnc]; rw [pairBitEnc_length, BTNEngine.nat2Enc_len, pairBitEnc_length, BTNEngine.nat2Enc_len]; dsimp only; unfold M apMMax at hF0L ⊢; dsimp only [C₀] at *; omega)
  have hOutAll : (sumBitEnc binRawEnc natEnc (if decide (s.hi ≤ s.lo) then .inr s.lo
      else if rawRatLeBool (f30RawFn ((s.lo + s.hi) / 2) s.x.N s.x.k) s.F₀ then
        .inl (((s.lo + s.hi) / 2 + 1, s.hi), ((s.x.N, s.x.k), s.F₀))
      else .inl ((s.lo, (s.lo + s.hi) / 2), ((s.x.N, s.x.k), s.F₀)))).length ≤ 500 * M := by
    by_cases hlt : s.hi ≤ s.lo
    · simp only [hlt, decide_true, ↓reduceIte, sumBitEnc, List.length_cons]
      have hloL := natEnc_len_le_apMMax hC₀.2 (le_trans s.hlo_le s.hhi_le)
      unfold M apMMax; dsimp only [C₀] at *; omega
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact hOutInner
  have hDoneB := hDone raw; have hHaltB := hHalt raw; have hQB := hQ raw
  have hF0B := hF0 raw; have hLeB := hLe (f30RawFn ((s.lo + s.hi) / 2) s.x.N s.x.k, s.F₀)
  have hRB := hR raw; have hLB := hL' raw
  unfold tmBinStep
  rw [tmReencOut_timeOf, tmReencOut_spaceOf]
  have hEvalTS := ArithSubroutines.comp_ts
    (tmReencOut (tmComap ptmBinToQuery.spec (fun s : BinSt C₀ => ((s.lo, s.hi), ((s.x.N, s.x.k), s.F₀))) (fun _ => rfl))
      (fun s : BinSt C₀ => mkF30Query s.x ((s.lo + s.hi) / 2)) (fun _ => rfl))
    (tmEvalF30 O) s
    (by dsimp only [tmReencOut, tmComap]
        exact ⟨le_trans hQB.1 (Nat.mul_le_mul_left Cq hP3), le_trans hQB.2 (Nat.mul_le_mul_left Cq hP3)⟩)
    ⟨hEvalT, le_trans hEvalS hUsp⟩
  have hPairTS := ArithSubroutines.pair_ts _
    (tmComap ptmBinGetF0.spec (fun s : BinSt C₀ => ((s.lo, s.hi), ((s.x.N, s.x.k), s.F₀))) (fun _ => rfl))
    s hEvalTS
    (by rw [tmComap_timeOf, tmComap_spaceOf]
        exact ⟨le_trans hF0B.1 (Nat.mul_le_mul_left Cf hP4), le_trans hF0B.2 (Nat.mul_le_mul_left Cf hP4)⟩)
  have hLeTS := ArithSubroutines.comp_ts _ ptmRawRatLe.spec s hPairTS
    ⟨le_trans hLeB.1 (Nat.mul_le_mul_left Cle hP5), le_trans hLeB.2 (Nat.mul_le_mul_left Cle hP5)⟩
  have hInnerTS := cond_ts_both _
    (tmComap ptmBinRight.spec (fun s : BinSt C₀ => ((s.lo, s.hi), ((s.x.N, s.x.k), s.F₀))) (fun _ => rfl))
    (tmComap ptmBinLeft.spec (fun s : BinSt C₀ => ((s.lo, s.hi), ((s.x.N, s.x.k), s.F₀))) (fun _ => rfl))
    s hLeTS
    (by rw [tmComap_timeOf, tmComap_spaceOf]
        exact ⟨le_trans hRB.1 (Nat.mul_le_mul_left Cr hP6), le_trans hRB.2 (Nat.mul_le_mul_left Cr hP6)⟩)
    (by rw [tmComap_timeOf, tmComap_spaceOf]
        exact ⟨le_trans hLB.1 (Nat.mul_le_mul_left Cl hP7), le_trans hLB.2 (Nat.mul_le_mul_left Cl hP7)⟩)
  have hOuterTS := cond_ts_both
    (tmComap ptmBinIsDone.spec (fun s : BinSt C₀ => ((s.lo, s.hi), ((s.x.N, s.x.k), s.F₀))) (fun _ => rfl))
    (tmComap ptmBinHalt.spec (fun s : BinSt C₀ => ((s.lo, s.hi), ((s.x.N, s.x.k), s.F₀))) (fun _ => rfl))
    _ s
    (by rw [tmComap_timeOf, tmComap_spaceOf]
        exact ⟨le_trans hDoneB.1 (Nat.mul_le_mul_left Cd hP1), le_trans hDoneB.2 (Nat.mul_le_mul_left Cd hP1)⟩)
    (by rw [tmComap_timeOf, tmComap_spaceOf]
        exact ⟨le_trans hHaltB.1 (Nat.mul_le_mul_left Ch hP2), le_trans hHaltB.2 (Nat.mul_le_mul_left Ch hP2)⟩)
    hInnerTS
  have hCM : C * M ^ D = 10 ^ 6 * (U.C_sp * M ^ D) + 10 ^ 6 * (K * M ^ D) + 10 ^ 9 * M ^ D := by
    dsimp only [C]; ring
  have hPairFL : (pairBitEnc rawRatEnc rawRatEnc (f30RawFn ((s.lo + s.hi) / 2) s.x.N s.x.k, s.F₀)).length ≤ 1000 * M := by
    rw [pairBitEnc_length]; dsimp only; omega
  dsimp only [mkF30Query] at hQL hEvalTS hPairTS hLeTS hInnerTS hOuterTS
  dsimp only [binStEnc, binRawEnc, boolBitEnc, List.length_singleton] at hSL hOutInner hOutAll hOuterTS ⊢
  by_cases hlt : s.hi ≤ s.lo
  · simp only [hlt, decide_true, ↓reduceIte] at hOutAll hOuterTS
    by_cases hbr : rawRatLeBool (f30RawFn ((s.lo + s.hi) / 2) s.x.N s.x.k) s.F₀ = true
    · simp only [hbr, ↓reduceIte] at hOutInner hOuterTS
      change _ ≤ 32 * evalTimeNat U.C_eval s.x + C * M ^ D ∧ _ ≤ C * M ^ D
      exact ⟨le_trans hOuterTS.1 (by omega), le_trans hOuterTS.2 (by omega)⟩
    · simp only [hbr, Bool.false_eq_true, ↓reduceIte] at hOutInner hOuterTS
      change _ ≤ 32 * evalTimeNat U.C_eval s.x + C * M ^ D ∧ _ ≤ C * M ^ D
      exact ⟨le_trans hOuterTS.1 (by omega), le_trans hOuterTS.2 (by omega)⟩
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at hOutAll hOuterTS
    by_cases hbr : rawRatLeBool (f30RawFn ((s.lo + s.hi) / 2) s.x.N s.x.k) s.F₀ = true
    · simp only [hbr, ↓reduceIte] at hOutAll hOutInner hOuterTS
      change _ ≤ 32 * evalTimeNat U.C_eval s.x + C * M ^ D ∧ _ ≤ C * M ^ D
      exact ⟨le_trans hOuterTS.1 (by omega), le_trans hOuterTS.2 (by omega)⟩
    · simp only [hbr, Bool.false_eq_true, ↓reduceIte] at hOutAll hOutInner hOuterTS
      change _ ≤ 32 * evalTimeNat U.C_eval s.x + C * M ^ D ∧ _ ≤ C * M ^ D
      exact ⟨le_trans hOuterTS.1 (by omega), le_trans hOuterTS.2 (by omega)⟩

/-- Exact binary search loop of Paper Algorithm 3 on `FinTM2`. -/
noncomputable def tmAlg3BinSearch (hL : Model.UnconditionalLinnik5) (O : PiJEvalOracleTM2) :
    TM2Spec (binStEnc (C₀ := Classical.choose hL)) natEnc binFinal :=
  let C₀ := Classical.choose hL
  let U := evalF30Uniform hL O
  let hS := tmBinStep_cost hL O
  let Cs := Classical.choose hS
  let ds := Classical.choose (Classical.choose_spec hS)
  let tStep := fun s : BinSt C₀ =>
    4 * (32 * evalTimeNat U.C_eval s.x + Cs * (apMMax C₀ s.x) ^ ds) + 10000 * apMMax C₀ s.x + 100
  let sStep := fun s : BinSt C₀ =>
    Cs * (apMMax C₀ s.x) ^ ds + 2000 * apMMax C₀ s.x + 100
  tmLoopBounded binFinal (tmBinStep O)
    (fun s => (apMMax C₀ s.x + 2) * tStep s)
    (fun s => sStep s)
    (fun s0 => by
      have hC₀ := Classical.choose_spec hL
      have hS_spec := (Classical.choose_spec (Classical.choose_spec hS)).2
      refine loopTrace_of_measure_le
        (fun s : BinSt C₀ => s.x = s0.x)
        binMeas binFinal
        (apMMax C₀ s0.x + 2) (tStep s0) (sStep s0)
        (fun s hsx => by
          have hstep := hS_spec s
          have hSL := binStEnc_len hC₀.2 s
          have hOutL : (natEnc s.lo).length ≤ apMMax C₀ s.x := by
            have := natEnc_len_le_apMMax hC₀.2 (le_trans s.hlo_le s.hhi_le); unfold apMMax; dsimp only [C₀]; omega
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [binStepFn, tStep, U, C₀, Cs, ds] at hstep hSL hOutL ⊢
            split_ifs with hlt hle <;> dsimp only
            · rw [hsx] at hstep hSL hOutL; omega
            · have hNL : (binStEnc (binNextRight s hlt hle)).length ≤ 400 * apMMax (Classical.choose hL) s.x :=
                binStEnc_len hC₀.2 (binNextRight s hlt hle)
              rw [hsx] at hstep hSL hNL; omega
            · have hNL : (binStEnc (binNextLeft s hlt hle)).length ≤ 400 * apMMax (Classical.choose hL) s.x :=
                binStEnc_len hC₀.2 (binNextLeft s hlt hle)
              rw [hsx] at hstep hSL hNL; omega
          · dsimp only [binStepFn, sStep, U, C₀, Cs, ds] at hstep hSL hOutL ⊢
            split_ifs with hlt hle <;> dsimp only
            · rw [hsx] at hstep hSL hOutL; omega
            · have hNL : (binStEnc (binNextRight s hlt hle)).length ≤ 400 * apMMax (Classical.choose hL) s.x :=
                binStEnc_len hC₀.2 (binNextRight s hlt hle)
              rw [hsx] at hstep hSL hNL; omega
            · have hNL : (binStEnc (binNextLeft s hlt hle)).length ≤ 400 * apMMax (Classical.choose hL) s.x :=
                binStEnc_len hC₀.2 (binNextLeft s hlt hle)
              rw [hsx] at hstep hSL hNL; omega
          · dsimp only [binStepFn]
            split_ifs with hlt hle
            · exact binFinal_eq_done s hlt
            · exact ⟨hsx, binFinal_eq_right s hlt hle, binMeas_lt_right s hlt hle⟩
            · exact ⟨hsx, binFinal_eq_left s hlt hle, binMeas_lt_left s hlt hle⟩)
        s0 rfl
        (by
          have hlog := nat_log2_le_apMMax hC₀.2 s0.x
          unfold binMeas; dsimp only [C₀]
          split_ifs
          · omega
          · have hmono : Nat.log 2 (s0.hi - s0.lo) ≤ Nat.log 2 (2 * leastPrimeOfInput s0.x) :=
              Nat.log_mono_right (le_trans (Nat.sub_le _ _) s0.hhi_le)
            omega))
attribute [irreducible] tmAlg3BinSearch

theorem tmAlg3BinSearch_cost (hL : Model.UnconditionalLinnik5) (O : PiJEvalOracleTM2) :
    ∃ (C d : ℕ), 1 ≤ C ∧ ∀ s : BinSt (Classical.choose hL),
      (tmAlg3BinSearch hL O).timeOf s ≤
        C * (apMMax (Classical.choose hL) s.x) ^ d * evalTimeNat (evalF30Uniform hL O).C_eval s.x ∧
      (tmAlg3BinSearch hL O).spaceOf s ≤
        C * (apMMax (Classical.choose hL) s.x) ^ d := by
  let C₀ := Classical.choose hL
  have hC₀ := Classical.choose_spec hL
  let U := evalF30Uniform hL O
  let hS := tmBinStep_cost hL O
  let Cs := Classical.choose hS
  let ds := Classical.choose (Classical.choose_spec hS)
  let D := ds + 3
  let C := 1000 * (Cs + 10000)
  refine ⟨C, D, Nat.mul_pos (by decide) (by omega), fun s => ?_⟩
  set M := apMMax (Classical.choose hL) s.x
  set E := evalTimeNat (evalF30Uniform hL O).C_eval s.x
  have hM10 : 10 ≤ M := (apMMax_ge (Classical.choose hL) s.x).1
  have hSL : (binStEnc s).length ≤ 400 * M := binStEnc_len hC₀.2 s
  have hFinL : (natEnc (binFinal s)).length ≤ M := by
    have := natEnc_len_le_apMMax hC₀.2 (le_trans (binFinal_spec s).2.1 s.hhi_le)
    unfold M apMMax; omega
  have hE1 : 1 ≤ E := by dsimp only [E]; unfold evalTimeNat; omega
  have hMds : M ^ ds * M ≤ M ^ D := by
    have h1 : M ^ ds * M = M ^ (ds + 1) := (pow_succ M ds).symm
    rw [h1]; exact Nat.pow_le_pow_right (by omega) (by dsimp only [D]; omega)
  have hM2 : M * M ≤ M ^ D := by
    have h1 : M * M = M ^ 2 := (sq M).symm
    rw [h1]; exact Nat.pow_le_pow_right (by omega) (by dsimp only [D]; omega)
  have hM1 : M ≤ M ^ D := by
    have h1 : 1 ≤ D := by dsimp only [D]; omega
    simpa [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ M) h1
  have hMds_le : M ^ ds ≤ M ^ D := Nat.pow_le_pow_right (by omega) (by dsimp only [D]; omega)
  have h1MD : 1 ≤ M ^ D := Nat.one_le_pow _ _ (by omega)
  have hM2E : (M + 2) * (128 * E + 4 * (Cs * M ^ ds) + 10000 * M + 100) ≤
      (8 * Cs + 22000) * M ^ D * E := by
    have hM2_le : M + 2 ≤ 2 * M := by omega
    have h1 : (M + 2) * E ≤ 2 * M ^ D * E := Nat.mul_le_mul_right E (by omega)
    have h2 : (M + 2) * (Cs * M ^ ds) ≤ 2 * Cs * M ^ D * E := by
      have ha : (M + 2) * (Cs * M ^ ds) ≤ 2 * Cs * M ^ D := by
        calc (M + 2) * (Cs * M ^ ds) ≤ (2 * M) * (Cs * M ^ ds) := Nat.mul_le_mul_right _ hM2_le
          _ = 2 * Cs * (M ^ ds * M) := by ring
          _ ≤ 2 * Cs * M ^ D := Nat.mul_le_mul_left _ hMds
      exact le_trans ha (Nat.le_mul_of_pos_right _ hE1)
    have h3 : (M + 2) * M ≤ 2 * M ^ D * E := by
      have ha : (M + 2) * M ≤ 2 * M ^ D := by nlinarith
      exact le_trans ha (Nat.le_mul_of_pos_right _ hE1)
    have h4 : (M + 2) * 100 ≤ 200 * M ^ D * E := by
      have ha : (M + 2) * 100 ≤ 200 * M ^ D := by omega
      exact le_trans ha (Nat.le_mul_of_pos_right _ hE1)
    nlinarith
  have h1000 : C * M ^ D = 1000 * (Cs * M ^ D) + 10 ^ 7 * M ^ D := by dsimp only [C]; ring
  have h1000E : C * M ^ D * E = 1000 * (Cs * M ^ D * E) + 10 ^ 7 * (M ^ D * E) := by rw [h1000]; ring
  unfold tmAlg3BinSearch
  dsimp only [tmLoopBounded, TM2Spec.weaken]
  change 4 * (binStEnc s).length +
      (M + 2) * (4 * (32 * E + Cs * M ^ ds) + 10000 * M + 100) +
      4 * (natEnc (binFinal s)).length + 14 ≤ C * M ^ D * E ∧
    max (Cs * M ^ ds + 2000 * M + 100) (max (binStEnc s).length (natEnc (binFinal s)).length) + 1 +
      (binStEnc s).length + (natEnc (binFinal s)).length ≤ C * M ^ D
  have h4SL : 4 * (binStEnc s).length + 4 * (natEnc (binFinal s)).length + 14 ≤ 10000 * (M ^ D * E) := by
    have : 4 * (binStEnc s).length + 4 * (natEnc (binFinal s)).length + 14 ≤ 10000 * M ^ D := by omega
    exact le_trans this (Nat.mul_le_mul_left 10000 (Nat.le_mul_of_pos_right (M ^ D) hE1))
  constructor
  · have hEq : 4 * (32 * E + Cs * M ^ ds) + 10000 * M + 100 = 128 * E + 4 * (Cs * M ^ ds) + 10000 * M + 100 := by ring
    rw [hEq]
    have h8 : (8 * Cs + 22000) * M ^ D * E = 8 * (Cs * M ^ D * E) + 22000 * (M ^ D * E) := by ring
    omega
  · have : Cs * M ^ ds ≤ Cs * M ^ D := Nat.mul_le_mul_left Cs hMds_le
    omega

end PrimeDirichletTM2.TM2.SubexpLeastPrime
