import PrimeDirichletTM2.BTNEngine.CRTMatrixCircuitTM2
import PrimeDirichletTM2.BTNEngine.CircuitEvalTM2
import PrimeDirichletTM2.ArithSubroutines.CRTPrimesAndRecon

/-!
# Constructive `FinTM2` Driver for Paper Lemma 6 (`lem:matrix-chain`)

Implements the complete CRT block-grouped `2 × 2` matrix-chain contraction driver and an unweighted
indicator-circuit contraction helper on `FinTM2`:

1. **Parameter & precision algebra** (`mcP0`, `mcPRec`, `mcPLin`): proves `b_blk + 2 ≤ ⌈s^(9/10)⌉₊`
   for `s ≥ 1024` and linear modulus precision `mcPLin ≤ C' * s` for all primes
   `q ≤ 2 * (mcPRec + 8)^2`.
2. **Exact Gaussian contraction & error bounds** (`matrixChainZ0`, `matrixChainZ1`,
   `matrixChainZ_complex_eq`, `matrixChainZ_mod_q_eq`, `matrixChain_error_and_crt_eq`): connects
   `BTNMath.attachCRTMatrixChain`, `ArithSubroutines.signedCRTRecon`, and
   `BTNMath.matrix_chain_total_error`.
3. **Unweighted indicator contraction helper** (`unweighted_circuit_contraction_tm2`): directly
   computes `|baseSupport (baseCirc a)|` via `contractCircuitFamilyTM2` when `< 2 ^ P`.
4. **Paper Lemma 6 (`matrixChain_driver_tm2`)**: given `M_base`, `M_weights`, `M_params`, and
   `hBTN : Model.BTNOracleTM2`, builds the attached per-`(a, q, β)` circuit family via
   `tmAttachCRTMatrixChain`, invokes `contractCircuitFamilyTM2 hBTN` at linear precision `O(s)`,
   loops over the first `P_rec + 1` primes from `tmFirstKPrimes`, reconstructs `(Z_0, Z_1)` via
   `tmSignedCRTRecon`, and certifies exactness, `2^(-P₁)` complex approximation error,
   `Model.TM2IODiscipline`, `A_t * s^d_t * 2^(c_t * s / √(log s))` bit time, and `poly(s)` space.
-/

open PrimeDirichletTM2.Model PrimeDirichletTM2.TM2 PrimeDirichletTM2.TM2.TapeSubroutines
open PrimeDirichletTM2.BTNMath
open scoped BigOperators

namespace PrimeDirichletTM2.TM2.BTNEngine

set_option Elab.async false

/-! ## Section 1: Lemma 6 Parameters, Degree/Precision Bounds, and Exact CRT/Error Algebra -/

/-- Lemma 6 rounding precision `P₀ = P₁ + (C₁ + 2 C₂ + 10) r² M + ⌈log₂(2 K)⌉`. -/
def mcP0 (r C₁ C₂ M K P₁ : ℕ) : ℕ :=
  P₁ + (C₁ + 2 * C₂ + 10) * r ^ 2 * M + Nat.clog 2 (2 * K)

/-- Lemma 6 CRT reconstruction precision `P_rec = K P₀ + (C₁ + 2 C₂ + 10) r² M`. -/
def mcPRec (r C₁ C₂ M K P₁ : ℕ) : ℕ :=
  K * mcP0 r C₁ C₂ M K P₁ + (C₁ + 2 * C₂ + 10) * r ^ 2 * M

/-- Lemma 6 linear BTN modulus precision `P_lin = C₁ r M + ⌈K / b⌉ (1 + ⌈log₂ q⌉) + 2`. -/
def mcPLin (r C₁ M K s q : ℕ) : ℕ :=
  let b := Nat.clog 2 s
  let B := (K + b - 1) / b
  C₁ * r * M + B * (1 + Nat.clog 2 q) + 2

private lemma clog2_le_self (n : ℕ) : Nat.clog 2 n ≤ n :=
  (Nat.clog_le_iff_le_pow (by decide)).mpr (le_of_lt Nat.lt_two_pow_self)

private lemma sq_add_two_le_two_pow {k : ℕ} (hk : 10 ≤ k) : (k + 2) ^ 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h1 : (m + 1 + 2) ^ 2 ≤ 2 * (m + 2) ^ 2 := by nlinarith
    rw [pow_succ' 2 m]
    exact le_trans h1 (Nat.mul_le_mul_left 2 ih)

/-- For every `s ≥ 1024`, the Lemma 6 block gate degree `⌈log₂ s⌉ + 2` satisfies
`⌈log₂ s⌉ + 2 ≤ ⌈s^(9/10)⌉₊`. -/
theorem clog2_add_two_le_ceil_rpow {s : ℕ} (hs : 1024 ≤ s) :
    Nat.clog 2 s + 2 ≤ ⌈(s : ℝ) ^ (9 / 10 : ℝ)⌉₊ := by
  set k := Nat.clog 2 s
  have hk10 : 10 ≤ k := by
    by_contra hlt
    push Not at hlt
    have h1 : s ≤ 2 ^ k := Nat.le_pow_clog (by decide) s
    have h2 : 2 ^ k ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h2km1 : 2 ^ (k - 1) ≤ s := by
    have hlt : 2 ^ (k - 1) < s := Nat.pow_pred_clog_lt_self (by decide) (by omega)
    exact le_of_lt hlt
  have hnat : (k + 2) ^ 10 ≤ s ^ 9 := by
    have hsq := sq_add_two_le_two_pow hk10
    calc (k + 2) ^ 10 = ((k + 2) ^ 2) ^ 5 := by ring
      _ ≤ (2 ^ k) ^ 5 := Nat.pow_le_pow_left hsq 5
      _ = 2 ^ (5 * k) := by rw [← pow_mul]; ring_nf
      _ ≤ 2 ^ (9 * (k - 1)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (2 ^ (k - 1)) ^ 9 := by rw [← pow_mul]; ring_nf
      _ ≤ s ^ 9 := Nat.pow_le_pow_left h2km1 9
  have hreal : ((k + 2 : ℕ) : ℝ) ^ (10 : ℝ) ≤ (s : ℝ) ^ (9 : ℝ) := by
    have h1 : ((k + 2 : ℕ) : ℝ) ^ (10 : ℕ) ≤ (s : ℝ) ^ (9 : ℕ) := by exact_mod_cast hnat
    simpa [Real.rpow_natCast] using h1
  have hroot : ((k + 2 : ℕ) : ℝ) ≤ (s : ℝ) ^ (9 / 10 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hreal (by norm_num : (0 : ℝ) ≤ 1 / 10)
    rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)] at h1
    norm_num at h1
    simpa using h1
  exact Nat.cast_le.mp (le_trans hroot (Nat.le_ceil _))

lemma mcPRec_le {r C₁ C₂ C₃ M K P₁ s : ℕ}
    (_hr : 1 ≤ r) (hRM : r * M ≤ s) (hK : K ≤ 8 * r * M) (hP1 : P₁ ≤ C₃ * r * M) (hs : 2 ≤ s) :
    let A₀ := C₃ + (C₁ + 2 * C₂ + 10) * r + 16
    mcP0 r C₁ C₂ M K P₁ ≤ A₀ * s ∧ mcPRec r C₁ C₂ M K P₁ ≤ 9 * A₀ * s ^ 2 := by
  intro A₀
  have hKs : K ≤ 8 * s := by nlinarith
  have hP1s : P₁ ≤ C₃ * s := by nlinarith
  have hclog : Nat.clog 2 (2 * K) ≤ 2 * K := clog2_le_self (2 * K)
  have hr2M : (C₁ + 2 * C₂ + 10) * r ^ 2 * M ≤ (C₁ + 2 * C₂ + 10) * r * s := by
    have : (C₁ + 2 * C₂ + 10) * r ^ 2 * M = (C₁ + 2 * C₂ + 10) * r * (r * M) := by ring
    rw [this]; exact Nat.mul_le_mul_left _ hRM
  have hP0 : mcP0 r C₁ C₂ M K P₁ ≤ A₀ * s := by
    unfold mcP0; dsimp only [A₀]; nlinarith
  have hP_rec : mcPRec r C₁ C₂ M K P₁ ≤ 9 * A₀ * s ^ 2 := by
    unfold mcPRec
    have h1 : K * mcP0 r C₁ C₂ M K P₁ ≤ (8 * s) * (A₀ * s) := Nat.mul_le_mul hKs hP0
    have h2 : (C₁ + 2 * C₂ + 10) * r ^ 2 * M ≤ A₀ * s := by dsimp only [A₀]; nlinarith
    have h3 : A₀ * s ≤ A₀ * s ^ 2 := Nat.mul_le_mul_left A₀ (by nlinarith)
    nlinarith
  exact ⟨hP0, hP_rec⟩

lemma mcPLin_le {r C₁ C₂ C₃ M K P₁ s q : ℕ}
    (hr : 1 ≤ r) (hRM : r * M ≤ s) (hK : K ≤ 8 * r * M) (hP1 : P₁ ≤ C₃ * r * M) (hs : 2 ≤ s)
    (hq : q ≤ 2 * (mcPRec r C₁ C₂ M K P₁ + 8) ^ 2) :
    let A₀ := C₃ + (C₁ + 2 * C₂ + 10) * r + 16
    let Aq := 2 * (9 * A₀ + 8) ^ 2
    mcPLin r C₁ M K s q ≤ (C₁ + 9 * (Nat.clog 2 Aq + 5) + 1) * s := by
  intro A₀ Aq
  have hPR := (mcPRec_le (C₁ := C₁) (C₂ := C₂) hr hRM hK hP1 hs).2
  have hs1 : 1 ≤ s := by omega
  have hsq : 1 ≤ s ^ 2 := by nlinarith
  have hPR8 : mcPRec r C₁ C₂ M K P₁ + 8 ≤ (9 * A₀ + 8) * s ^ 2 := by dsimp only [A₀] at hPR ⊢; nlinarith
  have hq_le : q ≤ Aq * s ^ 4 := by
    calc q ≤ 2 * (mcPRec r C₁ C₂ M K P₁ + 8) ^ 2 := hq
      _ ≤ 2 * ((9 * A₀ + 8) * s ^ 2) ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hPR8 2)
      _ = Aq * s ^ 4 := by dsimp only [Aq]; ring
  set b := Nat.clog 2 s
  have hb1 : 1 ≤ b := by
    have : 0 < b := Nat.clog_pos (by decide) (by omega)
    omega
  have hs_le : s ≤ 2 ^ b := Nat.le_pow_clog (by decide) s
  have hAq_le : Aq ≤ 2 ^ Nat.clog 2 Aq := Nat.le_pow_clog (by decide) Aq
  have hq_pow : q ≤ 2 ^ (Nat.clog 2 Aq + 4 * b) := by
    calc q ≤ Aq * s ^ 4 := hq_le
      _ ≤ 2 ^ Nat.clog 2 Aq * (2 ^ b) ^ 4 := Nat.mul_le_mul hAq_le (Nat.pow_le_pow_left hs_le 4)
      _ = 2 ^ (Nat.clog 2 Aq + 4 * b) := by rw [← pow_mul, ← pow_add]; ring_nf
  have hclog_q : Nat.clog 2 q ≤ Nat.clog 2 Aq + 4 * b :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr hq_pow
  have h1q : 1 + Nat.clog 2 q ≤ (Nat.clog 2 Aq + 5) * b := by nlinarith
  have hBb : ((K + b - 1) / b) * b ≤ 9 * s := by
    have hdiv : ((K + b - 1) / b) * b ≤ K + b - 1 := Nat.div_mul_le_self (K + b - 1) b
    have hKs : K ≤ 8 * s := by nlinarith
    have hbs : b ≤ s := clog2_le_self s
    omega
  have hterm : ((K + b - 1) / b) * (1 + Nat.clog 2 q) ≤ 9 * (Nat.clog 2 Aq + 5) * s := by
    calc ((K + b - 1) / b) * (1 + Nat.clog 2 q)
        ≤ ((K + b - 1) / b) * ((Nat.clog 2 Aq + 5) * b) := Nat.mul_le_mul_left _ h1q
      _ = (Nat.clog 2 Aq + 5) * (((K + b - 1) / b) * b) := by ring
      _ ≤ (Nat.clog 2 Aq + 5) * (9 * s) := Nat.mul_le_mul_left _ hBb
      _ = 9 * (Nat.clog 2 Aq + 5) * s := by ring
  unfold mcPLin
  change C₁ * r * M + ((K + b - 1) / b) * (1 + Nat.clog 2 q) + 2 ≤ _
  have hC1 : C₁ * r * M ≤ C₁ * s := by
    have : C₁ * r * M = C₁ * (r * M) := by ring
    rw [this]; exact Nat.mul_le_mul_left C₁ hRM
  have hring : (C₁ + 9 * (Nat.clog 2 Aq + 5) + 1) * s =
      C₁ * s + 9 * (Nat.clog 2 Aq + 5) * s + s := by ring
  omega

/-- Exact signed integer real-part matrix-chain contraction `Z₀`. -/
def matrixChainZ0 (D₀ : CircuitDesc) (P₀ : ℕ) (ws : List ℕ) (uvs : List IntPair) : ℤ :=
  ∑ w ∈ baseSupport D₀,
    (scaledGaussianProd P₀ (uvs.map Prod.fst) (uvs.map Prod.snd) (ws.map (extendWire D₀ w))).1

/-- Exact signed integer imaginary-part matrix-chain contraction `Z₁`. -/
def matrixChainZ1 (D₀ : CircuitDesc) (P₀ : ℕ) (ws : List ℕ) (uvs : List IntPair) : ℤ :=
  ∑ w ∈ baseSupport D₀,
    (scaledGaussianProd P₀ (uvs.map Prod.fst) (uvs.map Prod.snd) (ws.map (extendWire D₀ w))).2

/-- Dyadic complex weight `ŵ_t = (u_t + i v_t) / 2^{P₀}` from an integer pair `(u_t, v_t)`. -/
noncomputable def roundedWeightOfPair (P₀ : ℕ) (uv : IntPair) : ℂ :=
  ((uv.1 : ℝ) + (uv.2 : ℝ) * Complex.I) / ((2 : ℝ) ^ P₀ : ℂ)

lemma scaledGaussianProd_complex_eq (P₀ : ℕ) (ws : List ℕ) (uvs : List IntPair)
    (hlen : ws.length = uvs.length) (w : ℕ → Bool) :
    let gp := scaledGaussianProd P₀ (uvs.map Prod.fst) (uvs.map Prod.snd) (ws.map w)
    (gp.1 : ℂ) + Complex.I * (gp.2 : ℂ) =
      (2 : ℂ) ^ (ws.length * P₀) *
        ∏ t : Fin ws.length,
          if w (ws[t.val]'t.isLt) then roundedWeightOfPair P₀ (uvs[t.val]'(by omega)) else 1 := by
  induction ws generalizing uvs with
  | nil =>
    cases uvs with
    | nil => simp [scaledGaussianProd]
    | cons _ _ => simp at hlen
  | cons wire wr ih =>
    cases uvs with
    | nil => simp at hlen
    | cons uv uvr =>
      rcases uv with ⟨u, v⟩
      have hlen' : wr.length = uvr.length := by simpa using hlen
      dsimp only
      simp only [List.map_cons, scaledGaussianProd]
      have hrec := ih uvr hlen'
      dsimp only at hrec
      set gp := scaledGaussianProd P₀ (uvr.map Prod.fst) (uvr.map Prod.snd) (wr.map w)
      have hpow : (2 : ℂ) ^ ((wire :: wr).length * P₀) =
          (2 : ℂ) ^ P₀ * (2 : ℂ) ^ (wr.length * P₀) := by
        simp only [List.length_cons, Nat.succ_mul, pow_add]; ring
      rw [hpow]
      have hprod_split :
          (∏ t : Fin (wire :: wr).length,
            if w ((wire :: wr)[t.val]'t.isLt) then roundedWeightOfPair P₀ (((u, v) :: uvr)[t.val]'(by rw [← hlen]; exact t.isLt)) else 1) =
          (if w wire then roundedWeightOfPair P₀ (u, v) else 1) *
            ∏ t : Fin wr.length,
              if w (wr[t.val]'t.isLt) then roundedWeightOfPair P₀ (uvr[t.val]'(by omega)) else 1 := by
        exact Fin.prod_univ_succ (n := wr.length) (fun t : Fin (wr.length + 1) =>
          if w ((wire :: wr)[t.val]'t.isLt) then roundedWeightOfPair P₀ (((u, v) :: uvr)[t.val]'(by have := t.isLt; simp only [List.length_cons]; omega)) else 1)
      rw [hprod_split]
      cases hbit : w wire with
      | false =>
        simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, one_mul]
        push_cast
        have h1 : (2 : ℂ) ^ P₀ * (gp.1 : ℂ) + Complex.I * ((2 : ℂ) ^ P₀ * (gp.2 : ℂ)) =
            (2 : ℂ) ^ P₀ * ((gp.1 : ℂ) + Complex.I * (gp.2 : ℂ)) := by ring
        rw [h1, hrec]; ring
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have huv : ((u : ℂ) + Complex.I * (v : ℂ)) =
            (2 : ℂ) ^ P₀ * roundedWeightOfPair P₀ (u, v) := by
          unfold roundedWeightOfPair
          have h2c : ((2 : ℝ) ^ P₀ : ℂ) = (2 : ℂ) ^ P₀ := by norm_cast
          rw [h2c, mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ^ P₀ ≠ 0)]
          simp [mul_comm]
        push_cast
        have h1 : (gp.1 : ℂ) * (u : ℂ) - (gp.2 : ℂ) * (v : ℂ) +
            Complex.I * ((gp.1 : ℂ) * (v : ℂ) + (gp.2 : ℂ) * (u : ℂ)) =
            ((gp.1 : ℂ) + Complex.I * (gp.2 : ℂ)) * ((u : ℂ) + Complex.I * (v : ℂ)) := by
          linear_combination -Complex.I_sq * (gp.2 : ℂ) * (v : ℂ)
        rw [h1, hrec, huv]; ring

theorem matrixChainZ_complex_eq (D₀ : CircuitDesc) (P₀ : ℕ) (ws : List ℕ) (uvs : List IntPair)
    (hlen : ws.length = uvs.length) :
    ((matrixChainZ0 D₀ P₀ ws uvs : ℂ) + Complex.I * (matrixChainZ1 D₀ P₀ ws uvs : ℂ)) *
        (2 : ℂ) ^ (-(ws.length * P₀ : ℤ)) =
      ∑ w ∈ baseSupport D₀,
        ∏ t : Fin ws.length,
          if extendWire D₀ w (ws[t.val]'t.isLt) then roundedWeightOfPair P₀ (uvs[t.val]'(by omega))
          else 1 := by
  unfold matrixChainZ0 matrixChainZ1
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  have hsum :
      (∑ w ∈ baseSupport D₀,
        (((scaledGaussianProd P₀ (uvs.map Prod.fst) (uvs.map Prod.snd)
            (ws.map (extendWire D₀ w))).1 : ℂ) +
          Complex.I * ((scaledGaussianProd P₀ (uvs.map Prod.fst) (uvs.map Prod.snd)
            (ws.map (extendWire D₀ w))).2 : ℂ))) =
      (2 : ℂ) ^ (ws.length * P₀) *
        ∑ w ∈ baseSupport D₀,
          ∏ t : Fin ws.length,
            if extendWire D₀ w (ws[t.val]'t.isLt) then roundedWeightOfPair P₀ (uvs[t.val]'(by omega))
            else 1 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro w _
    exact scaledGaussianProd_complex_eq P₀ ws uvs hlen (extendWire D₀ w)
  rw [hsum, mul_comm ((2 : ℂ) ^ (ws.length * P₀)), mul_assoc]
  have hcancel : (2 : ℂ) ^ (ws.length * P₀) * (2 : ℂ) ^ (-(ws.length * P₀ : ℤ)) = 1 := by
    rw [zpow_neg, ← Nat.cast_mul, zpow_natCast, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ^ (ws.length * P₀) ≠ 0)]
  rw [hcancel, mul_one]

private lemma int_mod_eq_nat_mod_of_zmod_eq {Z : ℤ} {m q : ℕ} (_hq : 0 < q)
    (h : (Z : ZMod q) = (m : ZMod q)) :
    Z % (q : ℤ) = ((m % q : ℕ) : ℤ) := by
  have hcast : (Z : ZMod q) = ((m : ℤ) : ZMod q) := by simpa using h
  have hdvd : (q : ℤ) ∣ (m : ℤ) - Z := (ZMod.intCast_eq_intCast_iff_dvd_sub Z (m : ℤ) q).mp hcast
  have hmodeq : Z % (q : ℤ) = (m : ℤ) % (q : ℤ) := by
    have h1 := Int.modEq_iff_dvd.mpr hdvd
    exact h1
  rw [hmodeq]
  exact_mod_cast (rfl : m % q = m % q)

theorem matrixChainZ_mod_q_eq (x : CRTAttachValidIn) {C₁ r M : ℕ}
    (hInd : x.D.IsIndicator) (hCov : x.D.AllWiresUsed)
    (hcard : (baseSupport x.D).card ≤ 2 ^ (C₁ * r * M))
    (hPlin : C₁ * r * M +
      (chunkSteps x.b_blk x.hb (stepsOfComplexIntMod x.q x.P₀ x.wires x.uvs)).length *
        (1 + Nat.clog 2 x.q) + 2 ≤ x.P_lin) :
    (if x.β then matrixChainZ1 x.D x.P₀ x.wires x.uvs
     else matrixChainZ0 x.D x.P₀ x.wires x.uvs) % (x.q : ℤ) =
      ((x.attach.evalWireSum.val % x.q : ℕ) : ℤ) := by
  apply int_mod_eq_nat_mod_of_zmod_eq x.hq
  set steps := stepsOfComplexIntMod x.q x.P₀ x.wires x.uvs
  set blocks := chunkSteps x.b_blk x.hb steps
  have hrec := attachCRTMatrixChain_mod_q_recovery x.D x.hq blocks
    (chunkSteps_wires x.b_blk x.hb steps (stepsOfComplexIntMod_wires x.q x.P₀ x.wires x.uvs x.hWires))
    x.β hInd hCov hcard hPlin
  have hcon : (x.attach.toConcreteBTN).contraction = x.attach.evalWireSum :=
    x.attach.contraction_eq_wire_sum
      (attachCRTMatrixChain_allWiresUsed x.D x.q blocks
        (chunkSteps_wires x.b_blk x.hb steps (stepsOfComplexIntMod_wires x.q x.P₀ x.wires x.uvs x.hWires))
        x.β x.P_lin hCov)
  have hmodq : (x.attach.evalWireSum.val : ZMod x.q) =
      ∑ w ∈ baseSupport x.D, matChainProdRevMod x.q blocks.flatten (extendWire x.D w) (boolToFin2 x.β) 0 := by
    rw [← hcon]; exact hrec.2
  rw [hmodq]
  have hflat : blocks.flatten = steps := chunkSteps_flatten x.b_blk x.hb steps
  rw [hflat]
  have hst := stepsOfComplexIntMod_eq_range_map x.q x.P₀ x.wires x.uvs x.hlen
  have hmat : ∀ w ∈ baseSupport x.D,
      matChainProdRevMod x.q steps (extendWire x.D w) (boolToFin2 x.β) 0 =
      let gp := scaledGaussianProd x.P₀ (x.uvs.map Prod.fst) (x.uvs.map Prod.snd) (x.wires.map (extendWire x.D w))
      if x.β then (gp.2 : ZMod x.q) else (gp.1 : ZMod x.q) := by
    intro w _
    have hm := matChainProdRevMod_ofComplexIntMod x.hq x.P₀ x.wires (x.uvs.map Prod.fst)
      (x.uvs.map Prod.snd) (by simp [x.hlen]) (by simp [x.hlen]) (extendWire x.D w)
    dsimp only at hm
    have hst' : steps =
        (List.range x.wires.length).attach.map (fun ⟨t, ht⟩ =>
          have ht' : t < x.wires.length := List.mem_range.mp ht
          MatrixChainStepSpec.ofComplexIntMod x.q (x.wires[t]'ht') x.P₀
            ((x.uvs.map Prod.fst)[t]'(by rw [List.length_map, ← x.hlen]; exact ht'))
            ((x.uvs.map Prod.snd)[t]'(by rw [List.length_map, ← x.hlen]; exact ht'))) := hst
    rw [hst', hm]
    cases x.β <;> simp [boolToFin2, complexMat2]
  rw [Finset.sum_congr rfl hmat]
  cases x.β <;> simp [matrixChainZ0, matrixChainZ1]

private lemma norm_wHat_sub_le_of_five_eighths (P₀ : ℕ) (uv : IntPair) (w : ℂ)
    (hre : |(uv.1 : ℝ) - (2 : ℝ) ^ P₀ * w.re| ≤ 5 / 8)
    (him : |(uv.2 : ℝ) - (2 : ℝ) ^ P₀ * w.im| ≤ 5 / 8) :
    ‖roundedWeightOfPair P₀ uv - w‖ ≤ (2 : ℝ) ^ (-(P₀ : ℤ)) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ P₀ := by positivity
  have hre_err : (roundedWeightOfPair P₀ uv - w).re = ((uv.1 : ℝ) - (2 : ℝ) ^ P₀ * w.re) / (2 : ℝ) ^ P₀ := by
    simp only [roundedWeightOfPair, Complex.sub_re]
    rw [show ((2 : ℝ) ^ P₀ : ℂ) = (((2 : ℝ) ^ P₀ : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_re]
    simp [Complex.add_re, Complex.mul_re]; field_simp
  have him_err : (roundedWeightOfPair P₀ uv - w).im = ((uv.2 : ℝ) - (2 : ℝ) ^ P₀ * w.im) / (2 : ℝ) ^ P₀ := by
    simp only [roundedWeightOfPair, Complex.sub_im]
    rw [show ((2 : ℝ) ^ P₀ : ℂ) = (((2 : ℝ) ^ P₀ : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_im]
    simp [Complex.add_im, Complex.mul_im]; field_simp
  have hns : ‖roundedWeightOfPair P₀ uv - w‖ ^ 2 =
      (roundedWeightOfPair P₀ uv - w).re ^ 2 + (roundedWeightOfPair P₀ uv - w).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hsq : ‖roundedWeightOfPair P₀ uv - w‖ ^ 2 ≤ ((2 : ℝ) ^ (-(P₀ : ℤ))) ^ 2 := by
    rw [hns, hre_err, him_err, div_pow, div_pow, ← add_div, zpow_neg, zpow_natCast, inv_pow,
      div_eq_mul_inv]
    have hu2 : ((uv.1 : ℝ) - (2 : ℝ) ^ P₀ * w.re) ^ 2 ≤ (5 / 8) ^ 2 := by nlinarith [abs_le.mp hre]
    have hv2 : ((uv.2 : ℝ) - (2 : ℝ) ^ P₀ * w.im) ^ 2 ≤ (5 / 8) ^ 2 := by nlinarith [abs_le.mp him]
    have hsum : ((uv.1 : ℝ) - (2 : ℝ) ^ P₀ * w.re) ^ 2 + ((uv.2 : ℝ) - (2 : ℝ) ^ P₀ * w.im) ^ 2 ≤ 1 := by
      linarith
    have hinv_nn : (0 : ℝ) ≤ (((2 : ℝ) ^ P₀) ^ 2)⁻¹ := by positivity
    nlinarith
  have hrhs : (0 : ℝ) ≤ (2 : ℝ) ^ (-(P₀ : ℤ)) := by positivity
  nlinarith [norm_nonneg (roundedWeightOfPair P₀ uv - w)]

/-- Combined CRT exactness and `2^(-P₁)` complex approximation theorem for Lemma 6. -/
theorem matrixChain_error_and_crt_eq
    (D₀ : CircuitDesc) {r M C₁ C₂ P₁ : ℕ}
    (hr : 1 ≤ r) (hM : 16 ≤ M) (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂)
    (ws : List ℕ) (uvs : List IntPair) (hlen : ws.length = uvs.length) (hK : 1 ≤ ws.length)
    (hcard : (baseSupport D₀).card ≤ 2 ^ (C₁ * r * M))
    (wTrue : Fin ws.length → ℂ)
    (hprod : ∏ t : Fin ws.length, max 1 ‖wTrue t‖ ≤ (2 : ℝ) ^ (C₂ * r ^ 2 * M))
    (hround : ∀ t : Fin ws.length,
      |((uvs[t.val]'(by omega)).1 : ℝ) - (2 : ℝ) ^ (mcP0 r C₁ C₂ M ws.length P₁) * (wTrue t).re| ≤ 5 / 8 ∧
      |((uvs[t.val]'(by omega)).2 : ℝ) - (2 : ℝ) ^ (mcP0 r C₁ C₂ M ws.length P₁) * (wTrue t).im| ≤ 5 / 8)
    (rs0 rs1 : List ℕ)
    (hlen0 : rs0.length = (ArithSubroutines.firstKPrimes (mcPRec r C₁ C₂ M ws.length P₁ + 1)).length)
    (hlen1 : rs1.length = (ArithSubroutines.firstKPrimes (mcPRec r C₁ C₂ M ws.length P₁ + 1)).length)
    (hmod0 : ∀ i (hi : i < (ArithSubroutines.firstKPrimes (mcPRec r C₁ C₂ M ws.length P₁ + 1)).length),
      matrixChainZ0 D₀ (mcP0 r C₁ C₂ M ws.length P₁) ws uvs %
        ((ArithSubroutines.firstKPrimes (mcPRec r C₁ C₂ M ws.length P₁ + 1))[i] : ℤ) =
        (rs0[i]'(hlen0 ▸ hi) : ℤ))
    (hmod1 : ∀ i (hi : i < (ArithSubroutines.firstKPrimes (mcPRec r C₁ C₂ M ws.length P₁ + 1)).length),
      matrixChainZ1 D₀ (mcP0 r C₁ C₂ M ws.length P₁) ws uvs %
        ((ArithSubroutines.firstKPrimes (mcPRec r C₁ C₂ M ws.length P₁ + 1))[i] : ℤ) =
        (rs1[i]'(hlen1 ▸ hi) : ℤ)) :
    let P₀ := mcP0 r C₁ C₂ M ws.length P₁
    let P_rec := mcPRec r C₁ C₂ M ws.length P₁
    let qs := ArithSubroutines.firstKPrimes (P_rec + 1)
    let Z₀ := matrixChainZ0 D₀ P₀ ws uvs
    let Z₁ := matrixChainZ1 D₀ P₀ ws uvs
    ArithSubroutines.signedCRTRecon ((qs, rs0), P_rec) = Z₀ ∧
    ArithSubroutines.signedCRTRecon ((qs, rs1), P_rec) = Z₁ ∧
    ‖((Z₀ : ℂ) + Complex.I * (Z₁ : ℂ)) * (2 : ℂ) ^ (-(ws.length * P₀ : ℤ)) -
      ∑ w ∈ baseSupport D₀, ∏ t : Fin ws.length,
        if extendWire D₀ w (ws[t.val]'t.isLt) then wTrue t else 1‖ ≤ (2 : ℝ) ^ (-(P₁ : ℤ)) := by
  intro P₀ P_rec qs Z₀ Z₁
  let wHat : Fin ws.length → ℂ := fun t => roundedWeightOfPair P₀ (uvs[t.val]'(by omega))
  have herr : ∀ t : Fin ws.length, ‖wHat t - wTrue t‖ ≤ (2 : ℝ) ^ (-(P₀ : ℤ)) := fun t =>
    norm_wHat_sub_le_of_five_eighths P₀ (uvs[t.val]'(by omega)) (wTrue t) (hround t).1 (hround t).2
  have htot := matrix_chain_total_error (baseSupport D₀) hr hM hC₁ hC₂ hK hcard wTrue wHat
    (fun w t => extendWire D₀ w (ws[t.val]'t.isLt)) hprod herr
  dsimp only at htot
  have hcx := matrixChainZ_complex_eq D₀ P₀ ws uvs hlen
  have hnormZ : ‖(Z₀ : ℂ) + Complex.I * (Z₁ : ℂ)‖ < (2 : ℝ) ^ (P_rec - 2) := by
    have hmul : (Z₀ : ℂ) + Complex.I * (Z₁ : ℂ) =
        (2 : ℂ) ^ (ws.length * P₀) *
          ∑ w ∈ baseSupport D₀, ∏ t : Fin ws.length,
            if extendWire D₀ w (ws[t.val]'t.isLt) then wHat t else 1 := by
      rw [← hcx, mul_comm ((2 : ℂ) ^ (ws.length * P₀)), mul_assoc]
      have h1 : (2 : ℂ) ^ (-(ws.length * P₀ : ℤ)) * (2 : ℂ) ^ (ws.length * P₀) = 1 := by
        rw [zpow_neg, ← Nat.cast_mul, zpow_natCast, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ^ (ws.length * P₀) ≠ 0)]
      rw [h1, mul_one]
    rw [hmul, norm_mul, norm_pow, Complex.norm_ofNat]
    exact htot.2
  have hP_ge2 : 2 ≤ P_rec := by
    have : 1 ≤ r ^ 2 := by nlinarith
    have : 10 * r ^ 2 * M ≥ 160 := by nlinarith
    unfold P_rec mcPRec; nlinarith
  have hpow_lt : (2 : ℝ) ^ (P_rec - 2) < (2 : ℝ) ^ (P_rec - 1) := by
    have : 2 ^ (P_rec - 2) < 2 ^ (P_rec - 1) := Nat.pow_lt_pow_right (by decide) (by omega)
    exact_mod_cast this
  have hZ0_abs : |(Z₀ : ℝ)| < ((2 ^ (P_rec - 1) : ℕ) : ℝ) := by
    have hre : (Z₀ : ℝ) = ((Z₀ : ℂ) + Complex.I * (Z₁ : ℂ)).re := by simp
    have h1 := Complex.abs_re_le_norm ((Z₀ : ℂ) + Complex.I * (Z₁ : ℂ))
    rw [← hre] at h1
    have h2 : |(Z₀ : ℝ)| < (2 : ℝ) ^ (P_rec - 1) := lt_trans (lt_of_le_of_lt h1 hnormZ) hpow_lt
    simpa using h2
  have hZ1_abs : |(Z₁ : ℝ)| < ((2 ^ (P_rec - 1) : ℕ) : ℝ) := by
    have him : (Z₁ : ℝ) = ((Z₀ : ℂ) + Complex.I * (Z₁ : ℂ)).im := by simp
    have h1 := Complex.abs_im_le_norm ((Z₀ : ℂ) + Complex.I * (Z₁ : ℂ))
    rw [← him] at h1
    have h2 : |(Z₁ : ℝ)| < (2 : ℝ) ^ (P_rec - 1) := lt_trans (lt_of_le_of_lt h1 hnormZ) hpow_lt
    simpa using h2
  have hZ0_bounds : -((2 ^ (P_rec - 1) : ℕ) : ℤ) < Z₀ ∧ Z₀ < ((2 ^ (P_rec - 1) : ℕ) : ℤ) := by
    rcases abs_lt.mp hZ0_abs with ⟨hlo, hhi⟩
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  have hZ1_bounds : -((2 ^ (P_rec - 1) : ℕ) : ℤ) < Z₁ ∧ Z₁ < ((2 ^ (P_rec - 1) : ℕ) : ℤ) := by
    rcases abs_lt.mp hZ1_abs with ⟨hlo, hhi⟩
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  have hcop : qs.Pairwise Nat.Coprime := ArithSubroutines.firstKPrimes_pairwise_coprime (P_rec + 1)
  have hge2 : ∀ q ∈ qs, 2 ≤ q := fun q hq => (ArithSubroutines.firstKPrimes_prime (P_rec + 1) hq).two_le
  have hprodQ : 2 ^ P_rec < qs.prod :=
    lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self P_rec))
      (ArithSubroutines.two_pow_le_firstKPrimes_prod (P_rec + 1))
  refine ⟨ArithSubroutines.signedCRTRecon_eq_of_two_pow hcop hge2 hlen0 (by omega) hprodQ
      hZ0_bounds.1 hZ0_bounds.2 hmod0,
    ArithSubroutines.signedCRTRecon_eq_of_two_pow hcop hge2 hlen1 (by omega) hprodQ
      hZ1_bounds.1 hZ1_bounds.2 hmod1, ?_⟩
  rw [hcx]; exact htot.1

/-! ## Section 2: `PTM2` Parameter Machines & `poly(size)` Composition Helpers -/

private lemma nat_clog2_eq' (n : ℕ) :
    Nat.clog 2 n = if decide (n ≤ 1) then 0 else Nat.log 2 (n - 1) + 1 := by
  by_cases h : n ≤ 1
  · simp only [h, decide_true, ↓reduceIte]; interval_cases n <;> simp
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hlt1 : n - 1 < 2 ^ (Nat.log 2 (n - 1) + 1) :=
      Nat.lt_pow_succ_log_self (by decide) (n - 1)
    have hupper : Nat.clog 2 n ≤ Nat.log 2 (n - 1) + 1 :=
      (Nat.clog_le_iff_le_pow (by decide)).mpr (by omega)
    have hlower : Nat.log 2 (n - 1) < Nat.clog 2 n := by
      by_contra hnot
      have h1 : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
      have h2 : 2 ^ Nat.clog 2 n ≤ 2 ^ Nat.log 2 (n - 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have h3 : 2 ^ Nat.log 2 (n - 1) ≤ n - 1 := Nat.pow_log_le_self 2 (by omega)
      omega
    omega

private noncomputable def ptmClog2 : PTM2 natEnc natEnc (Nat.clog 2) :=
  ((((PTM2.id natEnc).pair (PTM2.const natEnc natEnc 1)).comp PTM2.natLe).cond
    (PTM2.const natEnc natEnc 0)
    (((PTM2.subConst 1).comp PTM2.natLog2).comp (PTM2.addConst 1))).weaken
    (fun n => (nat_clog2_eq' n).symm)

noncomputable def tmClog2 : TM2Spec natEnc natEnc (Nat.clog 2) := ptmClog2.spec
theorem polyTM2_clog2 : PolyTM2 tmClog2 := ptmClog2.poly
attribute [irreducible] tmClog2

private noncomputable def ptmMcP0 (r C₁ C₂ : ℕ) :
    PTM2 nat3Enc natEnc (fun p => mcP0 r C₁ C₂ p.1 p.2.1 p.2.2) :=
  let mM := PTM2.fst natEnc nat2Enc
  let mKP := PTM2.snd natEnc nat2Enc
  let mK := mKP.comp (PTM2.fst natEnc natEnc)
  let mP1 := mKP.comp (PTM2.snd natEnc natEnc)
  let mCoeff := PTM2.const nat3Enc natEnc ((C₁ + 2 * C₂ + 10) * r ^ 2)
  let mTerm := (mCoeff.pair mM).comp PTM2.natMul
  let mClog := (mK.comp PTM2.natShiftL1).comp ptmClog2
  (((mP1.pair mTerm).comp PTM2.natAdd).pair mClog).comp PTM2.natAdd

noncomputable def tmMcP0 (r C₁ C₂ : ℕ) :
    TM2Spec nat3Enc natEnc (fun p => mcP0 r C₁ C₂ p.1 p.2.1 p.2.2) := (ptmMcP0 r C₁ C₂).spec
theorem polyTM2_mcP0 (r C₁ C₂ : ℕ) : PolyTM2 (tmMcP0 r C₁ C₂) := (ptmMcP0 r C₁ C₂).poly
attribute [irreducible] tmMcP0

private noncomputable def ptmMcPRec (r C₁ C₂ : ℕ) :
    PTM2 nat3Enc natEnc (fun p => mcPRec r C₁ C₂ p.1 p.2.1 p.2.2) :=
  let mM := PTM2.fst natEnc nat2Enc
  let mK := (PTM2.snd natEnc nat2Enc).comp (PTM2.fst natEnc natEnc)
  let mCoeff := PTM2.const nat3Enc natEnc ((C₁ + 2 * C₂ + 10) * r ^ 2)
  let mTerm := (mCoeff.pair mM).comp PTM2.natMul
  (((mK.pair (ptmMcP0 r C₁ C₂)).comp PTM2.natMul).pair mTerm).comp PTM2.natAdd

noncomputable def tmMcPRec (r C₁ C₂ : ℕ) :
    TM2Spec nat3Enc natEnc (fun p => mcPRec r C₁ C₂ p.1 p.2.1 p.2.2) := (ptmMcPRec r C₁ C₂).spec
theorem polyTM2_mcPRec (r C₁ C₂ : ℕ) : PolyTM2 (tmMcPRec r C₁ C₂) := (ptmMcPRec r C₁ C₂).poly
attribute [irreducible] tmMcPRec

private noncomputable def ptmMcPLin (r C₁ : ℕ) :
    PTM2 (pairBitEnc nat2Enc nat2Enc) natEnc (fun p => mcPLin r C₁ p.1.1 p.1.2 p.2.1 p.2.2) :=
  let pe := pairBitEnc nat2Enc nat2Enc
  let mMK := PTM2.fst nat2Enc nat2Enc; let mSQ := PTM2.snd nat2Enc nat2Enc
  let mM := mMK.comp (PTM2.fst natEnc natEnc); let mK := mMK.comp (PTM2.snd natEnc natEnc)
  let mS := mSQ.comp (PTM2.fst natEnc natEnc); let mQ := mSQ.comp (PTM2.snd natEnc natEnc)
  let mB := mS.comp ptmClog2
  let mBlks := ((((mK.pair mB).comp PTM2.natAdd).comp (PTM2.subConst 1)).pair mB).comp PTM2.natDiv
  let mQBits := (mQ.comp ptmClog2).comp (PTM2.addConst 1)
  let mTerm1 := ((PTM2.const pe natEnc (C₁ * r)).pair mM).comp PTM2.natMul
  let mTerm2 := (mBlks.pair mQBits).comp PTM2.natMul
  (((mTerm1.pair mTerm2).comp PTM2.natAdd).comp (PTM2.addConst 2)).weaken (fun p => by
    unfold mcPLin; dsimp only; ring_nf)

noncomputable def tmMcPLin (r C₁ : ℕ) :
    TM2Spec (pairBitEnc nat2Enc nat2Enc) natEnc (fun p => mcPLin r C₁ p.1.1 p.1.2 p.2.1 p.2.2) :=
  (ptmMcPLin r C₁).spec
theorem polyTM2_mcPLin (r C₁ : ℕ) : PolyTM2 (tmMcPLin r C₁) := (ptmMcPLin r C₁).poly
attribute [irreducible] tmMcPLin

lemma polyTM2_signedCRTRecon : PolyTM2 ArithSubroutines.tmSignedCRTRecon := by
  refine ⟨8 * 10 ^ 30, 4, fun p => ?_⟩
  have h := ArithSubroutines.tmSignedCRTRecon_cost p
  set L := (ArithSubroutines.crtInEnc p).length + 1
  have hL1 : 1 ≤ L := Nat.succ_pos _
  have hL4 : L ≤ L ^ 4 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hL1 (by decide : 1 ≤ 4)
  have hW : (ArithSubroutines.natListBitEnc p.1.1).length +
      (ArithSubroutines.natListBitEnc p.1.2).length + (natEnc p.2).length + 1 ≤ L := by
    simp only [L, ArithSubroutines.crtInEnc, pairBitEnc_length]; omega
  have hW4 : ((ArithSubroutines.natListBitEnc p.1.1).length +
      (ArithSubroutines.natListBitEnc p.1.2).length + (natEnc p.2).length + 1) ^ 4 ≤ L ^ 4 :=
    Nat.pow_le_pow_left hW 4
  have h1 : 4 * 10 ^ 30 * L ^ 4 + 4 * 10 ^ 30 ≤ 8 * 10 ^ 30 * L ^ 4 := by
    have : 1 ≤ L ^ 4 := one_le_pow₀ hL1; nlinarith
  have h2 : 5 * 10 ^ 10 * L + 5 * 10 ^ 10 ≤ 8 * 10 ^ 30 * L ^ 4 := by
    have : 1 ≤ L ^ 4 := one_le_pow₀ hL1; nlinarith
  exact ⟨le_trans h.1 (by nlinarith), le_trans h.2 (by nlinarith)⟩

/-- Polynomial `size`-bound predicate for a `TM2Spec` on an abstract instance family `α`. -/
def PolySize {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    (size : α → ℕ) (M : TM2Spec ea eb f) : Prop :=
  ∃ C d : ℕ, ∀ a : α, M.timeOf a ≤ C * (size a) ^ d ∧ M.spaceOf a ≤ C * (size a) ^ d

lemma polySize_of_polyTM2 {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    {size : α → ℕ} (hSize : ∀ a, 2 ≤ size a)
    {M : TM2Spec ea eb f} (hM : PolyTM2 M)
    {cIn dIn : ℕ} (hIn : ∀ a, (ea a).length ≤ cIn * (size a) ^ dIn) :
    PolySize size M := by
  rcases hM with ⟨C, d, h⟩
  refine ⟨C * (cIn + 1) ^ d, dIn * d, fun a => ?_⟩
  have hs1 : 1 ≤ size a := by have := hSize a; omega
  have hlen : (ea a).length + 1 ≤ (cIn + 1) * (size a) ^ dIn := by
    have := hIn a; have : 1 ≤ (size a) ^ dIn := one_le_pow₀ hs1
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hpow : ((ea a).length + 1) ^ d ≤ (cIn + 1) ^ d * (size a) ^ (dIn * d) := by
    calc ((ea a).length + 1) ^ d ≤ ((cIn + 1) * (size a) ^ dIn) ^ d := Nat.pow_le_pow_left hlen d
      _ = (cIn + 1) ^ d * (size a) ^ (dIn * d) := by rw [mul_pow, ← pow_mul]
  exact ⟨le_trans (h a).1 (by rw [mul_assoc]; exact Nat.mul_le_mul_left C hpow),
    le_trans (h a).2 (by rw [mul_assoc]; exact Nat.mul_le_mul_left C hpow)⟩

lemma polySize_comp_polyTM2 {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} {size : α → ℕ} (hSize : ∀ a, 2 ≤ size a)
    {M₁ : TM2Spec ea eb f} {M₂ : TM2Spec eb ec g}
    {cIn dIn : ℕ} (hIn : ∀ a, (ea a).length ≤ cIn * (size a) ^ dIn)
    (h1 : PolySize size M₁) (h2 : PolyTM2 M₂) :
    PolySize size (TM2Spec.comp M₁ M₂) := by
  rcases h1 with ⟨C₁, d₁, hb1⟩
  rcases h2 with ⟨C₂, d₂, hb2⟩
  set D := max (max dIn d₁) (d₁ * d₂)
  set A2 := C₂ * (C₁ + 1) ^ d₂
  set K := 10 * (cIn + C₁ + A2 + 2)
  refine ⟨K, D, fun a => ?_⟩
  have hs1 : 1 ≤ size a := by have := hSize a; omega
  have hS1 : 1 ≤ (size a) ^ D := one_le_pow₀ hs1
  have hInD : (ea a).length ≤ cIn * (size a) ^ D :=
    le_trans (hIn a) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_trans (le_max_left _ _) (le_max_left _ _))))
  have h1t : M₁.timeOf a ≤ C₁ * (size a) ^ D :=
    le_trans (hb1 a).1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_trans (le_max_right _ _) (le_max_left _ _))))
  have h1s : M₁.spaceOf a ≤ C₁ * (size a) ^ D :=
    le_trans (hb1 a).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_trans (le_max_right _ _) (le_max_left _ _))))
  have heb_len : (eb (f a)).length + 1 ≤ (C₁ + 1) * (size a) ^ d₁ := by
    have := tm2Spec_output_length_le_spaceOf M₁ a
    have := (hb1 a).2
    have : 1 ≤ (size a) ^ d₁ := one_le_pow₀ hs1
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hpow2 : ((eb (f a)).length + 1) ^ d₂ ≤ (C₁ + 1) ^ d₂ * (size a) ^ D := by
    calc ((eb (f a)).length + 1) ^ d₂
        ≤ ((C₁ + 1) * (size a) ^ d₁) ^ d₂ := Nat.pow_le_pow_left heb_len d₂
      _ = (C₁ + 1) ^ d₂ * (size a) ^ (d₁ * d₂) := by rw [mul_pow, ← pow_mul]
      _ ≤ (C₁ + 1) ^ d₂ * (size a) ^ D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_max_right _ _))
  have h2t : M₂.timeOf (f a) ≤ A2 * (size a) ^ D := by
    have := le_trans (hb2 (f a)).1 (Nat.mul_le_mul_left C₂ hpow2)
    simpa only [A2, mul_assoc] using this
  have h2s : M₂.spaceOf (f a) ≤ A2 * (size a) ^ D := by
    have := le_trans (hb2 (f a)).2 (Nat.mul_le_mul_left C₂ hpow2)
    simpa only [A2, mul_assoc] using this
  have hebD : (eb (f a)).length ≤ C₁ * (size a) ^ D :=
    le_trans (tm2Spec_output_length_le_spaceOf M₁ a) h1s
  have hecD : (ec (g (f a))).length ≤ A2 * (size a) ^ D :=
    le_trans (tm2Spec_output_length_le_spaceOf M₂ (f a)) h2s
  have hct := tm2Spec_comp_timeOf M₁ M₂ a
  have hcs := tm2Spec_comp_spaceOf_le M₁ M₂ a
  have hK : K * (size a) ^ D = 10 * (cIn * (size a) ^ D) + 10 * (C₁ * (size a) ^ D) +
      10 * (A2 * (size a) ^ D) + 20 * (size a) ^ D := by dsimp only [K]; ring
  constructor <;> [rw [hct]; skip] <;> omega

lemma polySize_pair {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ} {size : α → ℕ} (hSize : ∀ a, 2 ≤ size a)
    {M₁ : TM2Spec ea eb f} {M₂ : TM2Spec ea ec g}
    {cIn dIn : ℕ} (hIn : ∀ a, (ea a).length ≤ cIn * (size a) ^ dIn)
    (h1 : PolySize size M₁) (h2 : PolySize size M₂) :
    PolySize size (TM2Spec.pair M₁ M₂) := by
  rcases h1 with ⟨C₁, d₁, hb1⟩
  rcases h2 with ⟨C₂, d₂, hb2⟩
  set D := max dIn (max d₁ d₂)
  set K := 10 * (cIn + C₁ + C₂ + 3)
  refine ⟨K, D, fun a => ?_⟩
  have hs1 : 1 ≤ size a := by have := hSize a; omega
  have hS1 : 1 ≤ (size a) ^ D := one_le_pow₀ hs1
  have hInD : (ea a).length ≤ cIn * (size a) ^ D :=
    le_trans (hIn a) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_max_left _ _)))
  have h1t : M₁.timeOf a ≤ C₁ * (size a) ^ D :=
    le_trans (hb1 a).1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_trans (le_max_left _ _) (le_max_right _ _))))
  have h1s : M₁.spaceOf a ≤ C₁ * (size a) ^ D :=
    le_trans (hb1 a).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_trans (le_max_left _ _) (le_max_right _ _))))
  have h2t : M₂.timeOf a ≤ C₂ * (size a) ^ D :=
    le_trans (hb2 a).1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_trans (le_max_right _ _) (le_max_right _ _))))
  have h2s : M₂.spaceOf a ≤ C₂ * (size a) ^ D :=
    le_trans (hb2 a).2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hebD : (eb (f a)).length ≤ C₁ * (size a) ^ D :=
    le_trans (tm2Spec_output_length_le_spaceOf M₁ a) h1s
  have hecD : (ec (g a)).length ≤ C₂ * (size a) ^ D :=
    le_trans (tm2Spec_output_length_le_spaceOf M₂ a) h2s
  have hpt := tm2Spec_pair_timeOf M₁ M₂ a
  have hps := tm2Spec_pair_spaceOf_le M₁ M₂ a
  have hK : K * (size a) ^ D = 10 * (cIn * (size a) ^ D) + 10 * (C₁ * (size a) ^ D) +
      10 * (C₂ * (size a) ^ D) + 30 * (size a) ^ D := by dsimp only [K]; ring
  constructor <;> [rw [hpt]; skip] <;> omega

/-! ## Section 3: Unweighted Indicator-Circuit Contraction Helper -/

lemma evalWireSum_of_isIndicator (D : CircuitDesc) (hInd : D.IsIndicator) :
    D.evalWireSum = ((baseSupport D).card : ZMod (2 ^ D.P)) := by
  unfold CircuitDesc.evalWireSum baseSupport
  have hterm : ∀ w : Fin D.nWires → Bool,
      (∏ g : Fin D.gates.length, evalGate D.P (D.gates.get g).kind (D.readGate w g)) =
      if ∀ g : Fin D.gates.length, gatePred (D.gates.get g).kind (D.readGate w g) then
        (1 : ZMod (2 ^ D.P))
      else 0 := by
    intro w
    have h1 : ∀ g : Fin D.gates.length,
        evalGate D.P (D.gates.get g).kind (D.readGate w g) =
        if gatePred (D.gates.get g).kind (D.readGate w g) then (1 : ZMod (2 ^ D.P)) else 0 :=
      fun g => evalGate_eq_ite_of_isIndicator (hInd (D.gates.get g) (List.get_mem _ _)) _
    simp_rw [h1]
    by_cases hall : ∀ g : Fin D.gates.length, gatePred (D.gates.get g).kind (D.readGate w g)
    · rw [ite_eq_left hall]; exact Finset.prod_eq_one (fun g _ => ite_eq_left (hall g))
    · rw [ite_eq_right hall]; push Not at hall
      rcases hall with ⟨g, hg⟩
      exact Finset.prod_eq_zero (Finset.mem_univ g) (ite_eq_right hg)
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- **Unweighted indicator-circuit contraction helper**: given any covered indicator `CircuitDesc`
family with `|baseSupport (circFam a)| < 2 ^ (circFam a).P`, `contractCircuitFamilyTM2` computes
`|(baseSupport (circFam a))|` directly with `Model.TM2IODiscipline`. -/
theorem unweighted_circuit_contraction_tm2
    (hBTN : Model.BTNOracleTM2)
    {α : Type} {eInst : α → List Bool} (size : α → ℕ)
    (hSize : ∀ a, 2 ≤ size a)
    (inLenC inLenD : ℕ) (hInLen : ∀ a, (eInst a).length ≤ inLenC * (size a) ^ inLenD)
    (circFam : α → CircuitDesc) (M_circ : TM2Spec eInst circuitDescEnc circFam)
    (tC tD sC sD : ℕ)
    (hCircT : ∀ a, M_circ.timeOf a ≤ tC * (size a) ^ tD)
    (hCircS : ∀ a, M_circ.spaceOf a ≤ sC * (size a) ^ sD)
    (hInd : ∀ a, (circFam a).IsIndicator)
    (hCov : ∀ a, (circFam a).AllWiresUsed)
    (hNonempty : ∀ a, 0 < (circFam a).nWires ∨ 0 < (circFam a).gates.length)
    (vC vD : ℕ) (hVert : ∀ a, (circFam a).nWires + (circFam a).gates.length ≤ vC * (size a) ^ vD)
    (hP_pos : ∀ a, 1 ≤ (circFam a).P)
    (C : ℝ) (hC : 0 < C)
    (hEdge : ∀ a, ((circFam a).normalizeFanout.edgeCount : ℝ) ≤ C * (size a : ℝ))
    (hDeg : ∀ a, ((circFam a).normalizeFanout.toConcreteBTN).maxDegree ≤ ⌈((size a : ℝ) ^ (9 / 10 : ℝ))⌉₊)
    (hP_lin : ∀ a, ((circFam a).P : ℝ) ≤ C * (size a : ℝ))
    (hNoWrap : ∀ a, (baseSupport (circFam a)).card < 2 ^ (circFam a).P) :
    ∃ (M : TM2Spec eInst natEnc (fun a => (baseSupport (circFam a)).card))
      (c_t : ℝ) (A_t d_t A_s d_s : ℕ),
      0 < c_t ∧
      Model.TM2IODiscipline M.tm ∧
      ∀ a : α,
        (M.timeOf a : ℝ) ≤ (A_t : ℝ) * (size a : ℝ) ^ d_t *
          (2 : ℝ) ^ (c_t * (size a : ℝ) / Real.sqrt (Real.log (size a : ℝ))) ∧
        M.spaceOf a ≤ A_s * (size a) ^ d_s := by
  obtain ⟨M0, c_t, A_t, d_t, A_s, d_s, hc_pos, hIO, hBnd⟩ :=
    contractCircuitFamilyTM2 hBTN size hSize inLenC inLenD hInLen circFam M_circ tC tD sC sD
      hCircT hCircS hCov hNonempty vC vD hVert hP_pos C hC hEdge hDeg hP_lin
  have heq : ∀ a, (circFam a).evalWireSum.val = (baseSupport (circFam a)).card := fun a => by
    let : NeZero (2 ^ (circFam a).P) := ⟨Nat.ne_of_gt (Nat.two_pow_pos _)⟩
    rw [evalWireSum_of_isIndicator (circFam a) (hInd a), ZMod.val_natCast,
      Nat.mod_eq_of_lt (hNoWrap a)]
  exact ⟨M0.weaken heq M0.timeOf M0.spaceOf (fun _ => le_rfl) (fun _ => le_rfl),
    c_t, A_t, d_t, A_s, d_s, hc_pos, hIO, hBnd⟩

end PrimeDirichletTM2.TM2.BTNEngine
