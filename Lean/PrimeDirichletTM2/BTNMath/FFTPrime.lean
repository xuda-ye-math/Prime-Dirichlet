import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import PrimeDirichletTM2.Model.Oracles
import PrimeDirichletTM2.NumberTheory.GRHArithmetic
import PrimeDirichletTM2.BTNMath.BasicGadgets

/-!
# Lemma 3 (`lem:fft-prime`) and Proposition 1 (`prop:fft-mul`) — FFT Multiplication Gadget

Sections 3–4 of `BTNMath`: `FFTParams`, `FFTPrimeData`, `leastFFTPrime`, `primitiveRoot`,
`fft_prime_bound`, Cooley–Tukey DFT factorization, `schoolbookMulGadget`, `fftMulGadget`,
and unified `mulGadget`.
-/

open Finset BigOperators

namespace PrimeDirichletTM2.BTNMath

open CircuitState

/-! ## Section 3: Lemma 3 (`lem:fft-prime`) — FFT Prime and Primitive Root -/

/-- Parameter bundle for the two-stage Cooley–Tukey FFT multiplication gadget (eq. 5.5). -/
structure FFTParamBundle where
  b : ℕ
  K₀ : ℕ
  D : ℕ
  R₁ : ℕ
  R₂ : ℕ
  Q : ℕ
  deriving DecidableEq, Repr

/-- Exact FFT parameter bundle from eq. (5.5) of the paper. -/
def FFTParams (M : ℕ) : FFTParamBundle :=
  let b := Nat.clog 2 M
  let K₀ := (M + b - 1) / b
  let D := 2 ^ Nat.clog 2 (2 * K₀)
  let R₁ := 2 ^ (Nat.log 2 D / 2)
  let R₂ := D / R₁
  let Q := 2 ^ Nat.clog 2 (K₀ * 2 ^ (2 * b) + 1)
  { b, K₀, D, R₁, R₂, Q }

namespace FFTParams

lemma b_def (M : ℕ) : (FFTParams M).b = Nat.clog 2 M := rfl
lemma K₀_def (M : ℕ) : (FFTParams M).K₀ = (M + (FFTParams M).b - 1) / (FFTParams M).b := rfl
lemma D_def (M : ℕ) : (FFTParams M).D = 2 ^ Nat.clog 2 (2 * (FFTParams M).K₀) := rfl
lemma R₁_def (M : ℕ) : (FFTParams M).R₁ = 2 ^ (Nat.log 2 (FFTParams M).D / 2) := rfl
lemma R₂_def (M : ℕ) : (FFTParams M).R₂ = (FFTParams M).D / (FFTParams M).R₁ := rfl
lemma Q_def (M : ℕ) :
    (FFTParams M).Q = 2 ^ Nat.clog 2 ((FFTParams M).K₀ * 2 ^ (2 * (FFTParams M).b) + 1) := rfl

lemma b_ge_four {M : ℕ} (hM : 16 ≤ M) : 4 ≤ (FFTParams M).b := by
  rw [b_def]
  exact le_trans (by decide : 4 ≤ Nat.clog 2 16) (Nat.clog_mono_right 2 hM)

lemma M_le_two_pow_b (M : ℕ) : M ≤ 2 ^ (FFTParams M).b :=
  Nat.le_pow_clog (by norm_num) M

lemma two_pow_b_lt {M : ℕ} (hM : 2 ≤ M) : 2 ^ (FFTParams M).b < 2 * M := by
  rw [b_def]
  have h1 : 1 ≤ Nat.clog 2 M :=
    le_trans (by decide : 1 ≤ Nat.clog 2 2) (Nat.clog_mono_right 2 hM)
  have hlt : 2 ^ (Nat.clog 2 M - 1) < M :=
    Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
  have hpow : 2 ^ Nat.clog 2 M = 2 * 2 ^ (Nat.clog 2 M - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel h1]
    rw [pow_succ, mul_comm]
  omega

private lemma two_mul_le_two_pow_pred (n : ℕ) (hn : 5 ≤ n) : 2 * n ≤ 2 ^ (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h1 : k + 1 - 1 = k := by omega
    have h2 : k - 1 + 1 = k := by omega
    rw [h1, ← h2, pow_succ]
    omega

lemma two_mul_b_le_M {M : ℕ} (hM : 16 ≤ M) : 2 * (FFTParams M).b ≤ M := by
  have hb4 := b_ge_four hM
  by_cases hb5 : 5 ≤ (FFTParams M).b
  · have hlt : 2 ^ ((FFTParams M).b - 1) < M :=
      Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
    have hle := two_mul_le_two_pow_pred (FFTParams M).b hb5
    omega
  · omega

lemma b_le_M {M : ℕ} (hM : 16 ≤ M) : (FFTParams M).b ≤ M := by
  have := two_mul_b_le_M hM; omega

lemma K₀_ge_two {M : ℕ} (hM : 16 ≤ M) : 2 ≤ (FFTParams M).K₀ := by
  rw [K₀_def]
  have hb4 := b_ge_four hM
  have h2b := two_mul_b_le_M hM
  exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)

lemma K₀_pos {M : ℕ} (hM : 16 ≤ M) : 1 ≤ (FFTParams M).K₀ := by
  have := K₀_ge_two hM; omega

lemma M_le_K₀_mul_b {M : ℕ} (hM : 16 ≤ M) : M ≤ (FFTParams M).K₀ * (FFTParams M).b := by
  rw [K₀_def]
  have hb : 0 < (FFTParams M).b := by have := b_ge_four hM; omega
  have hdiv := Nat.div_add_mod (M + (FFTParams M).b - 1) (FFTParams M).b
  have hmod : (M + (FFTParams M).b - 1) % (FFTParams M).b < (FFTParams M).b := Nat.mod_lt _ hb
  rw [mul_comm] at hdiv
  omega

lemma K₀_mul_b_le_two_M {M : ℕ} (hM : 16 ≤ M) : (FFTParams M).K₀ * (FFTParams M).b ≤ 2 * M := by
  rw [K₀_def]
  have hb4 := b_ge_four hM
  have hle := Nat.div_mul_le_self (M + (FFTParams M).b - 1) (FFTParams M).b
  have hbM := b_le_M hM
  omega

lemma two_mul_K₀_le_D (M : ℕ) : 2 * (FFTParams M).K₀ ≤ (FFTParams M).D :=
  Nat.le_pow_clog (by norm_num) _

lemma clog_two_K₀_ge_two {M : ℕ} (hM : 16 ≤ M) : 2 ≤ Nat.clog 2 (2 * (FFTParams M).K₀) := by
  have hK := K₀_ge_two hM
  exact le_trans (by decide : 2 ≤ Nat.clog 2 4) (Nat.clog_mono_right 2 (by omega))

lemma D_lt_four_mul_K₀ {M : ℕ} (hM : 16 ≤ M) : (FFTParams M).D < 4 * (FFTParams M).K₀ := by
  rw [D_def]
  have hpos : 0 < Nat.clog 2 (2 * (FFTParams M).K₀) := by
    have := clog_two_K₀_ge_two hM; omega
  have hlt : 2 ^ (Nat.clog 2 (2 * (FFTParams M).K₀) - 1) < 2 * (FFTParams M).K₀ :=
    Nat.pow_pred_clog_lt_self (by norm_num) (by have := K₀_ge_two hM; omega)
  have hpow : 2 ^ Nat.clog 2 (2 * (FFTParams M).K₀) =
      2 * 2 ^ (Nat.clog 2 (2 * (FFTParams M).K₀) - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hpos]
    rw [pow_succ, mul_comm]
  omega

lemma D_ge_four {M : ℕ} (hM : 16 ≤ M) : 4 ≤ (FFTParams M).D := by
  have h1 := two_mul_K₀_le_D M
  have h2 := K₀_ge_two hM
  omega

lemma log_D (M : ℕ) : Nat.log 2 (FFTParams M).D = Nat.clog 2 (2 * (FFTParams M).K₀) := by
  rw [D_def, Nat.log_pow (by norm_num)]

theorem R₁_mul_R₂ (M : ℕ) : (FFTParams M).R₁ * (FFTParams M).R₂ = (FFTParams M).D := by
  rw [R₂_def, R₁_def, log_D, D_def]
  set d := Nat.clog 2 (2 * (FFTParams M).K₀)
  exact Nat.mul_div_cancel' (Nat.pow_dvd_pow 2 (Nat.div_le_self d 2))

lemma R₂_eq_pow (M : ℕ) :
    (FFTParams M).R₂ =
      2 ^ (Nat.clog 2 (2 * (FFTParams M).K₀) - Nat.clog 2 (2 * (FFTParams M).K₀) / 2) := by
  rw [R₂_def, R₁_def, log_D, D_def]
  exact Nat.pow_div (Nat.div_le_self _ 2) (by norm_num)

lemma R₁_pos (M : ℕ) : 0 < (FFTParams M).R₁ := by rw [R₁_def]; positivity
lemma R₂_pos (M : ℕ) : 0 < (FFTParams M).R₂ := by rw [R₂_eq_pow]; positivity

lemma R₁_le_R₂ (M : ℕ) : (FFTParams M).R₁ ≤ (FFTParams M).R₂ := by
  rw [R₁_def, log_D, R₂_eq_pow]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

lemma R₂_le_two_mul_R₁ (M : ℕ) : (FFTParams M).R₂ ≤ 2 * (FFTParams M).R₁ := by
  rw [R₁_def, log_D, R₂_eq_pow]
  set d := Nat.clog 2 (2 * (FFTParams M).K₀)
  calc 2 ^ (d - d / 2) ≤ 2 ^ (d / 2 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 2 * 2 ^ (d / 2) := by rw [pow_succ, mul_comm]

lemma R₂_sq_le_two_mul_D (M : ℕ) : (FFTParams M).R₂ ^ 2 ≤ 2 * (FFTParams M).D := by
  have h1 := R₂_le_two_mul_R₁ M
  have h2 := R₁_mul_R₂ M
  calc (FFTParams M).R₂ ^ 2 = (FFTParams M).R₂ * (FFTParams M).R₂ := sq _
    _ ≤ (2 * (FFTParams M).R₁) * (FFTParams M).R₂ := Nat.mul_le_mul_right _ h1
    _ = 2 * (FFTParams M).D := by rw [mul_assoc, h2]

theorem K₀_mul_pow_lt_Q (M : ℕ) :
    (FFTParams M).K₀ * 2 ^ (2 * (FFTParams M).b) < (FFTParams M).Q := by
  rw [Q_def]
  have hle := Nat.le_pow_clog (by norm_num : 1 < 2) ((FFTParams M).K₀ * 2 ^ (2 * (FFTParams M).b) + 1)
  omega

theorem D_dvd_Q {M : ℕ} (hM : 16 ≤ M) : (FFTParams M).D ∣ (FFTParams M).Q := by
  rw [D_def, Q_def]
  apply Nat.pow_dvd_pow 2
  apply Nat.clog_mono_right 2
  have hb4 := b_ge_four hM
  have hpow : 2 ≤ 2 ^ (2 * (FFTParams M).b) :=
    le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hmul : 2 * (FFTParams M).K₀ ≤ (FFTParams M).K₀ * 2 ^ (2 * (FFTParams M).b) := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ hpow
  omega

lemma Q_lt_two_mul {M : ℕ} (hM : 16 ≤ M) :
    (FFTParams M).Q < 2 * ((FFTParams M).K₀ * 2 ^ (2 * (FFTParams M).b) + 1) := by
  rw [Q_def]
  set n := (FFTParams M).K₀ * 2 ^ (2 * (FFTParams M).b) + 1
  have hn : 2 ≤ n := by
    have hK := K₀_pos hM
    have hmul : 1 ≤ (FFTParams M).K₀ * 2 ^ (2 * (FFTParams M).b) := Nat.mul_pos hK Nat.one_le_two_pow
    omega
  have h1 : 1 ≤ Nat.clog 2 n := le_trans (by decide : 1 ≤ Nat.clog 2 2) (Nat.clog_mono_right 2 hn)
  have hlt : 2 ^ (Nat.clog 2 n - 1) < n := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
  have hpow : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel h1]
    rw [pow_succ, mul_comm]
  omega

theorem Q_mul_b_le_bound {M : ℕ} (hM : 16 ≤ M) :
    (FFTParams M).Q * (FFTParams M).b ≤ 16 * M ^ 3 := by
  have hQlt := Q_lt_two_mul hM
  have h2b : 2 ^ (FFTParams M).b < 2 * M := two_pow_b_lt (by omega)
  have h22b : 2 ^ (2 * (FFTParams M).b) < 4 * M ^ 2 := by
    rw [two_mul, pow_add]
    calc 2 ^ (FFTParams M).b * 2 ^ (FFTParams M).b < (2 * M) * (2 * M) :=
          Nat.mul_lt_mul_of_lt_of_lt h2b h2b
      _ = 4 * M ^ 2 := by ring
  have hKb := K₀_mul_b_le_two_M hM
  have hbM := b_le_M hM
  have hstep : ((FFTParams M).K₀ * 2 ^ (2 * (FFTParams M).b) + 1) * (FFTParams M).b ≤ 8 * M ^ 3 := by
    have h1 : (FFTParams M).K₀ * (FFTParams M).b * 2 ^ (2 * (FFTParams M).b) ≤
        (2 * M) * (4 * M ^ 2 - 1) := Nat.mul_le_mul hKb (by omega)
    have h2 : ((FFTParams M).K₀ * 2 ^ (2 * (FFTParams M).b) + 1) * (FFTParams M).b =
        (FFTParams M).K₀ * (FFTParams M).b * 2 ^ (2 * (FFTParams M).b) + (FFTParams M).b := by ring
    have h3 : 1 ≤ 4 * M ^ 2 := by nlinarith
    have h4 : (2 * M) * (4 * M ^ 2 - 1) + 2 * M = 8 * M ^ 3 := by
      calc (2 * M) * (4 * M ^ 2 - 1) + 2 * M = (2 * M) * (4 * M ^ 2 - 1 + 1) := by ring
        _ = (2 * M) * (4 * M ^ 2) := by rw [Nat.sub_add_cancel h3]
        _ = 8 * M ^ 3 := by ring
    rw [h2]; omega
  calc (FFTParams M).Q * (FFTParams M).b
      ≤ 2 * ((FFTParams M).K₀ * 2 ^ (2 * (FFTParams M).b) + 1) * (FFTParams M).b :=
        Nat.mul_le_mul_right _ (le_of_lt hQlt)
    _ = 2 * (((FFTParams M).K₀ * 2 ^ (2 * (FFTParams M).b) + 1) * (FFTParams M).b) := by ring
    _ ≤ 2 * (8 * M ^ 3) := Nat.mul_le_mul_left 2 hstep
    _ = 16 * M ^ 3 := by ring

theorem Q_le_bound {M : ℕ} (hM : 16 ≤ M) : (FFTParams M).Q ≤ 16 * M ^ 3 := by
  have h1 := Q_mul_b_le_bound hM
  have hb : 1 ≤ (FFTParams M).b := by have := b_ge_four hM; omega
  exact le_trans (Nat.le_mul_of_pos_right _ hb) h1

end FFTParams

/-- Any `g : ZMod p` with `g ^ ((p - 1) / 2) = -1` produces a primitive `2 ^ d`-th root of unity
`ρ = g ^ ((p - 1) / 2 ^ d)` whenever `1 ≤ d` and `2 ^ d ∣ p - 1`. -/
theorem isPrimitiveRoot_of_half_pow_eq_neg_one {p d : ℕ} [Fact p.Prime]
    (hd : 1 ≤ d) (hD : 2 ^ d ∣ p - 1) (g : ZMod p)
    (hg : g ^ ((p - 1) / 2) = -1) :
    IsPrimitiveRoot (g ^ ((p - 1) / 2 ^ d)) (2 ^ d) := by
  have hp : p.Prime := Fact.out
  have h2dvd : 2 ∣ p - 1 := dvd_trans (by
    calc 2 = 2 ^ 1 := by norm_num
      _ ∣ 2 ^ d := Nat.pow_dvd_pow 2 hd) hD
  have hneg_ne_one : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h2zero : (2 : ZMod p) = 0 := by
      have : (1 : ZMod p) + 1 = 0 := by linear_combination -h
      simpa [one_add_one_eq_two] using this
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2zero)
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have hp2 : p ≠ 2 := by intro h2; subst h2; norm_num at h2dvd
    have := hp.two_le; omega
  set ρ : ZMod p := g ^ ((p - 1) / 2 ^ d)
  have hpowD : ρ ^ (2 ^ d) = 1 := by
    rw [← pow_mul, Nat.div_mul_cancel hD]
    have h2mul : p - 1 = (p - 1) / 2 * 2 := (Nat.div_mul_cancel h2dvd).symm
    rw [h2mul, pow_mul, hg]; norm_num
  have hpowHalf : ρ ^ (2 ^ (d - 1)) = -1 := by
    rw [← pow_mul]
    have hexp : (p - 1) / 2 ^ d * 2 ^ (d - 1) = (p - 1) / 2 := by
      rcases hD with ⟨k, hk⟩
      have h2d : 2 ^ d = 2 ^ (d - 1) * 2 := by
        conv_lhs => rw [← Nat.sub_add_cancel hd]
        rw [pow_succ]
      rw [hk, Nat.mul_div_cancel_left k (by positivity)]
      rw [h2d, mul_assoc, mul_comm 2 k, ← mul_assoc, Nat.mul_div_cancel _ (by norm_num)]
      ring
    rw [hexp, hg]
  rw [IsPrimitiveRoot.iff_orderOf]
  have hord_dvd : orderOf ρ ∣ 2 ^ d := orderOf_dvd_of_pow_eq_one hpowD
  obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hord_dvd
  have hk_eq_d : k = d := by
    by_contra hne
    have h1 : ρ ^ (2 ^ (d - 1)) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (hk_eq ▸ Nat.pow_dvd_pow 2 (by omega))
    exact hneg_ne_one (hpowHalf.symm.trans h1)
  rw [hk_eq, hk_eq_d]

/-- Every odd prime `p` admits a quadratic non-residue `g : ZMod p` with `g ^ ((p - 1) / 2) = -1`. -/
theorem exists_quad_nonres_half_pow {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ g : ZMod p, g ^ ((p - 1) / 2) = -1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord_u : orderOf u = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card, ZMod.card_units]
  have h2dvd : 2 ∣ p - 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · exact absurd rfl hp2
    · omega
  refine ⟨(u : ZMod p), ?_⟩
  have hsq : ((u : ZMod p) ^ ((p - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, Nat.div_mul_cancel h2dvd]
    have : u ^ (p - 1) = 1 := by rw [← hord_u]; exact pow_orderOf_eq_one u
    rw [← Units.val_pow_eq_pow_val, this, Units.val_one]
  rcases sq_eq_one_iff.mp hsq with h1 | hneg
  · exfalso
    have hdvd : orderOf u ∣ (p - 1) / 2 := orderOf_dvd_of_pow_eq_one (Units.ext (by simpa using h1))
    rw [hord_u] at hdvd
    have hle : p - 1 ≤ (p - 1) / 2 := Nat.le_of_dvd (by have := hp.two_le; omega) hdvd
    have := hp.two_le; omega
  · exact hneg

/-- Bundled FFT prime, primitive `D`-th root of unity, and inverse `D⁻¹` in `ZMod p` (Lemma 3). -/
structure FFTPrimeData (M : ℕ) where
  p : ℕ
  hp : p.Prime
  p_gt : (FFTParams M).K₀ * 2 ^ (2 * (FFTParams M).b) < p
  D_dvd_p_sub_one : (FFTParams M).D ∣ p - 1
  ρ : ZMod p
  hρ : IsPrimitiveRoot ρ (FFTParams M).D
  D_inv : ZMod p
  hD_inv : ((FFTParams M).D : ZMod p) * D_inv = 1

/-- Bit-width `w := Nat.clog 2 p` of an FFT prime modulus. -/
def FFTPrimeData.w {M : ℕ} (F : FFTPrimeData M) : ℕ := Nat.clog 2 F.p

lemma FFTPrimeData.p_le_two_pow_w {M : ℕ} (F : FFTPrimeData M) : F.p ≤ 2 ^ F.w :=
  Nat.le_pow_clog (by norm_num) F.p

lemma FFTPrimeData.p_lt_two_pow_w {M : ℕ} (F : FFTPrimeData M) (hM : 16 ≤ M) : F.p < 2 ^ F.w := by
  have hle := F.p_le_two_pow_w
  have hne : F.p ≠ 2 ^ F.w := by
    intro heq
    have hgt : 4 < F.p := by
      have hK := FFTParams.K₀_pos hM
      have hb := FFTParams.b_ge_four hM
      have hpow : 16 ≤ 2 ^ (2 * (FFTParams M).b) :=
        le_trans (by norm_num : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by norm_num) (by omega))
      have := F.p_gt
      nlinarith
    have hw : 2 ≤ F.w := by
      by_contra hlt
      have : 2 ^ F.w ≤ 2 := by
        have : F.w ≤ 1 := by omega
        calc 2 ^ F.w ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) this
          _ = 2 := by norm_num
      omega
    have h2dvd : 2 ∣ F.p := by
      rw [heq]; exact dvd_pow_self 2 (by omega)
    rcases (Nat.dvd_prime F.hp).mp h2dvd with h1 | h2 <;> omega
  omega

/-- Existence of a positive multiplier `c ≥ 1` making `c * (FFTParams M).Q + 1` prime (from
Dirichlet's theorem via `Model.exists_prime_modEq`). -/
theorem exists_fft_multiplier {M : ℕ} (hM : 16 ≤ M) :
    ∃ c : ℕ, 1 ≤ c ∧ Nat.Prime (c * (FFTParams M).Q + 1) := by
  set Q := (FFTParams M).Q
  have hQ2 : 2 ≤ Q := by
    have hK := FFTParams.K₀_pos hM
    have hb4 := FFTParams.b_ge_four hM
    have hgt := FFTParams.K₀_mul_pow_lt_Q M
    have hpow : 2 ≤ 2 ^ (2 * (FFTParams M).b) :=
      le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega))
    nlinarith
  obtain ⟨p, hp, hmod⟩ := Model.exists_prime_modEq Q 1 hQ2 (Nat.coprime_one_left Q)
  have hQ_dvd : Q ∣ p - 1 := (Nat.modEq_iff_dvd' hp.one_le).mp hmod.symm
  obtain ⟨c, hc⟩ := hQ_dvd
  have hc_pos : 1 ≤ c := by
    by_contra hc0; have : c = 0 := by omega
    rw [this, mul_zero] at hc; have := hp.two_le; omega
  have hp_eq : p = c * Q + 1 := by
    have := hp.one_le; have hc' : p - 1 = c * Q := by rw [mul_comm]; exact hc
    omega
  exact ⟨c, hc_pos, hp_eq ▸ hp⟩

/-- The least multiplier `c ≥ 1` such that `c * (FFTParams M).Q + 1` is prime (Lemma 3). -/
noncomputable def leastFFTMultiplier {M : ℕ} (hM : 16 ≤ M) : ℕ :=
  Nat.find (exists_fft_multiplier hM)

/-- The least FFT prime `p = c * (FFTParams M).Q + 1` with `c ≥ 1` (Lemma 3). -/
noncomputable def leastFFTPrime {M : ℕ} (hM : 16 ≤ M) : ℕ :=
  leastFFTMultiplier hM * (FFTParams M).Q + 1

theorem leastFFTMultiplier_pos {M : ℕ} (hM : 16 ≤ M) : 1 ≤ leastFFTMultiplier hM :=
  (Nat.find_spec (exists_fft_multiplier hM)).1

theorem leastFFTPrime_prime {M : ℕ} (hM : 16 ≤ M) : (leastFFTPrime hM).Prime :=
  (Nat.find_spec (exists_fft_multiplier hM)).2

theorem leastFFTPrime_gt {M : ℕ} (hM : 16 ≤ M) :
    (FFTParams M).K₀ * 2 ^ (2 * (FFTParams M).b) < leastFFTPrime hM := by
  have hQ_gt := FFTParams.K₀_mul_pow_lt_Q M
  have hQ_le : (FFTParams M).Q ≤ leastFFTMultiplier hM * (FFTParams M).Q :=
    Nat.le_mul_of_pos_left _ (leastFFTMultiplier_pos hM)
  unfold leastFFTPrime; omega

theorem leastFFTPrime_D_dvd {M : ℕ} (hM : 16 ≤ M) :
    (FFTParams M).D ∣ leastFFTPrime hM - 1 := by
  have hsub : leastFFTPrime hM - 1 = leastFFTMultiplier hM * (FFTParams M).Q := by
    unfold leastFFTPrime; omega
  rw [hsub]
  exact dvd_mul_of_dvd_right (FFTParams.D_dvd_Q hM) _

theorem exists_quad_nonres_nat {M : ℕ} (hM : 16 ≤ M) :
    ∃ g : ℕ, 2 ≤ g ∧ g < leastFFTPrime hM ∧
      (g : ZMod (leastFFTPrime hM)) ^ ((leastFFTPrime hM - 1) / 2) = -1 := by
  have : Fact (leastFFTPrime hM).Prime := ⟨leastFFTPrime_prime hM⟩
  have hp2 : leastFFTPrime hM ≠ 2 := by
    have hD4 := FFTParams.D_ge_four hM
    have hDle := Nat.le_of_dvd (by have := (leastFFTPrime_prime hM).two_le; omega) (leastFFTPrime_D_dvd hM)
    omega
  obtain ⟨g, hg⟩ := exists_quad_nonres_half_pow (p := leastFFTPrime hM) hp2
  have hpos : 0 < (leastFFTPrime hM - 1) / 2 := by
    have := (leastFFTPrime_prime hM).two_le; omega
  have hneg1_ne_zero : (-1 : ZMod (leastFFTPrime hM)) ≠ 0 := by
    intro h0
    have : (1 : ZMod (leastFFTPrime hM)) = 0 := by simpa using congrArg Neg.neg h0
    exact one_ne_zero this
  have hneg1_ne_one : (-1 : ZMod (leastFFTPrime hM)) ≠ 1 := by
    intro h1
    have h2 : (2 : ZMod (leastFFTPrime hM)) = 0 := by
      have : (1 : ZMod (leastFFTPrime hM)) + 1 = 0 := by
        calc (1 : ZMod (leastFFTPrime hM)) + 1 = (-1 : ZMod (leastFFTPrime hM)) + 1 := by rw [h1]
          _ = 0 := neg_add_cancel 1
      simpa [one_add_one_eq_two] using this
    have hdvd : leastFFTPrime hM ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (leastFFTPrime hM)).mp h2
    have hle := Nat.le_of_dvd (by omega) hdvd
    have := (leastFFTPrime_prime hM).two_le; omega
  have hg0 : g ≠ 0 := by
    intro h0; subst h0; rw [zero_pow (by omega)] at hg; exact hneg1_ne_zero hg.symm
  have hg1 : g ≠ 1 := by
    intro h1; subst h1; rw [one_pow] at hg; exact hneg1_ne_one hg.symm
  refine ⟨g.val, ?_, g.val_lt, by simpa only [ZMod.natCast_zmod_val] using hg⟩
  by_contra hlt
  have hcases : g.val = 0 ∨ g.val = 1 := by omega
  rcases hcases with hv | hv
  · exact hg0 (by rw [← ZMod.natCast_zmod_val g, hv, Nat.cast_zero])
  · exact hg1 (by rw [← ZMod.natCast_zmod_val g, hv, Nat.cast_one])

/-- The least integer `g ∈ [2, p - 1]` satisfying `g^((p - 1) / 2) ≡ -1 (mod p)` (Paper Lemma 3). -/
noncomputable def leastQuadNonres {M : ℕ} (hM : 16 ≤ M) : ℕ :=
  Nat.find (exists_quad_nonres_nat hM)

theorem leastQuadNonres_spec {M : ℕ} (hM : 16 ≤ M) :
    2 ≤ leastQuadNonres hM ∧ leastQuadNonres hM < leastFFTPrime hM ∧
      (leastQuadNonres hM : ZMod (leastFFTPrime hM)) ^ ((leastFFTPrime hM - 1) / 2) = -1 :=
  Nat.find_spec (exists_quad_nonres_nat hM)

theorem leastQuadNonres_min {M : ℕ} (hM : 16 ≤ M) {g : ℕ} (hg : g < leastQuadNonres hM) :
    ¬ (2 ≤ g ∧ g < leastFFTPrime hM ∧
      (g : ZMod (leastFFTPrime hM)) ^ ((leastFFTPrime hM - 1) / 2) = -1) :=
  Nat.find_min (exists_quad_nonres_nat hM) hg

/-- Constructive primitive `D`-th root of unity `ρ = g^((p - 1) / D) mod p` built from the least
quadratic nonresidue `leastQuadNonres hM` (Paper Lemma 3). -/
noncomputable def primitiveRoot {M : ℕ} (hM : 16 ≤ M) : ZMod (leastFFTPrime hM) :=
  (leastQuadNonres hM : ZMod (leastFFTPrime hM)) ^ ((leastFFTPrime hM - 1) / (FFTParams M).D)

theorem primitiveRoot_spec {M : ℕ} (hM : 16 ≤ M) :
    IsPrimitiveRoot (primitiveRoot hM) (FFTParams M).D := by
  have : Fact (leastFFTPrime hM).Prime := ⟨leastFFTPrime_prime hM⟩
  have hg := (leastQuadNonres_spec hM).2.2
  have hd_ge := FFTParams.clog_two_K₀_ge_two hM
  simpa [primitiveRoot, FFTParams.D_def] using
    isPrimitiveRoot_of_half_pow_eq_neg_one (p := leastFFTPrime hM)
      (d := Nat.clog 2 (2 * (FFTParams M).K₀)) (by omega)
      (by simpa [FFTParams.D_def] using leastFFTPrime_D_dvd hM) _ hg

/-- Canonical `FFTPrimeData M` built on `leastFFTPrime hM` and `primitiveRoot hM`. -/
noncomputable def leastFFTPrimeData {M : ℕ} (hM : 16 ≤ M) : FFTPrimeData M :=
  haveI : Fact (leastFFTPrime hM).Prime := ⟨leastFFTPrime_prime hM⟩
  { p := leastFFTPrime hM
    hp := leastFFTPrime_prime hM
    p_gt := leastFFTPrime_gt hM
    D_dvd_p_sub_one := leastFFTPrime_D_dvd hM
    ρ := primitiveRoot hM
    hρ := primitiveRoot_spec hM
    D_inv := ((FFTParams M).D : ZMod (leastFFTPrime hM))⁻¹
    hD_inv := by
      apply mul_inv_cancel₀
      intro h0
      have hdvd : leastFFTPrime hM ∣ (FFTParams M).D := (ZMod.natCast_eq_zero_iff _ _).mp h0
      have hDpos : 0 < (FFTParams M).D := by have := FFTParams.D_ge_four hM; omega
      have hple := Nat.le_of_dvd hDpos hdvd
      have hDle := Nat.le_of_dvd (by have := (leastFFTPrime_prime hM).two_le; omega) (leastFFTPrime_D_dvd hM)
      omega }

/-- **Lemma 3 (`lem:fft-prime`, polynomial size & logarithmic bit-width bound)**:
under `Model.UnconditionalLinnik5`, `leastFFTPrime hM ≤ C₀ * Q ^ 5` and
`(leastFFTPrimeData hM).w ≤ Nat.clog 2 C₀ + 20 + 15 * b = O(log M)`. -/
theorem fft_prime_bound (hL : Model.UnconditionalLinnik5) :
    ∃ C₀ : ℕ, 1 ≤ C₀ ∧ ∀ (M : ℕ) (hM : 16 ≤ M),
      leastFFTPrime hM ≤ C₀ * (FFTParams M).Q ^ 5 ∧
      (leastFFTPrimeData hM).w ≤ Nat.clog 2 C₀ + 20 + 15 * (FFTParams M).b := by
  rcases hL with ⟨C₀, hC₀, hlinnik⟩
  refine ⟨C₀, hC₀, fun M hM => ?_⟩
  set Q := (FFTParams M).Q
  have hQ2 : 2 ≤ Q := by
    have hK := FFTParams.K₀_pos hM
    have hb4 := FFTParams.b_ge_four hM
    have hgt := FFTParams.K₀_mul_pow_lt_Q M
    have hpow : 2 ≤ 2 ^ (2 * (FFTParams M).b) :=
      le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega))
    nlinarith
  set p₀ := Model.leastPrimeAP Q 1 hQ2 (Nat.coprime_one_left Q)
  have hp₀ : p₀.Prime := NumberTheory.leastPrimeAP_prime Q 1 hQ2 (Nat.coprime_one_left Q)
  have hmod₀ : p₀ ≡ 1 [MOD Q] := NumberTheory.leastPrimeAP_modEq Q 1 hQ2 (Nat.coprime_one_left Q)
  have hle₀ : p₀ ≤ C₀ * Q ^ 5 := hlinnik Q 1 hQ2 le_rfl (by omega) (Nat.coprime_one_left Q)
  obtain ⟨c₀, hc₀⟩ := (Nat.modEq_iff_dvd' hp₀.one_le).mp hmod₀.symm
  have hc₀_pos : 1 ≤ c₀ := by
    by_contra h0; have : c₀ = 0 := by omega
    rw [this, mul_zero] at hc₀; have := hp₀.two_le; omega
  have hp₀_eq : p₀ = c₀ * Q + 1 := by
    have := hp₀.one_le; have hc' : p₀ - 1 = c₀ * Q := by rw [mul_comm]; exact hc₀
    omega
  have hc_le : leastFFTMultiplier hM ≤ c₀ :=
    Nat.find_min' (exists_fft_multiplier hM) ⟨hc₀_pos, hp₀_eq ▸ hp₀⟩
  have hple : leastFFTPrime hM ≤ C₀ * Q ^ 5 := by
    calc leastFFTPrime hM = leastFFTMultiplier hM * Q + 1 := rfl
      _ ≤ c₀ * Q + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right Q hc_le) 1
      _ = p₀ := hp₀_eq.symm
      _ ≤ C₀ * Q ^ 5 := hle₀
  refine ⟨hple, ?_⟩
  change Nat.clog 2 (leastFFTPrime hM) ≤ Nat.clog 2 C₀ + 20 + 15 * (FFTParams M).b
  have hQle := FFTParams.Q_le_bound hM
  have hMle := FFTParams.M_le_two_pow_b M
  have hC₀le : C₀ ≤ 2 ^ Nat.clog 2 C₀ := Nat.le_pow_clog (by norm_num) C₀
  have hQpow : Q ≤ 2 ^ (4 + 3 * (FFTParams M).b) := by
    calc Q ≤ 16 * M ^ 3 := hQle
      _ ≤ 16 * (2 ^ (FFTParams M).b) ^ 3 := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hMle 3)
      _ = 2 ^ 4 * 2 ^ (3 * (FFTParams M).b) := by rw [← pow_mul]; ring
      _ = 2 ^ (4 + 3 * (FFTParams M).b) := by rw [pow_add]
  have hple_pow : leastFFTPrime hM ≤ 2 ^ (Nat.clog 2 C₀ + 20 + 15 * (FFTParams M).b) := by
    calc leastFFTPrime hM ≤ C₀ * Q ^ 5 := hple
      _ ≤ 2 ^ Nat.clog 2 C₀ * (2 ^ (4 + 3 * (FFTParams M).b)) ^ 5 :=
          Nat.mul_le_mul hC₀le (Nat.pow_le_pow_left hQpow 5)
      _ = 2 ^ Nat.clog 2 C₀ * 2 ^ ((4 + 3 * (FFTParams M).b) * 5) := by rw [← pow_mul]
      _ = 2 ^ (Nat.clog 2 C₀ + (4 + 3 * (FFTParams M).b) * 5) := by rw [← pow_add]
      _ = 2 ^ (Nat.clog 2 C₀ + 20 + 15 * (FFTParams M).b) := by congr 1; ring
  calc Nat.clog 2 (leastFFTPrime hM)
      ≤ Nat.clog 2 (2 ^ (Nat.clog 2 C₀ + 20 + 15 * (FFTParams M).b)) := Nat.clog_mono_right 2 hple_pow
    _ = Nat.clog 2 C₀ + 20 + 15 * (FFTParams M).b := Nat.clog_pow 2 _ (by norm_num)

/-- Convenience alias (`exists_fft_prime`) packaging Lemma 3. -/
theorem exists_fft_prime (hL : Model.UnconditionalLinnik5) :
    ∃ C₀ : ℕ, 1 ≤ C₀ ∧ ∀ (M : ℕ) (hM : 16 ≤ M),
      ∃ F : FFTPrimeData M,
        F.p = leastFFTPrime hM ∧
        F.p ≤ C₀ * (FFTParams M).Q ^ 5 ∧
        F.w ≤ Nat.clog 2 C₀ + 20 + 15 * (FFTParams M).b := by
  obtain ⟨C₀, hC₀, hb⟩ := fft_prime_bound hL
  exact ⟨C₀, hC₀, fun M hM => ⟨leastFFTPrimeData hM, rfl, (hb M hM).1, (hb M hM).2⟩⟩

/-! ## Section 4: Proposition 1 (`prop:fft-mul`) — Cooley–Tukey Linear-Edge FFT Multiplication -/

/-- Row-major bijection `Fin R₁ × Fin R₂ ≃ Fin D` when `R₁ * R₂ = D`. -/
def finProdEquiv (R₁ R₂ D : ℕ) (hD : R₁ * R₂ = D) : Fin R₁ × Fin R₂ ≃ Fin D where
  toFun p := ⟨p.1.val * R₂ + p.2.val, by
    have h1 := p.1.isLt; have h2 := p.2.isLt
    have hmul : (p.1.val + 1) * R₂ ≤ R₁ * R₂ := Nat.mul_le_mul_right R₂ h1
    nlinarith⟩
  invFun j :=
    have hR₂ : 0 < R₂ := by
      by_contra h0; have : R₂ = 0 := by omega
      rw [this, mul_zero] at hD; have := j.isLt; omega
    (⟨j.val / R₂, (Nat.div_lt_iff_lt_mul hR₂).mpr (by rw [hD]; exact j.isLt)⟩,
     ⟨j.val % R₂, Nat.mod_lt j.val hR₂⟩)
  left_inv p := by
    have hR₂ : 0 < R₂ := Nat.pos_of_ne_zero (by intro h0; have := p.2.isLt; omega)
    apply Prod.ext <;> apply Fin.ext <;> dsimp only
    · rw [mul_comm p.1.val R₂, Nat.mul_add_div hR₂, Nat.div_eq_of_lt p.2.isLt, add_zero]
    · rw [mul_comm p.1.val R₂, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv j := by apply Fin.ext; dsimp only; rw [mul_comm, Nat.div_add_mod]

/-- Two-stage Cooley–Tukey forward DFT factorization over `ZMod p`. -/
theorem cooley_tukey_dft {p R₁ R₂ D : ℕ} (hD : R₁ * R₂ = D)
    (ρ : ZMod p) (hρ : ρ ^ D = 1) (x : Fin D → ZMod p) (k₁ : Fin R₁) (k₂ : Fin R₂) :
    ∑ j : Fin D, x j * ρ ^ (j.val * (k₂.val * R₁ + k₁.val)) =
      ∑ j₂ : Fin R₂,
        (ρ ^ (k₁.val * j₂.val) *
          ∑ j₁ : Fin R₁,
            x (finProdEquiv R₁ R₂ D hD (j₁, j₂)) * (ρ ^ R₂) ^ (j₁.val * k₁.val)) *
        (ρ ^ R₁) ^ (j₂.val * k₂.val) := by
  rw [← (finProdEquiv R₁ R₂ D hD).sum_comp, Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl; intro j₂ _
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro j₁ _
  dsimp only [finProdEquiv, Equiv.coe_fn_mk]
  have hexp : (j₁.val * R₂ + j₂.val) * (k₂.val * R₁ + k₁.val) =
      D * (j₁.val * k₂.val) + (k₁.val * j₂.val + R₂ * (j₁.val * k₁.val) + R₁ * (j₂.val * k₂.val)) := by
    rw [← hD]; ring
  rw [hexp, pow_add, pow_mul, hρ, one_pow, one_mul, pow_add, pow_add, pow_mul, pow_mul]
  ring

/-- Two-stage Cooley–Tukey inverse DFT factorization over `ZMod p`. -/
theorem cooley_tukey_idft {p R₁ R₂ D : ℕ} (hD : R₁ * R₂ = D)
    (η : ZMod p) (hη : η ^ D = 1) (cHat : Fin D → ZMod p) (j₁ : Fin R₁) (j₂ : Fin R₂) :
    ∑ k : Fin D, cHat k * η ^ (k.val * (j₁.val * R₂ + j₂.val)) =
      ∑ k₁ : Fin R₁,
        (η ^ (k₁.val * j₂.val) *
          ∑ k₂ : Fin R₂,
            cHat (finProdEquiv R₂ R₁ D (by rw [mul_comm, hD]) (k₂, k₁)) *
              (η ^ R₁) ^ (k₂.val * j₂.val)) *
        (η ^ R₂) ^ (k₁.val * j₁.val) := by
  rw [← (finProdEquiv R₂ R₁ D (by rw [mul_comm, hD])).sum_comp, Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl; intro k₁ _
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro k₂ _
  dsimp only [finProdEquiv, Equiv.coe_fn_mk]
  have hexp : (k₂.val * R₁ + k₁.val) * (j₁.val * R₂ + j₂.val) =
      D * (k₂.val * j₁.val) + (k₁.val * j₂.val + R₁ * (k₂.val * j₂.val) + R₂ * (k₁.val * j₁.val)) := by
    rw [← hD]; ring
  rw [hexp, pow_add, pow_mul, hη, one_pow, one_mul, pow_add, pow_add, pow_mul, pow_mul]
  ring

private lemma primitiveRoot_inv_eq_pow {p D : ℕ} [Fact p.Prime] (hD : 0 < D)
    {ρ : ZMod p} (hρ : IsPrimitiveRoot ρ D) : ρ⁻¹ = ρ ^ (D - 1) := by
  have hmul : ρ * ρ ^ (D - 1) = 1 := by rw [← pow_succ', Nat.sub_add_cancel hD, hρ.pow_eq_one]
  have hne : ρ ≠ 0 := fun h0 => zero_ne_one (by rw [h0, zero_mul] at hmul; exact hmul)
  exact (mul_left_cancel₀ hne (by rw [mul_inv_cancel₀ hne, hmul])).symm

private lemma dft_geom_sum {p D : ℕ} [Fact p.Prime]
    {ρ : ZMod p} (hρ : IsPrimitiveRoot ρ D) (m : ℕ) :
    ∑ k : Fin D, (ρ ^ m) ^ k.val = if D ∣ m then (D : ZMod p) else 0 := by
  by_cases hdvd : D ∣ m
  · rw [ite_eq_left hdvd, (hρ.pow_eq_one_iff_dvd m).mpr hdvd]; simp
  · rw [ite_eq_right hdvd]
    have hne : ρ ^ m ≠ 1 := fun h => hdvd ((hρ.pow_eq_one_iff_dvd m).mp h)
    have hsum : (∑ k : Fin D, (ρ ^ m) ^ k.val) * (ρ ^ m - 1) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun k => (ρ ^ m) ^ k) D, geom_sum_mul,
          ← pow_mul, mul_comm m D, pow_mul, hρ.pow_eq_one, one_pow, sub_self]
    exact (mul_eq_zero.mp hsum).resolve_right (sub_ne_zero.mpr hne)

theorem dft_orthogonality {p D : ℕ} [Fact p.Prime] (hD : 0 < D)
    {ρ : ZMod p} (hρ : IsPrimitiveRoot ρ D) (a b : Fin D) :
    ∑ k : Fin D, ρ ^ (a.val * k.val) * (ρ⁻¹) ^ (b.val * k.val) =
      if a = b then (D : ZMod p) else 0 := by
  have hinv := primitiveRoot_inv_eq_pow hD hρ
  have hrew : ∀ k : Fin D,
      ρ ^ (a.val * k.val) * (ρ⁻¹) ^ (b.val * k.val) = (ρ ^ (a.val + b.val * (D - 1))) ^ k.val := by
    intro k; rw [hinv, ← pow_mul, ← pow_add, ← pow_mul]; congr 1; ring
  simp_rw [hrew]; rw [dft_geom_sum hρ]
  have hiff : D ∣ a.val + b.val * (D - 1) ↔ a = b := by
    have hsum : a.val + b.val * (D - 1) + b.val = a.val + b.val * D := by
      have : b.val * (D - 1) + b.val = b.val * D := by
        calc b.val * (D - 1) + b.val = b.val * (D - 1 + 1) := by ring
          _ = b.val * D := by rw [Nat.sub_add_cancel hD]
      omega
    constructor
    · rintro ⟨q, hq⟩
      have hmod : a.val % D = b.val % D := by
        have h1 : (a.val + b.val * (D - 1) + b.val) % D = b.val % D := by rw [hq, Nat.mul_add_mod]
        have h2 : (a.val + b.val * D) % D = a.val % D := Nat.add_mul_mod_self_right a.val b.val D
        rw [hsum] at h1; exact h2.symm.trans h1
      rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at hmod
      exact Fin.ext hmod
    · rintro rfl
      refine ⟨a.val, ?_⟩
      have : a.val * (D - 1) + a.val = a.val * D := by
        calc a.val * (D - 1) + a.val = a.val * (D - 1 + 1) := by ring
          _ = a.val * D := by rw [Nat.sub_add_cancel hD]
      rw [mul_comm D a.val]; omega
  by_cases hab : a = b
  · rw [ite_eq_left (hiff.mpr hab), ite_eq_left hab]
  · rw [ite_eq_right (fun h => hab (hiff.mp h)), ite_eq_right hab]

/-- Exact integer linear convolution `c_j = ∑_{u + v = j} x_u * y_v`. -/
def linConv (K₀ : ℕ) (x y : Fin K₀ → ℕ) (j : ℕ) : ℕ :=
  ∑ u : Fin K₀, ∑ v : Fin K₀, if u.val + v.val = j then x u * y v else 0

theorem linConv_le_bound (K₀ b : ℕ) (x y : Fin K₀ → ℕ)
    (hx : ∀ u : Fin K₀, x u < 2 ^ b) (hy : ∀ v : Fin K₀, y v < 2 ^ b) (j : ℕ) :
    linConv K₀ x y j ≤ K₀ * (2 ^ b - 1) ^ 2 := by
  unfold linConv
  calc ∑ u : Fin K₀, ∑ v : Fin K₀, (if u.val + v.val = j then x u * y v else 0)
      ≤ ∑ _u : Fin K₀, (2 ^ b - 1) ^ 2 := by
        apply Finset.sum_le_sum; intro u _
        by_cases h : u.val ≤ j ∧ j - u.val < K₀
        · let v₀ : Fin K₀ := ⟨j - u.val, h.2⟩
          have hsingle : (∑ v : Fin K₀, if u.val + v.val = j then x u * y v else 0) = x u * y v₀ := by
            rw [Finset.sum_eq_single v₀]
            · simp [v₀, show u.val + (j - u.val) = j by omega]
            · intro v _ hne
              have : u.val + v.val ≠ j := fun heq => hne (Fin.ext (by dsimp [v₀]; omega))
              simp [this]
            · intro hmem; exact absurd (Finset.mem_univ v₀) hmem
          rw [hsingle, sq]
          exact Nat.mul_le_mul (Nat.le_sub_one_of_lt (hx u)) (Nat.le_sub_one_of_lt (hy v₀))
        · have hzero : (∑ v : Fin K₀, if u.val + v.val = j then x u * y v else 0) = 0 := by
            apply Finset.sum_eq_zero; intro v _
            have : u.val + v.val ≠ j := fun heq => h ⟨by omega, by have := v.isLt; omega⟩
            simp [this]
          rw [hzero]; exact Nat.zero_le _
    _ = K₀ * (2 ^ b - 1) ^ 2 := by simp

theorem K₀_mul_pred_sq_lt (K₀ b : ℕ) (hK : 1 ≤ K₀) (_hb : 1 ≤ b) :
    K₀ * (2 ^ b - 1) ^ 2 < K₀ * 2 ^ (2 * b) := by
  have h1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have hlt : 2 ^ b - 1 < 2 ^ b := by omega
  have hsq : (2 ^ b - 1) ^ 2 < 2 ^ (2 * b) := by
    rw [two_mul, pow_add, sq]; exact Nat.mul_lt_mul_of_lt_of_lt hlt hlt
  exact Nat.mul_lt_mul_of_pos_left hsq (by omega)

private lemma sum_fin_truncate {α : Type*} [AddCommMonoid α] {A B : ℕ} (hAB : A ≤ B) (f : Fin A → α) :
    (∑ i : Fin B, if h : i.val < A then f ⟨i.val, h⟩ else 0) = ∑ i : Fin A, f i := by
  rw [Fin.sum_univ_eq_sum_range (fun n => if h : n < A then f ⟨n, h⟩ else 0) B]
  have hsub : (∑ n ∈ Finset.range B, if h : n < A then f ⟨n, h⟩ else 0) =
      ∑ n ∈ Finset.range A, if h : n < A then f ⟨n, h⟩ else 0 := by
    symm; apply Finset.sum_subset (Finset.range_mono hAB)
    intro n _ hn; have hge : ¬ n < A := by simpa [Finset.mem_range] using hn
    simp [hge]
  rw [hsub, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl; intro i _; simp [i.isLt]

/-- Exact convolution theorem over `ZMod p` (no wrap-around). -/
theorem idft_pointwise_mul_eq_linConv {p K₀ D : ℕ} [Fact p.Prime]
    (hD_pos : 0 < D) (h2K : 2 * K₀ ≤ D)
    {ρ D_inv : ZMod p} (hρ : IsPrimitiveRoot ρ D) (hD_inv : (D : ZMod p) * D_inv = 1)
    (x y : Fin K₀ → ℕ) (j : Fin D) :
    let xPad : Fin D → ZMod p := fun u => if h : u.val < K₀ then (x ⟨u.val, h⟩ : ZMod p) else 0
    let yPad : Fin D → ZMod p := fun v => if h : v.val < K₀ then (y ⟨v.val, h⟩ : ZMod p) else 0
    let xHat : Fin D → ZMod p := fun k => ∑ u : Fin D, xPad u * ρ ^ (u.val * k.val)
    let yHat : Fin D → ZMod p := fun k => ∑ v : Fin D, yPad v * ρ ^ (v.val * k.val)
    D_inv * ∑ k : Fin D, (xHat k * yHat k) * (ρ⁻¹) ^ (k.val * j.val) =
      (linConv K₀ x y j.val : ZMod p) := by
  intro xPad yPad xHat yHat
  have hKle : K₀ ≤ D := by omega
  have hxHat' : ∀ k : Fin D, xHat k = ∑ u : Fin K₀, (x u : ZMod p) * ρ ^ (u.val * k.val) := by
    intro k; dsimp only [xHat, xPad]
    have hrew : (∑ u : Fin D, (if h : u.val < K₀ then (x ⟨u.val, h⟩ : ZMod p) else 0) * ρ ^ (u.val * k.val)) =
        ∑ u : Fin D, if h : u.val < K₀ then (x ⟨u.val, h⟩ : ZMod p) * ρ ^ (u.val * k.val) else 0 := by
      apply Finset.sum_congr rfl; intro u _; split_ifs <;> simp
    rw [hrew]; exact sum_fin_truncate hKle (fun u => (x u : ZMod p) * ρ ^ (u.val * k.val))
  have hyHat' : ∀ k : Fin D, yHat k = ∑ v : Fin K₀, (y v : ZMod p) * ρ ^ (v.val * k.val) := by
    intro k; dsimp only [yHat, yPad]
    have hrew : (∑ v : Fin D, (if h : v.val < K₀ then (y ⟨v.val, h⟩ : ZMod p) else 0) * ρ ^ (v.val * k.val)) =
        ∑ v : Fin D, if h : v.val < K₀ then (y ⟨v.val, h⟩ : ZMod p) * ρ ^ (v.val * k.val) else 0 := by
      apply Finset.sum_congr rfl; intro v _; split_ifs <;> simp
    rw [hrew]; exact sum_fin_truncate hKle (fun v => (y v : ZMod p) * ρ ^ (v.val * k.val))
  have hexpand : ∑ k : Fin D, (xHat k * yHat k) * (ρ⁻¹) ^ (k.val * j.val) =
      ∑ u : Fin K₀, ∑ v : Fin K₀,
        ((x u : ZMod p) * (y v : ZMod p)) *
          ∑ k : Fin D, ρ ^ ((u.val + v.val) * k.val) * (ρ⁻¹) ^ (j.val * k.val) := by
    simp_rw [hxHat', hyHat']
    have hstep : ∀ k : Fin D,
        ((∑ u : Fin K₀, (x u : ZMod p) * ρ ^ (u.val * k.val)) *
          (∑ v : Fin K₀, (y v : ZMod p) * ρ ^ (v.val * k.val))) * (ρ⁻¹) ^ (k.val * j.val) =
        ∑ u : Fin K₀, ∑ v : Fin K₀,
          ((x u : ZMod p) * (y v : ZMod p)) *
            (ρ ^ ((u.val + v.val) * k.val) * (ρ⁻¹) ^ (j.val * k.val)) := by
      intro k; rw [Finset.sum_mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro u _
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro v _
      rw [add_mul, pow_add, mul_comm k.val j.val]; ring
    simp_rw [hstep]
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro u _
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro v _
    rw [← Finset.mul_sum]
  rw [hexpand]
  have horth : ∀ u v : Fin K₀,
      ∑ k : Fin D, ρ ^ ((u.val + v.val) * k.val) * (ρ⁻¹) ^ (j.val * k.val) =
        if u.val + v.val = j.val then (D : ZMod p) else 0 := by
    intro u v
    have huv_lt : u.val + v.val < D := by have := u.isLt; have := v.isLt; omega
    simpa [Fin.ext_iff] using dft_orthogonality hD_pos hρ ⟨u.val + v.val, huv_lt⟩ j
  simp_rw [horth]
  unfold linConv; push_cast
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _
  split_ifs
  · calc D_inv * ((x u : ZMod p) * (y v : ZMod p) * (D : ZMod p))
        = ((D : ZMod p) * D_inv) * ((x u : ZMod p) * (y v : ZMod p)) := by ring
      _ = (x u : ZMod p) * (y v : ZMod p) := by rw [hD_inv, one_mul]
  · simp

theorem wordSum_mul_eq_linConv (K₀ b : ℕ) (x y : Fin K₀ → ℕ) :
    (∑ u : Fin K₀, x u * 2 ^ (b * u.val)) * (∑ v : Fin K₀, y v * 2 ^ (b * v.val)) =
      ∑ j : Fin (2 * K₀), linConv K₀ x y j.val * 2 ^ (b * j.val) := by
  unfold linConv
  rw [Finset.sum_mul_sum]
  have h1 : ∀ u v : Fin K₀,
      x u * 2 ^ (b * u.val) * (y v * 2 ^ (b * v.val)) =
      ∑ j : Fin (2 * K₀), (if u.val + v.val = j.val then x u * y v else 0) * 2 ^ (b * j.val) := by
    intro u v
    have huv : u.val + v.val < 2 * K₀ := by have := u.isLt; have := v.isLt; omega
    rw [Finset.sum_eq_single ⟨u.val + v.val, huv⟩]
    · simp only [↓reduceIte]; rw [mul_add, pow_add]; ring
    · intro j _ hne; simp [show u.val + v.val ≠ j.val from fun h => hne (Fin.ext h.symm)]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  calc ∑ u : Fin K₀, ∑ v : Fin K₀, x u * 2 ^ (b * u.val) * (y v * 2 ^ (b * v.val))
      = ∑ u : Fin K₀, ∑ v : Fin K₀,
          ∑ j : Fin (2 * K₀), (if u.val + v.val = j.val then x u * y v else 0) * 2 ^ (b * j.val) := by
        apply Finset.sum_congr rfl; intro u _; apply Finset.sum_congr rfl; intro v _; exact h1 u v
    _ = ∑ j : Fin (2 * K₀),
          (∑ u : Fin K₀, ∑ v : Fin K₀, if u.val + v.val = j.val then x u * y v else 0) * 2 ^ (b * j.val) := by
        simp_rw [Finset.sum_mul]
        calc ∑ u : Fin K₀, ∑ v : Fin K₀,
              ∑ j : Fin (2 * K₀), (if u.val + v.val = j.val then x u * y v else 0) * 2 ^ (b * j.val)
            = ∑ u : Fin K₀, ∑ j : Fin (2 * K₀),
                ∑ v : Fin K₀, (if u.val + v.val = j.val then x u * y v else 0) * 2 ^ (b * j.val) := by
              apply Finset.sum_congr rfl; intro u _; exact Finset.sum_comm
          _ = ∑ j : Fin (2 * K₀), ∑ u : Fin K₀,
                ∑ v : Fin K₀, (if u.val + v.val = j.val then x u * y v else 0) * 2 ^ (b * j.val) :=
              Finset.sum_comm


end PrimeDirichletTM2.BTNMath
