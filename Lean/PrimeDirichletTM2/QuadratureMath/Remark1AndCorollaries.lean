import Mathlib.Data.Nat.Totient
import PrimeDirichletTM2.QuadratureMath.F30Core

/-!
# Remark 1 Multiplicative Summatory Identities and Corollaries 4–6 Algebraic Reductions

Pure mathematical formalization of:
1. **Remark 1 (`rem:mult-summatory`)**: exact algebraic & Bézout-witness identities for
   `mertensSum`, `squarefreeCount`, `divisorSum`, and `totientSum`.
2. **Corollaries 4, 5, and 6**: exact algebraic reductions for `piAP`, fixed-form dyadic search,
   and 2-form Möbius inversion for `goldbachPrefix`.
-/

namespace PrimeDirichletTM2.QuadratureMath

open scoped Classical ArithmeticFunction.Moebius
open Finset BigOperators PrimeDirichletTM2.Model PrimeDirichletTM2.NumberTheory

/-! ## Section 1: Remark 1 (`rem:mult-summatory`) — Classical Multiplicative Summatory Identities -/

/-- **Remark 1 (Mertens)**: exact complex expansion via coprime exponential sums. -/
theorem mertensSum_eq_one_add_ramanujan {N : ℕ} (hN : 1 ≤ N) :
    (mertensSum N : ℂ) =
      1 + ∑ d ∈ Finset.Icc 2 N,
        ∑ h ∈ (Finset.Ico 1 d).filter (fun h => Nat.Coprime h d),
          Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) / (d : ℂ)) := by
  unfold mertensSum
  have hIcc : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext x; simp only [mem_Icc, mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp), ArithmeticFunction.moebius_apply_one, Int.cast_add,
    Int.cast_one, Int.cast_sum]
  congr 1
  exact Finset.sum_congr rfl fun d hd => ramanujan_sum_eq_moebius (mem_Icc.mp hd).1

/-- **Remark 1 (Mertens)**: exact complex expansion via bounded Bézout witnesses. -/
theorem mertensSum_eq_one_add_bezout {N : ℕ} (hN : 1 ≤ N) :
    (mertensSum N : ℂ) =
      1 + ∑ d ∈ Finset.Icc 2 N,
        ∑ w ∈ bezoutWitnesses d,
          Complex.exp (2 * Real.pi * Complex.I * (w.1 : ℂ) / (d : ℂ)) := by
  unfold mertensSum
  have hIcc : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext x; simp only [mem_Icc, mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp), ArithmeticFunction.moebius_apply_one, Int.cast_add,
    Int.cast_one, Int.cast_sum]
  congr 1
  exact Finset.sum_congr rfl fun d hd => moebius_eq_bezout_sum (mem_Icc.mp hd).1

/-- Indicator of squarefree integers `n ≥ 1` via `∑_{d^2 ∣ n} μ(d)`. -/
private theorem squarefree_indicator_eq_sum_moebius {n N : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    (if Squarefree n then (1 : ℤ) else 0) =
      ∑ d ∈ (Finset.Icc 1 N).filter (fun d => d * d ∣ n), (ArithmeticFunction.moebius d : ℤ) := by
  let k : ℕ := ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)
  have hk_pos : 0 < k := Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hk_fac : ∀ p : ℕ, p.Prime → k.factorization p = n.factorization p / 2 := by
    intro p hp
    rw [Nat.factorization_prod (fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero)]
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
    by_cases hmem : p ∈ n.primeFactors
    · rw [Finset.sum_eq_single p]
      · rw [hp.factorization_pow, Finsupp.single_eq_same]
      · intro q hq hqp
        rw [(Nat.prime_of_mem_primeFactors hq).factorization_pow, Finsupp.single_eq_of_ne hqp.symm]
      · intro hc; exact (hc hmem).elim
    · rw [Finset.sum_eq_zero]
      · have h0 : n.factorization p = 0 := by
          rw [Nat.factorization_eq_zero_iff]
          exact Or.inr (Or.inl fun hdvd => hmem (Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩))
        simp [h0]
      · intro q hq
        have hqp : q ≠ p := fun h => hmem (h ▸ hq)
        rw [(Nat.prime_of_mem_primeFactors hq).factorization_pow, Finsupp.single_eq_of_ne hqp.symm]
  have hdvd_iff : ∀ d : ℕ, 1 ≤ d → (d * d ∣ n ↔ d ∣ k) := by
    intro d hd1
    rw [← Nat.factorization_prime_le_iff_dvd (by positivity) (by omega),
      ← Nat.factorization_prime_le_iff_dvd (by omega) hk_pos.ne']
    refine forall_congr' fun p => forall_congr' fun hp => ?_
    rw [Nat.factorization_mul (by omega) (by omega), Finsupp.coe_add, Pi.add_apply, hk_fac p hp]
    omega
  have hk_le : k ≤ N := by
    have hk2 : k * k ∣ n := (hdvd_iff k hk_pos).mpr dvd_rfl
    exact le_trans (Nat.le_mul_self k) (le_trans (Nat.le_of_dvd (by omega) hk2) hnN)
  have hfilt : (Finset.Icc 1 N).filter (fun d => d * d ∣ n) = k.divisors := by
    ext d
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd1, _⟩, hd2⟩
      exact ⟨(hdvd_iff d hd1).mp hd2, hk_pos.ne'⟩
    · rintro ⟨hd, _⟩
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd hk_pos
      exact ⟨⟨hd1, le_trans (Nat.le_of_dvd hk_pos hd) hk_le⟩, (hdvd_iff d hd1).mpr hd⟩
  rw [hfilt]
  have hsum : ∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℤ) = if k = 1 then 1 else 0 := by
    exact_mod_cast sum_moebius_divisors_rat k hk_pos
  rw [hsum]
  have hsf_iff : Squarefree n ↔ k = 1 := by
    rw [Nat.squarefree_iff_factorization_le_one (by omega)]
    constructor
    · intro hsf
      apply Nat.eq_of_factorization_eq hk_pos.ne' (by omega)
      intro p
      by_cases hp : p.Prime
      · rw [hk_fac p hp, Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply]
        have := hsf p
        omega
      · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_one, Finsupp.coe_zero,
          Pi.zero_apply]
    · intro hk1 p
      by_cases hp : p.Prime
      · have h0 := hk_fac p hp
        rw [hk1, Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply] at h0
        omega
      · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
        omega
  by_cases hsf : Squarefree n
  · simp [hsf, hsf_iff.mp hsf]
  · simp [hsf, show k ≠ 1 from fun h => hsf (hsf_iff.mpr h)]

/-- **Remark 1 (Squarefree counting)**: `Q(N) = N + ∑_{2 ≤ d, d^2 m ≤ N} μ(d)`. -/
theorem squarefreeCount_eq_N_add_sum (N : ℕ) :
    (squarefreeCount N : ℤ) =
      (N : ℤ) +
        ∑ p ∈ ((Finset.Icc 2 N) ×ˢ (Finset.Icc 1 N)).filter (fun p => p.1 * p.1 * p.2 ≤ N),
          (ArithmeticFunction.moebius p.1 : ℤ) := by
  unfold squarefreeCount
  rw [Finset.card_filter, Nat.cast_sum]
  simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hstep :
      ∑ n ∈ Finset.Icc 1 N, (if Squarefree n then (1 : ℤ) else 0) =
      ∑ n ∈ Finset.Icc 1 N,
        ∑ d ∈ (Finset.Icc 1 N).filter (fun d => d * d ∣ n), (ArithmeticFunction.moebius d : ℤ) :=
    Finset.sum_congr rfl fun n hn =>
      squarefree_indicator_eq_sum_moebius (mem_Icc.mp hn).1 (mem_Icc.mp hn).2
  rw [hstep]
  have hswap :
      ∑ n ∈ Finset.Icc 1 N,
        ∑ d ∈ (Finset.Icc 1 N).filter (fun d => d * d ∣ n), (ArithmeticFunction.moebius d : ℤ) =
      ∑ d ∈ Finset.Icc 1 N,
        ∑ m ∈ (Finset.Icc 1 N).filter (fun m => d * d * m ≤ N), (ArithmeticFunction.moebius d : ℤ) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun n _ => n / (d * d)) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [mem_filter, mem_Icc] at hn ⊢
      rcases hn with ⟨⟨hn1, hnN⟩, hdvd⟩
      have hq_pos : 1 ≤ n / (d * d) := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by positivity)
      have hmul : d * d * (n / (d * d)) = n := Nat.mul_div_cancel' hdvd
      exact ⟨⟨hq_pos, le_trans (Nat.div_le_self n _) hnN⟩, by rwa [hmul]⟩
    · intro n₁ hn₁ n₂ hn₂ heq
      have h1 := Nat.mul_div_cancel' (mem_filter.mp hn₁).2
      have h2 := Nat.mul_div_cancel' (mem_filter.mp hn₂).2
      rw [← h1, ← h2, heq]
    · intro m hm
      simp only [mem_filter, mem_Icc] at hm
      rcases hm with ⟨⟨hm1, _⟩, hle⟩
      refine ⟨d * d * m, ?_, Nat.mul_div_cancel_left m (by positivity)⟩
      simp only [mem_filter, mem_Icc]
      exact ⟨⟨by nlinarith, hle⟩, dvd_mul_right (d * d) m⟩
    · intro _ _; rfl
  rw [hswap]
  rcases eq_or_ne N 0 with rfl | hN0
  · simp
  · have hIcc : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hsplit :
        ∑ d ∈ Finset.Icc 1 N, ∑ m ∈ (Finset.Icc 1 N).filter (fun m => d * d * m ≤ N),
          (ArithmeticFunction.moebius d : ℤ) =
        (∑ m ∈ (Finset.Icc 1 N).filter (fun m => 1 * 1 * m ≤ N),
          (ArithmeticFunction.moebius 1 : ℤ)) +
        ∑ d ∈ Finset.Icc 2 N, ∑ m ∈ (Finset.Icc 1 N).filter (fun m => d * d * m ≤ N),
          (ArithmeticFunction.moebius d : ℤ) := by
      conv_lhs => arg 1; rw [hIcc]
      rw [Finset.sum_insert (by simp)]
    rw [hsplit]
    have h1term : ∑ m ∈ (Finset.Icc 1 N).filter (fun m => 1 * 1 * m ≤ N),
        (ArithmeticFunction.moebius 1 : ℤ) = (N : ℤ) := by
      have hfilt : (Finset.Icc 1 N).filter (fun m => 1 * 1 * m ≤ N) = Finset.Icc 1 N := by
        ext m; simp only [mem_filter, mem_Icc, one_mul, and_iff_left_iff_imp]; intro hm; exact hm.2
      rw [hfilt, ArithmeticFunction.moebius_apply_one]
      simp
    rw [h1term]
    congr 1
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_filter]

/-- **Remark 1 (Divisor sum)**: `D(N) = #{(d, m) ∈ [1, N]^2 : d * m ≤ N}`. -/
theorem divisorSum_eq_card_pairs (N : ℕ) :
    divisorSum N =
      (((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun p => p.1 * p.2 ≤ N)).card := by
  unfold divisorSum
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
  rw [← Finset.card_filter]
  have hfilt : (Finset.Icc 1 N).filter (fun m => d * m ≤ N) = Finset.Icc 1 (N / d) := by
    ext m
    simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨hm1, _⟩, hmul⟩
      exact ⟨hm1, (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [mul_comm])⟩
    · rintro ⟨hm1, hle⟩
      exact ⟨⟨hm1, le_trans hle (Nat.div_le_self N d)⟩,
        by rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by omega)).mp hle⟩
  rw [hfilt, Nat.card_Icc, Nat.add_sub_cancel]

/-- Cardinality of `bezoutWitnesses d` equals `φ(d)` for `d ≥ 2`. -/
theorem card_bezoutWitnesses_eq_totient {d : ℕ} (hd : 2 ≤ d) :
    (bezoutWitnesses d).card = Nat.totient d := by
  rw [Nat.totient_eq_card_coprime]
  have hset : (Finset.range d).filter d.Coprime =
      (Finset.Ico 1 d).filter (fun h => Nat.Coprime h d) := by
    ext h
    simp only [mem_filter, mem_range, mem_Ico, Nat.coprime_comm]
    constructor
    · rintro ⟨hlt, hcop⟩
      have hne : h ≠ 0 := by
        rintro rfl
        rw [Nat.coprime_zero_right] at hcop
        omega
      exact ⟨⟨by omega, hlt⟩, hcop⟩
    · rintro ⟨⟨_, hlt⟩, hcop⟩
      exact ⟨hlt, hcop⟩
  rw [hset]
  refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
  · rintro ⟨h, u, v⟩ hw
    rw [mem_bezoutWitnesses] at hw
    rcases hw with ⟨hh1, hh2, _, _, _, huv⟩
    simp only [mem_filter, mem_Ico]
    refine ⟨⟨hh1, hh2⟩, ?_⟩
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.eq_one_of_dvd_one
    have hg1 : Nat.gcd h d ∣ u * h := dvd_mul_of_dvd_right (Nat.gcd_dvd_left h d) u
    have hg2 : Nat.gcd h d ∣ v * d := dvd_mul_of_dvd_right (Nat.gcd_dvd_right h d) v
    rw [huv] at hg1
    exact (Nat.dvd_add_right hg2).mp hg1
  · rintro ⟨h₁, u₁, v₁⟩ hw₁ ⟨h₂, u₂, v₂⟩ hw₂ heq
    dsimp only at heq
    subst heq
    rw [mem_bezoutWitnesses] at hw₁ hw₂
    rcases hw₁ with ⟨hh1, hh2, hu1, hu2, hv1, huv1⟩
    rcases hw₂ with ⟨_, _, hu1', hu2', hv2, huv2⟩
    have hcop : Nat.Coprime h₁ d := by
      rw [Nat.coprime_iff_gcd_eq_one]
      apply Nat.eq_one_of_dvd_one
      have hg1 : Nat.gcd h₁ d ∣ u₁ * h₁ := dvd_mul_of_dvd_right (Nat.gcd_dvd_left h₁ d) u₁
      have hg2 : Nat.gcd h₁ d ∣ v₁ * d := dvd_mul_of_dvd_right (Nat.gcd_dvd_right h₁ d) v₁
      rw [huv1] at hg1
      exact (Nat.dvd_add_right hg2).mp hg1
    obtain ⟨p, _, huniq⟩ := (bezout_unique_iff hd hh1 hh2).mp hcop
    exact Prod.ext rfl ((huniq (u₁, v₁) ⟨hu1, hu2, hv1, huv1⟩).trans
      (huniq (u₂, v₂) ⟨hu1', hu2', hv2, huv2⟩).symm)
  · intro h hh
    simp only [mem_filter, mem_Ico] at hh
    rcases hh with ⟨⟨hh1, hh2⟩, hcop⟩
    obtain ⟨⟨u, v⟩, ⟨hu1, hu2, hv, huv⟩, _⟩ := (bezout_unique_iff hd hh1 hh2).mp hcop
    exact ⟨(h, u, v), mem_bezoutWitnesses.mpr ⟨hh1, hh2, hu1, hu2, hv, huv⟩, rfl⟩

/-- **Remark 1 (Totient sum)**: `Φ(N) = 1 + ∑_{2 ≤ d ≤ N} |bezoutWitnesses d|`. -/
theorem totientSum_eq_one_add_bezout {N : ℕ} (hN : 1 ≤ N) :
    totientSum N = 1 + ∑ d ∈ Finset.Icc 2 N, (bezoutWitnesses d).card := by
  unfold totientSum
  have hIcc : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext x; simp only [mem_Icc, mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp), Nat.totient_one]
  congr 1
  exact Finset.sum_congr rfl fun d hd => (card_bezoutWitnesses_eq_totient (mem_Icc.mp hd).1).symm

/-! ## Section 2: Corollaries 4, 5, and 6 — Algebraic Reductions -/

/-- **Corollary 4 (`cor:pi-ap`)**, Case `N < k`: `π(N; q, k) = 0`. -/
theorem piAP_eq_zero_of_lt {N q k : ℕ} (_hq : 1 ≤ q) (_hk1 : 1 ≤ k) (hkq : k ≤ q) (h : N < k) :
    piAP N q k = 0 := by
  unfold piAP
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp
  have hpN : p ≤ N := (mem_Icc.mp hp).2
  rintro ⟨hpr, hmod⟩
  change p % q = k % q at hmod
  by_cases hlt : k < q
  · rw [Nat.mod_eq_of_lt hlt] at hmod
    have : k ≤ p := by rw [← hmod]; exact Nat.mod_le p q
    omega
  · have hkeq : k = q := by omega
    rw [hkeq, Nat.mod_self] at hmod
    have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero hmod
    have : q ≤ p := Nat.le_of_dvd hpr.pos hdvd
    omega

/-- **Corollary 4 (`cor:pi-ap`)**, Case `gcd(q, k) > 1`: at most the single prime `g = gcd(q, k)`. -/
theorem piAP_of_gcd_gt_one {N q k : ℕ} (hg : 1 < Nat.gcd q k) :
    piAP N q k =
      if (Nat.gcd q k).Prime ∧ Nat.gcd q k ≤ N ∧ Nat.gcd q k ≡ k [MOD q] then 1 else 0 := by
  set g := Nat.gcd q k
  have huniq : ∀ p, p.Prime → p ≡ k [MOD q] → p = g := by
    intro p hpr hmod
    have hg_dvd_p : g ∣ p := by
      have h1 : p % g = k % g := hmod.of_dvd (Nat.gcd_dvd_left q k)
      rw [Nat.dvd_iff_mod_eq_zero, h1, ← Nat.dvd_iff_mod_eq_zero]
      exact Nat.gcd_dvd_right q k
    rcases (Nat.dvd_prime hpr).mp hg_dvd_p with h1 | h2
    · omega
    · exact h2.symm
  unfold piAP
  split_ifs with h
  · rcases h with ⟨hgp, hgN, hgmod⟩
    have hset : (Finset.Icc 1 N).filter (fun p => p.Prime ∧ p ≡ k [MOD q]) = {g} := by
      ext p
      simp only [mem_filter, mem_Icc, mem_singleton]
      constructor
      · rintro ⟨_, hpr, hmod⟩; exact huniq p hpr hmod
      · rintro rfl; exact ⟨⟨hgp.one_le, hgN⟩, hgp, hgmod⟩
    rw [hset, Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp ⟨hpr, hmod⟩
    have hpg : p = g := huniq p hpr hmod
    subst hpg
    exact h ⟨hpr, (mem_Icc.mp hp).2, hmod⟩

/-- **Corollary 4 (`cor:pi-ap`)**: `1`-form `AffineSpec` for `π(N; q, k)` at bit-length `x.M + 2`. -/
def piAPToAffineSpec (x : PiAPInput) : AffineSpec 1 where
  a := fun _ => x.q
  ha_pos := fun _ => x.hq
  b := fun _ => (x.k : ℤ) - (x.q : ℤ)
  N := (x.N - x.k) / x.q + 1
  hN_pos := Nat.succ_pos _
  M := x.M + 2
  hM_ge := by have : 3 ≤ x.M := le_max_left _ _; omega
  hbound := by
    intro _
    have hNlt : x.N < 2 ^ x.M := by
      have h1 : max x.N x.q < 2 ^ bitLen (max x.N x.q) := lt_two_pow_bitLen _
      exact lt_of_le_of_lt (le_max_left _ _)
        (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))
    have hqlt : x.q < 2 ^ x.M := by
      have h1 : max x.N x.q < 2 ^ bitLen (max x.N x.q) := lt_two_pow_bitLen _
      exact lt_of_le_of_lt (le_max_right _ _)
        (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))
    have hmul : x.q * ((x.N - x.k) / x.q) ≤ x.N - x.k := Nat.mul_div_le (x.N - x.k) x.q
    have hnat : x.q * ((x.N - x.k) / x.q + 1) + (x.q - x.k) ≤ 2 ^ (x.M + 2) := by
      have hpow : 2 ^ (x.M + 2) = 4 * 2 ^ x.M := by ring
      have h1 : x.q * ((x.N - x.k) / x.q + 1) = x.q * ((x.N - x.k) / x.q) + x.q := by ring
      omega
    have habs : |(x.k : ℤ) - (x.q : ℤ)| = ((x.q - x.k : ℕ) : ℤ) := by
      have hkq := x.hkq
      rw [abs_of_nonpos (by omega)]
      omega
    rw [habs]
    exact_mod_cast hnat

/-- **Corollary 4 (`cor:pi-ap`)**: exact reduction `π(N; q, k) = π_{a, b}(N')` for `k ≤ N`. -/
theorem piAP_eq_piAffine (x : PiAPInput) (hkN : x.k ≤ x.N) :
    piAP x.N x.q x.k = piAffine (piAPToAffineSpec x) := by
  unfold piAP piAffine
  symm
  refine Finset.card_bij (fun n _ => x.q * (n - 1) + x.k) ?_ ?_ ?_
  · intro n hn
    rw [mem_filter, mem_Icc] at hn ⊢
    rcases hn with ⟨⟨hn1, hnN'⟩, hall⟩
    dsimp only [piAPToAffineSpec, AffineSpec.eval] at hnN' hall
    have h0 := hall 0
    have heval : (x.q : ℤ) * (n : ℤ) + ((x.k : ℤ) - (x.q : ℤ)) = ((x.q * (n - 1) + x.k : ℕ) : ℤ) := by
      zify [hn1]; ring
    rw [heval, Int.toNat_natCast] at h0
    have hle : x.q * (n - 1) + x.k ≤ x.N := by
      have h1 : n - 1 ≤ (x.N - x.k) / x.q := by omega
      have h2 : x.q * (n - 1) ≤ x.q * ((x.N - x.k) / x.q) := Nat.mul_le_mul_left x.q h1
      have h3 : x.q * ((x.N - x.k) / x.q) ≤ x.N - x.k := Nat.mul_div_le _ _
      omega
    have hmod : x.q * (n - 1) + x.k ≡ x.k [MOD x.q] := by
      change (x.q * (n - 1) + x.k) % x.q = x.k % x.q
      rw [Nat.mul_add_mod]
    have hk1 := x.hk1
    exact ⟨⟨by omega, hle⟩, h0.2, hmod⟩
  · intro n₁ hn₁ n₂ hn₂ heq
    rw [mem_filter, mem_Icc] at hn₁ hn₂
    have hmul : x.q * (n₁ - 1) = x.q * (n₂ - 1) := by omega
    have hsub := Nat.eq_of_mul_eq_mul_left x.hq hmul
    omega
  · intro p hp
    rw [mem_filter, mem_Icc] at hp
    rcases hp with ⟨⟨_, hpN⟩, hpr, hmod⟩
    have hkp : x.k ≤ p := by
      change p % x.q = x.k % x.q at hmod
      by_cases hlt : x.k < x.q
      · rw [Nat.mod_eq_of_lt hlt] at hmod
        rw [← hmod]; exact Nat.mod_le p x.q
      · have hkq := x.hkq
        have hkeq : x.k = x.q := by omega
        rw [hkeq, Nat.mod_self] at hmod
        rw [hkeq]
        exact Nat.le_of_dvd hpr.pos (Nat.dvd_of_mod_eq_zero hmod)
    have hdvd : x.q ∣ (p - x.k) := (Nat.modEq_iff_dvd' hkp).mp hmod.symm
    let t := (p - x.k) / x.q
    have hqt : x.q * t + x.k = p := by rw [Nat.mul_div_cancel' hdvd]; omega
    refine ⟨t + 1, ?_, by simpa using hqt⟩
    rw [mem_filter, mem_Icc]
    dsimp only [piAPToAffineSpec, AffineSpec.eval]
    refine ⟨⟨Nat.succ_pos t, ?_⟩, fun _ => ?_⟩
    · exact Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le_sub_right hpN x.k)) 1
    · have heval : (x.q : ℤ) * ((t + 1 : ℕ) : ℤ) + ((x.k : ℤ) - (x.q : ℤ)) = (p : ℤ) := by
        have hpZ : (x.q : ℤ) * (t : ℤ) + (x.k : ℤ) = (p : ℤ) := by exact_mod_cast hqt
        push_cast; linarith
      rw [heval, Int.toNat_natCast]
      exact ⟨by exact_mod_cast hpr.pos, hpr⟩

/-- **Corollary 5 (`cor:twin`)**: monotonicity and dyadic existence criterion for `piAffineFixed`. -/
theorem piAffineFixed_mono {r : ℕ} (a : Fin r → ℕ) (b : Fin r → ℤ) :
    Monotone (piAffineFixed a b) := by
  intro N₁ N₂ hN
  unfold piAffineFixed
  refine Finset.card_le_card fun n hn => ?_
  simp only [mem_filter, mem_Icc] at hn ⊢
  exact ⟨⟨hn.1.1, le_trans hn.1.2 hN⟩, hn.2⟩

theorem leastAffineTupleInDyadic_isSome_iff {r : ℕ} (a : Fin r → ℕ) (b : Fin r → ℤ)
    {N : ℕ} (hN : 1 ≤ N) :
    (leastAffineTupleInDyadic a b N).isSome ↔
      piAffineFixed a b (N - 1) < piAffineFixed a b (2 * N) := by
  unfold leastAffineTupleInDyadic piAffineFixed
  let P : ℕ → Prop := fun n => ∀ i : Fin r,
    0 < (a i : ℤ) * (n : ℤ) + b i ∧ ((a i : ℤ) * (n : ℤ) + b i).toNat.Prime
  have hdisj :
      (Finset.Icc 1 (2 * N)).filter P =
      (Finset.Icc 1 (N - 1)).filter P ∪ (Finset.Icc N (2 * N)).filter P := by
    ext n
    simp only [mem_filter, mem_union, mem_Icc]
    by_cases hP : P n
    · simp only [hP, and_true]; omega
    · simp [hP]
  have hd : Disjoint ((Finset.Icc 1 (N - 1)).filter P) ((Finset.Icc N (2 * N)).filter P) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [mem_filter, mem_Icc] at h1 h2
    omega
  have hcard_eq :
      ((Finset.Icc 1 (2 * N)).filter P).card =
      ((Finset.Icc 1 (N - 1)).filter P).card + ((Finset.Icc N (2 * N)).filter P).card := by
    rw [hdisj, Finset.card_union_of_disjoint hd]
  show Option.isSome _ = true ↔ ((Finset.Icc 1 (N - 1)).filter P).card < ((Finset.Icc 1 (2 * N)).filter P).card
  rw [hcard_eq]
  split_ifs with h
  · simp only [Option.isSome_some, true_iff]
    obtain ⟨n, hn, hpr⟩ := h
    have hpos : 0 < ((Finset.Icc N (2 * N)).filter P).card :=
      Finset.card_pos.mpr ⟨n, mem_filter.mpr ⟨hn, hpr⟩⟩
    omega
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_lt]
    have h0 : ((Finset.Icc N (2 * N)).filter P).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro n hn hpr
      exact h ⟨n, hn, hpr⟩
    omega

/-- **Corollary 6 (`cor:goldbach`)**: weighted 2-form Goldbach prime-power correlation sum. -/
noncomputable def PiGoldbach_rat (N N₀ j₁ j₂ : ℕ) : ℚ :=
  ∑ n₁ ∈ Finset.Icc 2 N₀,
    if (∃ y₁ : ℕ, 2 ≤ y₁ ∧ (n₁ : ℤ) = ((y₁ ^ j₁ : ℕ) : ℤ)) ∧
       (∃ y₂ : ℕ, 2 ≤ y₂ ∧ ((N - n₁ : ℕ) : ℤ) = ((y₂ ^ j₂ : ℕ) : ℤ)) then
      vonMangoldtDivLogRat (rootOf (n₁ : ℤ) j₁) *
        vonMangoldtDivLogRat (rootOf ((N - n₁ : ℕ) : ℤ) j₂)
    else 0

/-- **Corollary 6 (`cor:goldbach`)**: exact 2-form Möbius inversion for `goldbachPrefix N N₀`. -/
theorem goldbachPrefix_eq_mobius_sum {N N₀ M : ℕ} (hN : N ≤ 2 ^ M) (hN₀ : N₀ ≤ N) :
    (goldbachPrefix N N₀ : ℚ) =
      ∑ j₁ ∈ Finset.Icc 1 M, ∑ j₂ ∈ Finset.Icc 1 M,
        ((ArithmeticFunction.moebius j₁ : ℚ) / (j₁ : ℚ)) *
        ((ArithmeticFunction.moebius j₂ : ℚ) / (j₂ : ℚ)) *
        PiGoldbach_rat N N₀ j₁ j₂ := by
  let f₁ : ℕ → ℕ → ℚ := fun n₁ j₁ =>
    ((ArithmeticFunction.moebius j₁ : ℚ) / (j₁ : ℚ)) *
      (if ∃ y₁ : ℕ, 2 ≤ y₁ ∧ (n₁ : ℤ) = ((y₁ ^ j₁ : ℕ) : ℤ) then
        vonMangoldtDivLogRat (rootOf (n₁ : ℤ) j₁) else 0)
  let f₂ : ℕ → ℕ → ℚ := fun n₁ j₂ =>
    ((ArithmeticFunction.moebius j₂ : ℚ) / (j₂ : ℚ)) *
      (if ∃ y₂ : ℕ, 2 ≤ y₂ ∧ ((N - n₁ : ℕ) : ℤ) = ((y₂ ^ j₂ : ℕ) : ℤ) then
        vonMangoldtDivLogRat (rootOf ((N - n₁ : ℕ) : ℤ) j₂) else 0)
  have hPi : ∀ j₁ j₂ : ℕ,
      ((ArithmeticFunction.moebius j₁ : ℚ) / (j₁ : ℚ)) *
      ((ArithmeticFunction.moebius j₂ : ℚ) / (j₂ : ℚ)) *
      PiGoldbach_rat N N₀ j₁ j₂ =
      ∑ n₁ ∈ Finset.Icc 2 N₀, f₁ n₁ j₁ * f₂ n₁ j₂ := by
    intro j₁ j₂
    unfold PiGoldbach_rat
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    dsimp only [f₁, f₂]
    by_cases h1 : ∃ y₁ : ℕ, 2 ≤ y₁ ∧ (n₁ : ℤ) = ((y₁ ^ j₁ : ℕ) : ℤ)
    · by_cases h2 : ∃ y₂ : ℕ, 2 ≤ y₂ ∧ ((N - n₁ : ℕ) : ℤ) = ((y₂ ^ j₂ : ℕ) : ℤ)
      · simp only [h1, h2, and_self, ite_true]; ring
      · simp only [h1, h2, and_false, ite_true, ite_false]; ring
    · simp only [h1, false_and, ite_false]; ring
  simp_rw [hPi]
  have hswap : (∑ j₁ ∈ Finset.Icc 1 M, ∑ j₂ ∈ Finset.Icc 1 M, ∑ n₁ ∈ Finset.Icc 2 N₀, f₁ n₁ j₁ * f₂ n₁ j₂) =
      ∑ n₁ ∈ Finset.Icc 2 N₀, (∑ j₁ ∈ Finset.Icc 1 M, f₁ n₁ j₁) * (∑ j₂ ∈ Finset.Icc 1 M, f₂ n₁ j₂) := by
    conv_lhs =>
      arg 2; ext j₁
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [Finset.mul_sum]
  rw [hswap]
  unfold goldbachPrefix
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun n₁ hn₁ => ?_
  have hn1_lo : 2 ≤ n₁ := (mem_Icc.mp hn₁).1
  have hn1_hi : n₁ ≤ N := le_trans (mem_Icc.mp hn₁).2 hN₀
  have h1 := coord_mobius_sum (z := (n₁ : ℤ)) (M := M) (by exact_mod_cast le_trans hn1_hi hN)
  have h2 := coord_mobius_sum (z := ((N - n₁ : ℕ) : ℤ)) (M := M)
    (by exact_mod_cast le_trans (Nat.sub_le N n₁) hN)
  change _ = (∑ k ∈ Finset.Icc 1 M, _) * (∑ k ∈ Finset.Icc 1 M, _)
  rw [h1, h2]
  simp only [Int.toNat_natCast]
  by_cases hp1 : n₁.Prime
  · by_cases hp2 : (N - n₁).Prime
    · have hlt : n₁ < N := by have := hp2.pos; omega
      have hpos1 : 0 < n₁ := hp1.pos
      simp [hp1, hp2, hlt, hpos1]
    · simp [hp1, hp2]
  · simp [hp1]

theorem L_M_sq_mul_PiGoldbach_rat_isInt {N N₀ M j₁ j₂ : ℕ}
    (hN : N ≤ 2 ^ M) (hN₀ : N₀ ≤ N) (hj₁ : 1 ≤ j₁) (hj₂ : 1 ≤ j₂) :
    ∃ z : ℤ, ((L_M M : ℚ) ^ 2) * PiGoldbach_rat N N₀ j₁ j₂ = z := by
  unfold PiGoldbach_rat
  rw [Finset.mul_sum]
  suffices h : ∀ n₁ ∈ Finset.Icc 2 N₀,
      ∃ z : ℤ, ((L_M M : ℚ) ^ 2) *
        (if (∃ y₁ : ℕ, 2 ≤ y₁ ∧ (n₁ : ℤ) = ((y₁ ^ j₁ : ℕ) : ℤ)) ∧
            (∃ y₂ : ℕ, 2 ≤ y₂ ∧ ((N - n₁ : ℕ) : ℤ) = ((y₂ ^ j₂ : ℕ) : ℤ)) then
          vonMangoldtDivLogRat (rootOf (n₁ : ℤ) j₁) *
            vonMangoldtDivLogRat (rootOf ((N - n₁ : ℕ) : ℤ) j₂) else 0) = z by
    choose f hf using h
    refine ⟨∑ n₁ ∈ (Finset.Icc 2 N₀).attach, f n₁.1 n₁.2, ?_⟩
    rw [Int.cast_sum, ← Finset.sum_attach]
    exact Finset.sum_congr rfl fun n₁ _ => hf n₁.1 n₁.2
  intro n₁ hn₁
  have hn1_le : n₁ ≤ 2 ^ M := le_trans (le_trans (mem_Icc.mp hn₁).2 hN₀) hN
  have hn2_le : N - n₁ ≤ 2 ^ M := le_trans (Nat.sub_le N n₁) hN
  have hsingle : ∀ (m j : ℕ), m ≤ 2 ^ M → 1 ≤ j →
      (∃ y : ℕ, 2 ≤ y ∧ (m : ℤ) = ((y ^ j : ℕ) : ℤ)) →
      ∃ z : ℤ, (L_M M : ℚ) * vonMangoldtDivLogRat (rootOf (m : ℤ) j) = z := by
    intro m j hm hj ⟨y, hy2, hyz⟩
    rw [rootOf_eq hj hy2 hyz]
    unfold vonMangoldtDivLogRat
    split_ifs with hpp
    · have hy_le : y ≤ 2 ^ M := by
        have hyj : y ^ j = m := by exact_mod_cast hyz.symm
        exact le_trans (Nat.le_self_pow (by omega : j ≠ 0) y) (hyj.symm ▸ hm)
      have hdvd : primePowExp y ∣ L_M M :=
        dvd_L_M (primePowExp_pos_of_isPrimePow hpp) (primePowExp_le_of_le_two_pow hpp hy_le)
      refine ⟨((L_M M / primePowExp y : ℕ) : ℤ), ?_⟩
      have hne : (primePowExp y : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (primePowExp_pos_of_isPrimePow hpp).ne'
      have hmul : ((L_M M / primePowExp y : ℕ) : ℚ) * (primePowExp y : ℚ) = (L_M M : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      rw [Int.cast_natCast, mul_one_div, div_eq_iff hne]
      exact hmul.symm
    · exact ⟨0, by simp⟩
  split_ifs with h
  · obtain ⟨z₁, hz₁⟩ := hsingle n₁ j₁ hn1_le hj₁ h.1
    obtain ⟨z₂, hz₂⟩ := hsingle (N - n₁) j₂ hn2_le hj₂ h.2
    refine ⟨z₁ * z₂, ?_⟩
    calc ((L_M M : ℚ) ^ 2) *
          (vonMangoldtDivLogRat (rootOf (n₁ : ℤ) j₁) *
            vonMangoldtDivLogRat (rootOf ((N - n₁ : ℕ) : ℤ) j₂))
        = ((L_M M : ℚ) * vonMangoldtDivLogRat (rootOf (n₁ : ℤ) j₁)) *
          ((L_M M : ℚ) * vonMangoldtDivLogRat (rootOf ((N - n₁ : ℕ) : ℤ) j₂)) := by ring
      _ = (z₁ : ℚ) * (z₂ : ℚ) := by rw [hz₁, hz₂]
      _ = ((z₁ * z₂ : ℤ) : ℚ) := by push_cast; ring
  · exact ⟨0, by simp⟩

theorem goldbachPrefix_mono (N : ℕ) : Monotone (goldbachPrefix N) := by
  intro a b hab
  unfold goldbachPrefix
  refine Finset.card_le_card fun n₁ hn₁ => ?_
  simp only [mem_filter, mem_Icc] at hn₁ ⊢
  exact ⟨⟨hn₁.1.1, le_trans hn₁.1.2 hab⟩, hn₁.2⟩

theorem leastGoldbachPair_isSome_iff (N : ℕ) :
    (leastGoldbachPair N).isSome ↔ 0 < goldbachCount N := by
  unfold leastGoldbachPair goldbachCount goldbachPrefix
  split_ifs with h
  · simp only [Option.isSome_some, true_iff]
    obtain ⟨p, hp2, hpN, hpr, hpr2⟩ := h
    exact Finset.card_pos.mpr ⟨p, mem_filter.mpr ⟨mem_Icc.mpr ⟨hp2, hpN⟩, hpr, hpr2⟩⟩
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_lt, Nat.le_zero]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp ⟨hpr, hpr2⟩
    exact h ⟨p, (mem_Icc.mp hp).1, (mem_Icc.mp hp).2, hpr, hpr2⟩

end PrimeDirichletTM2.QuadratureMath
