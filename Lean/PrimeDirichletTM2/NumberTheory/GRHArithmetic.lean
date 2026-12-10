import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic
import PrimeDirichletTM2.Model.Oracles
import PrimeDirichletTM2.NumberTheory.BasicArith

/-!
# GRH Arithmetic, Miller–Bach Primality Criterion, and Elementary Chebyshev Bounds

Pure number-theoretic results supporting Section 4.1 (`subsec:grh-search`, Theorem 1) and
downstream modules, aligned with `PrimeDirichletTM2.Model`:

1. **Least prime in an arithmetic progression (`Model.leastPrimeAP`)**:
   - `leastPrimeAP_prime`, `leastPrimeAP_modEq`, `leastPrimeAP_minimal`, `leastPrimeAP_ge_k`,
     and `leastPrimeAP_eq_add_mul`.
2. **Strong probable primes & subgroup representation (`Model.StrongProbablePrime`,
   `Model.RepresentedInSubgroup`)**:
   - `two_pow_mul_oddPartPred`, `odd_oddPartPred`, `strongProbablePrime_iff_modEq`,
     `strongProbablePrime_of_prime`.
   - `coprime_of_representedInSubgroup`, `representedInSubgroup_iff_unitOfCoprime`,
     `not_representedInSubgroup_iff`, `representedInSubgroup_one`, `representedInSubgroup_mul`.
3. **Miller–Bach prime criterion (Algorithm 2 correctness under `Model.DirichletGRHConsequences`)**:
   - `miller_bach_prime_iff`, `millerBachAccepts`, `millerBachAccepts_iff_prime`,
     `upward_horizon_bounds`.
4. **Algorithm 1 scan correctness, stopping-index bound, and bit-length bound**:
   - `alg1Accepts`, `ValidHorizon`, `validHorizon_of_upward_bound`, `alg1Accepts_iff_prime`,
     `exists_grh_scan_halt`, `grh_scan_correct`, `stopping_index_bound`,
     `stopping_index_bound_lls`, `candidate_count_and_bitLen_bound`, `leastPrimeAP_bitLen_bound`.
5. **Erdős primorial bound & Chebyshev `π(x) ≤ 6 * x / Real.log x`**:
   - `primeCount`, `primeCount_le_self`, `one_le_primeCount`, `primeProd_le_four_pow`,
     `primeCount_chebyshev_bound`, `primeCounting_upper_bound`, `primeCount_sieve_bound`,
     `primeCount_horizon_bound`, `segmented_sieve_reload_bound`,
     `H_tilde_explicit`, `H_tilde_explicit_lo`, `H_tilde_explicit_hi`.
-/

open scoped Classical
open PrimeDirichletTM2.Model

namespace PrimeDirichletTM2.NumberTheory

/-! ## Section 1: Least Prime in an Arithmetic Progression -/

/-- `leastPrimeAP N k` is prime. -/
theorem leastPrimeAP_prime (N k : ℕ) (hN : 2 ≤ N) (hcop : Nat.Coprime k N) :
    (leastPrimeAP N k hN hcop).Prime :=
  (Nat.find_spec (exists_prime_modEq N k hN hcop)).1

/-- `leastPrimeAP N k` satisfies `leastPrimeAP N k ≡ k [MOD N]`. -/
theorem leastPrimeAP_modEq (N k : ℕ) (hN : 2 ≤ N) (hcop : Nat.Coprime k N) :
    leastPrimeAP N k hN hcop ≡ k [MOD N] :=
  (Nat.find_spec (exists_prime_modEq N k hN hcop)).2

/-- `leastPrimeAP N k` is minimal among all primes congruent to `k` modulo `N`. -/
theorem leastPrimeAP_minimal (N k : ℕ) (hN : 2 ≤ N) (hcop : Nat.Coprime k N)
    {p : ℕ} (hp : p.Prime) (hmod : p ≡ k [MOD N]) :
    leastPrimeAP N k hN hcop ≤ p :=
  Nat.find_min' (exists_prime_modEq N k hN hcop) ⟨hp, hmod⟩

/-- When `k < N`, the least prime `p(N, k)` satisfies `k ≤ p(N, k)`. -/
theorem leastPrimeAP_ge_k (N k : ℕ) (hN : 2 ≤ N) (hkN : k < N) (hcop : Nat.Coprime k N) :
    k ≤ leastPrimeAP N k hN hcop := by
  have hmod : leastPrimeAP N k hN hcop % N = k := by
    have h := leastPrimeAP_modEq N k hN hcop
    change leastPrimeAP N k hN hcop % N = k % N at h
    rwa [Nat.mod_eq_of_lt hkN] at h
  calc k = leastPrimeAP N k hN hcop % N := hmod.symm
    _ ≤ leastPrimeAP N k hN hcop := Nat.mod_le _ _

/-- When `k < N`, writing `t* = (p(N, k) - k) / N`, we have `k + t* * N = p(N, k)` and
`t* = p(N, k) / N`. -/
theorem leastPrimeAP_eq_add_mul (N k : ℕ) (hN : 2 ≤ N) (hkN : k < N) (hcop : Nat.Coprime k N) :
    let p := leastPrimeAP N k hN hcop
    k + ((p - k) / N) * N = p ∧ (p - k) / N = p / N := by
  intro p
  have hmod : p % N = k := by
    have h := leastPrimeAP_modEq N k hN hcop
    change p % N = k % N at h
    rwa [Nat.mod_eq_of_lt hkN] at h
  have hdiv : p = p % N + N * (p / N) := (Nat.mod_add_div p N).symm
  have hsub : p - k = (p / N) * N := by
    have h1 : p = k + (p / N) * N := by
      rw [hmod] at hdiv
      linarith
    omega
  have hq : (p - k) / N = p / N := by
    rw [hsub, Nat.mul_div_cancel _ (by omega : 0 < N)]
  constructor
  · rw [hq, ← hsub]
    have hge : k ≤ p := leastPrimeAP_ge_k N k hN hkN hcop
    omega
  · exact hq

/-! ## Section 2: Strong Probable Primes and Subgroup Representation -/

/-- Exact decomposition `2 ^ twoAdicExponent n * oddPartPred n = n - 1`. -/
theorem two_pow_mul_oddPartPred (n : ℕ) :
    2 ^ twoAdicExponent n * oddPartPred n = n - 1 := by
  unfold twoAdicExponent oddPartPred
  exact Nat.mul_div_cancel' (Nat.ordProj_dvd (n - 1) 2)

/-- For `n ≥ 2`, `oddPartPred n` is odd. -/
theorem odd_oddPartPred {n : ℕ} (hn : 2 ≤ n) : Odd (oddPartPred n) := by
  rw [Nat.odd_iff]
  have hndvd : ¬ 2 ∣ oddPartPred n := by
    unfold oddPartPred twoAdicExponent
    exact Nat.not_dvd_ordCompl Nat.prime_two (by omega)
  omega

/-- Congruence characterization of `Model.StrongProbablePrime` over `ℕ` for `n ≥ 1`. -/
theorem strongProbablePrime_iff_modEq {n a : ℕ} (hn : 1 ≤ n) :
    StrongProbablePrime n a ↔
      (a ^ oddPartPred n ≡ 1 [MOD n] ∨
        ∃ j < twoAdicExponent n, a ^ (2 ^ j * oddPartPred n) ≡ n - 1 [MOD n]) := by
  unfold StrongProbablePrime
  have hnm1 : ((n - 1 : ℕ) : ZMod n) = (-1 : ZMod n) := by
    rw [Nat.cast_sub hn, ZMod.natCast_self, zero_sub, Nat.cast_one]
  constructor
  · rintro (h1 | ⟨j, hj, hjm1⟩)
    · left
      rw [← ZMod.natCast_eq_natCast_iff]
      simpa using h1
    · right
      refine ⟨j, hj, ?_⟩
      rw [← ZMod.natCast_eq_natCast_iff, hnm1]
      simpa using hjm1
  · rintro (h1 | ⟨j, hj, hjm1⟩)
    · left
      rw [← ZMod.natCast_eq_natCast_iff] at h1
      simpa using h1
    · right
      refine ⟨j, hj, ?_⟩
      rw [← ZMod.natCast_eq_natCast_iff, hnm1] at hjm1
      simpa using hjm1

/-- Auxiliary lemma in a field: if `x ^ (2 ^ k) = 1`, then either `x = 1` or
`x ^ (2 ^ j) = -1` for some `j < k`. -/
private theorem eq_one_or_exists_pow_two_eq_neg_one {K : Type*} [Field K]
    {x : K} {k : ℕ} (hx : x ^ (2 ^ k) = 1) :
    x = 1 ∨ ∃ j < k, x ^ (2 ^ j) = -1 := by
  induction k with
  | zero =>
    left
    simpa using hx
  | succ k ih =>
    have hsq : (x ^ (2 ^ k)) ^ 2 = 1 := by
      rw [← pow_mul, ← pow_succ]
      exact hx
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · rcases ih h1 with h | ⟨j, hj, hjeq⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, hjeq⟩
    · exact Or.inr ⟨k, Nat.lt_succ_self k, hm1⟩

/-- Every odd prime `n` passes the strong probable prime test for every base `a`
not divisible by `n`. -/
theorem strongProbablePrime_of_prime {n a : ℕ} (hn : n.Prime) (_hodd : Odd n)
    (hndvd : ¬ (n ∣ a)) : StrongProbablePrime n a := by
  have : Fact n.Prime := ⟨hn⟩
  have hdec : 2 ^ twoAdicExponent n * oddPartPred n = n - 1 :=
    two_pow_mul_oddPartPred n
  have ha0 : (a : ZMod n) ≠ 0 := by
    intro h0
    exact hndvd ((ZMod.natCast_eq_zero_iff a n).mp h0)
  have hflt : (a : ZMod n) ^ (n - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha0
  have hpow : ((a : ZMod n) ^ oddPartPred n) ^ (2 ^ twoAdicExponent n) = 1 := by
    rw [← pow_mul, mul_comm, hdec]
    exact hflt
  rcases eq_one_or_exists_pow_two_eq_neg_one hpow with h1 | ⟨j, hj, hjm1⟩
  · exact Or.inl h1
  · refine Or.inr ⟨j, hj, ?_⟩
    rw [mul_comm, pow_mul]
    exact hjm1

/-- Representation in `G` implies coprimality to `n`. -/
theorem coprime_of_representedInSubgroup {n : ℕ} {G : Subgroup (ZMod n)ˣ} {a : ℕ}
    (h : RepresentedInSubgroup n G a) : Nat.Coprime a n := by
  obtain ⟨u, _, hu⟩ := h
  rw [← ZMod.isUnit_iff_coprime, ← hu]
  exact u.isUnit

/-- For `a` coprime to `n`, representation in `G` is equivalent to `ZMod.unitOfCoprime a hcop ∈ G`. -/
theorem representedInSubgroup_iff_unitOfCoprime {n : ℕ} {G : Subgroup (ZMod n)ˣ} {a : ℕ}
    (hcop : Nat.Coprime a n) :
    RepresentedInSubgroup n G a ↔ ZMod.unitOfCoprime a hcop ∈ G := by
  constructor
  · rintro ⟨u, huG, huEq⟩
    have hEq : u = ZMod.unitOfCoprime a hcop := by
      apply Units.ext
      simpa [ZMod.coe_unitOfCoprime] using huEq
    rwa [← hEq]
  · intro hmem
    exact ⟨ZMod.unitOfCoprime a hcop, hmem, ZMod.coe_unitOfCoprime a hcop⟩

/-- Not being represented in `G` means either `¬ Nat.Coprime a n` or the unit of `a` lies
outside `G`. -/
theorem not_representedInSubgroup_iff {n : ℕ} {G : Subgroup (ZMod n)ˣ} {a : ℕ} :
    ¬ RepresentedInSubgroup n G a ↔
      ¬ Nat.Coprime a n ∨ ∃ hcop : Nat.Coprime a n, ZMod.unitOfCoprime a hcop ∉ G := by
  constructor
  · intro hnot
    by_cases hcop : Nat.Coprime a n
    · right
      exact ⟨hcop, fun hmem => hnot ((representedInSubgroup_iff_unitOfCoprime hcop).mpr hmem)⟩
    · exact Or.inl hcop
  · rintro (hncop | ⟨hcop, hnotmem⟩) hrep
    · exact hncop (coprime_of_representedInSubgroup hrep)
    · exact hnotmem ((representedInSubgroup_iff_unitOfCoprime hcop).mp hrep)

/-- `1` is always represented in every subgroup `G ≤ (ZMod n)ˣ`. -/
theorem representedInSubgroup_one (n : ℕ) (G : Subgroup (ZMod n)ˣ) :
    RepresentedInSubgroup n G 1 :=
  ⟨1, G.one_mem, by simp⟩

/-- Representation in a subgroup `G ≤ (ZMod n)ˣ` is multiplicatively closed. -/
theorem representedInSubgroup_mul {n : ℕ} {G : Subgroup (ZMod n)ˣ} {a b : ℕ}
    (ha : RepresentedInSubgroup n G a) (hb : RepresentedInSubgroup n G b) :
    RepresentedInSubgroup n G (a * b) := by
  obtain ⟨u, huG, huEq⟩ := ha
  obtain ⟨v, hvG, hvEq⟩ := hb
  refine ⟨u * v, G.mul_mem huG hvG, ?_⟩
  simp [huEq, hvEq]

/-! ## Section 3: Miller–Bach Prime Criterion (Algorithm 2 Correctness) -/

/-- **Miller–Bach Prime Criterion** (`lem::miller_bach_cert`, correctness half):
Under `DirichletGRHConsequences`, an odd integer `n > 2` is prime if and only if for any horizon
`H` obeying `min (n - 1) ⌈2 * (Real.log n)^2⌉₊ ≤ H` and `H ≤ n - 1`, every prime `q ≤ H`
satisfies `¬ (q ∣ n)` and `StrongProbablePrime n q`. -/
theorem miller_bach_prime_iff (oracle : DirichletGRHConsequences) {n H : ℕ}
    (hn : 2 < n) (hodd : Odd n)
    (hH_lo : min (n - 1) ⌈2 * (Real.log n) ^ 2⌉₊ ≤ H) (hH_hi : H ≤ n - 1) :
    n.Prime ↔ ∀ q ≤ H, q.Prime → ¬ (q ∣ n) ∧ StrongProbablePrime n q := by
  constructor
  · intro hprime q hqH hqPrime
    have hq_lt : q < n := by omega
    have hq_ndvd : ¬ (q ∣ n) := by
      intro hdvd
      rcases (Nat.dvd_prime hprime).mp hdvd with h1 | hqn
      · exact hqPrime.ne_one h1
      · omega
    have hn_ndvd_q : ¬ (n ∣ q) := Nat.not_dvd_of_pos_of_lt hqPrime.pos hq_lt
    exact ⟨hq_ndvd, strongProbablePrime_of_prime hprime hodd hn_ndvd_q⟩
  · intro htest
    by_contra hnotprime
    obtain ⟨G, _, hG_spp, b, hb1, hb_lt, hb_notG⟩ :=
      oracle.miller_bach_subgroup n hn hodd hnotprime
    have hex : ∃ m : ℕ, 1 ≤ m ∧ ¬ RepresentedInSubgroup n G m := ⟨b, hb1, hb_notG⟩
    let q := Nat.find hex
    have hq_spec : 1 ≤ q ∧ ¬ RepresentedInSubgroup n G q := Nat.find_spec hex
    have hq_min : ∀ m < q, 1 ≤ m → RepresentedInSubgroup n G m := by
      intro m hm hm1
      by_contra hnot
      exact Nat.find_min hex hm ⟨hm1, hnot⟩
    have hq_ne_one : q ≠ 1 := by
      intro hq1
      exact hq_spec.2 (hq1 ▸ representedInSubgroup_one n G)
    have hq_two_le : 2 ≤ q := by omega
    have hq_prime : q.Prime := by
      by_contra hq_not_prime
      let d := q.minFac
      have hd_prime : d.Prime := Nat.minFac_prime hq_ne_one
      have hd_dvd : d ∣ q := Nat.minFac_dvd q
      have hd_sq : d ^ 2 ≤ q := Nat.minFac_sq_le_self (by omega) hq_not_prime
      have hd_ge2 : 2 ≤ d := hd_prime.two_le
      have hd_lt_q : d < q := by nlinarith
      let r := q / d
      have hdr : d * r = q := Nat.mul_div_cancel' hd_dvd
      have hr_pos : 1 ≤ r :=
        Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) hd_prime.pos
      have hr_lt_q : r < q := by nlinarith
      have hd_rep : RepresentedInSubgroup n G d := hq_min d hd_lt_q (by omega)
      have hr_rep : RepresentedInSubgroup n G r := hq_min r hr_lt_q hr_pos
      have hq_rep : RepresentedInSubgroup n G q := by
        rw [← hdr]
        exact representedInSubgroup_mul hd_rep hr_rep
      exact hq_spec.2 hq_rep
    have hq_le_b : q ≤ b := Nat.find_min' hex ⟨hb1, hb_notG⟩
    have hq_le_ceil : q ≤ ⌈2 * (Real.log n) ^ 2⌉₊ := by
      have hreal : (q : ℝ) ≤ (⌈2 * (Real.log n) ^ 2⌉₊ : ℝ) :=
        ((Nat.cast_le.mpr hq_le_b).trans (le_of_lt hb_lt)).trans (Nat.le_ceil _)
      exact Nat.cast_le.mp hreal
    let p := n.minFac
    have hp_prime : p.Prime := Nat.minFac_prime (by omega)
    have hp_dvd : p ∣ n := Nat.minFac_dvd n
    have hp_sq : p ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnotprime
    have hp_ge2 : 2 ≤ p := hp_prime.two_le
    have hp_not_cop : ¬ Nat.Coprime p n := by
      intro hcop
      have hgd : p ∣ Nat.gcd p n := Nat.dvd_gcd (dvd_refl p) hp_dvd
      rw [hcop.gcd_eq_one] at hgd
      have : p ≤ 1 := Nat.le_of_dvd (by norm_num) hgd
      omega
    have hp_notG : ¬ RepresentedInSubgroup n G p :=
      fun hrep => hp_not_cop (coprime_of_representedInSubgroup hrep)
    have hq_le_p : q ≤ p := Nat.find_min' hex ⟨by omega, hp_notG⟩
    have hp_lt_n : p < n := by nlinarith
    have hp_le_nm1 : p ≤ n - 1 := by omega
    have hq_le_nm1 : q ≤ n - 1 := hq_le_p.trans hp_le_nm1
    have hq_le_H : q ≤ H := (le_min hq_le_nm1 hq_le_ceil).trans hH_lo
    obtain ⟨hq_ndvd, hq_spp⟩ := htest q hq_le_H hq_prime
    have hq_cop : Nat.Coprime q n := hq_prime.coprime_iff_not_dvd.mpr hq_ndvd
    exact hq_spec.2 (hG_spp q hq_cop hq_spp)

/-- Algorithm 2's full acceptance predicate (early base-`2` strong probable prime filter,
followed by divisibility checks `q ∣ n` for all primes `q ≤ H` and strong probable prime
tests for `q > 2`). -/
def millerBachAccepts (H n : ℕ) : Prop :=
  StrongProbablePrime n 2 ∧
    ∀ q ≤ H, q.Prime → ¬ (q ∣ n) ∧ (2 < q → StrongProbablePrime n q)

/-- Algorithm 2 accepts an odd integer `n > 2` if and only if `n` is prime, for any
horizon `H` obeying `min (n - 1) ⌈2 * (Real.log n)^2⌉₊ ≤ H ≤ n - 1`. -/
theorem millerBachAccepts_iff_prime (oracle : DirichletGRHConsequences) {n H : ℕ}
    (hn : 2 < n) (hodd : Odd n)
    (hH_lo : min (n - 1) ⌈2 * (Real.log n) ^ 2⌉₊ ≤ H) (hH_hi : H ≤ n - 1) :
    millerBachAccepts H n ↔ n.Prime := by
  constructor
  · rintro ⟨hspp2, hloop⟩
    refine (miller_bach_prime_iff oracle hn hodd hH_lo hH_hi).mpr ?_
    intro q hqH hqPrime
    obtain ⟨hndvd, hgt2⟩ := hloop q hqH hqPrime
    refine ⟨hndvd, ?_⟩
    rcases eq_or_lt_of_le hqPrime.two_le with rfl | hqgt
    · exact hspp2
    · exact hgt2 hqgt
  · intro hprime
    refine ⟨?_, ?_⟩
    · have hn_ndvd2 : ¬ (n ∣ 2) := Nat.not_dvd_of_pos_of_lt (by norm_num) (by omega)
      exact strongProbablePrime_of_prime hprime hodd hn_ndvd2
    · intro q hqH hqPrime
      obtain ⟨hndvd, hspp⟩ :=
        (miller_bach_prime_iff oracle hn hodd hH_lo hH_hi).mp hprime q hqH hqPrime
      exact ⟨hndvd, fun _ => hspp⟩

/-- Upward-rounded horizon construction: given any integer upper bound
`H_tilde ≥ ⌈2 * (Real.log n)^2⌉₊`, setting `H = min (n - 1) H_tilde` satisfies the
horizon inequalities required by `miller_bach_prime_iff`. -/
theorem upward_horizon_bounds {n H_tilde : ℕ} (hHt : ⌈2 * (Real.log n) ^ 2⌉₊ ≤ H_tilde) :
    min (n - 1) ⌈2 * (Real.log n) ^ 2⌉₊ ≤ min (n - 1) H_tilde ∧ min (n - 1) H_tilde ≤ n - 1 :=
  ⟨min_le_min_left (n - 1) hHt, min_le_left _ _⟩

/-! ## Section 4: Algorithm 1 Sequential Scan Correctness, Stopping Index, and Bit-Length Bound -/

/-- Single-candidate decision predicate of Algorithm 1:
accepts `n ∈ {2, 3}`, rejects `n ≤ 1`, `2 ∣ n`, or `3 ∣ n` for `n > 3`, and otherwise
invokes Algorithm 2 (`millerBachAccepts (H n) n`). -/
def alg1Accepts (H : ℕ → ℕ) (n : ℕ) : Prop :=
  (n = 2 ∨ n = 3) ∨
    (3 < n ∧ ¬ (2 ∣ n) ∧ ¬ (3 ∣ n) ∧ millerBachAccepts (H n) n)

/-- Validity condition on a horizon schedule `H : ℕ → ℕ` for all odd `n > 3` with `3 ∤ n`. -/
def ValidHorizon (H : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 3 < n → Odd n → ¬ (3 ∣ n) →
    min (n - 1) ⌈2 * (Real.log n) ^ 2⌉₊ ≤ H n ∧ H n ≤ n - 1

/-- Any upward-rounded bound `H_tilde n ≥ ⌈2 * (Real.log n)^2⌉₊` induces a `ValidHorizon`
via `H n = min (n - 1) (H_tilde n)`. -/
theorem validHorizon_of_upward_bound {H_tilde : ℕ → ℕ}
    (hHt : ∀ n : ℕ, 3 < n → Odd n → ¬ (3 ∣ n) → ⌈2 * (Real.log n) ^ 2⌉₊ ≤ H_tilde n) :
    ValidHorizon (fun n => min (n - 1) (H_tilde n)) := fun n hn hodd h3 =>
  upward_horizon_bounds (hHt n hn hodd h3)

/-- Under `DirichletGRHConsequences` and any `ValidHorizon H`, Algorithm 1's candidate predicate
is exact on all natural numbers `n`. -/
theorem alg1Accepts_iff_prime (oracle : DirichletGRHConsequences) {H : ℕ → ℕ}
    (hH : ValidHorizon H) (n : ℕ) :
    alg1Accepts H n ↔ n.Prime := by
  unfold alg1Accepts
  by_cases h2 : n = 2
  · subst h2; simp [Nat.prime_two]
  by_cases h3 : n = 3
  · subst h3; simp [Nat.prime_three]
  by_cases hle3 : n ≤ 3
  · have h01 : n = 0 ∨ n = 1 := by omega
    rcases h01 with rfl | rfl <;> simp [Nat.not_prime_zero, Nat.not_prime_one]
  · have hgt3 : 3 < n := by omega
    simp only [h2, h3, false_or, hgt3, true_and]
    by_cases h2dvd : 2 ∣ n
    · constructor
      · rintro ⟨hndvd, _⟩; exact absurd h2dvd hndvd
      · intro hp
        rcases (Nat.dvd_prime hp).mp h2dvd with h1 | h2n
        · omega
        · exact absurd h2n.symm h2
    · by_cases h3dvd : 3 ∣ n
      · constructor
        · rintro ⟨_, hndvd, _⟩; exact absurd h3dvd hndvd
        · intro hp
          rcases (Nat.dvd_prime hp).mp h3dvd with h1 | h3n
          · omega
          · exact absurd h3n.symm h3
      · have hodd : Odd n := by
          rw [Nat.odd_iff]
          omega
        obtain ⟨hlo, hhi⟩ := hH n hgt3 hodd h3dvd
        simp only [h2dvd, not_false_eq_true, h3dvd, true_and]
        exact millerBachAccepts_iff_prime oracle (by omega : 2 < n) hodd hlo hhi

/-- Existence of a halting iteration for Algorithm 1 on `(N, k)`. -/
theorem exists_grh_scan_halt (oracle : DirichletGRHConsequences) {H : ℕ → ℕ}
    (hH : ValidHorizon H) {N k : ℕ} (hN : 2 ≤ N) (hkN : k < N) (hcop : Nat.Coprime k N) :
    ∃ t : ℕ, alg1Accepts H (k + t * N) := by
  refine ⟨(leastPrimeAP N k hN hcop - k) / N, ?_⟩
  rw [(leastPrimeAP_eq_add_mul N k hN hkN hcop).1]
  exact (alg1Accepts_iff_prime oracle hH _).mpr (leastPrimeAP_prime N k hN hcop)

/-- **Algorithm 1 Sequential Scan Correctness**:
scanning `n = k + t * N` for `t = 0, 1, ...` halts at the exact stopping index
`t* = (leastPrimeAP N k - k) / N`, with `k + t* * N = leastPrimeAP N k`, rejecting every
earlier index `t < t*` and accepting at `t*`. -/
theorem grh_scan_correct (oracle : DirichletGRHConsequences) {H : ℕ → ℕ}
    (hH : ValidHorizon H) {N k : ℕ} (hN : 2 ≤ N) (hkN : k < N) (hcop : Nat.Coprime k N) :
    let p := leastPrimeAP N k hN hcop
    let tStar := (p - k) / N
    Nat.find (exists_grh_scan_halt oracle hH hN hkN hcop) = tStar ∧
    k + tStar * N = p ∧
    alg1Accepts H (k + tStar * N) ∧
    ∀ t < tStar, ¬ alg1Accepts H (k + t * N) := by
  intro p tStar
  have heq : k + tStar * N = p := (leastPrimeAP_eq_add_mul N k hN hkN hcop).1
  have hacc : alg1Accepts H (k + tStar * N) := by
    rw [heq]
    exact (alg1Accepts_iff_prime oracle hH p).mpr (leastPrimeAP_prime N k hN hcop)
  have hnone : ∀ t < tStar, ¬ alg1Accepts H (k + t * N) := by
    intro t ht haccept
    have hprime : (k + t * N).Prime := (alg1Accepts_iff_prime oracle hH _).mp haccept
    have hmod : k + t * N ≡ k [MOD N] := by
      change (k + t * N) % N = k % N
      simp [Nat.add_mul_mod_self_right]
    have hle : p ≤ k + t * N := leastPrimeAP_minimal N k hN hcop hprime hmod
    have hlt : k + t * N < k + tStar * N := by
      have : t * N < tStar * N := Nat.mul_lt_mul_of_pos_right ht (by omega)
      omega
    omega
  have hfind : Nat.find (exists_grh_scan_halt oracle hH hN hkN hcop) = tStar := by
    apply le_antisymm
    · exact Nat.find_min' (exists_grh_scan_halt oracle hH hN hkN hcop) hacc
    · by_contra hge
      have hlt : Nat.find (exists_grh_scan_halt oracle hH hN hkN hcop) < tStar :=
        Nat.lt_of_not_ge hge
      exact hnone _ hlt (Nat.find_spec (exists_grh_scan_halt oracle hH hN hkN hcop))
  exact ⟨hfind, heq, hacc, hnone⟩

/-- **Stopping-Index Bound** (`eq:grh-t-bound`):
under `DirichletGRHConsequences`, `t* = (p(N, k) - k) / N` satisfies `t* ≤ p(N, k) / N` and
`(t* : ℝ) < 2 * (N : ℝ) * (Real.log N) ^ 2`. -/
theorem stopping_index_bound (oracle : DirichletGRHConsequences) {N k : ℕ}
    (hN : 2 ≤ N) (hk1 : 1 ≤ k) (hkN : k < N) (hcop : Nat.Coprime k N) :
    let p := leastPrimeAP N k hN hcop
    let tStar := (p - k) / N
    tStar ≤ p / N ∧ (tStar : ℝ) < 2 * (N : ℝ) * (Real.log N) ^ 2 := by
  intro p tStar
  have hdiv_eq : tStar = p / N := (leastPrimeAP_eq_add_mul N k hN hkN hcop).2
  constructor
  · exact le_of_eq hdiv_eq
  · have hmul_le : tStar * N ≤ p := by
      have heq : k + tStar * N = p := (leastPrimeAP_eq_add_mul N k hN hkN hcop).1
      omega
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hlinnik : (p : ℝ) < 2 * ((N : ℝ) * Real.log N) ^ 2 :=
      oracle.linnik_bach_sorenson N k hN hk1 hkN hcop
    have hprod : (tStar : ℝ) * (N : ℝ) < (2 * (N : ℝ) * (Real.log N) ^ 2) * (N : ℝ) := by
      calc (tStar : ℝ) * (N : ℝ)
          = ((tStar * N : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ (p : ℝ) := by exact_mod_cast hmul_le
        _ < 2 * ((N : ℝ) * Real.log N) ^ 2 := hlinnik
        _ = (2 * (N : ℝ) * (Real.log N) ^ 2) * (N : ℝ) := by ring
    exact lt_of_mul_lt_mul_right hprod hNpos.le

/-- Tighter Lamzouri–Li–Soundararajan stopping-index bound for `N > 3` from `linnik_lls`. -/
theorem stopping_index_bound_lls (oracle : DirichletGRHConsequences) {N k : ℕ}
    (hN : 3 < N) (hk1 : 1 ≤ k) (hkN : k < N) (hcop : Nat.Coprime k N) :
    let p := leastPrimeAP N k (by omega) hcop
    let tStar := (p - k) / N
    (tStar : ℝ) ≤ ((Nat.totient N : ℝ) ^ 2 / (N : ℝ)) * (Real.log N) ^ 2 ∧
    (tStar : ℝ) ≤ (N : ℝ) * (Real.log N) ^ 2 := by
  intro p tStar
  have hmul_le : tStar * N ≤ p := by
    have heq : k + tStar * N = p := (leastPrimeAP_eq_add_mul N k (by omega) hkN hcop).1
    omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlls : (p : ℝ) ≤ ((Nat.totient N : ℝ) * Real.log N) ^ 2 :=
    oracle.linnik_lls N k hN hk1 hkN hcop
  have h1 : (tStar : ℝ) ≤ ((Nat.totient N : ℝ) ^ 2 / (N : ℝ)) * (Real.log N) ^ 2 := by
    have hprod : (tStar : ℝ) * (N : ℝ) ≤
        (((Nat.totient N : ℝ) ^ 2 / (N : ℝ)) * (Real.log N) ^ 2) * (N : ℝ) := by
      calc (tStar : ℝ) * (N : ℝ)
          = ((tStar * N : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ (p : ℝ) := by exact_mod_cast hmul_le
        _ ≤ ((Nat.totient N : ℝ) * Real.log N) ^ 2 := hlls
        _ = (((Nat.totient N : ℝ) ^ 2 / (N : ℝ)) * (Real.log N) ^ 2) * (N : ℝ) := by
            field_simp [hNpos.ne']
    exact le_of_mul_le_mul_right hprod hNpos
  refine ⟨h1, h1.trans ?_⟩
  have hphi_le : (Nat.totient N : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.totient_le N
  have hphi_sq : (Nat.totient N : ℝ) ^ 2 / (N : ℝ) ≤ (N : ℝ) := by
    rw [div_le_iff₀ hNpos]
    have hphi_nn : 0 ≤ (Nat.totient N : ℝ) := Nat.cast_nonneg _
    nlinarith
  exact mul_le_mul_of_nonneg_right hphi_sq (sq_nonneg _)

/-- Explicit candidate-count and sharp bit-length bounds from `DirichletGRHConsequences`:
for `N ≥ 2`, `1 ≤ k < N`, `Nat.Coprime k N`,
- `(t* + 1 : ℝ) ≤ 3 * (N : ℝ) * (bitLen N : ℝ) ^ 2`, and
- `bitLen (leastPrimeAP N k hN hcop) ≤ 4 * bitLen N + 1`. -/
theorem candidate_count_and_bitLen_bound (oracle : DirichletGRHConsequences) {N k : ℕ}
    (hN : 2 ≤ N) (hk1 : 1 ≤ k) (hkN : k < N) (hcop : Nat.Coprime k N) :
    let p := leastPrimeAP N k hN hcop
    let tStar := (p - k) / N
    ((tStar + 1 : ℕ) : ℝ) ≤ 3 * (N : ℝ) * (bitLen N : ℝ) ^ 2 ∧
    bitLen p ≤ 4 * bitLen N + 1 := by
  intro p tStar
  have hM2 : 2 ≤ bitLen N := two_le_bitLen hN
  have hlog_lt : Real.log (N : ℝ) < (bitLen N : ℝ) := log_lt_bitLen hN
  have hlog_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hlog_sq : (Real.log (N : ℝ)) ^ 2 ≤ (bitLen N : ℝ) ^ 2 := by nlinarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  constructor
  · have ht := (stopping_index_bound oracle hN hk1 hkN hcop).2
    have h1 : (1 : ℝ) ≤ (N : ℝ) * (bitLen N : ℝ) ^ 2 := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      have hM1 : (1 : ℝ) ≤ (bitLen N : ℝ) := by exact_mod_cast (by omega : 1 ≤ bitLen N)
      nlinarith
    push_cast
    nlinarith
  · have hlinnik : (p : ℝ) < 2 * ((N : ℝ) * Real.log N) ^ 2 :=
      oracle.linnik_bach_sorenson N k hN hk1 hkN hcop
    have hN_lt : (N : ℝ) < (2 : ℝ) ^ bitLen N := by
      exact_mod_cast lt_two_pow_bitLen N
    have hM_lt : (bitLen N : ℝ) < (2 : ℝ) ^ bitLen N := by
      exact_mod_cast Nat.lt_two_pow_self (n := bitLen N)
    have hprod_lt : (N : ℝ) * Real.log (N : ℝ) < (2 : ℝ) ^ bitLen N * (2 : ℝ) ^ bitLen N := by
      have hlog_lt2 : Real.log (N : ℝ) < (2 : ℝ) ^ bitLen N := hlog_lt.trans hM_lt
      nlinarith
    have hpow_lt : (p : ℝ) < (2 : ℝ) ^ (4 * bitLen N + 1) := by
      have h2pow : 2 * ((2 : ℝ) ^ bitLen N * (2 : ℝ) ^ bitLen N) ^ 2 =
          (2 : ℝ) ^ (4 * bitLen N + 1) := by
        rw [← pow_add, ← pow_mul]
        have hexp : (bitLen N + bitLen N) * 2 + 1 = 4 * bitLen N + 1 := by ring
        rw [← hexp, pow_succ]
        ring
      have hnonneg : 0 ≤ (N : ℝ) * Real.log (N : ℝ) := mul_nonneg hN_pos.le hlog_nonneg
      have hsq : ((N : ℝ) * Real.log (N : ℝ)) ^ 2 <
          ((2 : ℝ) ^ bitLen N * (2 : ℝ) ^ bitLen N) ^ 2 := by
        nlinarith
      linarith
    have hp_lt : p < 2 ^ (4 * bitLen N + 1) := by exact_mod_cast hpow_lt
    have hlog2p : Nat.log 2 p < 4 * bitLen N + 1 :=
      (Nat.log_lt_iff_lt_pow (by norm_num) (leastPrimeAP_prime N k hN hcop).ne_zero).mpr hp_lt
    change Nat.log 2 p + 1 ≤ 4 * bitLen N + 1
    omega

/-- Under `DirichletGRHConsequences`, `bitLen (leastPrimeAP N k hN hcop) ≤ 4 * bitLen N + 2`. -/
theorem leastPrimeAP_bitLen_bound (oracle : DirichletGRHConsequences) {N k : ℕ}
    (hN : 2 ≤ N) (hk1 : 1 ≤ k) (hkN : k < N) (hcop : Nat.Coprime k N) :
    bitLen (leastPrimeAP N k hN hcop) ≤ 4 * bitLen N + 2 := by
  have h := (candidate_count_and_bitLen_bound oracle hN hk1 hkN hcop).2
  omega

/-! ## Section 5: Erdős Primorial Bound, Chebyshev `π(x) ≤ 6 x / log x`, and Explicit Horizon -/

/-- Prime counting function `π(x) = |{p ∈ [2, x] : p prime}|`. -/
def primeCount (x : ℕ) : ℕ :=
  ((Finset.Icc 2 x).filter Nat.Prime).card

/-- Trivial upper bound `π(x) ≤ x`. -/
theorem primeCount_le_self (x : ℕ) : primeCount x ≤ x := by
  unfold primeCount
  calc ((Finset.Icc 2 x).filter Nat.Prime).card
      ≤ (Finset.Icc 2 x).card := Finset.card_filter_le _ _
    _ = x + 1 - 2 := Nat.card_Icc 2 x
    _ ≤ x := by omega

/-- For `x ≥ 2`, `1 ≤ π(x)` since `2` is prime. -/
theorem one_le_primeCount {x : ℕ} (hx : 2 ≤ x) : 1 ≤ primeCount x := by
  unfold primeCount
  have hmem : 2 ∈ (Finset.Icc 2 x).filter Nat.Prime := by
    simp [Finset.mem_Icc, hx, Nat.prime_two]
  exact Finset.one_le_card.mpr ⟨2, hmem⟩

/-- Product of distinct primes dividing `n` divides `n`. -/
private lemma prod_primes_dvd_of_dvd {s : Finset ℕ} {n : ℕ}
    (hprime : ∀ p ∈ s, p.Prime) (hdvd : ∀ p ∈ s, p ∣ n) :
    (∏ p ∈ s, p) ∣ n := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_prime : a.Prime := hprime a (Finset.mem_insert_self a s)
    have ha_dvd : a ∣ n := hdvd a (Finset.mem_insert_self a s)
    have hs_dvd : (∏ p ∈ s, p) ∣ n :=
      ih (fun p hp => hprime p (Finset.mem_insert_of_mem hp))
         (fun p hp => hdvd p (Finset.mem_insert_of_mem hp))
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      refine Nat.Coprime.prod_right (fun p hp => ?_)
      have hp_prime : p.Prime := hprime p (Finset.mem_insert_of_mem hp)
      have hne : a ≠ p := fun h => ha (h ▸ hp)
      exact (Nat.coprime_primes ha_prime hp_prime).mpr hne
    exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd hs_dvd

/-- Elementary binomial bound `C(2m + 1, m) ≤ 4^m`. -/
private lemma choose_two_mul_add_one_le (m : ℕ) : (2 * m + 1).choose m ≤ 4 ^ m := by
  have hsymm : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
    have h := Nat.choose_symm (by omega : m ≤ 2 * m + 1)
    have hsub : 2 * m + 1 - m = m + 1 := by omega
    rwa [hsub] at h
  have hsub : ({m, m + 1} : Finset ℕ) ⊆ Finset.range (2 * m + 2) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [Finset.mem_range]
    omega
  have hsum_le : ∑ k ∈ ({m, m + 1} : Finset ℕ), (2 * m + 1).choose k ≤
      ∑ k ∈ Finset.range (2 * m + 2), (2 * m + 1).choose k :=
    Finset.sum_le_sum_of_subset hsub
  have hsum_eq : ∑ k ∈ Finset.range (2 * m + 2), (2 * m + 1).choose k = 2 ^ (2 * m + 1) :=
    Nat.sum_range_choose (2 * m + 1)
  have hpair : ∑ k ∈ ({m, m + 1} : Finset ℕ), (2 * m + 1).choose k =
      2 * (2 * m + 1).choose m := by
    rw [Finset.sum_pair (by omega : m ≠ m + 1), hsymm]
    ring
  have hpow : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
    rw [pow_succ, pow_mul]
    norm_num
    ring
  omega

/-- A prime `p` does not divide `k!` whenever `k < p`. -/
private lemma prime_not_dvd_factorial {p k : ℕ} (hp : p.Prime) (h : k < p) :
    ¬ p ∣ k.factorial := by
  induction k with
  | zero =>
    simp only [Nat.factorial_zero]
    exact hp.not_dvd_one
  | succ k ih =>
    rw [Nat.factorial_succ]
    intro hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k) h h1
    · exact ih (by omega) h2

/-- Erdős's elementary primorial bound: `∏_{p ≤ n} p ≤ 4^n` for all `n : ℕ`. -/
theorem primeProd_le_four_pow (n : ℕ) :
    (∏ p ∈ (Finset.Icc 2 n).filter Nat.Prime, p) ≤ 4 ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn2 : n ≤ 2
    · interval_cases n
      · norm_num
      · norm_num
      · have hset : (Finset.Icc 2 2).filter Nat.Prime = {2} := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨h1, h2⟩, _⟩; omega
          · rintro rfl; exact ⟨⟨le_rfl, le_rfl⟩, Nat.prime_two⟩
        rw [hset]
        norm_num
    · rcases Nat.even_or_odd n with heven | hodd
      · have hnotprime : ¬ n.Prime := by
          intro hp
          obtain ⟨k, hk⟩ := heven
          have h2dvd : 2 ∣ n := ⟨k, by omega⟩
          rcases (Nat.dvd_prime hp).mp h2dvd with h1 | h2
          · omega
          · omega
        have hset : (Finset.Icc 2 n).filter Nat.Prime = (Finset.Icc 2 (n - 1)).filter Nat.Prime := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨h2, hle⟩, hp⟩
            refine ⟨⟨h2, ?_⟩, hp⟩
            have hne : p ≠ n := fun h => hnotprime (h ▸ hp)
            omega
          · rintro ⟨⟨h2, hle⟩, hp⟩
            exact ⟨⟨h2, by omega⟩, hp⟩
        rw [hset]
        calc (∏ p ∈ (Finset.Icc 2 (n - 1)).filter Nat.Prime, p)
            ≤ 4 ^ (n - 1) := ih (n - 1) (by omega)
          _ ≤ 4 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
      · obtain ⟨m, rfl⟩ := hodd
        let A := (Finset.Icc 2 (m + 1)).filter Nat.Prime
        let B := (Finset.Icc (m + 2) (2 * m + 1)).filter Nat.Prime
        have hdisj : Disjoint A B := by
          rw [Finset.disjoint_left]
          intro p hpA hpB
          simp only [A, B, Finset.mem_filter, Finset.mem_Icc] at hpA hpB
          omega
        have hunion : (Finset.Icc 2 (2 * m + 1)).filter Nat.Prime = A ∪ B := by
          ext p
          simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨h2, hle⟩, hp⟩
            by_cases hpm : p ≤ m + 1
            · exact Or.inl ⟨⟨h2, hpm⟩, hp⟩
            · exact Or.inr ⟨⟨by omega, hle⟩, hp⟩
          · rintro (⟨⟨h2, hle⟩, hp⟩ | ⟨⟨hge, hle⟩, hp⟩)
            · exact ⟨⟨h2, by omega⟩, hp⟩
            · exact ⟨⟨by omega, hle⟩, hp⟩
        rw [hunion, Finset.prod_union hdisj]
        have hA : (∏ p ∈ A, p) ≤ 4 ^ (m + 1) := ih (m + 1) (by omega)
        have hB_dvd : (∏ p ∈ B, p) ∣ (2 * m + 1).choose m := by
          apply prod_primes_dvd_of_dvd
          · intro p hp
            exact (Finset.mem_filter.mp hp).2
          · intro p hp
            have hpIcc : m + 2 ≤ p ∧ p ≤ 2 * m + 1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
            have hpPrime : p.Prime := (Finset.mem_filter.mp hp).2
            have hfac_eq : (2 * m + 1).choose m * m.factorial * (m + 1).factorial =
                (2 * m + 1).factorial := by
              have h := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m + 1)
              have hsub : 2 * m + 1 - m = m + 1 := by omega
              rwa [hsub] at h
            have hdvd_tot : p ∣ (2 * m + 1).factorial :=
              Nat.dvd_factorial hpPrime.pos hpIcc.2
            rw [← hfac_eq] at hdvd_tot
            have hndvd_m1 : ¬ p ∣ (m + 1).factorial :=
              prime_not_dvd_factorial hpPrime (by omega)
            have hndvd_m : ¬ p ∣ m.factorial :=
              prime_not_dvd_factorial hpPrime (by omega)
            rcases hpPrime.dvd_mul.mp hdvd_tot with h1 | h2
            · rcases hpPrime.dvd_mul.mp h1 with h3 | h4
              · exact h3
              · exact absurd h4 hndvd_m
            · exact absurd h2 hndvd_m1
        have hB_le : (∏ p ∈ B, p) ≤ 4 ^ m := by
          have hpos : 0 < (2 * m + 1).choose m := Nat.choose_pos (by omega)
          exact (Nat.le_of_dvd hpos hB_dvd).trans (choose_two_mul_add_one_le m)
        calc (∏ p ∈ A, p) * (∏ p ∈ B, p)
            ≤ 4 ^ (m + 1) * 4 ^ m := Nat.mul_le_mul hA hB_le
          _ = 4 ^ (2 * m + 1) := by
              rw [← pow_add]
              congr 1
              omega

/-- **Explicit unconditional Chebyshev prime-counting upper bound**:
for every `x ≥ 2`, `π(x) ≤ 6 * x / Real.log x`. -/
theorem primeCount_chebyshev_bound (x : ℕ) (hx : 2 ≤ x) :
    (primeCount x : ℝ) ≤ 6 * (x : ℝ) / Real.log (x : ℝ) := by
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  have hsqrt_pos : 0 < Real.sqrt (x : ℝ) := Real.sqrt_pos.mpr hx_pos
  let P := (Finset.Icc 2 x).filter Nat.Prime
  let S₁ := P.filter (fun p => p ≤ Nat.sqrt x)
  let S₂ := P.filter (fun p => ¬ (p ≤ Nat.sqrt x))
  have hcard : primeCount x = S₁.card + S₂.card := by
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hp1).2
    have hunion : P = S₁ ∪ S₂ := by
      ext p
      simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
      by_cases hle : p ≤ Nat.sqrt x <;> simp [hle]
    unfold primeCount
    change P.card = S₁.card + S₂.card
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hS₁_le_sqrt : (S₁.card : ℝ) ≤ Real.sqrt (x : ℝ) := by
    have hsub : S₁ ⊆ Finset.Icc 1 (Nat.sqrt x) := by
      intro p hp
      simp only [S₁, P, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      exact ⟨by omega, hp.2⟩
    have hcard_le : S₁.card ≤ Nat.sqrt x := by
      calc S₁.card ≤ (Finset.Icc 1 (Nat.sqrt x)).card := Finset.card_le_card hsub
        _ = Nat.sqrt x + 1 - 1 := Nat.card_Icc 1 (Nat.sqrt x)
        _ = Nat.sqrt x := by omega
    have hsqrt_cast : (Nat.sqrt x : ℝ) ≤ Real.sqrt (x : ℝ) := by
      apply Real.le_sqrt_of_sq_le
      have hsq : Nat.sqrt x * Nat.sqrt x ≤ x := Nat.sqrt_le x
      have hsqR : (Nat.sqrt x : ℝ) * (Nat.sqrt x : ℝ) ≤ (x : ℝ) := by exact_mod_cast hsq
      simpa [sq] using hsqR
    exact (by exact_mod_cast hcard_le : (S₁.card : ℝ) ≤ (Nat.sqrt x : ℝ)).trans hsqrt_cast
  have hsqrt_le_div : Real.sqrt (x : ℝ) ≤ 2 * (x : ℝ) / Real.log (x : ℝ) := by
    have hlog_sqrt : Real.log (Real.sqrt (x : ℝ)) ≤ Real.sqrt (x : ℝ) := by
      have := Real.log_le_sub_one_of_pos hsqrt_pos
      linarith
    have hlogx_le : Real.log (x : ℝ) ≤ 2 * Real.sqrt (x : ℝ) := by
      rw [Real.log_sqrt hx_pos.le] at hlog_sqrt
      linarith
    rw [le_div_iff₀ hlogx_pos]
    have hmul := Real.mul_self_sqrt hx_pos.le
    nlinarith
  have hS₁_bound : (S₁.card : ℝ) ≤ 2 * (x : ℝ) / Real.log (x : ℝ) :=
    hS₁_le_sqrt.trans hsqrt_le_div
  have hS₂_bound : (S₂.card : ℝ) ≤ 4 * (x : ℝ) / Real.log (x : ℝ) := by
    have hprod_nat : (∏ p ∈ S₂, p) ≤ 4 ^ x := by
      have hle : (∏ p ∈ S₂, p) ≤ ∏ p ∈ P, p := by
        apply Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _)
        intro p hp _
        have hpIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
        omega
      exact hle.trans (primeProd_le_four_pow x)
    have hpow_le_sq : x ^ S₂.card ≤ (∏ p ∈ S₂, p) ^ 2 := by
      have hsq_mem : ∀ p ∈ S₂, x ≤ p ^ 2 := by
        intro p hp
        have hgt : Nat.sqrt x < p := by
          have hnot := (Finset.mem_filter.mp hp).2
          omega
        have hlt : x < (Nat.sqrt x + 1) * (Nat.sqrt x + 1) := Nat.lt_succ_sqrt x
        have hmul : (Nat.sqrt x + 1) * (Nat.sqrt x + 1) ≤ p * p := Nat.mul_le_mul hgt hgt
        rw [sq]
        omega
      suffices ∀ s : Finset ℕ, (∀ p ∈ s, x ≤ p ^ 2) → x ^ s.card ≤ (∏ p ∈ s, p) ^ 2 from
        this S₂ hsq_mem
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert p s hp ih =>
        intro hs
        rw [Finset.card_insert_of_notMem hp, Finset.prod_insert hp, pow_succ, mul_pow]
        have hp_sq : x ≤ p ^ 2 := hs p (Finset.mem_insert_self p s)
        have hs_sq : x ^ s.card ≤ (∏ q ∈ s, q) ^ 2 :=
          ih (fun q hq => hs q (Finset.mem_insert_of_mem hq))
        calc x ^ s.card * x ≤ (∏ q ∈ s, q) ^ 2 * p ^ 2 := Nat.mul_le_mul hs_sq hp_sq
          _ = p ^ 2 * (∏ q ∈ s, q) ^ 2 := mul_comm _ _
    have hpow_le_4 : x ^ S₂.card ≤ 4 ^ (2 * x) := by
      calc x ^ S₂.card ≤ (∏ p ∈ S₂, p) ^ 2 := hpow_le_sq
        _ ≤ (4 ^ x) ^ 2 := Nat.pow_le_pow_left hprod_nat 2
        _ = 4 ^ (2 * x) := by rw [← pow_mul, mul_comm]
    have hpow_real : (x : ℝ) ^ S₂.card ≤ (4 : ℝ) ^ (2 * x) := by
      exact_mod_cast hpow_le_4
    have hlog_ineq : Real.log ((x : ℝ) ^ S₂.card) ≤ Real.log ((4 : ℝ) ^ (2 * x)) :=
      Real.log_le_log (pow_pos hx_pos _) hpow_real
    rw [Real.log_pow, Real.log_pow] at hlog_ineq
    have hlog4 : Real.log (4 : ℝ) ≤ 2 := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h4, Real.log_pow]
      have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      push_cast
      linarith
    have hmul_le : (S₂.card : ℝ) * Real.log (x : ℝ) ≤ 4 * (x : ℝ) := by
      have h2x : ((2 * x : ℕ) : ℝ) = 2 * (x : ℝ) := by push_cast; ring
      rw [h2x] at hlog_ineq
      calc (S₂.card : ℝ) * Real.log (x : ℝ)
          ≤ (2 * (x : ℝ)) * Real.log (4 : ℝ) := hlog_ineq
        _ ≤ (2 * (x : ℝ)) * 2 := mul_le_mul_of_nonneg_left hlog4 (by linarith)
        _ = 4 * (x : ℝ) := by ring
    rw [le_div_iff₀ hlogx_pos]
    linarith
  have hcast : (primeCount x : ℝ) = (S₁.card : ℝ) + (S₂.card : ℝ) := by
    rw [hcard]; push_cast; rfl
  rw [hcast]
  have hsum : 2 * (x : ℝ) / Real.log (x : ℝ) + 4 * (x : ℝ) / Real.log (x : ℝ) =
      6 * (x : ℝ) / Real.log (x : ℝ) := by ring
  linarith

/-- Unconditional Chebyshev prime-counting upper bound in existential form:
`∃ C_π > 0, ∀ H ≥ 2, π(H) ≤ C_π * H / log H`. -/
theorem primeCounting_upper_bound :
    ∃ C_π : ℝ, 0 < C_π ∧
      ∀ H : ℕ, 2 ≤ H → (primeCount H : ℝ) ≤ C_π * (H : ℝ) / Real.log (H : ℝ) :=
  ⟨6, by norm_num, primeCount_chebyshev_bound⟩

/-- Transferring a Chebyshev/PNT upper bound `π(x) ≤ C_π x / log x` from any segment length
`2 ≤ S ≤ A * M` (with `A ≥ 1`, `M ≥ 2`) to `π(S) ≤ max 2 (2 * C_π * A) * (M / log M)`. -/
theorem primeCount_sieve_bound {C_π A : ℝ} {S M : ℕ}
    (hC_π : 0 < C_π) (_hA : 1 ≤ A) (hM : 2 ≤ M) (hS2 : 2 ≤ S) (hSM : (S : ℝ) ≤ A * (M : ℝ))
    (hpi : ∀ x : ℕ, 2 ≤ x → (primeCount x : ℝ) ≤ C_π * (x : ℝ) / Real.log (x : ℝ)) :
    (primeCount S : ℝ) ≤ max 2 (2 * C_π * A) * ((M : ℝ) / Real.log (M : ℝ)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  have hsqrt_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
  rcases le_or_gt (S : ℝ) (Real.sqrt (M : ℝ)) with hle | hgt
  · have hlog_sqrt : Real.log (Real.sqrt (M : ℝ)) ≤ Real.sqrt (M : ℝ) := by
      have := Real.log_le_sub_one_of_pos hsqrt_pos
      linarith
    have hlogM_le : Real.log (M : ℝ) ≤ 2 * Real.sqrt (M : ℝ) := by
      have hsq : Real.log (Real.sqrt (M : ℝ)) = Real.log (M : ℝ) / 2 := Real.log_sqrt hM_pos.le
      linarith
    have hsqrt_le : Real.sqrt (M : ℝ) ≤ 2 * ((M : ℝ) / Real.log (M : ℝ)) := by
      rw [mul_div_assoc', le_div_iff₀ hlogM_pos]
      have hsq_eq : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) := Real.mul_self_sqrt hM_pos.le
      nlinarith
    have hpc_le : (primeCount S : ℝ) ≤ (S : ℝ) := by exact_mod_cast primeCount_le_self S
    calc (primeCount S : ℝ)
        ≤ (S : ℝ) := hpc_le
      _ ≤ Real.sqrt (M : ℝ) := hle
      _ ≤ 2 * ((M : ℝ) / Real.log (M : ℝ)) := hsqrt_le
      _ ≤ max 2 (2 * C_π * A) * ((M : ℝ) / Real.log (M : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hlogS_ge : Real.log (M : ℝ) / 2 ≤ Real.log (S : ℝ) := by
      have h1 : Real.log (Real.sqrt (M : ℝ)) ≤ Real.log (S : ℝ) :=
        Real.log_le_log hsqrt_pos hgt.le
      rwa [Real.log_sqrt hM_pos.le] at h1
    have hhalf_pos : 0 < Real.log (M : ℝ) / 2 := by positivity
    calc (primeCount S : ℝ)
        ≤ C_π * (S : ℝ) / Real.log (S : ℝ) := hpi S hS2
      _ ≤ C_π * (A * (M : ℝ)) / (Real.log (M : ℝ) / 2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hSM hC_π.le) hhalf_pos hlogS_ge
      _ = (2 * C_π * A) * ((M : ℝ) / Real.log (M : ℝ)) := by ring
      _ ≤ max 2 (2 * C_π * A) * ((M : ℝ) / Real.log (M : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Transferring a Chebyshev/PNT upper bound `π(x) ≤ C_π x / log x` from any Bach horizon
`H ≤ C_H * M^2` (with `C_H > 0`, `M ≥ 2`) to `π(H) ≤ max 1 (C_π * C_H) * (M^2 / log M)`. -/
theorem primeCount_horizon_bound {C_π C_H : ℝ} {H M : ℕ}
    (hC_π : 0 < C_π) (_hC_H : 0 < C_H) (hM : 2 ≤ M) (hHM : (H : ℝ) ≤ C_H * (M : ℝ) ^ 2)
    (hpi : ∀ x : ℕ, 2 ≤ x → (primeCount x : ℝ) ≤ C_π * (x : ℝ) / Real.log (x : ℝ)) :
    (primeCount H : ℝ) ≤ max 1 (C_π * C_H) * ((M : ℝ) ^ 2 / Real.log (M : ℝ)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  rcases le_or_gt H M with hle | hgt
  · have hlogM_le_M : Real.log (M : ℝ) ≤ (M : ℝ) := by
      have := Real.log_le_sub_one_of_pos hM_pos
      linarith
    have hM_le : (M : ℝ) ≤ (M : ℝ) ^ 2 / Real.log (M : ℝ) := by
      rw [le_div_iff₀ hlogM_pos]
      nlinarith
    have hpc_le : (primeCount H : ℝ) ≤ (H : ℝ) := by exact_mod_cast primeCount_le_self H
    have hHM_le : (H : ℝ) ≤ (M : ℝ) := by exact_mod_cast hle
    calc (primeCount H : ℝ)
        ≤ (H : ℝ) := hpc_le
      _ ≤ (M : ℝ) := hHM_le
      _ ≤ 1 * ((M : ℝ) ^ 2 / Real.log (M : ℝ)) := by simpa using hM_le
      _ ≤ max 1 (C_π * C_H) * ((M : ℝ) ^ 2 / Real.log (M : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hH2 : 2 ≤ H := by omega
    have hlog_le : Real.log (M : ℝ) ≤ Real.log (H : ℝ) :=
      Real.log_le_log hM_pos (by exact_mod_cast hgt.le)
    calc (primeCount H : ℝ)
        ≤ C_π * (H : ℝ) / Real.log (H : ℝ) := hpi H hH2
      _ ≤ C_π * (C_H * (M : ℝ) ^ 2) / Real.log (M : ℝ) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hHM hC_π.le) hlogM_pos hlog_le
      _ = (C_π * C_H) * ((M : ℝ) ^ 2 / Real.log (M : ℝ)) := by ring
      _ ≤ max 1 (C_π * C_H) * ((M : ℝ) ^ 2 / Real.log (M : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Segmented-sieve counter reload bound: for every `2 ≤ p ≤ S`,
`(⌊S / p⌋ + 1) * Real.log p ≤ 2 * S`. -/
theorem segmented_sieve_reload_bound {p S : ℕ} (hp : 2 ≤ p) (hpS : p ≤ S) :
    ((S / p + 1 : ℕ) : ℝ) * Real.log p ≤ 2 * (S : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hlog_nonneg : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  have hlog_le_p : Real.log (p : ℝ) ≤ (p : ℝ) := by
    have := Real.log_le_sub_one_of_pos hp_pos
    linarith
  have hdiv_le : ((S / p : ℕ) : ℝ) ≤ (S : ℝ) / (p : ℝ) := Nat.cast_div_le
  have hterm1 : ((S / p : ℕ) : ℝ) * Real.log (p : ℝ) ≤ (S : ℝ) := by
    calc ((S / p : ℕ) : ℝ) * Real.log (p : ℝ)
        ≤ ((S : ℝ) / (p : ℝ)) * (p : ℝ) :=
          mul_le_mul hdiv_le hlog_le_p hlog_nonneg (by positivity)
      _ = (S : ℝ) := div_mul_cancel₀ (S : ℝ) hp_pos.ne'
  have hterm2 : Real.log (p : ℝ) ≤ (S : ℝ) :=
    hlog_le_p.trans (by exact_mod_cast hpS)
  push_cast
  linarith

/-- Explicit computable upward-rounded horizon `H_tilde_explicit n = 2 * (bitLen n)^2`,
avoiding any real-arithmetic oracle while obeying `⌈2 (log n)^2⌉₊ ≤ H_tilde_explicit n ≤ 2 M^2`. -/
def H_tilde_explicit (n : ℕ) : ℕ := 2 * (bitLen n) ^ 2

/-- Lower bound: for all `n > 3`, `⌈2 * (Real.log n)^2⌉₊ ≤ H_tilde_explicit n`. -/
theorem H_tilde_explicit_lo :
    ∀ n : ℕ, 3 < n → Odd n → ¬ (3 ∣ n) → ⌈2 * (Real.log n) ^ 2⌉₊ ≤ H_tilde_explicit n := by
  intro n hn _ _
  apply Nat.ceil_le.mpr
  have hn2 : 2 ≤ n := by omega
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hlog_lt : Real.log (n : ℝ) < (bitLen n : ℝ) := log_lt_bitLen hn2
  have hsq : (Real.log (n : ℝ)) ^ 2 ≤ (bitLen n : ℝ) ^ 2 := by nlinarith
  unfold H_tilde_explicit
  push_cast
  linarith

/-- Upper bound: for every `n : ℕ`, `(H_tilde_explicit n : ℝ) ≤ 2 * (bitLen n : ℝ)^2`. -/
theorem H_tilde_explicit_hi :
    ∀ n : ℕ, (H_tilde_explicit n : ℝ) ≤ (2 : ℝ) * (bitLen n : ℝ) ^ 2 := by
  intro n
  unfold H_tilde_explicit
  push_cast
  exact le_rfl

end PrimeDirichletTM2.NumberTheory
