---
namespace: grh_ap
imports:
  - mtm_btn.md
---

# Classical Linear-Space Algorithm via Dirichlet GRH

This module analyzes the classical sequential Miller–Bach search algorithm for computing Dirichlet's least prime $p(N, k)$, assembling prior GRH bounds, segmented sieving, and linear-space MTM integer multiplication into an explicit $O(M)$-space deterministic MTM upper bound of $O_\kappa(N M^6 / (\log M)^\kappa) \le N^{1 + o(1)}$ bit operations under the Dirichlet GRH Oracle. Throughout this document, let $N \ge 2$ have binary bit-length $M := \lfloor \log_2 N \rfloor + 1$ and let $1 \le k < N$ be coprime to $N$<sup>[mtm](mtm_btn.md#mtm_btn::def::mtm)</sup>.

---

<a id="grh_ap::as::grh_oracle"></a>`as::grh_oracle` << [mtm_btn::def::mtm](mtm_btn.md#mtm_btn::def::mtm)

**Assumption (Dirichlet GRH Oracle and Imported Consequences).**
For every primitive Dirichlet character $\chi$, every nontrivial zero $\rho$ with $0 < \mathrm{Re}(\rho) < 1$ of the Dirichlet $L$-function $L(s, \chi)$ over $\mathbb{Q}$ satisfies $\mathrm{Re}(\rho) = 1/2$. In particular, every nontrivial zero $\rho$ of the Riemann zeta function $\zeta(s)$ with $0 < \mathrm{Re}(\rho) < 1$ satisfies $\mathrm{Re}(\rho) = 1/2$<sup>[GRH_Lean_2026](references.md#references::ref::GRH_Lean_2026)</sup>. The proofs in this module are relative to Dirichlet GRH together with its two classical explicit analytic consequences from the literature:

1. *(Imported conditional Linnik bound.)* Under Dirichlet GRH, for all coprime $1 \le k < N$ with $N \ge 2$, $p(N, k) < 2 (N \log N)^2$<sup>[Bach_Sorenson_1996](references.md#references::ref::Bach_Sorenson_1996)</sup>, and for all $N > 3$, $p(N, k) \le (\varphi(N) \log N)^2$<sup>[Lamzouri_Li_Soundararajan_2015](references.md#references::ref::Lamzouri_Li_Soundararajan_2015)</sup>.
2. *(Imported Miller–Bach witness bound.)* For every odd composite integer $n > 2$, the bases $a \in (\mathbb{Z} / n \mathbb{Z})^\times$ passing the strong probable prime test modulo $n$ lie in a proper subgroup of $(\mathbb{Z} / n \mathbb{Z})^\times$<sup>[Miller_1976](references.md#references::ref::Miller_1976)</sup>; under Dirichlet GRH, every proper subgroup of $(\mathbb{Z} / n \mathbb{Z})^\times$ omits a positive integer strictly below $2 (\log n)^2$<sup>[Bach_1990](references.md#references::ref::Bach_1990)</sup>.

---

<a id="grh_ap::lem::miller_bach_cert"></a>`lem::miller_bach_cert` << [mtm_btn::def::mtm](mtm_btn.md#mtm_btn::def::mtm), [mtm_btn::as::tape_mul](mtm_btn.md#mtm_btn::as::tape_mul), [as::grh_oracle](#grh_ap::as::grh_oracle)

**Lemma (Linear-Space Miller–Bach Certification via Segmented Sieving).**
Under [grh_oracle](#grh_ap::as::grh_oracle) and [tape_mul](mtm_btn.md#mtm_btn::as::tape_mul), given an odd integer $n > 3$ with $3 \nmid n$, binary bit-length $L := \lfloor \log_2 n \rfloor + 1 = O(M)$, and fixed $0 \le \kappa < 1/2$, there is a deterministic MTM<sup>[mtm](mtm_btn.md#mtm_btn::def::mtm)</sup> subroutine that decides whether $n$ is prime in worst-case bit time
$$O\biggl(\frac{M^3}{\log M} M_{\mathbb{Z}}(M)\biggr) = O_\kappa\biggl(\frac{M^4}{(\log M)^\kappa}\biggr)$$
and linear working space $O(M)$ bits.

**Proof.**

1. **Algorithm specification and explicit integer horizon.**
   Write $n - 1 = 2^\nu u$ with $\nu \ge 1$ and $u$ odd by stripping trailing zero bits of $n - 1$ in $O(L) = O(M)$ bit time and $O(M)$ space. First perform the strong probable prime test at base $q = 2$: compute $2^u \bmod n$ and its successive squarings $2^{2^j u} \bmod n$ for $0 \le j < \nu$; reject immediately if $2^u \not\equiv 1 \pmod n$ and $2^{2^j u} \not\equiv -1 \pmod n$ for every $0 \le j < \nu$.

   Read the binary bit-length $L := \lfloor \log_2 n \rfloor + 1$ in $O(L) = O(M)$ bit time. Because $n < 2^L$ implies $\log n < L \log 2 < L$, the explicit integer choice $\widetilde{H} := 2 L^2$ satisfies

   $$\lceil 2 (\log n)^2 \rceil \le \widetilde{H} = 2 L^2 = O(M^2)$$

   and is computed in $O(L + (\log M)^2) = O(M)$ bit time and $O(\log M)$ space. Any integer cutoff $\widetilde{H} \in [\lceil 2 (\log n)^2 \rceil, 2 L^2]$ computable in $O(M)$ time and space yields the same asymptotic bounds. Setting $H := \min(n - 1, \widetilde{H})$ and $S := \max(2, \lfloor \sqrt{H} \rfloor) = O(M)$ yields

   <a id="grh_ap::ineq::horizon_bounds"></a>`ineq::horizon_bounds`
   $$\min\bigl(n - 1, \lceil 2 (\log n)^2 \rceil\bigr) \le H \le n - 1, \qquad H = O(M^2).$$

2. **Correctness under Dirichlet GRH.**
   If $n$ is prime, every prime $q \le H \le n - 1$ satisfies $q \nmid n$ and passes the strong probable prime test modulo $n$ by Fermat's little theorem and the fact that $x^2 \equiv 1 \pmod n$ has only roots $\pm 1$, so the subroutine accepts.

   Conversely, suppose $n > 3$ is odd and composite. By part 2 of [grh_oracle](#grh_ap::as::grh_oracle), the bases in $(\mathbb{Z} / n \mathbb{Z})^\times$ passing the strong probable prime test lie in a proper subgroup $G \subsetneq (\mathbb{Z} / n \mathbb{Z})^\times$, which omits a positive integer below $2 (\log n)^2$.

   Let $q$ be the least positive integer not represented in $G$. Since $G$ is multiplicatively closed and $1 \in G$, minimality forces $q$ to be prime.

   Moreover, the least prime factor $p \mid n$ is not represented in $G \subseteq (\mathbb{Z} / n \mathbb{Z})^\times$, so $q \le p \le \sqrt{n} < n - 1$, and $q < 2 (\log n)^2$; hence [horizon_bounds](#grh_ap::ineq::horizon_bounds) gives $q \le H$. Either $q \mid n$ or $q \in (\mathbb{Z} / n \mathbb{Z})^\times \setminus G$, so testing divisibility and strong probable primality for every prime $q \le H$ detects compositeness and rejects.

3. **Linear-space segmented sieve and bit-time analysis.**
   To generate all primes $q \le H$ in $O(M)$ space, allocate a bit array of length $S + 1 = O(M)$ indexed by $0, \dots, S$, mark $0$ and $1$ as composite, and sieve all base primes $p \le S$ by scanning $m = p^2, p^2 + p, \dots \le S$ with a linear-scan binary decrement counter for each of the $\pi(\sqrt{S}) = O(\sqrt{S} / \log S)$ primes $p \le \lfloor \sqrt{S} \rfloor$, taking $O(S^{3/2} / \log S) = O(M^{3/2})$ bit operations and storing all $\pi(S) = O(\sqrt{H} / \log H)$ base primes implicitly in $O(M)$ bits.

   Next partition $[2, H]$ into $\lceil (H - 1) / S \rceil = O(\sqrt{H}) = O(M)$ segments $[L', R']$ of length at most $S$, reusing a single bit array of length $S = O(M)$. Before marking each segment $[L', R']$, explicitly clear its active $R' - L' + 1 \le S$ cells to $0$ in $O(S)$ bit operations so no composite mark from an earlier segment persists.

   Scanning the base array takes $O(S)$ steps. For each base prime $p \le S$, compute $m_0 := \max(p^2, \lceil L' / p \rceil p)$ on $O(\log H)$-bit operands in $O((\log H)^2) = O(\sqrt{H})$ bit time; if $m_0 > R'$, skip $p$. Otherwise mark $m = m_0, m_0 + p, \dots \le R'$ in one left-to-right pass starting at $L'$ via a binary decrement counter initialized to $m_0 - L'$ with a moving MSB marker for zero detection, marking at zero, reloading $p$, and decrementing on every advance including the step leaving a marked cell.

   Across $S$ steps, decrementing uses amortized $O(1)$ MTM transitions per cell, and reloading $p$ into the counter happens at most $\lfloor S / p \rfloor + 1$ times at cost $O(\log p)$ each, totaling

   $$O\bigl((\log H)^2\bigr) + O(S) + O\bigl((S / p + 1) \log p\bigr) = O(S) = O(\sqrt{H}).$$

   By the prime number theorem<sup>[Montgomery_Vaughan_2007](references.md#references::ref::Montgomery_Vaughan_2007)</sup>, $\pi(S) = O(\sqrt{H} / \log H)$ and $\pi(H) = O(M^2 / \log M)$, so total prime-generation cost across all $O(\sqrt{H})$ segments is

   $$O(\sqrt{H}) \cdot \pi(S) \cdot O(\sqrt{H}) = O\biggl(\frac{H^{3/2}}{\log H}\biggr) = O\biggl(\frac{M^3}{\log M}\biggr)$$

   bit operations in $O(M)$ working space.

   For each unmarked prime $q \le H$ (skipping the strong probable prime test at $q = 2$ already performed by the early filter), testing $q \mid n$ costs $O(M_{\mathbb{Z}}(L)) = O(M_{\mathbb{Z}}(M))$ bit operations by the scaling bound in [tape_mul](mtm_btn.md#mtm_btn::as::tape_mul). Each strong probable prime test performs one modular exponentiation $q^u \bmod n$ plus at most $\nu - 1 < L = O(M)$ successive squarings modulo $n$ in $O(M \cdot M_{\mathbb{Z}}(M))$ bit operations and $O(M)$ space.

   Since $M_{\mathbb{Z}}(M) = \Omega(M)$, summing over all $\pi(H) = O(M^2 / \log M)$ prime bases and applying [tape_mul](mtm_btn.md#mtm_btn::as::tape_mul) bounds the single-candidate work in $O(M)$ bits of space by

   $$O\biggl(\frac{M^3}{\log M} + \frac{M^2}{\log M} \cdot M \cdot M_{\mathbb{Z}}(M)\biggr) = O\biggl(\frac{M^3}{\log M} M_{\mathbb{Z}}(M)\biggr) = O_\kappa\biggl(\frac{M^4}{(\log M)^\kappa}\biggr)$$

   bit operations. $\blacksquare$

---

<a id="grh_ap::thm::grh_least_prime"></a>`thm::grh_least_prime` << [mtm_btn::def::mtm](mtm_btn.md#mtm_btn::def::mtm), [mtm_btn::as::tape_mul](mtm_btn.md#mtm_btn::as::tape_mul), [as::grh_oracle](#grh_ap::as::grh_oracle)

**Theorem (Deterministic GRH Least-Prime Algorithm in Linear Space).**
Under [grh_oracle](#grh_ap::as::grh_oracle) and [tape_mul](mtm_btn.md#mtm_btn::as::tape_mul), given coprime integers $1 \le k < N$ with $N \ge 2$, bit-length $M = \lfloor \log_2 N \rfloor + 1$, and any fixed $0 \le \kappa < 1/2$, a deterministic MTM<sup>[mtm](mtm_btn.md#mtm_btn::def::mtm)</sup> computes $p(N, k)$ with worst-case cost
$$\text{time } O\left(\frac{N M^5}{\log M} M_{\mathbb{Z}}(M)\right) = O_\kappa\left(\frac{N M^6}{(\log M)^\kappa}\right) \text{ bit operations}, \qquad \text{space } O(M) \text{ bits.}$$
In particular, its worst-case bit time is at most $N^{1 + o(1)}$.

**Proof.**

1. **Sequential scanning algorithm and correctness.**
   Initialize $n \gets k$ and scan $n = k + t N$ for $t = 0, 1, 2, \dots$ in strictly increasing order by repeatedly adding $N$ in $O(M)$ bit time and space.

   For each candidate $n$, return $n$ immediately if $n \in \{2, 3\}$, and skip $n$ if $n = 1$, $2 \mid n$, or $3 \mid n$ (checking $n \bmod 3$ by a linear scan in $O(M)$ time and $O(1)$ space).

   Otherwise invoke [miller_bach_cert](#grh_ap::lem::miller_bach_cert) on $n$ and return $n$ upon acceptance. Because candidates are tested in strictly increasing order and [miller_bach_cert](#grh_ap::lem::miller_bach_cert) is exact on odd $n > 3$ with $3 \nmid n$, the algorithm halts at the first prime $n = p(N, k)$ in the progression.

2. **Horizon, bit-time, and working-space bounds.**
   By part 1 of [grh_oracle](#grh_ap::as::grh_oracle), we have $p(N, k) < 2 (N \log N)^2$ for all $N \ge 2$ (tightened to $p(N, k) \le (\varphi(N) \log N)^2$ for $N > 3$). Hence the stopping index $t^* := (p(N, k) - k) / N$ and the bit-length of every tested candidate $n \le p(N, k)$ satisfy

   $$t^* \le \frac{p(N, k)}{N} = O(N M^2), \qquad \lfloor \log_2 n \rfloor + 1 \le \lfloor \log_2 p(N, k) \rfloor + 1 = O(M).$$

   Each of the $t^* + 1 = O(N M^2)$ candidates costs $O(M)$ bit operations for the addition and $\{2, 3\}$-filter plus at most $O(M^3 M_{\mathbb{Z}}(M) / \log M) = O_\kappa(M^4 / (\log M)^\kappa)$ bit operations by [miller_bach_cert](#grh_ap::lem::miller_bach_cert), reusing the same $O(M)$ bits of working space across all iterations. Multiplying $O(N M^2)$ candidates by the per-candidate bound yields a total bit-time bound of

   $$O(N M^2) \cdot O\left(\frac{M^3}{\log M} M_{\mathbb{Z}}(M)\right) = O\left(\frac{N M^5}{\log M} M_{\mathbb{Z}}(M)\right) = O_\kappa\left(\frac{N M^6}{(\log M)^\kappa}\right),$$

   which is at most $N^{1 + o(1)}$ for fixed $0 \le \kappa < 1/2$, in linear working space $O(M)$ bits. $\blacksquare$
