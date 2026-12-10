---
namespace: least_prime_ap
imports:
  - mtm_btn.md
  - fft_mul_gadget.md
  - quadrature_engine.md
---

# Subexponential Algorithm for Dirichlet's Least Prime

This module proves the deterministic $2^{O(M / \sqrt{\log M})} = N^{o(1)}$ least-prime algorithm in $\mathrm{poly}(M)$ working space using the Linear-Precision BTN Contraction Oracle alone (without Dirichlet GRH). It introduces the monotone $8$-term prime-power filter $F_{30}(T; N, k)$, evaluates its constituent weighted progression sums $\Pi_j(T; N, k)$ via linear-edge BTNs and CRT block-grouped matrix chains, bounds the surviving composite prime powers $p^\nu$ ($\nu \ge 7$) below Xylouris's Linnik horizon via Chinese Remainder Theorem root counting, and combines exponential doubling, binary search, and AKS primality testing.

---

<a id="least_prime_ap::def::F30_filter"></a>`def::F30_filter` << [mtm_btn::def::mtm](mtm_btn.md#mtm_btn::def::mtm)

**Definition (Weighted Progression Sums and the $F_{30}$ Filter).**
For coprime integers $1 \le k < N$ with $N \ge 2$, an integer search threshold $T \ge 1$, and an integer $j \ge 1$, define the weighted prime-power progression sum and the $8$-term filter (summed over the positive divisors $j \mid 30$)
$$\Pi_j(T; N, k) := \sum_{\substack{2 \le n \le \lfloor T^{1 / j} \rfloor \\ n^j \equiv k \pmod N}} \frac{\Lambda(n)}{\log n}, \qquad F_{30}(T; N, k) := \sum_{j \mid 30} \frac{\mu(j)}{j} \Pi_j(T; N, k).$$

---

<a id="least_prime_ap::lem::F30_monotone"></a>`lem::F30_monotone` << [def::F30_filter](#least_prime_ap::def::F30_filter)

**Lemma (Monotonicity and Prime-Power Weights of $F_{30}$).**
For all coprime integers $1 \le k < N$ with $N \ge 2$ and every integer $T \ge 1$, the filter $F_{30}$<sup>[F30_filter](#least_prime_ap::def::F30_filter)</sup> satisfies
$$F_{30}(T; N, k) = \sum_{\substack{p^\nu \le T \\ p^\nu \equiv k \pmod N}} c_\nu, \qquad c_\nu := \frac{1}{\nu} \mathbf{1}_{\gcd(\nu, 30) = 1} \ge 0,$$
where the sum ranges over all primes $p$ and exponents $\nu \in \mathbb{Z}_{\ge 1}$. In particular, $c_1 = 1$, $c_\nu = 0$ for $2 \le \nu \le 6$, $F_{30}(T; N, k)$ is non-decreasing in $T$, and every strict jump of $T \mapsto F_{30}(T; N, k)$ occurs at a prime $p \equiv k \pmod N$ (with jump $+1$) or at a prime power $p^\nu \equiv k \pmod N$ with $\nu \ge 7$ and $\gcd(\nu, 30) = 1$.

**Proof.**
By definition of the von Mangoldt function, $\Lambda(n) / \log n$ is nonzero if and only if $n = p^m$ for a prime $p$ and integer $m \ge 1$, in which case $\Lambda(p^m) / \log(p^m) = 1 / m$. Such a prime power contributes to $\Pi_j(T; N, k)$ precisely when $p^{m j} \le T$ and $p^{m j} \equiv k \pmod N$.

Writing $\nu := m j$, each prime power $p^\nu \le T$ with $p^\nu \equiv k \pmod N$ receives contributions from all divisors $j \mid \gcd(\nu, 30)$, with $m = \nu / j$, so its net coefficient in $F_{30}(T; N, k)$ is

$$c_\nu = \sum_{j \mid \gcd(\nu, 30)} \frac{\mu(j)}{j} \cdot \frac{1}{\nu / j} = \frac{1}{\nu} \sum_{j \mid \gcd(\nu, 30)} \mu(j) = \frac{1}{\nu} \mathbf{1}_{\gcd(\nu, 30) = 1}.$$

Because $30 = 2 \cdot 3 \cdot 5$, every $\nu \in \{2, 3, 4, 5, 6\}$ shares a prime factor with $30$ and hence has $c_\nu = 0$, whereas $c_1 = 1$ and $c_\nu \ge 0$ for all $\nu \ge 1$. Non-negativity of $c_\nu$ implies $F_{30}(T; N, k)$ is non-decreasing in $T$ and jumps strictly only at primes or prime powers $p^\nu \equiv k \pmod N$ with $\nu \ge 7$ and $\gcd(\nu, 30) = 1$. $\blacksquare$

---

<a id="least_prime_ap::lem::eval_Pi_j"></a>`lem::eval_Pi_j` << [mtm_btn::def::mtm](mtm_btn.md#mtm_btn::def::mtm), [mtm_btn::as::btn_oracle](mtm_btn.md#mtm_btn::as::btn_oracle), [def::F30_filter](#least_prime_ap::def::F30_filter)

**Lemma (Subexponential Evaluation of $\Pi_j(T; N, k)$).**
Let $1 \le k < N$ be coprime with $N \ge 2$, let $T \ge 1$ be an integer, let $j \mid 30$, and set $M_T := \max(M, \lfloor \log_2 T \rfloor + 1)$. Under [btn_oracle](mtm_btn.md#mtm_btn::as::btn_oracle), a deterministic MTM<sup>[mtm](mtm_btn.md#mtm_btn::def::mtm)</sup> computes the exact rational value $\Pi_j(T; N, k)$<sup>[F30_filter](#least_prime_ap::def::F30_filter)</sup> in bit time $2^{O(M_T / \sqrt{\log M_T})}$ and working space $\mathrm{poly}(M_T)$ bits.

**Proof.**

1. **Base cases, bit-width padding, and von Mangoldt decomposition.**
   If $T < 2^j$, the sum defining $\Pi_j(T; N, k)$ is empty, so return $0$. Let $M_0 \ge 16$ be a sufficiently large absolute constant such that, at size parameter $s = M'$ below, the degree hypothesis $\Delta(G) \le \lceil (M')^{9/10} \rceil$ of [btn_oracle](mtm_btn.md#mtm_btn::as::btn_oracle), the threshold $s_0(1)$ of [matrix_chain](quadrature_engine.md#quadrature_engine::lem::matrix_chain), and the final $1 / (4 L_{M'})$ rounding-error bounds hold for all $M' \ge M_0$. If $M_T < M_0$, evaluate $\Pi_j(T; N, k)$ directly in $O(1)$ bit time.

   Assume now $M_T \ge M_0$. Compute $U := \lfloor T^{1 / j} \rfloor$ by binary search over $[1, T]$ in $\mathrm{poly}(M_T)$ bit time, and set the padded wire bit-width

   $$M' := \max\bigl(\lfloor \log_2 U \rfloor + 1, M, M_0\bigr) + 1 \le M_T + 1 = O(M_T),$$

   so every integer in $[0, \max(U, N)]$ is representable in $M'$ bits in $[0, 2^{M'} - 1]$ and $M' > M_0$. Test $n \in \{2, 3\}$ against $n \le U$ and $n^j \equiv k \pmod N$ to obtain their exact contribution $S_0^{(j)} \in \{0, 1, 2\}$; if $U < 4$, return $S_0^{(j)}$.

   For $4 \le n \le U$, apply the von Mangoldt identity $\Lambda(n) = \sum_{d m = n} \mu(d) \log m$<sup>[Montgomery_Vaughan_2007](references.md#references::ref::Montgomery_Vaughan_2007)</sup>. Separating $d = 1$ (contributing $1$) from $d \ge 2$ and noting that $m = 1$ vanishes because $\log 1 = 0$ yields

   <a id="least_prime_ap::eq::Pi_j_decomp"></a>`eq::Pi_j_decomp`
   $$\Pi_j(T; N, k) = S_0^{(j)} + S_1^{(j)} + \Sigma^{(j)}, \qquad S_1^{(j)} := \#\bigl\{4 \le n \le U : n^j \equiv k \pmod N\bigr\},$$

   together with the weighted double sum

   $$\Sigma^{(j)} := \sum_{\substack{4 \le n \le U, \; n^j \equiv k \pmod N \\ d m = n, \; d, m \ge 2}} \mu(d) \frac{\log m}{\log n}.$$

2. **Exact computation of $S_1^{(j)}$.**
   If $j = 1$, a single integer division computes $S_1^{(1)}$ in $O(M_{\mathbb{Z}}(M_T)) = \mathrm{poly}(M_T)$ bit time (using $M_{\mathbb{Z}}$ from [mtm](mtm_btn.md#mtm_btn::def::mtm)). For $j \ge 2$ with $j \mid 30$, build an unweighted indicator BTN over $M'$-bit wires enforcing $4 \le n \le U$ via part 3 of [basic_gadgets](mtm_btn.md#mtm_btn::lem::basic_gadgets) and $n^j \equiv k \pmod N$ via part 2 of [power_gadget](fft_mul_gadget.md#fft_mul_gadget::lem::power_gadget).

   Since $j \le 30 = O(1)$, this BTN has $O(M') = O(M_T)$ edges and maximum degree $O(\sqrt{M' \log M'}) \le \lceil (M')^{9/10} \rceil$. Because $0 \le S_1^{(j)} \le U < 2^{M'} < 2^{2 M'}$, contracting over $\mathbb{Z} / 2^{2 M'} \mathbb{Z}$ via [btn_oracle](mtm_btn.md#mtm_btn::as::btn_oracle) (which obeys $2 M' = 2 s$) returns $S_1^{(j)}$ without wrap-around in bit time $2^{O(M_T / \sqrt{\log M_T})}$ and $\mathrm{poly}(M_T)$ space.

3. **Indicator BTN and quadrature expansion of $\Sigma^{(j)}$.**
   Substituting part 2 of [bezout_witness](mtm_btn.md#mtm_btn::lem::bezout_witness) expresses $\Sigma^{(j)}$ as the sum of $W(d, h, m, n)$<sup>[quad_weight](quadrature_engine.md#quadrature_engine::def::quad_weight)</sup> over all tuples $(n, d, m, h, u, v)$ obeying $4 \le n \le U$, $n^j \equiv k \pmod N$, $d m = n$ with $d, m \ge 2$, $1 \le h < d$, and the bounded Bézout conditions $1 \le u < d$, $0 \le v < h$, $u h = v d + 1$.

   Build the base indicator BTN over $M'$-bit wires using part 2 of [power_gadget](fft_mul_gadget.md#fft_mul_gadget::lem::power_gadget), three copies of [fft_mul](fft_mul_gadget.md#fft_mul_gadget::prop::fft_mul), and [basic_gadgets](mtm_btn.md#mtm_btn::lem::basic_gadgets): clamp the upper $M'$ bits of $d m = n$ to $0$, enforce the strict comparison $h < d$ explicitly via part 3 of [basic_gadgets](mtm_btn.md#mtm_btn::lem::basic_gadgets) (while $0 \le v < h$ enforces $h \ge 1$), and enforce $u h = v d + 1$ by coupling two $M'$-bit products through a $2 M'$-bit $+1$ shift, which cannot overflow since $v d + 1 \le (2^{M'} - 2)(2^{M'} - 1) + 1 < 2^{2 M'}$.

   Because $j \le 30$, this base BTN has $O(M')$ edges and degree $O(\sqrt{M' \log M'})$. Because every internal gadget has unit multiplicity, projection of the BTN support $\mathcal{D}$ onto the witness wires $(n, d, m, h, u, v)$ is a bijection with the admissible tuple set; each triple $(d, m, h) \in [0, 2^{M'} - 1]^3$ uniquely determines $n = d m$ and, by part 1 of [bezout_witness](mtm_btn.md#mtm_btn::lem::bezout_witness), determines at most one Bézout pair $(u, v)$ (none when $\gcd(d, h) > 1$), so $|\mathcal{D}| \le 2^{3 M'}$.

   Partition $\mathcal{D}$ over the $O((M')^3)$ dyadic boxes $\ell = (\ell_d, \ell_m, \ell_n)$<sup>[quad_weight](quadrature_engine.md#quadrature_engine::def::quad_weight)</sup> by clamping bits $\ell_d, \ell_m, \ell_n$ to $1$ and all higher bits to $0$ on $d, m, n$, respectively, while retaining $1 \le h < d$.

   Here $n \ge 4$ ensures $\ell_n \ge 2$ and $d, m \ge 2$ ensure $\ell_d, \ell_m \ge 1$. Applying [quad_decomp](quadrature_engine.md#quadrature_engine::lem::quad_decomp) with $r = 1$ and $P_1 = 20 M'$ to each box yields $O((M')^{13})$ outer sub-calls indexed by pairs $(\ell, \sigma)$ with $\sigma \in \mathcal{Q}(\ell)$ and outer scalar $\lambda_{\ell, \sigma}$ (written $\lambda_\sigma$ on a fixed box $\ell$) satisfying $|\lambda_{\ell, \sigma}| = O(M')$.

4. **Linear-precision CRT matrix chain, error budget, and exact rounding.**
   With $P_0$ and $P_{\mathrm{rec}}$ defined by [matrix_chain](quadrature_engine.md#quadrature_engine::lem::matrix_chain) at $K = 4 M'$, part 3 of [quad_decomp](quadrature_engine.md#quadrature_engine::lem::quad_decomp) at $P_2 = P_0 + 3 = \mathrm{poly}(M')$ supplies the required $2^{-P_0 - 3}$ approximability, while part 2 of [quad_decomp](quadrature_engine.md#quadrature_engine::lem::quad_decomp) bounds the partial product by $\exp(42 P_1) = \exp(840 M') < 2^{1212 M'}$ (using $840 \log_2 e < 1212$).

   Thus each sub-call satisfies [matrix_chain](quadrature_engine.md#quadrature_engine::lem::matrix_chain) at bit-width $M'$ and size parameter $s = M'$ with fixed integer constants $C_1 = 3$, $C_2 = 1212$, $C_3 = 20$, $K = 4 M'$, $P_1 = 20 M'$, and $P_{\mathrm{rec}} = O((M')^2)$.

   Evaluate each sub-call via the linear-precision CRT block-grouped reduction of [matrix_chain](quadrature_engine.md#quadrature_engine::lem::matrix_chain) (invoking [btn_oracle](mtm_btn.md#mtm_btn::as::btn_oracle) at precision $P_{\mathrm{lin}} = O(M')$) in bit time $2^{O(M' / \sqrt{\log M'})}$ and $\mathrm{poly}(M')$ working space, returning a dyadic approximation $\widehat{S}_{\ell, \sigma} \in 2^{-K P_0} (\mathbb{Z} + i \mathbb{Z})$.

   Evaluate $\lambda_{\ell, \sigma}$ via part 3 of [quad_decomp](quadrature_engine.md#quadrature_engine::lem::quad_decomp) to additive error $2^{-P_0 - 3}$ and round its real and imaginary parts onto $2^{-P_0 - 2} \mathbb{Z}$ to obtain $\widehat{\lambda}_{\ell, \sigma} \in 2^{-P_0 - 2} (\mathbb{Z} + i \mathbb{Z})$ with $|\widehat{\lambda}_{\ell, \sigma} - \lambda_{\ell, \sigma}| \le 2^{-P_0}$.

   Take the exact real part $\mathrm{Re}(\widehat{\lambda}_{\ell, \sigma} \widehat{S}_{\ell, \sigma})$ of each dyadic product (since projection onto $\mathbb{R}$ does not increase error and [rounding](quadrature_engine.md#quadrature_engine::lem::rounding) uses only the real part) and sum over their common denominator $2^{(K + 1) P_0 + 2}$ in a single $O((M')^2)$-bit signed integer accumulator. This avoids rounding drift across sub-calls and keeps each sub-call's scalar-approximation error below

   $$2^{-P_0} \cdot 2^{(C_1 + C_2) M' + 1} < 2^{-20 M'}.$$

   The exact integer $S_0^{(j)} + S_1^{(j)}$ is kept exact and added (scaled by $L_{M'}$) to the scaled quadrature accumulator immediately before rounding. Summing over all $O((M')^{13})$ sub-calls and using $L_{M'} \le 2^{2 M'}$ from part 1 of [rounding](quadrature_engine.md#quadrature_engine::lem::rounding) with $M' > M_0$, both the quadrature truncation error from part 1 of [quad_decomp](quadrature_engine.md#quadrature_engine::lem::quad_decomp) and the combined matrix-chain and scaling error from [matrix_chain](quadrature_engine.md#quadrature_engine::lem::matrix_chain) satisfy

   $$O\bigl(2^{3 M'} \cdot 2^{-20 M'}\bigr) < \frac{1}{8 L_{M'}}, \qquad O\bigl((M')^{14} \cdot 2^{-20 M'}\bigr) < \frac{1}{8 L_{M'}}.$$

   Hence the total approximation error for [Pi_j_decomp](#least_prime_ap::eq::Pi_j_decomp) is strictly below $1 / (4 L_{M'})$. Every prime power $n = p^\nu \le U < 2^{M'}$ satisfies $1 \le \nu < M'$ and thus $\nu \mid L_{M'}$, so $L_{M'} \Pi_j(T; N, k) \in \mathbb{Z}$. Since $M' \le M_T + 1$ and $x \mapsto x / \sqrt{\log x}$ is increasing for $x \ge 16$, part 2 of [rounding](quadrature_engine.md#quadrature_engine::lem::rounding) recovers $\Pi_j(T; N, k)$ exactly in total bit time

   $$O\bigl((M')^{13}\bigr) \cdot 2^{O(M' / \sqrt{\log M'})} = 2^{O(M_T / \sqrt{\log M_T})},$$

   reusing $\mathrm{poly}(M_T)$ bits of working space across all outer sub-calls. $\blacksquare$

---

<a id="least_prime_ap::lem::ap_skip"></a>`lem::ap_skip` << [mtm_btn::def::mtm](mtm_btn.md#mtm_btn::def::mtm)

**Lemma (Unconditional Count of High Prime Powers in a Progression).**
For any fixed constant $A \ge 1$, let $1 \le k < N$ be coprime with $N \ge 16$, and let $T$ be an integer with $1 \le T \le A N^5$. Then the number of proper prime powers $p^\nu \le T$ satisfying $p^\nu \equiv k \pmod N$ and $\nu \ge 7$ is $2^{O_A(M \log\log M / \log M)}$, where the implied constant depends only on $A$.

**Proof.**
Every prime power $p^\nu \le T \le A N^5$ has exponent $\nu \le \lfloor \log_2 T \rfloor = O_A(M)$. Split the range $7 \le \nu \le \lfloor \log_2 T \rfloor$ at the threshold $\nu_0 := \lceil (\log M)^2 \rceil$.

1. **Moderate exponents $7 \le \nu \le \nu_0$.**
   Because $\gcd(k, N) = 1$, solutions $x \in (\mathbb{Z} / N \mathbb{Z})^\times$ to $x^\nu \equiv k \pmod N$ decompose by the Chinese Remainder Theorem across exact prime-power divisors $q^f \parallel N$ ($q$ prime, $f \ge 1$, meaning $q^f \mid N$ and $q^{f + 1} \nmid N$). For every odd prime $q$, the group $(\mathbb{Z} / q^f \mathbb{Z})^\times$ is cyclic, so $x^\nu \equiv k \pmod{q^f}$ has at most $\gcd(\nu, \varphi(q^f)) \le \nu$ solutions.

   For $q = 2$, the group $(\mathbb{Z} / 2^f \mathbb{Z})^\times$ has order $1$ for $f = 1$ (giving $1$ solution) and order $2$ for $f = 2$ (giving at most $2$ solutions). For $f \ge 3$, it is isomorphic to $(\mathbb{Z} / 2 \mathbb{Z}) \times (\mathbb{Z} / 2^{f - 2} \mathbb{Z})$, giving at most $2 \gcd(\nu, 2^{f - 2})$ solutions.

   In all three cases there are at most $2 \nu$ solutions; multiplying over all $\omega(N)$ distinct prime divisors of $N$ gives at most $2 \nu^{\omega(N)}$ residue classes modulo $N$.

   Because $T \le A N^5$, $A \ge 1$, and $\nu \ge 7$, every base prime $p$ satisfies

   $$p \le T^{1 / \nu} \le A^{1 / 7} N^{5 / 7} \le A N,$$

   so at most $\lceil A \rceil$ primes $p$ fall into each residue class modulo $N$. Applying the classical bound $\omega(N) = O(M / \log M)$<sup>[Montgomery_Vaughan_2007](references.md#references::ref::Montgomery_Vaughan_2007)</sup> and summing over $7 \le \nu \le \nu_0$ bounds the number of such prime powers by

   $$\sum_{\nu = 7}^{\nu_0} 2 \lceil A \rceil \nu^{\omega(N)} \le 2 \lceil A \rceil \nu_0 \cdot \nu_0^{O(M / \log M)} = 2^{O_A(M \log\log M / \log M)}.$$

2. **Large exponents $\nu_0 < \nu \le \lfloor \log_2 T \rfloor$.**
   For every $\nu > \nu_0 = \lceil (\log M)^2 \rceil$, each base prime obeys

   $$p \le T^{1 / \nu} \le \bigl(A N^5\bigr)^{1 / (\log M)^2} = 2^{O_A(M / (\log M)^2)}.$$

   Summing over all $O_A(M)$ exponents in this range yields at most $O_A(M) \cdot 2^{O_A(M / (\log M)^2)}$ prime powers, which is absorbed into $2^{O_A(M \log\log M / \log M)}$ since $1 / (\log M)^2 = o(\log\log M / \log M)$. Combining both ranges establishes the lemma. $\blacksquare$

---

<a id="least_prime_ap::thm::btn_least_prime"></a>`thm::btn_least_prime` << [mtm_btn::def::mtm](mtm_btn.md#mtm_btn::def::mtm), [mtm_btn::as::btn_oracle](mtm_btn.md#mtm_btn::as::btn_oracle)

**Theorem (Subexponential Least-Prime Search via BTN Contraction).**
Under [btn_oracle](mtm_btn.md#mtm_btn::as::btn_oracle) (without invoking Dirichlet GRH), given coprime integers $1 \le k < N$ with $N \ge 2$ and bit-length $M = \lfloor \log_2 N \rfloor + 1$, a deterministic MTM<sup>[mtm](mtm_btn.md#mtm_btn::def::mtm)</sup> computes $p(N, k)$ with worst-case cost
$$\text{time } 2^{O(M / \sqrt{\log M})} = N^{o(1)} \text{ bit operations}, \qquad \text{space } \mathrm{poly}(M) \text{ bits.}$$

**Proof.**

1. **Algorithm and loop-invariant correctness.**
   By Xylouris's unconditional Linnik theorem<sup>[Xylouris_2018](references.md#references::ref::Xylouris_2018)</sup>, there exists an absolute constant $C_0 \ge 1$ such that $p(N, k) \le C_0 N^5$. If $N < 16$, scan $k + t N$ sequentially for $t = 0, 1, \dots$ and return the least prime in $O(1)$ bit time.

   Assume now $N \ge 16$. Initialize $T_0 \gets \max(2, k)$ and $F_0 \gets 0$, and repeat the following outer iteration:

   - *Exponential doubling.* Starting at $T \gets T_0$, while $F_{30}(T; N, k) \le F_0$, update $T \gets 2 T$, where each evaluation of $F_{30}$ computes the $8$ exact rational values $\Pi_j(T; N, k)$ ($j \mid 30$) via [eval_Pi_j](#least_prime_ap::lem::eval_Pi_j) and combines and compares them in exact rational arithmetic in $\mathrm{poly}(M)$ bit time.
   - *Binary search.* Binary search on $[T_0, T]$ for the least integer $m^*$ satisfying $F_{30}(m^*; N, k) > F_0$.
   - *Primality check and skip.* Test whether $m^*$ is prime via the deterministic AKS test<sup>[AKS_2004](references.md#references::ref::AKS_2004)</sup>. If $m^*$ is prime, return $m^*$; otherwise update $T_0 \gets m^* + 1$ and $F_0 \gets F_{30}(m^*; N, k)$ and continue.

   We verify by induction on the outer iteration that at the start of every iteration the following invariant holds: $T_0 \le p(N, k)$, $F_0 = F_{30}(T_0 - 1; N, k)$, and no prime strictly below $T_0$ is congruent to $k \pmod N$. Initially $T_0 = \max(2, k) \le p(N, k)$ and $F_0 = 0 = F_{30}(T_0 - 1; N, k)$ because every prime power $p^\nu \equiv k \pmod N$ satisfies $p^\nu \ge \max(2, k)$.

   Assume the invariant holds at the start of an iteration. By [F30_monotone](#least_prime_ap::lem::F30_monotone), $F_{30}(T; N, k)$ is non-decreasing in $T$ and increases by $c_1 = 1$ at $T = p(N, k)$, so $F_{30}(p(N, k); N, k) \ge F_0 + 1 > F_0$. Consequently, the doubling loop terminates at a threshold $T$ obeying

   <a id="least_prime_ap::ineq::doubling_ceiling"></a>`ineq::doubling_ceiling`
   $$T < 2 p(N, k) \le 2 C_0 N^5,$$

   and binary search returns the least strict jump point $m^* \in [T_0, p(N, k)]$. By [F30_monotone](#least_prime_ap::lem::F30_monotone), $m^*$ is either $p(N, k)$ or a proper prime power $p^\nu \equiv k \pmod N$ with $\nu \ge 7$ and $\gcd(\nu, 30) = 1$. If $m^* = p(N, k)$, AKS accepts and returns $p(N, k)$; if $m^*$ is composite, then $m^* + 1 \le p(N, k)$ and updating $(T_0, F_0) \gets (m^* + 1, F_{30}(m^*; N, k))$ preserves the invariant. Since $T_0$ increases strictly on every composite step, the algorithm halts at $m^* = p(N, k)$.

2. **Bit-time and working-space bounds.**
   Every composite jump point $m^*$ satisfies $m^* < p(N, k) \le 2 C_0 N^5$, $m^* \equiv k \pmod N$, and $m^* = p^\nu$ with $\nu \ge 7$. By [ap_skip](#least_prime_ap::lem::ap_skip) with the absolute constant $A = 2 C_0$, the outer loop executes at most $1 + 2^{O(M \log\log M / \log M)}$ iterations, and [doubling_ceiling](#least_prime_ap::ineq::doubling_ceiling) gives $M_T := \max(M, \lfloor \log_2 T \rfloor + 1) = O(M)$ uniformly for $N \ge 16$.

   Each outer iteration performs $O(M)$ evaluations of $F_{30}$ (at most $8$ calls to [eval_Pi_j](#least_prime_ap::lem::eval_Pi_j) each) plus one $\mathrm{poly}(M)$-time AKS check, reusing $\mathrm{poly}(M)$ bits of working space. Since $\log\log M / \log M = o(1 / \sqrt{\log M})$, total bit time is

   $$2^{O(M \log\log M / \log M)} \cdot O(M) \cdot 2^{O(M / \sqrt{\log M})} = 2^{O(M / \sqrt{\log M})} = N^{o(1)},$$

   in working space $\mathrm{poly}(M)$ bits. $\blacksquare$
