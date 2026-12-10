---
namespace: affine_counting
imports:
  - mtm_btn.md
  - fft_mul_gadget.md
  - quadrature_engine.md
---

# Extension to Exact Affine Prime-Pattern Counting

This module extends the linear-edge tensor and quadrature machinery to exact counting of primes in $r \ge 1$ coupled affine forms $a_1 n + b_1, \dots, a_r n + b_r$. Throughout this module, $M \ge 3$ overrides the default input bit-length and denotes the affine height parameter satisfying $\max_{1 \le i \le r} (a_i N + |b_i|) \le 2^M$.

Using the $O(M)$-edge exact powering gadget of [power_gadget](fft_mul_gadget.md#fft_mul_gadget::lem::power_gadget) and the linear-precision CRT matrix chain of [matrix_chain](quadrature_engine.md#quadrature_engine::lem::matrix_chain), we establish uniform $2^{O(M / \sqrt{\log M})}$-time evaluation of all coupled prime-power correlation sums $\Pi_{a, b}^{(j_1, \dots, j_r)}(N)$ ($1 \le j_1, \dots, j_r \le M$), full coordinatewise Möbius inversion, the sharp $2^{O(M / \sqrt{\log M})} = 2^{o(M)}$ counting theorem, and corollaries for arithmetic progressions, prime $r$-tuples, and Goldbach partitions.

---

<a id="affine_counting::def::affine_counts"></a>`def::affine_counts` << [mtm_btn::def::mtm](mtm_btn.md#mtm_btn::def::mtm)

**Definition (Affine Prime-Pattern Count and Correlation Sums).**
Fix integers $r \ge 1$, $N \ge 1$, positive slopes $a = (a_1, \dots, a_r) \in \mathbb{Z}_{> 0}^r$, shifts $b = (b_1, \dots, b_r) \in \mathbb{Z}^r$, and an integer bit-length bound $M \ge 3$ (ensuring $\log M > 1$ and $\log\log M > 0$) satisfying
$$\max_{1 \le i \le r} \bigl(a_i N + |b_i|\bigr) \le 2^M.$$
With integer summation variables $n, y_1, \dots, y_r$, define the *affine prime-pattern count* and, for any exponent tuple $(j_1, \dots, j_r) \in \mathbb{Z}_{\ge 1}^r$, the *weighted prime-power correlation sum* by
$$\pi_{a, b}(N) := \#\bigl\{1 \le n \le N : a_1 n + b_1, \dots, a_r n + b_r \text{ are all prime}\bigr\},$$
$$\Pi_{a, b}^{(j_1, \dots, j_r)}(N) := \sum_{\substack{1 \le n \le N, \; y_1, \dots, y_r \ge 2 \\ a_i n + b_i = y_i^{j_i} \; (1 \le i \le r)}} \prod_{i = 1}^r \frac{\Lambda(y_i)}{\log y_i}.$$

---

<a id="affine_counting::lem::coupled_eval"></a>`lem::coupled_eval` << [mtm_btn::def::mtm](mtm_btn.md#mtm_btn::def::mtm), [mtm_btn::as::btn_oracle](mtm_btn.md#mtm_btn::as::btn_oracle), [def::affine_counts](#affine_counting::def::affine_counts)

**Lemma (Uniform Subexponential Evaluation of Coupled Correlation Sums).**
Under [btn_oracle](mtm_btn.md#mtm_btn::as::btn_oracle), fix $r \ge 1$, let $a, b, N, M$ satisfy [affine_counts](#affine_counting::def::affine_counts), and let $1 \le j_1, \dots, j_r \le M$. Then a deterministic MTM<sup>[mtm](mtm_btn.md#mtm_btn::def::mtm)</sup> computes the exact rational value $\Pi_{a, b}^{(j_1, \dots, j_r)}(N)$ in bit time
$$2^{O(M / \sqrt{\log M})}$$
and working space $\mathrm{poly}(M)$ bits, where implied constants depend only on $r$.

**Proof.**

1. **Base cases, small-root peeling, and subset expansion.**
   Let $M_0(r) \ge 16$ be a sufficiently large constant depending only on $r$ so that, with internal wire bit-width $M' := M + 1$ and size parameter $s := r M'$, the degree condition $\Delta(G) \le \lceil s^{9/10} \rceil$ of [btn_oracle](mtm_btn.md#mtm_btn::as::btn_oracle) and the final $1 / (4 L_M^r)$ rounding-error bounds hold for all $M \ge M_0(r)$. When $M < M_0(r)$, direct enumeration over $1 \le n \le N \le 2^{M_0(r)}$ evaluates $\Pi_{a, b}^{(j_1, \dots, j_r)}(N)$ in $O_r(1)$ bit time.

   Assume now $M \ge M_0(r)$. Any index $n \in [1, N]$ for which some coordinate $i$ satisfies $a_i n + b_i = y_i^{j_i}$ with $y_i \in \{2, 3\}$ is uniquely fixed by $n = (y_i^{j_i} - b_i) / a_i$. Across all $1 \le i \le r$ and $y_i \in \{2, 3\}$, there are at most $2 r$ such integer candidates in $[1, N]$.

   Enumerate and deduplicate these candidates, form $x_i := a_i n + b_i$ for each $1 \le i \le r$, and first reject $n$ if any $x_i < 2$.

   On each surviving candidate ($x_i \ge 2$ for all $1 \le i \le r$), apply deterministic perfect-power extraction<sup>[Bernstein_1998](references.md#references::ref::Bernstein_1998)</sup> to write $x_i = p_i^{\nu_i}$ with primitive base $p_i \ge 2$ and maximal exponent $\nu_i \ge 1$ ($\nu_i = 1$ when $x_i$ is not a proper power), and test primality of $p_i$ via AKS<sup>[AKS_2004](references.md#references::ref::AKS_2004)</sup> in $\mathrm{poly}(M)$ bit time.

   Reject $n$ if any $p_i$ is composite or $j_i \nmid \nu_i$; otherwise add $\prod_{i = 1}^r (j_i / \nu_i)$ to form their exact rational contribution $S_0$, which satisfies $L_M^r S_0 \in \mathbb{Z}$ since $1 \le \nu_i / j_i \le M$.

   For all remaining indices $n \in [1, N]$ with every $y_i \ge 4$, expand each von Mangoldt factor via $\Lambda(y_i) = \sum_{d_i m_i = y_i} \mu(d_i) \log m_i$<sup>[Montgomery_Vaughan_2007](references.md#references::ref::Montgomery_Vaughan_2007)</sup> into

   $$\frac{\Lambda(y_i)}{\log y_i} = 1 + \sum_{\substack{d_i m_i = y_i \\ d_i, m_i \ge 2}} \mu(d_i) \frac{\log m_i}{\log y_i}.$$

   Substitute part 2 of [bezout_witness](mtm_btn.md#mtm_btn::lem::bezout_witness) into each factor and distribute the $r$-fold product over all $2^r$ subsets $I \subseteq \{1, \dots, r\}$:

   <a id="affine_counting::eq::subset_exp"></a>`eq::subset_exp`
   $$\Pi_{a, b}^{(j_1, \dots, j_r)}(N) = S_0 + \sum_{I \subseteq \{1, \dots, r\}} \Sigma_I,$$

   where $\Sigma_I$ sums $\prod_{i \in I} W(d_i, h_i, m_i, y_i)$<sup>[quad_weight](quadrature_engine.md#quadrature_engine::def::quad_weight)</sup> over the domain $\mathcal{D}_I$ consisting of $n \in [1, N]$, $y_1, \dots, y_r \in [4, 2^M]$ with $y_i^{j_i} = a_i n + b_i$, and for each $i \in I$ the bounded Bézout witness $(d_i, m_i, h_i, u_i, v_i)$ satisfying $d_i m_i = y_i$ ($d_i, m_i \ge 2$), $1 \le h_i < d_i$, $1 \le u_i < d_i$, $0 \le v_i < h_i$, and $u_i h_i = v_i d_i + 1$.

2. **Coupled indicator BTN and quadrature partitioning.**
   Because $M' = M + 1$, every integer in $[0, 2^M]$ (including $2^M$, $N$, $a_i n$, and $|b_i|$) is representable in $M'$ bits in $[0, 2^{M'} - 1]$.

   Construct the indicator BTN $\mathcal{N}_I$ over $M'$-bit wires by attaching $1 \le n \le N$ from part 3 of [basic_gadgets](mtm_btn.md#mtm_btn::lem::basic_gadgets) and fanning out $n$ across all $r$ blocks via a binary tree of degree-$3$ fanout vertices from part 1 of [basic_gadgets](mtm_btn.md#mtm_btn::lem::basic_gadgets) (keeping fanout degree $3$ independent of $r$). Attach the following gadgets:

   - *Linear scaling.* For each $1 \le i \le r$, clamp $a_i$ and enforce $z_i = a_i n$ via [fft_mul](fft_mul_gadget.md#fft_mul_gadget::lem::fft_mul) with the upper $M'$ bits of the product clamped to $0$ (overflow-free since $a_i n \le 2^M < 2^{M'}$).
   - *Affine shift and $O(M')$-edge exact power.* For each $1 \le i \le r$, introduce an $M'$-bit intermediate wire $w_i$, enforce $w_i = z_i + b_i$ via part 4 of [basic_gadgets](mtm_btn.md#mtm_btn::lem::basic_gadgets) (overflow-free since $|b_i| \le 2^M < 2^{M'}$ and $a_i n + b_i \le 2^M < 2^{M'}$, and rejecting $a_i n + b_i < 0$), and couple $w_i$ to the $O(M')$-edge exact powering gadget $y_i^{j_i} = w_i$ from part 1 of [power_gadget](fft_mul_gadget.md#fft_mul_gadget::lem::power_gadget) together with $4 \le y_i \le 2^M$ from part 3 of [basic_gadgets](mtm_btn.md#mtm_btn::lem::basic_gadgets).
   - *Bézout witness blocks.* For each $i \in I$, attach three copies of [fft_mul](fft_mul_gadget.md#fft_mul_gadget::lem::fft_mul), a $2 M'$-bit $+1$ shift, and range and strict-comparison gadgets from part 3 of [basic_gadgets](mtm_btn.md#mtm_btn::lem::basic_gadgets) to enforce $d_i m_i = y_i$ (upper $M'$ bits clamped to $0$), $d_i, m_i \ge 2$, $h_i < d_i$ explicitly, and the bounded Bézout conditions $1 \le u_i < d_i$, $0 \le v_i < h_i$ (which forces $h_i \ge 1$), and $u_i h_i = v_i d_i + 1$.

   Because every internal gadget has unit multiplicity, projection of the BTN support $\mathcal{D}(\mathcal{N}_I)$ onto the witness wires is a bijection with $\mathcal{D}_I$. Each admissible $n \in [1, N]$ uniquely fixes $y_1, \dots, y_r$, and each pair $(d_i, h_i) \in [0, 2^{M'} - 1]^2$ determines at most one $(m_i, u_i, v_i)$ by $d_i m_i = y_i$ and part 1 of [bezout_witness](mtm_btn.md#mtm_btn::lem::bezout_witness) (none when $d_i \nmid y_i$ or $\gcd(d_i, h_i) > 1$), so

   $$|\mathcal{D}_I| \le 2^{(2 |I| + 1) M'} \le 2^{3 r M'}, \qquad |E(\mathcal{N}_I)| = O(s) = O(r M'), \qquad \Delta(\mathcal{N}_I) = O(\sqrt{M \log M}).$$

   For $I = \varnothing$, since $0 \le \Sigma_\varnothing \le N < 2^{2 M'}$, contracting $\mathcal{N}_\varnothing$ once over $\mathbb{Z} / 2^{2 M'} \mathbb{Z}$ via [btn_oracle](mtm_btn.md#mtm_btn::as::btn_oracle) at precision $P = 2 M' \le 2 s$ returns the exact integer $\Sigma_\varnothing$.

   For each non-empty $I$, partition $\mathcal{D}_I$ over the $O((M')^{3 |I|})$ dyadic box tuples $\{\ell^{(i)}\}_{i \in I}$<sup>[quad_weight](quadrature_engine.md#quadrature_engine::def::quad_weight)</sup> (each $y_i \ge 4$ ensures $\ell_{y_i} \ge 2$) by clamping the leading-one bit and all higher zero bits on $d_i, m_i, y_i$ for each $i \in I$ while retaining $1 \le h_i < d_i$.

   Apply [quad_decomp](quadrature_engine.md#quadrature_engine::lem::quad_decomp) at bit-width $M'$ with $P_1 = 20 r M'$ to each $i \in I$, yielding $O_r(M^{13 |I|})$ outer sub-calls indexed by tuples $\{(\ell^{(i)}, \sigma_i)\}_{i \in I}$ with $\sigma_i \in \mathcal{Q}(\ell^{(i)})$ (writing $\lambda_{\ell^{(i)}, \sigma_i}$ for the scalar $\lambda_{\sigma_i}$ of [quad_decomp](quadrature_engine.md#quadrature_engine::lem::quad_decomp) on box $\ell^{(i)}$) and $|\prod_{i \in I} \lambda_{\ell^{(i)}, \sigma_i}| = O_r(M^{|I|})$.

3. **Linear-precision CRT matrix chain, telescoping error, and rounding.**
   With $P_{0, I}$ defined by [matrix_chain](quadrature_engine.md#quadrature_engine::lem::matrix_chain) at $K_I := 4 |I| M' \le 4 r M'$, part 3 of [quad_decomp](quadrature_engine.md#quadrature_engine::lem::quad_decomp) at $P_2 = P_{0, I} + 3 = \mathrm{poly}(s)$ supplies the $2^{-P_{0, I} - 3}$ approximability required by [matrix_chain](quadrature_engine.md#quadrature_engine::lem::matrix_chain), while combining the per-coordinate bound $\exp(42 P_1) = \exp(840 r M')$ from part 2 of [quad_decomp](quadrature_engine.md#quadrature_engine::lem::quad_decomp) across the $|I| \le r$ coordinates gives the joint partial-product bound $\exp(840 r^2 M') < 2^{1212 r^2 M'}$.

   Thus each sub-call satisfies [matrix_chain](quadrature_engine.md#quadrature_engine::lem::matrix_chain) at bit-width $M'$ and size parameter $s = r M'$ with fixed integer constants $C_1 = 3$, $C_2 = 1212$, and $C_3 = 20$, and parameters $P_1 = 20 r M'$ and $K_I = 4 |I| M'$.

   Evaluate each sub-call via [matrix_chain](quadrature_engine.md#quadrature_engine::lem::matrix_chain) (invoking [btn_oracle](mtm_btn.md#mtm_btn::as::btn_oracle) at linear modulus precision $O(s)$) in bit time $2^{O_r(M / \sqrt{\log M})}$ and $\mathrm{poly}(M)$ space, returning a dyadic output in $2^{-K_I P_{0, I}} (\mathbb{Z} + i \mathbb{Z})$.

   To form the outer factor $\prod_{i \in I} \lambda_{\ell^{(i)}, \sigma_i}$, evaluate each coordinate factor via part 3 of [quad_decomp](quadrature_engine.md#quadrature_engine::lem::quad_decomp) to additive error $O_r(M^{-r} 2^{-P_{0, I}})$ in $\mathrm{poly}(M)$ bit time and space, multiply these approximations, and round the product's real and imaginary parts onto $2^{-P_{0, I} - 2} \mathbb{Z}$, achieving absolute error at most $2^{-P_{0, I}}$.

   For each non-empty subset $I$, every dyadic product has common denominator $2^{E_I}$ with $E_I := (K_I + 1) P_{0, I} + 2$; setting $E_* := \max_{I \neq \varnothing} E_I = O(r^3 M^2)$ and left-shifting each subset-$I$ numerator by $E_* - E_I$ bits aligns all non-empty subsets over $2^{E_*}$ in a single $O(r^3 M^2)$-bit signed integer accumulator. Taking exact real parts avoids rounding drift and keeps each sub-call's scalar-approximation error below

   $$2^{-P_{0, I}} \cdot 2^{C_1 r M' + C_2 r^2 M' + 1} < 2^{-20 r M'}.$$

   The exact terms $S_0$ (with $L_M^r S_0 \in \mathbb{Z}$) and $\Sigma_\varnothing$ are kept exact; their scaled integer contributions $L_M^r S_0$ and $L_M^r \Sigma_\varnothing$ are added after scaling the dyadic quadrature accumulator by $L_M^r$ before rounding.

   On $\mathcal{D}_I$, set $W_i := W(d_i, h_i, m_i, y_i)$ for $i \in I$; each coordinate obeys $|W_i| = (\log m_i) / (\log y_i) < 1$ and its quadrature sum $\widehat{W}_i$ obeys $|\widehat{W}_i - W_i| \le 2^{-20 r M'}$ by part 1 of [quad_decomp](quadrature_engine.md#quadrature_engine::lem::quad_decomp). Telescoping across $i \in I$ gives

   $$\Biggl|\prod_{i \in I} \widehat{W}_i - \prod_{i \in I} W_i\Biggr| \le |I| \bigl(1 + 2^{-20 r M'}\bigr)^{|I| - 1} 2^{-20 r M'} = O_r\bigl(2^{-20 r M'}\bigr).$$

   Summing over $|\mathcal{D}_I| \le 2^{(2 r + 1) M'}$ and all $2^r$ subsets, and using $L_M^r \le 2^{2 r M}$ from part 1 of [rounding](quadrature_engine.md#quadrature_engine::lem::rounding) with $M \ge M_0(r)$, both the quadrature error and the sum of the matrix-chain error (weighted by $|\prod_{i \in I} \lambda_{\ell^{(i)}, \sigma_i}| = O_r(M^{|I|})$) and the scalar-approximation error above lie below $1 / (8 L_M^r)$:

   $$O_r\bigl(2^{(2 r + 1) M' - 20 r M'}\bigr) < \frac{1}{8 L_M^r}, \qquad O_r\bigl(M^{14 r} 2^{-20 r M'}\bigr) < \frac{1}{8 L_M^r}.$$

   Thus the total error across [subset_exp](#affine_counting::eq::subset_exp) is strictly below $1 / (4 L_M^r)$. Because every prime power $y_i = p_i^{e_i} \le a_i N + |b_i| \le 2^M$ has $1 \le e_i \le M$, each $e_i$ divides $L_M$ and hence $L_M^r \Pi_{a, b}^{(j_1, \dots, j_r)}(N) \in \mathbb{Z}$. Part 2 of [rounding](quadrature_engine.md#quadrature_engine::lem::rounding) therefore recovers $\Pi_{a, b}^{(j_1, \dots, j_r)}(N)$ exactly in bit time

   $$O_r\bigl(M^{13 r}\bigr) \cdot 2^{O_r(M / \sqrt{\log M})} = 2^{O_r(M / \sqrt{\log M})},$$

   reusing $\mathrm{poly}(M)$ bits of working space across all outer sub-calls. $\blacksquare$

---

<a id="affine_counting::lem::mobius_inv"></a>`lem::mobius_inv` << [mtm_btn::def::mtm](mtm_btn.md#mtm_btn::def::mtm), [def::affine_counts](#affine_counting::def::affine_counts)

**Lemma (Full Coordinatewise Möbius Inversion).**
Fix $r \ge 1$ and let $a, b, N, M$ satisfy [affine_counts](#affine_counting::def::affine_counts). Then
$$\pi_{a, b}(N) = \sum_{1 \le j_1, \dots, j_r \le M} \frac{\mu(j_1) \cdots \mu(j_r)}{j_1 \cdots j_r} \Pi_{a, b}^{(j_1, \dots, j_r)}(N).$$

**Proof.**
Expanding the right-hand side via the definition of $\Pi_{a, b}^{(j_1, \dots, j_r)}(N)$<sup>[affine_counts](#affine_counting::def::affine_counts)</sup>, an index $n \in [1, N]$ has a nonzero term before summing over $j_1, \dots, j_r$ if and only if every coordinate $a_i n + b_i = p_i^{\nu_i}$ is a prime power with $\nu_i \ge 1$. Since $p_i^{\nu_i} \le a_i N + |b_i| \le 2^M$ and $p_i \ge 2$, every exponent satisfies $1 \le \nu_i \le M$.

In coordinate $i$, the relation $y_i^{j_i} = p_i^{\nu_i}$ holds precisely when $j_i \mid \nu_i$ with $y_i = p_i^{\nu_i / j_i}$, contributing $(\mu(j_i) / j_i) \cdot (1 / (\nu_i / j_i)) = \mu(j_i) / \nu_i$. Summing over $1 \le j_i \le M$ covers all positive divisors of $\nu_i$, giving

$$\prod_{i = 1}^r \Biggl(\frac{1}{\nu_i} \sum_{j_i \mid \nu_i} \mu(j_i)\Biggr) = \prod_{i = 1}^r \mathbf{1}_{\nu_i = 1},$$

which equals $1$ precisely when every $a_i n + b_i$ is prime, establishing the identity. $\blacksquare$

---

<a id="affine_counting::thm::affine_counting"></a>`thm::affine_counting` << [mtm_btn::def::mtm](mtm_btn.md#mtm_btn::def::mtm), [mtm_btn::as::btn_oracle](mtm_btn.md#mtm_btn::as::btn_oracle), [def::affine_counts](#affine_counting::def::affine_counts)

**Theorem (Subexponential Affine Prime-Pattern Counting).**
Under [btn_oracle](mtm_btn.md#mtm_btn::as::btn_oracle), fix $r \ge 1$, let $N \ge 1$, and let $a \in \mathbb{Z}_{> 0}^r$, $b \in \mathbb{Z}^r$, and $M \ge 3$ satisfy [affine_counts](#affine_counting::def::affine_counts). Then a deterministic MTM<sup>[mtm](mtm_btn.md#mtm_btn::def::mtm)</sup> computes $\pi_{a, b}(N)$ and $\Pi_{a, b}^{(1, \dots, 1)}(N)$ with worst-case cost
$$\text{time } 2^{O(M / \sqrt{\log M})} = 2^{o(M)} \text{ bit operations}, \qquad \text{space } \mathrm{poly}(M) \text{ bits,}$$
where implied constants depend only on $r$.

**Proof.**
Evaluating [coupled_eval](#affine_counting::lem::coupled_eval) once at $(j_1, \dots, j_r) = (1, \dots, 1)$ computes $\Pi_{a, b}^{(1, \dots, 1)}(N)$ directly in bit time $2^{O_r(M / \sqrt{\log M})}$ and $\mathrm{poly}(M)$ space.

For $\pi_{a, b}(N)$, iterate over all $M^r$ tuples $(j_1, \dots, j_r) \in \{1, \dots, M\}^r$, evaluate $\Pi_{a, b}^{(j_1, \dots, j_r)}(N)$ via [coupled_eval](#affine_counting::lem::coupled_eval), and accumulate the rational sum of [mobius_inv](#affine_counting::lem::mobius_inv) over common denominator $L_M^{2 r} \le 2^{4 r M}$ (from part 1 of [rounding](quadrature_engine.md#quadrature_engine::lem::rounding)). Because each correlation sum is at most $N \le 2^M$, each inversion coefficient has absolute value at most $1$, and there are $M^r$ terms, every signed partial numerator has magnitude at most $M^r N L_M^{2 r} \le 2^{(5 r + 1) M}$ and fits in a single $O(r M)$-bit integer accumulator. Dividing by $L_M^{2 r}$ returns $\pi_{a, b}(N)$ exactly by [mobius_inv](#affine_counting::lem::mobius_inv) in bit time

$$M^r \cdot 2^{O_r(M / \sqrt{\log M})} = 2^{O_r(M / \sqrt{\log M})} = 2^{o(M)}$$

and working space $\mathrm{poly}(M)$ bits. $\blacksquare$

---

<a id="affine_counting::cor::pi_ap"></a>`cor::pi_ap` << [mtm_btn::def::mtm](mtm_btn.md#mtm_btn::def::mtm), [mtm_btn::as::btn_oracle](mtm_btn.md#mtm_btn::as::btn_oracle)

**Corollary (Exact Prime Counting in Arithmetic Progressions).**
Let $N \ge 2$, $q \ge 1$, and $1 \le k \le q$ be integers, and set $M := \max(3, \lfloor \log_2 \max(N, q) \rfloor + 1)$. Under [btn_oracle](mtm_btn.md#mtm_btn::as::btn_oracle), a deterministic MTM<sup>[mtm](mtm_btn.md#mtm_btn::def::mtm)</sup> computes
$$\pi(N; q, k) := \#\bigl\{p \le N : p \text{ prime}, \; p \equiv k \pmod q\bigr\}$$
in bit time $2^{O(M / \sqrt{\log M})} = \max(N, q)^{o(1)}$ and working space $\mathrm{poly}(M)$ bits.

**Proof.**
If $N < k$, return $0$. If $g := \gcd(q, k) > 1$, every integer $m \equiv k \pmod q$ is divisible by $g$, so the only possible prime in the progression is $g$ itself; test primality of $g$ via AKS<sup>[AKS_2004](references.md#references::ref::AKS_2004)</sup> and return $1$ if $g$ is prime, $g \le N$, and $g \equiv k \pmod q$, and $0$ otherwise.

When $\gcd(q, k) = 1$, set
$$N' := \biggl\lfloor \frac{N - k}{q} \biggr\rfloor + 1, \qquad r := 1, \qquad a_1 := q, \qquad b_1 := k - q.$$
Then $a_1 n + b_1 = q (n - 1) + k$ maps $\{1, \dots, N'\}$ bijectively onto $\{m \in [1, N] : m \equiv k \pmod q\}$, and
$$a_1 N' + |b_1| \le (N - k + q) + (q - k) = N + 2 q - 2 k < 3 \cdot 2^M < 2^{M + 2}.$$
Hence [affine_counts](#affine_counting::def::affine_counts) holds at bit-length $M + 2$, and [affine_counting](#affine_counting::thm::affine_counting) computes $\pi(N; q, k) = \pi_{a, b}(N')$ in bit time $2^{O(M / \sqrt{\log M})}$ and working space $\mathrm{poly}(M)$ bits. $\blacksquare$

---

<a id="affine_counting::rem::alt_least_prime"></a>`rem::alt_least_prime` << [mtm_btn::def::mtm](mtm_btn.md#mtm_btn::def::mtm), [mtm_btn::as::btn_oracle](mtm_btn.md#mtm_btn::as::btn_oracle)

**Remark (Independent Least-Prime Search via Exact Progression Counting).**
Derived independently of the $F_{30}$ filter and CRT prime-power skipping, [pi_ap](#affine_counting::cor::pi_ap) yields a second deterministic MTM<sup>[mtm](mtm_btn.md#mtm_btn::def::mtm)</sup> algorithm under [btn_oracle](mtm_btn.md#mtm_btn::as::btn_oracle) computing $p(N, k)$ for coprime $1 \le k < N$ ($N \ge 2$, bit-length $M := \lfloor \log_2 N \rfloor + 1$) in bit time $2^{O(M / \sqrt{\log M})} = N^{o(1)}$ and working space $\mathrm{poly}(M)$ bits.

**Proof.**
Starting at $T \gets \max(2, k)$, while $\pi(T; N, k) = 0$ (evaluated by [pi_ap](#affine_counting::cor::pi_ap)), update $T \gets 2 T$. By Xylouris's unconditional Linnik theorem<sup>[Xylouris_2018](references.md#references::ref::Xylouris_2018)</sup>, $p(N, k) \le C_0 N^5$ for an absolute constant $C_0 \ge 1$, so the doubling loop halts at $T < 2 p(N, k) \le 2 C_0 N^5$ in $O(M)$ calls at bit-length $O(M)$.

Because $T \mapsto \pi(T; N, k)$ is non-decreasing and first becomes positive at $p(N, k)$, binary search on $[\max(2, k), T]$ for the least integer $m^*$ with $\pi(m^*; N, k) > 0$ returns $p(N, k)$ in $O(M)$ further calls to [pi_ap](#affine_counting::cor::pi_ap), taking $O(M) \cdot 2^{O(M / \sqrt{\log M})} = 2^{O(M / \sqrt{\log M})}$ bit time and reusing $\mathrm{poly}(M)$ working space. $\blacksquare$

---

<a id="affine_counting::cor::twin_tuples"></a>`cor::twin_tuples` << [mtm_btn::def::mtm](mtm_btn.md#mtm_btn::def::mtm), [mtm_btn::as::btn_oracle](mtm_btn.md#mtm_btn::as::btn_oracle), [def::affine_counts](#affine_counting::def::affine_counts)

**Corollary (Twin Primes and Prime $r$-Tuples).**
Fix $r \ge 1$, $a \in \mathbb{Z}_{> 0}^r$, and $b \in \mathbb{Z}^r$ (for example, twin primes $\{n, n + 2\}$, whose count $\pi_2(N)$ enumerates prime pairs $(n, n + 2)$ with $1 \le n \le N$, or Sophie Germain primes $\{n, 2 n + 1\}$). Under [btn_oracle](mtm_btn.md#mtm_btn::as::btn_oracle), given $N \ge 2$ with $M := \max(3, \lfloor \log_2 N \rfloor + 1)$, a deterministic MTM<sup>[mtm](mtm_btn.md#mtm_btn::def::mtm)</sup> performs the following in bit time $2^{O(M / \sqrt{\log M})} = N^{o(1)}$ and working space $\mathrm{poly}(M)$ bits (with implied constants depending only on $r, a, b$):

1. *(Exact count.)* Computes $\pi_{a, b}(N)$.
2. *(Dyadic search.)* Whenever $\pi_{a, b}(2 N) > \pi_{a, b}(N - 1)$, outputs the least $n \in [N, 2 N]$ such that $a_1 n + b_1, \dots, a_r n + b_r$ are all prime.

**Proof.**

1. **Exact count.**
   Because $a_i$ and $|b_i|$ are fixed constants independent of $N$, we have $\max_i (2 a_i N + |b_i|) \le 2^{M + O(1)}$, so [affine_counts](#affine_counting::def::affine_counts) holds at bit-length $M + O(1)$ for every threshold $T \le 2 N$. [affine_counting](#affine_counting::thm::affine_counting) directly computes $\pi_{a, b}(N)$ in the stated bounds.

2. **Dyadic search.**
   Since $T \mapsto \pi_{a, b}(T)$ is non-decreasing, binary search over $T \in [N, 2 N]$ testing $\pi_{a, b}(T) > \pi_{a, b}(N - 1)$ performs $O(M)$ calls to [affine_counting](#affine_counting::thm::affine_counting) at bit-length $M + O(1)$, locating the least admissible $n \in [N, 2 N]$ within the same bit time and space bounds. $\blacksquare$

---

<a id="affine_counting::cor::goldbach"></a>`cor::goldbach` << [mtm_btn::def::mtm](mtm_btn.md#mtm_btn::def::mtm), [mtm_btn::as::btn_oracle](mtm_btn.md#mtm_btn::as::btn_oracle)

**Corollary (Goldbach Partition Counts and Minimal Pair Search).**
Let $N \ge 4$ be even with $M := \lfloor \log_2 N \rfloor + 1 \ge 3$, let $N_0$ be an integer with $2 \le N_0 \le \lfloor N / 2 \rfloor$, and define
$$G(N; N_0) := \#\bigl\{2 \le n_1 \le N_0 : n_1 \text{ and } N - n_1 \text{ are prime}\bigr\}, \qquad G(N) := G\bigl(N; \lfloor N / 2 \rfloor\bigr).$$
Under [btn_oracle](mtm_btn.md#mtm_btn::as::btn_oracle), a deterministic MTM<sup>[mtm](mtm_btn.md#mtm_btn::def::mtm)</sup> computes $G(N; N_0)$, $G(N)$, and, whenever $G(N) > 0$, the lexicographically least prime pair $(p, q)$ with $p \le q$ and $p + q = N$, in bit time $2^{O(M / \sqrt{\log M})} = N^{o(1)}$ and working space $\mathrm{poly}(M)$ bits.

**Proof.**
Let $M_0 \ge 16$ be a sufficiently large absolute constant, handling $M < M_0$ directly in $O(1)$ bit time. For $M \ge M_0$, repeat the constructions of [coupled_eval](#affine_counting::lem::coupled_eval) and [mobius_inv](#affine_counting::lem::mobius_inv) for $r = 2$ at wire bit-width $M' = M + 1$, replacing the affine relations $a_i n + b_i$ by the overflow-free additive coupling $n_1 + n_2 = N$ and range $2 \le n_1 \le N_0$ from parts 2 and 3 of [basic_gadgets](mtm_btn.md#mtm_btn::lem::basic_gadgets), together with the $O(M')$-edge exact powering gadgets $y_1^{j_1} = n_1$ and $y_2^{j_2} = n_2$ from part 1 of [power_gadget](fft_mul_gadget.md#fft_mul_gadget::lem::power_gadget) for $1 \le j_1, j_2 \le M$.

Because $n_1$ fixes $n_2 = N - n_1 \in [2, N - 2]$ and $N < 2^M < 2^{M'}$, the support satisfies $|\mathcal{D}_I| \le 2^{(2 |I| + 1) M'} \le 2^{5 M'}$ and every prime-power exponent divides $L_M$.

For each fixed pair $(j_1, j_2) \in \{1, \dots, M\}^2$, at most $4$ pairs satisfy $y_1 \in \{2, 3\}$ or $y_2 \in \{2, 3\}$. Deduplicate these candidates, first check $n_1 \in [2, N_0]$ and $n_2 \ge 2$ before calling Bernstein's perfect-power extraction<sup>[Bernstein_1998](references.md#references::ref::Bernstein_1998)</sup>, test primality of each primitive base via AKS<sup>[AKS_2004](references.md#references::ref::AKS_2004)</sup>, retain a pair only when each $n_i = p_i^{\nu_i}$ is a prime power with $j_i \mid \nu_i$ for both $i \in \{1, 2\}$, and accumulate their exact rational contributions $(j_1 / \nu_1) (j_2 / \nu_2)$ (adding their $L_M^2$-scaled integer sum immediately before rounding).

On the remaining pairs with $y_1, y_2 \ge 4$, the identical four-subset quadrature, linear-precision CRT matrix-chain, and $L_M^2$-rounding analysis evaluates each weighted sum in bit time $2^{O(M / \sqrt{\log M})}$ and $\mathrm{poly}(M)$ space.

Full coordinatewise Möbius inversion over the $M^2$ pairs $(j_1, j_2) \in \{1, \dots, M\}^2$ returns $G(N; N_0)$ in bit time $2^{O(M / \sqrt{\log M})}$ and $\mathrm{poly}(M)$ working space. Setting $N_0 = \lfloor N / 2 \rfloor$ gives $G(N)$ with multiplicity $1$ at $p = q = N / 2$, and $O(M)$ binary-search calls on $G(N; N_0) > 0$ over $N_0 \in [2, \lfloor N / 2 \rfloor]$ find the lexicographically least prime pair $(p, N - p)$. $\blacksquare$

---

<a id="affine_counting::rem::mult_summatory"></a>`rem::mult_summatory` << [mtm_btn::def::mtm](mtm_btn.md#mtm_btn::def::mtm), [mtm_btn::as::btn_oracle](mtm_btn.md#mtm_btn::as::btn_oracle)

**Remark (Multiplicative Summatory Functions via the Same Linear-Edge Gadgets).**
For any integer $N \ge 2$ with bit-length $M := \lfloor \log_2 N \rfloor + 1$, the same linear-edge gadgets (requiring neither logarithmic weights nor Möbius inversion) compute the four classical multiplicative summatory functions
$$\sum_{d \le N} \mu(d), \qquad \sum_{d^2 m \le N} \mu(d), \qquad \sum_{d m \le N} 1, \qquad \sum_{d \le N} \varphi(d)$$
(summed over positive integers $d, m \in \mathbb{Z}_{\ge 1}$, with $m$ denoting the complementary positive factor in the squarefree and divisor sums) on a deterministic MTM<sup>[mtm](mtm_btn.md#mtm_btn::def::mtm)</sup> under [btn_oracle](mtm_btn.md#mtm_btn::as::btn_oracle) in bit time $2^{O(M / \sqrt{\log M})} = N^{o(1)}$ and working space $\mathrm{poly}(M)$ bits. *(For space reasons, the paper only outlines these four reductions without formal proofs; we record the complete reductions below.)*

**Proof.**
Handle bounded $M < M_0$ (for a sufficiently large absolute constant $M_0 \ge 16$) directly in $O(1)$ bit time. For $M \ge M_0$, work on $M' := M + 1$-bit wires using [basic_gadgets](mtm_btn.md#mtm_btn::lem::basic_gadgets) and [fft_mul](fft_mul_gadget.md#fft_mul_gadget::lem::fft_mul):

1. **Mertens sum $\sum_{d \le N} \mu(d)$.**
   Separate the $d = 1$ boundary term $+1$. For $2 \le d \le N$, substitute part 2 of [bezout_witness](mtm_btn.md#mtm_btn::lem::bezout_witness) into an $O(M)$-edge indicator BTN enforcing $2 \le d \le N$ and coprime $1 \le h < d$ via bounded Bézout witnesses $1 \le u < d$, $0 \le v < h$, and $u h = v d + 1$ (support size at most $2^{2 M'}$).

   Partition over $O(M)$ dyadic intervals in $d$, apply the phase factor $e^{2 \pi i h / d}$ of [quad_decomp](quadrature_engine.md#quadrature_engine::lem::quad_decomp)<sup>[Ni_2026](references.md#references::ref::Ni_2026)</sup> and [matrix_chain](quadrature_engine.md#quadrature_engine::lem::matrix_chain) at accuracy $P_1 = 20 M'$, and round the integer total via [rounding](quadrature_engine.md#quadrature_engine::lem::rounding) (with denominator $1$).

2. **Squarefree count $\sum_{d^2 m \le N} \mu(d)$.**
   Separate the $d = 1$ boundary contribution $+N$ (from all $1 \le m \le N$). For $d \ge 2$ and $m \ge 1$, enforce $d^2 \le N$ and $d^2 m \le N$ via two copies of [fft_mul](fft_mul_gadget.md#fft_mul_gadget::lem::fft_mul) with upper $M'$ product bits clamped to $0$ (avoiding overflow) coupled to the bounded Bézout witness for coprime $1 \le h < d$ from [bezout_witness](mtm_btn.md#mtm_btn::lem::bezout_witness) (support size at most $2^{3 M'}$). Applying the phase factor $e^{2 \pi i h / d}$ of [quad_decomp](quadrature_engine.md#quadrature_engine::lem::quad_decomp), [matrix_chain](quadrature_engine.md#quadrature_engine::lem::matrix_chain), and integer rounding recovers the exact count.

3. **Divisor count $\sum_{d m \le N} 1$.**
   Separate the $d = 1$ boundary term $+N$ or include $d \ge 1$ directly: construct a single unweighted $O(M)$-edge indicator BTN enforcing $1 \le d, m \le N$ and $d m \le N$ via [fft_mul](fft_mul_gadget.md#fft_mul_gadget::lem::fft_mul) (upper $M'$ bits clamped to $0$) and [basic_gadgets](mtm_btn.md#mtm_btn::lem::basic_gadgets). Since $0 \le \sum_{d m \le N} 1 \le N^2 < 2^{2 M'}$, a single contraction over $\mathbb{Z} / 2^{2 M'} \mathbb{Z}$ via [btn_oracle](mtm_btn.md#mtm_btn::as::btn_oracle) returns the exact count directly.

4. **Totient sum $\sum_{d \le N} \varphi(d)$.**
   Separate the $d = 1$ boundary term $+1$. For $2 \le d \le N$, part 1 of [bezout_witness](mtm_btn.md#mtm_btn::lem::bezout_witness) bijects coprime residues $1 \le h < d$ onto bounded Bézout tuples $(h, u, v)$, so $\sum_{2 \le d \le N} \varphi(d) \le N^2 < 2^{2 M'}$ equals the unweighted contraction of the Bézout indicator BTN over $\mathbb{Z} / 2^{2 M'} \mathbb{Z}$ via [btn_oracle](mtm_btn.md#mtm_btn::as::btn_oracle).

Every case runs in bit time $2^{O(M / \sqrt{\log M})}$ and $\mathrm{poly}(M)$ working space. $\blacksquare$
