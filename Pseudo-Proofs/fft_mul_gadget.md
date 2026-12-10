---
namespace: fft_mul_gadget
imports:
  - mtm_btn.md
---

# Linear-Edge FFT Integer Multiplication and Powering Gadgets

This module constructs an unconditional FFT prime modulus via Xylouris's Linnik constant $L_{\mathrm{Lin}} < 5$, builds the two-stage Cooley–Tukey linear-edge multiplication BTN $G_{\mathrm{mul}}(M)$ of edge count $O(M)$ and maximum degree $O(\sqrt{M \log M})$, and derives both an $O(M)$-edge exact powering gadget (independent of $j$ for $1 \le j \le M$) and a modular powering gadget of $O(M (1 + \log j))$ edges.

---

<a id="fft_mul_gadget::lem::fft_prime"></a>`lem::fft_prime` << [mtm_btn::def::mtm](mtm_btn.md#mtm_btn::def::mtm)

**Lemma (Unconditional FFT Prime Construction).**
Let $M \ge 16$, and define the word width, block count, transform length, radices, and dyadic step by
$$b := \lceil \log_2 M \rceil, \qquad K_0 := \lceil M / b \rceil, \qquad D := 2^{\lceil \log_2(2 K_0) \rceil},$$
$$R_1 := 2^{\lfloor (\log_2 D) / 2 \rfloor}, \qquad R_2 := D / R_1, \qquad Q := 2^{\lceil \log_2(K_0 2^{2 b} + 1) \rceil}.$$
Then:

1. *(Divisibility and size.)* One has $D \mid Q$ and $Q > K_0 2^{2 b}$.
2. *(Polynomial-time construction.)* A deterministic MTM<sup>[mtm](mtm_btn.md#mtm_btn::def::mtm)</sup> computes in $\mathrm{poly}(M)$ bit time and space the least prime $p = c Q + 1$ with $c \ge 1$, obeying $p > K_0 2^{2 b}$, $D \mid (p - 1)$, $p = O(M^{15})$, and bit-length $w := \lceil \log_2 p \rceil = O(\log M)$, together with a primitive $D$-th root of unity $\rho \in \mathbb{F}_p^\times$ and $D^{-1} \bmod p$.

**Proof.**

1. **Divisibility and size.**
   For $M \ge 16$, we have $b = \lceil \log_2 M \rceil \ge 4$ and $2^{2 b} \ge 256 > 2$, so $2 K_0 < K_0 2^{2 b} + 1$. Because both $D$ and $Q$ are powers of $2$ with $D \le Q$, it follows that $D \mid Q$. By definition of the ceiling, $Q \ge K_0 2^{2 b} + 1 > K_0 2^{2 b}$.

2. **Polynomial-time construction.**
   By definition of $b$ and $K_0$, we have $2^b < 2 M$ and $K_0 = \Theta(M / \log M)$, so

   $$Q < 2 (K_0 2^{2 b} + 1) = O\biggl(\frac{M^3}{\log M}\biggr).$$

   Since $\gcd(1, Q) = 1$, invoking Xylouris's imported unconditional Linnik theorem ($L_{\mathrm{Lin}} < 5$: for all coprime $1 \le k < Q$ with $Q \ge 2$, the least prime $p \equiv k \pmod Q$ obeys $p \le C_0 Q^5$ for an absolute constant $C_0 \ge 1$)<sup>[Xylouris_2018](references.md#references::ref::Xylouris_2018)</sup> yields

   $$p \le C_0 Q^5 = O\biggl(\frac{M^{15}}{(\log M)^5}\biggr) = O(M^{15}), \qquad w := \lceil \log_2 p \rceil = O(\log M).$$

   Because $p = c Q + 1$ with $c \ge 1$, part 1 gives $p > Q > K_0 2^{2 b}$ and $D \mid Q \mid (p - 1)$. Testing $c Q + 1$ sequentially for $c = 1, 2, \dots$ by trial division up to $\sqrt{c Q + 1} = O(M^{7.5})$ locates $p$ deterministically in $O(p^{3/2} \mathrm{poly}(\log M)) = \mathrm{poly}(M)$ bit time and space.

   To find a primitive $D$-th root of unity $\rho \in \mathbb{F}_p^\times$, search $g = 2, 3, \dots, p - 1$ sequentially for the least residue satisfying $g^{(p - 1) / 2} \equiv -1 \pmod p$. Such a $g$ exists because $\mathbb{F}_p^\times$ is cyclic of even order $p - 1$, so $(p - 1) / 2$ elements are quadratic non-residues; searching up to $p - 1 = O(M^{15})$ with modular exponentiation takes $\mathrm{poly}(M)$ bit time.

   Set $\rho := g^{(p - 1) / D} \bmod p$. Since $D$ is a power of $2$ dividing $p - 1$, we have $\rho^D \equiv g^{p - 1} \equiv 1 \pmod p$ and $\rho^{D / 2} \equiv g^{(p - 1) / 2} \equiv -1 \not\equiv 1 \pmod p$, confirming exact order $D$. Finally, the extended Euclidean algorithm computes $D^{-1} \bmod p$ in $\mathrm{poly}(\log M)$ bit time. $\blacksquare$

---

<a id="fft_mul_gadget::prop::fft_mul"></a>`prop::fft_mul` << [mtm_btn::def::btn](mtm_btn.md#mtm_btn::def::btn)

**Proposition (Linear-Edge FFT Integer Multiplication BTN).**
For any integer $M \ge 16$, building on [Akshima_2026](references.md#references::ref::Akshima_2026), there is a uniformly polynomial-time evaluable bipartite BTN<sup>[btn](mtm_btn.md#mtm_btn::def::btn)</sup> $G_{\mathrm{mul}}(M)$ over $R$ with $\{0, 1\}$-valued local tensors and boundary wires representing integers $0 \le x, y < 2^M$ and $0 \le z < 2^{2 M}$ such that:

1. *(Unit-multiplicity correctness.)* Contracting $G_{\mathrm{mul}}(M)$ over all internal edges yields $\mathbf{1}_{x \cdot y = z}$ with exact unit multiplicity on every valid triple $(x, y, z)$.
2. *(Linear edge count and sublinear degree.)* One has $|E(G_{\mathrm{mul}}(M))| = O(M)$ and $\Delta(G_{\mathrm{mul}}(M)) = O(\sqrt{M \log M})$.

For $1 \le M < 16$, a single degree-$4 M$ indicator vertex enforces $x \cdot y = z$ directly with $O(1)$ edges.

**Proof.**

1. **Unit-multiplicity correctness.**
   Let $b, K_0, D, R_1, R_2, p, w, \rho$ be the parameters from [fft_prime](#fft_mul_gadget::lem::fft_prime). Expand $x$ and $y$ in base $2^b$ into $K_0$ words in $[0, 2^b - 1]$, clamping the top $K_0 b - M$ padding bits to $0$ via part 2 of [basic_gadgets](mtm_btn.md#mtm_btn::lem::basic_gadgets).

   Likewise expand $z$ into $2 K_0$ words in $[0, 2^b - 1]$ with the top $2 K_0 b - 2 M$ padding bits clamped to $0$, zero-pad $x_j = y_j = 0$ for $K_0 \le j < D$, and represent each intermediate $\mathbb{F}_p$-wire by $w$ bits constrained to $[0, p - 1]$ inside its incident tensor.

   Write $j = j_1 R_2 + j_2$ and $k = k_2 R_1 + k_1$ with $0 \le j_1, k_1 < R_1$ and $0 \le j_2, k_2 < R_2$. Since $\rho^{R_1 R_2} = \rho^D = 1$, the $D$-point Cooley–Tukey DFT over $\mathbb{F}_p$ factors as

   $$\sum_{j = 0}^{D - 1} x_j \rho^{j k} = \sum_{j_2 = 0}^{R_2 - 1} \biggl(\rho^{k_1 j_2} \sum_{j_1 = 0}^{R_1 - 1} x_{j_1 R_2 + j_2} \bigl(\rho^{R_2}\bigr)^{j_1 k_1}\biggr) \bigl(\rho^{R_1}\bigr)^{j_2 k_2}.$$

   Construct $G_{\mathrm{mul}}(M)$ in six sequential layers:

   - *Inner forward DFT.* Place $R_2$ vertices each for $x$ and $y$, where vertex $j_2$ enforces the $R_1$-point DFT with root $\rho^{R_2}$ mapping $(x_{j_1 R_2 + j_2})_{j_1}$ to $R_1$ canonical $w$-bit $\mathbb{F}_p$-wires.
   - *Twiddle scaling.* Multiply each intermediate word $(k_1, j_2)$ by $\rho^{k_1 j_2} \bmod p$ via $D$ degree-$2 w$ vertices each for $x$ and $y$.
   - *Outer forward DFT.* Place $R_1$ vertices each for $x$ and $y$, where vertex $k_1$ enforces the $R_2$-point DFT with root $\rho^{R_1}$ over $j_2$.
   - *Pointwise multiplication.* Place $D$ degree-$3 w$ vertices enforcing $\widehat{c}_k \equiv \widehat{x}_k \widehat{y}_k \pmod p$ for $0 \le k < D$.
   - *Two-stage inverse DFT.* Apply the same two-stage decomposition with root $\rho^{-1}$ and overall factor $D^{-1} \bmod p$ to produce canonical words $c_0, \dots, c_{D - 1} \in [0, p - 1]$. Terminate $c_j$ for $2 K_0 \le j < D$ with degree-$1$ vertices clamping $c_j = 0$.
   - *Carry propagation.* Introduce carry wires $\gamma_0, \dots, \gamma_{2 K_0}$ of width $b + \lceil \log_2 K_0 \rceil$ bits with $\gamma_0 = \gamma_{2 K_0} = 0$, and at each $0 \le j < 2 K_0$ place a vertex enforcing

     <a id="fft_mul_gadget::eq::carry_step"></a>`eq::carry_step`
     $$c_j + \gamma_j = z_j + 2^b \gamma_{j + 1}, \qquad 0 \le z_j < 2^b, \qquad 0 \le \gamma_{j + 1} < K_0 2^b,$$

     and at $j = 2 K_0 - 1$ additionally enforce $c_{2 K_0 - 1} = 0$ directly inside that carry vertex so every wire has two endpoints. Finally, subdivide same-part edges via part 1 of [basic_gadgets](mtm_btn.md#mtm_btn::lem::basic_gadgets) to guarantee bipartiteness.

   Each exact linear convolution coefficient of the degree-$\le (K_0 - 1)$ base-$2^b$ digit polynomials (extending $x_u = y_v = 0$ outside $0 \le u, v < K_0$) satisfies

   <a id="fft_mul_gadget::ineq::conv_bound"></a>`ineq::conv_bound`
   $$0 \le \sum_{u + v = j} x_u y_v \le K_0 (2^b - 1)^2 < K_0 2^{2 b} < p$$

   by [fft_prime](#fft_mul_gadget::lem::fft_prime), and vanishes for $j \ge 2 K_0 - 1$ since $x_u = y_v = 0$ for $u, v \ge K_0$ and $D \ge 2 K_0$. Thus the cyclic convolution modulo $p$ agrees with the exact integer convolution without wrap-around: $c_j = \sum_{u + v = j} x_u y_v \in [0, p - 1]$ for all $0 \le j < D$, with $c_j = 0$ for $j \ge 2 K_0 - 1$.

   We check by induction on $j$ that the carry bound $\gamma_j < K_0 2^b$ holds at every step. The base case $\gamma_0 = 0 < K_0 2^b$ holds trivially. If $\gamma_j < K_0 2^b$, then [conv_bound](#fft_mul_gadget::ineq::conv_bound) implies

   $$c_j + \gamma_j < K_0 (2^b - 1)^2 + K_0 2^b = K_0 (2^{2 b} - 2^b + 1) \le K_0 2^{2 b},$$

   so $\gamma_{j + 1} = \lfloor (c_j + \gamma_j) / 2^b \rfloor < K_0 2^b$ and $z_j = (c_j + \gamma_j) \bmod 2^b$ are uniquely determined. Summing [carry_step](#fft_mul_gadget::eq::carry_step) against $2^{b j}$ over $0 \le j < 2 K_0$ with $\gamma_0 = 0$ telescopes to

   $$x \cdot y = \sum_{j = 0}^{2 K_0 - 1} c_j 2^{b j} = \sum_{j = 0}^{2 K_0 - 1} z_j 2^{b j} + 2^{2 K_0 b} \gamma_{2 K_0}.$$

   Since $0 \le x \cdot y < 2^{2 M} \le 2^{2 K_0 b}$ and $0 \le \sum_{j = 0}^{2 K_0 - 1} z_j 2^{b j} < 2^{2 K_0 b}$, the boundary condition $\gamma_{2 K_0} = 0$ holds if and only if $z = x \cdot y$, with the top $2 K_0 b - 2 M$ padding bits of $z$ equal to $0$. For fixed boundary inputs $(x, y)$, each forward transform, twiddle scaling, pointwise product, inverse transform, and carry update uniquely determines its output wires in canonical form; hence every internal wire is fixed with multiplicity $1$, and the carry identity accepts uniquely $z = x \cdot y$.

2. **Linear edge count and sublinear degree.**
   From [fft_prime](#fft_mul_gadget::lem::fft_prime), we have $b = \Theta(\log M)$, $K_0 = \Theta(M / \log M)$, $D = \Theta(M / \log M)$, $w = O(\log M)$, and $R_1, R_2 = \Theta(\sqrt{M / \log M})$. The five transform and pointwise layers each use $O(D)$ words of $w$ bits, and the carry-propagation layer uses $2 K_0 + 1$ carry wires of width $b + \lceil \log_2 K_0 \rceil = O(\log M)$ bits, giving

   $$\bigl|E(G_{\mathrm{mul}}(M))\bigr| = O\bigl(D w + K_0 (b + \log K_0)\bigr) = O(M).$$

   The highest-degree vertices are the $R_1$-point and $R_2$-point DFT vertices, each incident to $2 R_1 w$ or $2 R_2 w$ wires, so

   $$\Delta\bigl(G_{\mathrm{mul}}(M)\bigr) = O\bigl((R_1 + R_2) w\bigr) = O(\sqrt{M \log M}).$$

   Given the incident bit assignment of any DFT vertex, checking its $R_1$ or $R_2$ linear equations over $\mathbb{F}_p$ takes $O((R_1^2 + R_2^2) M_{\mathbb{Z}}(w)) = \mathrm{poly}(M)$ bit time and space (with $M_{\mathbb{Z}}(w) = O(w^2)$ from [mtm](mtm_btn.md#mtm_btn::def::mtm)), and checking any twiddle, pointwise, or carry vertex takes $\mathrm{poly}(\log M)$ bit time. Hence $G_{\mathrm{mul}}(M)$ is uniformly polynomial-time evaluable. $\blacksquare$

---

<a id="fft_mul_gadget::lem::power_gadget"></a>`lem::power_gadget` << [mtm_btn::def::btn](mtm_btn.md#mtm_btn::def::btn)

**Lemma (Exact and Modular Powering Gadgets).**
Let $M \ge 2$ be an integer.

1. *(Exact powering in $O(M)$ edges.)* For any $1 \le j \le M$, enforcing $y^j = z$ on $M$-bit unsigned integers $y, z \in [0, 2^M - 1]$ is realized by a uniformly polynomial-time evaluable bipartite BTN<sup>[btn](mtm_btn.md#mtm_btn::def::btn)</sup> over $R$ with $\{0, 1\}$-valued local tensors, unit multiplicity, $O(M)$ edges (independent of $j$), and maximum degree $O(\sqrt{M \log M})$.
2. *(Modular powering.)* For any $j \ge 1$, modulus $N \in [2, 2^M - 1]$, and residue $k \in [0, N - 1]$, enforcing $n^j \equiv k \pmod N$ on $n \in [0, 2^M - 1]$ is realized in uniform construction time $\mathrm{poly}(M + \log(j + 1))$ by a bipartite BTN<sup>[btn](mtm_btn.md#mtm_btn::def::btn)</sup> over $R$ with $\{0, 1\}$-valued local tensors, unit multiplicity, $O(M (1 + \log j))$ edges, and maximum degree $O(\sqrt{M \log M})$.

**Proof.**
Write $j$ in binary from most significant to least significant bit with digits $j_i \in \{0, 1\}$ as
$$j = \sum_{i = 0}^{t - 1} j_i 2^{t - 1 - i}, \qquad j_0 = 1, \qquad t := \lfloor \log_2 j \rfloor + 1 = O(1 + \log j),$$
and define the binary exponent prefixes $e_0 := 1$ and $e_i := 2 e_{i - 1} + j_i$ for $1 \le i \le t - 1$, so $e_{t - 1} = j$.

1. **Exact powering in $O(M)$ edges.**
   If $j = 1$, simply identify $y = z$ via $M$ equality edges. Assume now $2 \le j \le M$, and define the base width and prefix bit-widths

   $$B := \lfloor M / j \rfloor + 1 \le M, \qquad W_i := B e_i \quad (0 \le i \le t - 1).$$

   Because $e_i \le \lfloor j / 2^{t - 1 - i} \rfloor$, the exponent prefixes satisfy $\sum_{i = 0}^{t - 1} e_i \le 2 j$, and hence

   <a id="fft_mul_gadget::ineq::width_sum"></a>`ineq::width_sum`
   $$\sum_{i = 0}^{t - 1} W_i = B \sum_{i = 0}^{t - 1} e_i \le 2 B j = 2 \bigl(\lfloor M / j \rfloor + 1\bigr) j \le 2 (M + j) \le 4 M.$$

   Any $y \in [0, 2^M - 1]$ with $y^j < 2^M$ obeys $y < 2^{M / j} < 2^B$, so clamping the upper $M - B$ bits of $y$ to $0$ via part 2 of [basic_gadgets](mtm_btn.md#mtm_btn::lem::basic_gadgets) restricts $y$ to a $B$-bit word without excluding any solution.

   Fan out these $B$ bits through a binary tree of degree-$3$ vertices from part 1 of [basic_gadgets](mtm_btn.md#mtm_btn::lem::basic_gadgets) to supply one copy of $y$ to the initial wire $v_0 = y$ and one copy to each step $i \ge 1$ with $j_i = 1$; this fanout tree uses $O(B t) = O((M / j) \log(j + 1)) = O(M)$ edges.

   Maintain intermediate power wires $v_i = y^{e_i}$ of bit-width $W_i$, starting with $v_0 = y$. Because $y < 2^B$, induction gives $y^{e_i} < 2^{B e_i} = 2^{W_i}$ with no overflow at any step. At each step $1 \le i \le t - 1$:

   - Duplicate $v_{i - 1}$ into two copies via $W_{i - 1}$ degree-$3$ fanout vertices from part 1 of [basic_gadgets](mtm_btn.md#mtm_btn::lem::basic_gadgets), and square $v_{i - 1}$ into a $2 W_{i - 1}$-bit wire $s_i = v_{i - 1}^2$ via [fft_mul](#fft_mul_gadget::prop::fft_mul).
   - If $j_i = 0$, identify $v_i = s_i$. If $j_i = 1$, zero-pad the supplied $B$-bit copy of $y$ to $2 W_{i - 1}$ bits (noting $2 W_{i - 1} \ge 2 B > B$) and multiply $s_i \cdot y$ into a $W_i$-bit wire $v_i$ via [fft_mul](#fft_mul_gadget::prop::fft_mul), clamping the upper $4 W_{i - 1} - W_i$ product bits to $0$.

   Finally, since $W_{t - 1} = B j > M$, wire the lowest $M$ bits of $v_{t - 1} = y^j$ to $z$ and clamp the upper $B j - M$ bits of $v_{t - 1}$ to $0$, rejecting precisely those bases with $y^j \ge 2^M$. Since every width satisfies $W_i \le B j \le M + j \le 2 M$, applying [fft_mul](#fft_mul_gadget::prop::fft_mul) at widths at most $W_i \le 2 M$ across all steps and summing via [width_sum](#fft_mul_gadget::ineq::width_sum) gives total edge count $O(\sum_{i = 0}^{t - 1} W_i + M) = O(M)$ (independent of $j$), maximum degree $O(\sqrt{M \log M})$, and unit multiplicity for all internal wires.

2. **Modular powering.**
   First perform an initial Euclidean reduction $n = q_0 N + u$ with $0 \le u < N$ and $0 \le q_0 < 2^M$ by clamping $N$, forming the $2 M$-bit product $q_0 N$ via [fft_mul](#fft_mul_gadget::prop::fft_mul), zero-padding $n$ and $u$ to $2 M$ bits, and attaching $2 M$-bit overflow-free addition and $u < N$ from [basic_gadgets](mtm_btn.md#mtm_btn::lem::basic_gadgets). This uniquely fixes $q_0 = \lfloor n / N \rfloor < 2^M$ and $u = n \bmod N \in [0, N - 1]$.

   Fan out the $M$ bits of $u$ through a binary tree of degree-$3$ vertices from part 1 of [basic_gadgets](mtm_btn.md#mtm_btn::lem::basic_gadgets) to supply one copy of $u$ to the initial accumulator and one copy to each step $i \ge 1$ with $j_i = 1$. Execute binary exponentiation modulo $N$ using at most $2 t$ modular multiplication steps on residues $a, b \in [0, N - 1]$, duplicating the accumulator via $M$ degree-$3$ fanout vertices at each squaring step.

   Each modular multiplication enforces $a b = q N + u'$ together with the explicit remainder comparator $u' < N$ from part 3 of [basic_gadgets](mtm_btn.md#mtm_btn::lem::basic_gadgets), using two copies of [fft_mul](#fft_mul_gadget::prop::fft_mul) and $2 M$-bit overflow-free addition with $u'$ zero-padded to $2 M$ bits. Since $0 \le a, b < N < 2^M$ implies $0 \le a b \le (N - 1)^2 < N^2 < 2^{2 M}$, the comparator $0 \le u' < N$ forces $q N \le a b < N^2$ and hence $q = \lfloor a b / N \rfloor \in [0, N - 1]$ with $u' = a b \bmod N$ uniquely determined by Euclidean division, costing $O(M)$ edges per step.

   Clamping the final accumulator to $k$ yields unit multiplicity, uniform construction time $\mathrm{poly}(M + \log(j + 1))$ from the binary expansion of $j$, edge count $O(M (1 + \log j))$, and maximum degree $O(\sqrt{M \log M})$. $\blacksquare$
