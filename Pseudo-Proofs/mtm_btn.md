---
namespace: mtm_btn
imports: []
---

# Computational Model, Boolean Tensor Networks, and Elementary Gadgets

This module establishes the deterministic multitape Turing machine (MTM) complexity model, the linear-space integer multiplication interface, the bipartite Boolean tensor network (BTN) model with open-port composition, and the linear-precision Quantitative BTN Contraction Oracle.

It also constructs four elementary linear-edge arithmetic gadgets and the bounded Bézout witness representation of the Möbius function, laying the foundation for deterministic computation of Dirichlet's primes<sup>[Dirichlet_1837](references.md#references::ref::Dirichlet_1837), [Linnik_1944](references.md#references::ref::Linnik_1944), [Linnik_1944_II](references.md#references::ref::Linnik_1944_II)</sup>.

---

<a id="mtm_btn::def::mtm"></a>`def::mtm`

**Definition (Deterministic MTM and Arithmetic Notation).**
A *deterministic multitape Turing machine (MTM)* has a fixed finite alphabet and a fixed number of two-way infinite one-dimensional tapes, consisting of a read-only input tape, read-write work tapes, and a write-only output tape.

1. *(Time and space.)* The *bit time* (or number of bit operations) of a computation is the worst-case number of transitions until halting on canonical binary inputs placed on the read-only input tape. The *working space* is the worst-case number of tape cells visited across all work tapes, measured in bits (up to a constant factor depending only on the tape alphabet).
2. *(Arithmetic and multiplication notation.)* Unless stated otherwise, $N \ge 2$ is the primary integer input with binary bit-length $M := \lfloor \log_2 N \rfloor + 1$, and all logarithms are natural unless a base is written explicitly. We write $\mathbf{1}_E \in \{0, 1\}$ for the indicator of a condition $E$, and for coprime integers $1 \le k < N$, let $p(N, k)$ denote the least prime satisfying $p(N, k) \equiv k \pmod N$.

   We use standard arithmetic functions $\varphi(m)$, $\mu(m)$, $\Lambda(m)$, and $\pi(x)$ for Euler's totient, the Möbius function, the von Mangoldt function, and prime counting, respectively.

   For integers $L \ge 2$, we denote by $M_{\mathbb{Z}}(L)$ a regular upper bound on the deterministic MTM bit time to multiply two $L$-bit integers in linear working space $O(L)$ bits (obeying $M_{\mathbb{Z}}(L) = O(L^2)$ unconditionally via schoolbook multiplication), and write $\mathrm{poly}(M)$ for a quantity bounded by a fixed polynomial in $M$, with a subscript on $O(\cdot)$ recording the permitted dependence of the implied constant.

---

<a id="mtm_btn::as::tape_mul"></a>`as::tape_mul` << [def::mtm](#mtm_btn::def::mtm)

**Assumption (Linear-Space MTM Integer Multiplication).**
For integers $L \ge 2$, let $M_{\mathbb{Z}}(L)$ be a regular upper bound on the worst-case deterministic MTM<sup>[mtm](#mtm_btn::def::mtm)</sup> bit time to multiply two $L$-bit integers in linear working space $O(L)$ bits. We assume that $M_{\mathbb{Z}}(L) / L$ is non-decreasing and satisfies
$$M_{\mathbb{Z}}(L) = O_\kappa\bigl(L (\log L)^{1 - \kappa}\bigr), \qquad 0 \le \kappa < \frac{1}{2}.$$
Here every fixed $\kappa < 1/2$ (with implied constant depending on $\kappa$, via worst-case time $L (1 + \log L)^{1/2 + o(1)}$ and visited-cell space $O(L)$) is Lean 4 verified in [OpenAI_Tapes_2026](references.md#references::ref::OpenAI_Tapes_2026), while the endpoint $\kappa = 1/2$ is not established there; for time bounds alone on Mathlib's finite multi-stack machine model, [Platypii_2026](references.md#references::ref::Platypii_2026) independently verifies $\kappa = 4223103985 / 2^{46}$ in Lean 4. For any fixed integer $c \ge 1$, splitting $c L$-bit operands into $c$ blocks of $L$ bits reduces $c L$-bit multiplication to $c^2$ calls to $L$-bit multiplication in $O(c L)$ space, yielding the non-circular constant-factor scaling bound
$$M_{\mathbb{Z}}(c L) \le c^2 M_{\mathbb{Z}}(L) + O(c^3 L) = O\bigl(M_{\mathbb{Z}}(L)\bigr).$$

By standard MTM reductions<sup>[Schonhage_1994](references.md#references::ref::Schonhage_1994)</sup>, $L$-bit division with remainder and Barrett reduction run in $O(M_{\mathbb{Z}}(L))$ bit operations and $O(L)$ bits of space, Euclidean greatest common divisors and modular inverses run in $O(M_{\mathbb{Z}}(L) \log L)$ bit operations and $O(L)$ bits of space, and modular exponentiation $a^e \bmod n$ for $0 \le a, e < n < 2^L$ runs in $O(L \cdot M_{\mathbb{Z}}(L))$ bit operations and $O(L)$ bits of space.

---

<a id="mtm_btn::def::btn"></a>`def::btn` << [def::mtm](#mtm_btn::def::mtm)

**Definition (Bipartite Boolean Tensor Network and Open-Port Gadgets).**
Let $R := \mathbb{Z} / 2^P \mathbb{Z}$ for an integer $P \in \mathbb{Z}_{\ge 1}$. A *bipartite Boolean tensor network (BTN)* $\mathcal{N} = (G, \{T_v\}_{v \in V})$ over $R$ consists of a nonempty finite bipartite multigraph $G = (V_L \sqcup V_R, E)$ without self-loops, equipped with a fixed ordering $\delta(v)$ of the edges incident to each vertex $v \in V := V_L \sqcup V_R$, with edge set $E(\mathcal{N}) := E(G)$ and maximum degree $\Delta(\mathcal{N}) := \Delta(G) := \max_{v \in V} \deg(v)$, together with a local tensor $T_v : \{0, 1\}^{\deg(v)} \to R$ at each vertex $v \in V$.

1. *(Contraction value.)* The contraction value of $\mathcal{N}$ is

   $$Z(\mathcal{N}) := \sum_{x \in \{0, 1\}^E} \prod_{v \in V} T_v\bigl(x|_{\delta(v)}\bigr) \in R.$$

2. *(Support of an indicator BTN.)* When every $T_v$ takes values in $\{0, 1\} \subseteq R$, the *support* of $\mathcal{N}$ is

   $$\mathcal{D}(\mathcal{N}) := \Bigl\{x \in \{0, 1\}^E : \prod_{v \in V} T_v\bigl(x|_{\delta(v)}\bigr) = 1\Bigr\}.$$
3. *(Open-port gadgets and gluing.)* A *BTN gadget* with open boundary wires $E_{\mathrm{bd}} \subseteq E$ has each boundary wire modeled as a dangling half-edge (equivalently, terminated by a placeholder degree-$1$ all-ones vertex) and represents the function of a fixed boundary assignment $x|_{E_{\mathrm{bd}}}$ obtained by summing the tensor product over all internal assignments $x|_{E \setminus E_{\mathrm{bd}}}$, with boundary wires counted in $|E|$.

   For an indicator gadget enforcing a relation on $x|_{E_{\mathrm{bd}}}$, *unit multiplicity* means every admissible boundary assignment has a unique satisfying internal extension and every inadmissible boundary assignment has zero satisfying internal extensions. Gluing two gadgets along matching boundary wires identifies each matched pair into one internal edge, inserting a degree-$2$ equality vertex when both endpoints lie in the same bipartition part.
4. *(Uniform polynomial-time evaluability.)* A family of BTNs parametrized by an integer $s \ge 1$ and an instance description of bit-length $\mathrm{poly}(s)$ is *uniformly polynomial-time evaluable* if a deterministic MTM<sup>[mtm](#mtm_btn::def::mtm)</sup> computes the modulus bit-precision $P$ and the ordered adjacency lists of $G$ from the instance description in $\mathrm{poly}(s)$ bit time and space, and a deterministic MTM computes $T_v(y)$ from the instance description, $v \in V$, and $y \in \{0, 1\}^{\deg(v)}$ in $\mathrm{poly}(s)$ bit time and space.

---

<a id="mtm_btn::as::btn_oracle"></a>`as::btn_oracle` << [def::mtm](#mtm_btn::def::mtm), [def::btn](#mtm_btn::def::btn)

**Assumption (Linear-Precision BTN Contraction Oracle).**
For any fixed constant $C > 0$ and any uniformly polynomial-time evaluable family of bipartite BTNs<sup>[btn](#mtm_btn::def::btn)</sup> $\mathcal{N} = (G, \{T_v\})$ over $R = \mathbb{Z} / 2^P \mathbb{Z}$ ($P \in \mathbb{Z}_{\ge 1}$) parametrized by an integer $s \ge 2$ and satisfying
$$|E(G)| \le C s, \qquad \Delta(G) \le \lceil s^{9/10} \rceil, \qquad 1 \le P \le C s,$$
a deterministic MTM<sup>[mtm](#mtm_btn::def::mtm)</sup> computes the contraction value $Z(\mathcal{N}) \in R$ in bit time $2^{O(s / \sqrt{\log s})}$ and working space $\mathrm{poly}(s)$ bits, with implied constants depending only on $C$ and the family's polynomial evaluation bounds. *(Scalar $\ell = 1$ specialization of Appendix D, Theorem D.1 of [OpenAI_ETH_2026](references.md#references::ref::OpenAI_ETH_2026), whose accompanying Lean 4 development verifies exact bounded-width CNF counting at a weaker quantitative exponent.)*

---

<a id="mtm_btn::lem::basic_gadgets"></a>`lem::basic_gadgets` << [def::btn](#mtm_btn::def::btn)

**Lemma (Elementary Linear-Edge Gadgets).**
Let $M \ge 2$ and $R = \mathbb{Z} / 2^P \mathbb{Z}$. Represent $M$-bit unsigned integers in binary on $M$ Boolean edges. Each of the following constraints is realized by a uniformly polynomial-time evaluable bipartite BTN<sup>[btn](#mtm_btn::def::btn)</sup> over $R$ whose local tensors take values in $\{0, 1\}$ and whose internal edges are uniquely determined with multiplicity $1$ by each admissible boundary assignment:

1. *(Subdivision and fanout.)* Bipartite edge subdivision at most doubles $|E|$, and replicating an $M$-bit integer into $c = O(1)$ copies uses $O(c M)$ edges and maximum degree $c + 1$.
2. *(Addition and clamping.)* Overflow-free addition $x + y = z$, addition with carry bit $x + y = z + 2^M \gamma$ for $\gamma \in \{0, 1\}$, and constant clamping $x = a$ for any $a \in [0, 2^M - 1]$ each use $O(M)$ edges and maximum degree $O(1)$.
3. *(Order and range comparisons.)* Strict inequality $x < y$, non-strict inequality $x \le y$, and range membership $A \le x \le B$ for fixed $A, B \in [0, 2^M - 1]$ each use $O(M)$ edges and maximum degree $O(1)$.
4. *(Affine shift.)* For any fixed integer $b \in \mathbb{Z}$, the relation $y = x + b$ on $x, y \in [0, 2^M - 1]$ uses $O(M)$ edges and maximum degree $O(1)$, realized by a constant-$0$ tensor when $|b| \ge 2^M$.

**Proof.**

1. **Subdivision and fanout.**
   To restore bipartiteness on any edge joining two vertices in the same part, insert a degree-$2$ equality vertex in the opposite part with local tensor $\mathbf{1}_{x_1 = x_2}$. This replaces one edge by two edges and increases no existing vertex degree, so subdividing any subset of edges at most doubles $|E|$. For $c$-way fanout of an $M$-bit integer, place a degree-$(c + 1)$ equality vertex on each bit enforcing equality among the input wire and all $c$ output wires, using $(c + 1) M = O(c M)$ edges and maximum degree $c + 1$.

2. **Addition and clamping.**
   Write $x = \sum_{j = 0}^{M - 1} x_j 2^j$, $y = \sum_{j = 0}^{M - 1} y_j 2^j$, and $z = \sum_{j = 0}^{M - 1} z_j 2^j$ with bits in $\{0, 1\}$. Introduce carry wires $\gamma_0, \dots, \gamma_M \in \{0, 1\}$ with $\gamma_0 = 0$ clamped by a degree-$1$ vertex, and place at each $0 \le j < M$ a degree-$5$ full-adder vertex enforcing

   $$x_j + y_j + \gamma_j = z_j + 2 \gamma_{j + 1}.$$

   Since $x_j + y_j + \gamma_j \in \{0, 1, 2, 3\}$, induction on $j$ shows that each $(z_j, \gamma_{j + 1}) \in \{0, 1\}^2$ is uniquely determined by $(x_j, y_j, \gamma_j)$, and summing against $2^j$ telescopes to $x + y = z + 2^M \gamma_M$.

   Clamping $\gamma_M = 0$ enforces overflow-free addition $x + y = z$, while exposing $\gamma := \gamma_M$ realizes addition with carry. Constant clamping $x = a$ places $M$ degree-$1$ vertices enforcing $x_j = a_j$. Subdividing any same-part edges by part 1 preserves $O(M)$ edges and $O(1)$ maximum degree.

3. **Order and range comparisons.**
   For strict inequality $x < y$, construct an MSB-to-LSB finite-automaton chain of $M$ degree-$6$ vertices carrying two state bits $(e_j, \ell_j) \in \{0, 1\}^2$ for $0 \le j \le M$, representing prefix equality ($e_j = 1$) and confirmed strict inequality ($\ell_j = 1$). Clamp $(e_M, \ell_M) = (1, 0)$ at the top. At bit position $j \in \{M - 1, \dots, 0\}$, vertex $j$ rejects whenever $e_{j + 1} = 1$ and $x_j > y_j$, and otherwise enforces

   $$e_j = e_{j + 1} \mathbf{1}_{x_j = y_j}, \qquad \ell_j = \max\bigl(\ell_{j + 1}, e_{j + 1} \mathbf{1}_{x_j < y_j}\bigr).$$

   By downward induction on $j$, $(e_j, \ell_j)$ is uniquely determined by the high bits $(x_m, y_m)_{m \ge j}$, with $e_j = 1$ if and only if the prefixes agree and $\ell_j = 1$ if and only if the most significant differing bit satisfies $x_m < y_m$.

   Clamping $(e_0, \ell_0) = (0, 1)$ enforces $x < y$, while accepting both $(1, 0)$ and $(0, 1)$ enforces $x \le y$. For $A \le x \le B$ with $A, B \in [0, 2^M - 1]$, fan out $x$ into two copies via part 1, clamp constants $A$ and $B$ via part 2, and attach $A \le x$ and $x \le B$.

4. **Affine shift.**
   If $|b| \ge 2^M$, no pair $x, y \in [0, 2^M - 1]$ satisfies $y = x + b$, so place a degree-$1$ constant-$0$ vertex on one boundary bit and degree-$1$ constant-$1$ vertices on the remaining $2 M - 1$ boundary bits to realize the empty constraint with two endpoints per wire.

   If $0 \le b < 2^M$, clamp an $M$-bit constant wire to $b$ and attach overflow-free addition $x + b = y$ from part 2; if $-2^M < b < 0$, clamp $-b \in [1, 2^M - 1]$ and attach $y + (-b) = x$.

   In every case, internal wires are uniquely determined with multiplicity $1$, edge count is $O(M)$, and maximum degree is $O(1)$. Given a vertex's local data (such as its incident bit values and any clamped bit $a_j$), the local Boolean check takes $O(1)$ bit time, while a single uniform MTM<sup>[mtm](#mtm_btn::def::mtm)</sup> given the serial instance description locates the vertex data and evaluates every adjacency list and local tensor entry in $\mathrm{poly}(M)$ bit time and space. $\blacksquare$

---

<a id="mtm_btn::lem::bezout_witness"></a>`lem::bezout_witness` << [def::mtm](#mtm_btn::def::mtm)

**Lemma (Bounded Bézout Witness and Möbius Sum Identity).**
For every integer $d \ge 2$ and every integer $1 \le h < d$:

1. *(Unique Bézout pair.)* One has $\gcd(h, d) = 1$ if and only if there exists a unique integer pair $(u, v)$ satisfying

   $$1 \le u \le d - 1, \qquad 0 \le v \le h - 1, \qquad u h = v d + 1.$$

2. *(Witness-indexed Möbius identity.)* The Möbius function satisfies

   $$\mu(d) = \sum_{\substack{1 \le h < d \\ \gcd(h, d) = 1}} e^{2 \pi i h / d} = \sum_{\substack{1 \le h < d, \; 1 \le u < d, \; 0 \le v < h \\ u h = v d + 1}} e^{2 \pi i h / d}.$$

**Proof.**

1. **Unique Bézout pair.**
   If $(u, v)$ satisfies $u h = v d + 1$, then $u h - v d = 1$, so every common divisor of $h$ and $d$ divides $1$ and hence $\gcd(h, d) = 1$.

   Conversely, suppose $\gcd(h, d) = 1$. Since $h$ is invertible modulo $d$, there exists a unique residue $u \in \{1, \dots, d - 1\}$ with $u h \equiv 1 \pmod d$. Set $v := (u h - 1) / d \in \mathbb{Z}$. Since $u, h \ge 1$, we have $v \ge 0$, and since $u \le d - 1$,

   $$v = \frac{u h - 1}{d} \le \frac{(d - 1) h - 1}{d} = h - \frac{h + 1}{d} < h,$$

   so $0 \le v \le h - 1$. Uniqueness of $u$ forces uniqueness of $v$.

2. **Witness-indexed Möbius identity.**
   Because $d \ge 2$ implies $\gcd(d, d) = d > 1$, extending the sum to $h = d$ adds $0$. Substituting the Möbius identity $\mathbf{1}_{\gcd(h, d) = 1} = \sum_{e \mid \gcd(h, d)} \mu(e)$ and writing $h = e t$ ($1 \le t \le d / e$) gives

   $$\sum_{\substack{1 \le h < d \\ \gcd(h, d) = 1}} e^{2 \pi i h / d} = \sum_{e \mid d} \mu(e) \sum_{\substack{1 \le h \le d \\ e \mid h}} e^{2 \pi i h / d} = \sum_{e \mid d} \mu(e) \sum_{t = 1}^{d / e} e^{2 \pi i t / (d / e)}.$$

   For each divisor $e \mid d$ with $q := d / e \ge 2$, setting $\zeta := e^{2 \pi i / q} \neq 1$ gives $\sum_{t = 1}^q \zeta^t = \zeta (\zeta^q - 1) / (\zeta - 1) = 0$; for $e = d$, the single term $t = 1$ equals $1$. Thus only $e = d$ survives, yielding the standard Ramanujan sum evaluation modulo $d$, which equals $\mu(d)$.

   By part 1, the map $h \mapsto (h, u, v)$ is a bijection between coprime residues $1 \le h < d$ and integer triples $(h, u, v)$ obeying $1 \le h < d$, $1 \le u < d$, $0 \le v < h$, and $u h = v d + 1$, establishing the second equality. $\blacksquare$
