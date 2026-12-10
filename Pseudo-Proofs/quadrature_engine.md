---
namespace: quadrature_engine
imports:
  - mtm_btn.md
---

# Dyadic-Boxed Rotated Laplace–Cauchy Quadrature and Matrix Chains

This module establishes the analytic-to-algebraic bridge used in both the subexponential least-prime search and exact affine prime-pattern counting: dyadic-boxed rotated Laplace–Cauchy decomposition of the single-coordinate Ramanujan-sum weight $W(d, h, m, y)$, linear-precision Chinese Remainder Theorem (CRT) block-grouped $2 \times 2$ integer matrix-chain evaluation under the Linear-Precision BTN Contraction Oracle, and exact rational rounding via $L_t := \mathrm{lcm}(1, 2, \dots, t)$.

---

<a id="quadrature_engine::def::quad_weight"></a>`def::quad_weight`

**Definition (Dyadic Box and Single-Coordinate Weight).**
Fix $M \ge 16$ and an integer triple $\ell = (\ell_d, \ell_m, \ell_y) \in \mathbb{Z}^3$ satisfying $1 \le \ell_d < M$, $1 \le \ell_m < M$, and $2 \le \ell_y < M$.

1. *(Dyadic box.)* The *dyadic box* associated to $\ell$ consists of all integer tuples $(d, h, m, y)$ satisfying

   $$2^{\ell_d} \le d < 2^{\ell_d + 1}, \qquad 1 \le h < d, \qquad 2^{\ell_m} \le m < 2^{\ell_m + 1}, \qquad 2^{\ell_y} \le y < 2^{\ell_y + 1}.$$

   The condition $\ell_y \ge 2$ ensures $y \ge 4$ and bounds $\log y$ strictly away from $0$.
2. *(Single-coordinate weight.)* On this dyadic box, define

   $$W(d, h, m, y) := e^{2 \pi i h / d} \frac{\log m}{\log y}.$$

---

<a id="quadrature_engine::lem::quad_decomp"></a>`lem::quad_decomp` << [mtm_btn::def::mtm](mtm_btn.md#mtm_btn::def::mtm), [def::quad_weight](#quadrature_engine::def::quad_weight)

**Lemma (Dyadic-Boxed Rotated Laplace–Cauchy Decomposition).**
Fix integers $M \ge 16$, $P_1 \ge 20 M$, and a dyadic triple $\ell = (\ell_d, \ell_m, \ell_y)$ as in [quad_weight](#quadrature_engine::def::quad_weight). For fixed $(M, P_1, \ell)$, there exists a deterministic index set $\mathcal{Q}(\ell)$ of size $|\mathcal{Q}(\ell)| = O(M P_1^9)$ with an absolute implied constant, computable on an MTM<sup>[mtm](mtm_btn.md#mtm_btn::def::mtm)</sup> in $\mathrm{poly}(M, P_1)$ bit time and space.

For each $\sigma \in \mathcal{Q}(\ell)$ there exist an explicit scalar $\lambda_\sigma \in \mathbb{C}$ with $|\lambda_\sigma| = O(M)$ (absolute implied constant) and bitwise factors $\alpha_{\sigma, j}^{(d)}, \alpha_{\sigma, j}^{(h)}, \alpha_{\sigma, j}^{(m)}, \alpha_{\sigma, j}^{(y)} \in \mathbb{C}$ for $0 \le j < M$ satisfying (with convention $z^0 := 1$):

1. *(Uniform approximation.)* For every tuple $(d, h, m, y)$ in the dyadic box<sup>[quad_weight](#quadrature_engine::def::quad_weight)</sup> with binary digits $d_j, h_j, m_j, y_j \in \{0, 1\}$,

   $$\biggl| W(d, h, m, y) - \sum_{\sigma \in \mathcal{Q}(\ell)} \lambda_\sigma \prod_{j = 0}^{M - 1} \bigl(\alpha_{\sigma, j}^{(d)}\bigr)^{d_j} \bigl(\alpha_{\sigma, j}^{(h)}\bigr)^{h_j} \bigl(\alpha_{\sigma, j}^{(m)}\bigr)^{m_j} \bigl(\alpha_{\sigma, j}^{(y)}\bigr)^{y_j} \biggr| \le 2^{-P_1}.$$

2. *(Partial-product growth bound.)* For every $\sigma \in \mathcal{Q}(\ell)$,

   $$\prod_{j = 0}^{M - 1} \max\bigl(1, |\alpha_{\sigma, j}^{(d)}|\bigr) \max\bigl(1, |\alpha_{\sigma, j}^{(h)}|\bigr) \max\bigl(1, |\alpha_{\sigma, j}^{(m)}|\bigr) \max\bigl(1, |\alpha_{\sigma, j}^{(y)}|\bigr) \le \exp(42 P_1) = 2^{O(P_1)}.$$
3. *(Polynomial-time approximability.)* For any integer $P_2 \ge 1$, every scalar $\lambda_\sigma$ and every bitwise factor $\alpha_{\sigma, j}^{(d)}, \alpha_{\sigma, j}^{(h)}, \alpha_{\sigma, j}^{(m)}, \alpha_{\sigma, j}^{(y)}$ is deterministically approximable to additive error $2^{-P_2}$ in $\mathrm{poly}(M, P_1, P_2)$ bit time and space.

**Proof.**

1. **Uniform approximation via Cauchy contours and rotated Laplace integrals.**
   Define the normalized variables

   $$\widetilde{d} := \frac{d}{2^{\ell_d}} \in [1, 2), \qquad \widetilde{h} := \frac{h}{2^{\ell_d}} \in (0, 2), \qquad \widetilde{m} := \frac{m}{2^{\ell_m}} \in [1, 2), \qquad \widetilde{y} := \frac{y}{2^{\ell_y}} \in [1, 2),$$

   observing that $\widetilde{h} / \widetilde{d} = h / d \in (0, 1)$. Extending the Cauchy-kernel method of [Ni_2026](references.md#references::ref::Ni_2026), we discretize the three analytic factors of $W(d, h, m, y)$ using Cauchy's integral formula and the periodic trapezoidal rule<sup>[Trefethen_Weideman_2014](references.md#references::ref::Trefethen_Weideman_2014)</sup> with a common integer node count $L_1 := c_1 P_1$ for a sufficiently large fixed integer $c_1 \ge 1$. Here $\log z$ denotes the principal logarithm on the right half-plane $\mathrm{Re}(z) > 0$.

   - *Exponential factor $e^{2 \pi i h / d}$.* Take the circle $z_1(\theta) = 1/2 + e^{i \theta}$ of radius $1$ centered at $1/2$. On the strip $|\mathrm{Im} \theta| \le \log(3/2)$, we have $|e^{i \theta}| \in [2/3, 3/2]$, whence

     $$|z_1(\theta) - \widetilde{h} / \widetilde{d}| \ge |e^{i \theta}| - |1/2 - \widetilde{h} / \widetilde{d}| > \frac{2}{3} - \frac{1}{2} = \frac{1}{6}.$$

     Since $|\mathrm{Im} z_1(\theta)| \le |e^{i \theta}| \le 3/2$, we have $|e^{2 \pi i z_1(\theta)}| \le e^{3 \pi}$, so $e^{2 \pi i z_1(\theta)} e^{i \theta} / (z_1(\theta) - \widetilde{h} / \widetilde{d})$ is $2 \pi$-periodic, analytic, and uniformly bounded by $O(1)$ on this strip. By the imported periodic-strip trapezoidal error theorem<sup>[Trefethen_Weideman_2014](references.md#references::ref::Trefethen_Weideman_2014)</sup>, sampling $L_1 = \Theta(P_1)$ equispaced nodes $\theta_{n_1} = 2 \pi n_1 / L_1$ gives

     <a id="quadrature_engine::eq::cauchy_exp"></a>`eq::cauchy_exp`
     $$e^{2 \pi i h / d} = \frac{1}{L_1} \sum_{n_1 = 0}^{L_1 - 1} \frac{e^{2 \pi i z_1(\theta_{n_1})} e^{i \theta_{n_1}} \widetilde{d}}{z_1(\theta_{n_1}) \widetilde{d} - \widetilde{h}} + O(2^{-2 P_1}).$$

     Using $d_j = (1 - (-1)^{d_j}) / 2$ for $d_j \in \{0, 1\}$, expand the numerator $\widetilde{d}$ into $\ell_d + 2 \le M + 1$ bitwise terms:

     <a id="quadrature_engine::eq::d_tilde_expand"></a>`eq::d_tilde_expand`
     $$\widetilde{d} = \sum_{j = 0}^{\ell_d} 2^{j - \ell_d} d_j = \bigl(1 - 2^{-\ell_d - 1}\bigr) - \sum_{k = 0}^{\ell_d} 2^{k - \ell_d - 1} (-1)^{d_k}.$$

     In the $k$-th sub-term, multiplying $\alpha_{\sigma, k}^{(d)}$ by $-1$ absorbs $(-1)^{d_k}$ without altering $|\alpha_{\sigma, k}^{(d)}|$ or clamping bits.

   - *Logarithm numerator $\log m$.* Take the circle $z_2(\phi) = 3/2 + e^{i \phi}$. On $|\mathrm{Im} \phi| \le \log(5/4)$, we have $|e^{i \phi}| \in [4/5, 5/4]$, so $|z_2(\phi) - \widetilde{m}| \ge 3/10$ and $\mathrm{Re}(z_2(\phi)) \ge 1/4 > 0$. Thus $\log(2^{\ell_m} z_2(\phi)) = \ell_m \log 2 + \log z_2(\phi)$ is analytic with magnitude $O(M)$ on this strip, and $L_1$ equispaced nodes $\phi_{n_2} = 2 \pi n_2 / L_1$ yield

     <a id="quadrature_engine::eq::cauchy_log"></a>`eq::cauchy_log`
     $$\log m = \frac{1}{L_1} \sum_{n_2 = 0}^{L_1 - 1} \frac{\bigl(\ell_m \log 2 + \log z_2(\phi_{n_2})\bigr) e^{i \phi_{n_2}}}{z_2(\phi_{n_2}) - \widetilde{m}} + O(M \cdot 2^{-2 P_1}).$$

   - *Reciprocal logarithm $1 / \log y$.* Take the circle $z_3(\psi) = 3/2 + e^{i \psi}$. Because $\ell_y \ge 2$, the pole of $1 / (\ell_y \log 2 + \log z_3)$ lies at $z_3 = 2^{-\ell_y} \in (0, 1/4]$, at distance at least $5/4$ from the contour center $3/2$. On $|\mathrm{Im} \psi| \le \log(1.15) < \log(5/4)$, we have $|e^{i \psi}| \in [1/1.15, 1.15]$, so

     $$|z_3(\psi) - \widetilde{y}| \ge \frac{3}{10}, \qquad \mathrm{Re}\bigl(z_3(\psi)\bigr) \ge 0.35, \qquad \bigl|2^{\ell_y} z_3(\psi)\bigr| \ge 1.4.$$

     Hence $\mathrm{Re}(\log(2^{\ell_y} z_3(\psi))) \ge \log(1.4) > 0$, keeping the integrand analytic and $O(1)$-bounded. Sampling $L_1$ equispaced nodes $\psi_{n_3} = 2 \pi n_3 / L_1$ on $z_3(\psi)$ gives

     <a id="quadrature_engine::eq::cauchy_invlog"></a>`eq::cauchy_invlog`
     $$\frac{1}{\log y} = \frac{1}{L_1} \sum_{n_3 = 0}^{L_1 - 1} \frac{e^{i \psi_{n_3}}}{\bigl(\ell_y \log 2 + \log z_3(\psi_{n_3})\bigr) \bigl(z_3(\psi_{n_3}) - \widetilde{y}\bigr)} + O(2^{-2 P_1}).$$

   - *Rotated Laplace integral for $v_1 := z_1(\theta_{n_1}) \widetilde{d} - \widetilde{h}$.* Factoring out $e^{i \theta_{n_1}}$ gives

     $$e^{-i \theta_{n_1}} v_1 = \widetilde{d} \Bigl(1 + e^{-i \theta_{n_1}} \bigl(1/2 - \widetilde{h} / \widetilde{d}\bigr)\Bigr).$$

     Since $\widetilde{d} \in [1, 2)$ and $|1/2 - \widetilde{h} / \widetilde{d}| < 1/2$, we use $|\arg(1 + \zeta)| \le \arcsin(1/2) = \pi / 6$ for $|\zeta| \le 1/2$ to obtain

     $$\mathrm{Re}\bigl(e^{-i \theta_{n_1}} v_1\bigr) \ge \frac{1}{2}, \qquad \bigl|e^{-i \theta_{n_1}} v_1\bigr| \le 3, \qquad \bigl|\arg\bigl(e^{-i \theta_{n_1}} v_1\bigr)\bigr| \le \frac{\pi}{6}.$$

     Hence the rotated Laplace integral converges absolutely, and substituting $t = e^\tau$ with integrand $f(\tau) := \exp(\tau - e^\tau e^{-i \theta_{n_1}} v_1)$ yields

     $$v_1^{-1} = e^{-i \theta_{n_1}} \int_0^\infty \exp\bigl(-t e^{-i \theta_{n_1}} v_1\bigr) \mathrm{d} t = e^{-i \theta_{n_1}} \int_{-\infty}^{\infty} f(\tau) \mathrm{d} \tau.$$

     On the strip $|\mathrm{Im} \tau| \le \pi / 4$, the phase obeys $|\arg(e^\tau e^{-i \theta_{n_1}} v_1)| \le 5 \pi / 12 < \pi / 2$, so $f(\tau)$ is analytic with uniform horizontal-line $L^1$ norm, for every $|b| \le \pi / 4$,

     $$\int_{-\infty}^{\infty} |f(u + i b)| \mathrm{d} u \le \int_{-\infty}^{\infty} e^u \exp\Bigl(-\frac{1}{2} \cos\frac{5 \pi}{12} \cdot e^u\Bigr) \mathrm{d} u = \frac{2}{\cos(5 \pi / 12)} = O(1)$$

     and obeys $|f(\tau)| \le e^\tau \exp(-e^\tau / 2)$ on $\mathbb{R}$. Truncating to the half-open interval $\tau \in [-3 P_1, \log(6 P_1))$ on the mesh $\tau_\nu := -3 P_1 + \nu \eta$ with integer node count $L_0 := c_0 P_1^2$ (for a sufficiently large fixed integer $c_0 \ge 1$) and step $\eta := (3 P_1 + \log(6 P_1)) / L_0 = \Theta(1 / P_1)$ leaves continuous and discrete tails bounded by

     $$\int_{-\infty}^{-3 P_1} e^\tau \mathrm{d} \tau = e^{-3 P_1}, \qquad \int_{6 P_1}^{\infty} e^{-t / 2} \mathrm{d} t = 2 e^{-3 P_1}, \qquad \eta \sum_{\nu < 0 \text{ or } \nu \ge L_0} |f(\tau_\nu)| = O(e^{-3 P_1}),$$

     where the omitted endpoint $\tau_{L_0} = \log(6 P_1)$ contributes $\eta |f(\log(6 P_1))| \le 6 P_1 \eta e^{-3 P_1} = O(e^{-3 P_1})$. Combining the imported infinite-mesh real-line strip error $O(e^{-\pi^2 / (2 \eta)})$<sup>[Trefethen_Weideman_2014](references.md#references::ref::Trefethen_Weideman_2014)</sup> with these truncated tails, retaining the $L_0$ nodes $t_{\nu_1} := e^{\tau_{\nu_1}} \in (0, 6 P_1)$ ($0 \le \nu_1 < L_0$) incurs total finite-mesh error $O(e^{-\pi^2 / (2 \eta)} + e^{-3 P_1}) = O(2^{-2 P_1})$.

   - *Rotated Laplace integrals for $v_2 := z_2(\phi_{n_2}) - \widetilde{m}$ and $v_3 := z_3(\psi_{n_3}) - \widetilde{y}$.* On the dyadic box, the top bits $m_{\ell_m} = 1$ and $y_{\ell_y} = 1$ are fixed, so write $\widetilde{m} = 1 + \delta_m$ with $\delta_m := \sum_{j = 0}^{\ell_m - 1} m_j 2^{j - \ell_m} \in [0, 1)$, giving $v_2 = (e^{i \phi_{n_2}} + 1/2) - \delta_m$, and analogously $\widetilde{y} = 1 + \delta_y$ with $\delta_y := \sum_{j = 0}^{\ell_y - 1} y_j 2^{j - \ell_y} \in [0, 1)$, giving $v_3 = (e^{i \psi_{n_3}} + 1/2) - \delta_y$. Rotating by $e^{-i \phi_{n_2}}$ yields

     $$\mathrm{Re}\bigl(e^{-i \phi_{n_2}} v_2\bigr) \ge \frac{1}{2}, \qquad \bigl|e^{-i \phi_{n_2}} v_2\bigr| \le \frac{3}{2}, \qquad \bigl|\arg\bigl(e^{-i \phi_{n_2}} v_2\bigr)\bigr| \le \frac{\pi}{6},$$

     together with $\mathrm{Re}(e^{-i \phi_{n_2}} (z_2(\phi_{n_2}) - 1)) = 1 + (1/2) \cos \phi_{n_2} \ge 1/2 > 0$. Therefore the exact same half-open truncation $[-3 P_1, \log(6 P_1))$ and $L_0 = c_0 P_1^2$ nodes apply to $v_2^{-1}$ and $v_3^{-1}$ with error $O(2^{-2 P_1})$, and each outer shift factor $\exp(-t_{\nu_2} e^{-i \phi_{n_2}} (z_2(\phi_{n_2}) - 1))$ has modulus at most $e^{-t_{\nu_2} / 2} \le 1$, with the identical bound for $v_3$ at $t_{\nu_3}$.

   - *Assembly and error budget.* Let $\mathcal{Q}(\ell)$ consist of all tuples $\sigma = (n_1, n_2, n_3, \nu_1, \nu_2, \nu_3, k)$ with $0 \le n_a < L_1$ and $0 \le \nu_a < L_0$ ($a \in \{1, 2, 3\}$) together with $k \in \{-1, 0, \dots, \ell_d\}$, where $k = -1$ indexes the constant term $1 - 2^{-\ell_d - 1}$ in [d_tilde_expand](#quadrature_engine::eq::d_tilde_expand) and $0 \le k \le \ell_d$ indexes the signed bitwise terms, giving $|\mathcal{Q}(\ell)| = L_1^3 L_0^3 (\ell_d + 2) = O(M P_1^9)$.

     Since each Laplace weight satisfies $t_{\nu_a} \eta = O(1)$ ($a \in \{1, 2, 3\}$), the Cauchy weights in [cauchy_exp](#quadrature_engine::eq::cauchy_exp) and [cauchy_invlog](#quadrature_engine::eq::cauchy_invlog) are $O(1)$, and the Cauchy weight in [cauchy_log](#quadrature_engine::eq::cauchy_log) is $O(M)$, every combined outer scalar obeys $|\lambda_\sigma| = O(M)$. Choosing the fixed integers $c_1, c_0 \ge 1$ in $L_1 = c_1 P_1$ and $L_0 = c_0 P_1^2$ sufficiently large ensures that multiplying the three approximations yields total error $O(M \cdot 2^{-2 P_1}) \le 2^{-P_1}$ for all $M \ge 16$ and $P_1 \ge 20 M$.

2. **Partial-product growth bound.**
   Expanding the Laplace exponentials in binary gives, for $0 \le j \le \ell_d$,

   $$\alpha_{\sigma, j}^{(d)} = \exp\bigl(-t_{\nu_1} e^{-i \theta_{n_1}} z_1(\theta_{n_1}) 2^{j - \ell_d}\bigr), \qquad \alpha_{\sigma, j}^{(h)} = \exp\bigl(t_{\nu_1} e^{-i \theta_{n_1}} 2^{j - \ell_d}\bigr),$$

   setting both to $1$ for $j > \ell_d$ and negating $\alpha_{\sigma, k}^{(d)}$ on the $k$-th sub-term ($0 \le k \le \ell_d$) of [d_tilde_expand](#quadrature_engine::eq::d_tilde_expand). For $m$ and $y$, set

   $$\alpha_{\sigma, j}^{(m)} := \exp\bigl(t_{\nu_2} e^{-i \phi_{n_2}} 2^{j - \ell_m}\bigr) \quad (0 \le j < \ell_m), \qquad \alpha_{\sigma, j}^{(y)} := \exp\bigl(t_{\nu_3} e^{-i \psi_{n_3}} 2^{j - \ell_y}\bigr) \quad (0 \le j < \ell_y).$$

   Set $\alpha_{\sigma, j}^{(m)} := 1$ for $j \ge \ell_m$ and $\alpha_{\sigma, j}^{(y)} := 1$ for $j \ge \ell_y$. Because $|z_1(\theta_{n_1})| \le 3/2$, $\sum_{j = 0}^{\ell_d} 2^{j - \ell_d} < 2$, $\sum_{j = 0}^{\ell_m - 1} 2^{j - \ell_m} < 1$, $\sum_{j = 0}^{\ell_y - 1} 2^{j - \ell_y} < 1$, and $t_{\nu_a} < 6 P_1$ ($a \in \{1, 2, 3\}$), we obtain

   $$\prod_{j = 0}^{M - 1} \max\bigl(1, |\alpha_{\sigma, j}^{(d)}|\bigr) \max\bigl(1, |\alpha_{\sigma, j}^{(h)}|\bigr) \le \exp\bigl(6 P_1 \cdot (3/2 + 1) \cdot 2\bigr) = \exp(30 P_1),$$

   while each of $m$ and $y$ contributes at most $\exp(6 P_1)$, giving a joint upper bound $\exp(42 P_1) = 2^{O(P_1)}$.

3. **Polynomial-time approximability.**
   Every $\lambda_\sigma$ and every bitwise factor is an explicit elementary expression in $\pi$, $\log 2$, $\exp$, and $\log$ whose arguments have magnitude $O(P_1)$ and stay bounded away from all branch cuts and poles by absolute constants. Standard Taylor-series evaluation with argument reduction computes each value to additive error $2^{-P_2}$ in $\mathrm{poly}(M, P_1, P_2)$ bit time and space. $\blacksquare$

---

<a id="quadrature_engine::lem::matrix_chain"></a>`lem::matrix_chain` << [mtm_btn::def::mtm](mtm_btn.md#mtm_btn::def::mtm), [mtm_btn::def::btn](mtm_btn.md#mtm_btn::def::btn), [mtm_btn::as::btn_oracle](mtm_btn.md#mtm_btn::as::btn_oracle)

**Lemma (Linear-Precision CRT Block-Grouped Matrix-Chain Contraction).**
Fix integers $r \ge 1$ and $C_1, C_2, C_3 \ge 1$, and let $M \ge 16$ and $s \ge r M$ be integers. Suppose a uniformly polynomial-time evaluable bipartite indicator BTN<sup>[btn](mtm_btn.md#mtm_btn::def::btn)</sup> $\mathcal{N}_0 = (G_0, \{T_v\})$ with $\{0, 1\}$-valued local tensors has support $\mathcal{D} := \mathcal{D}(\mathcal{N}_0)$ obeying $|\mathcal{D}| \le 2^{C_1 r M}$, $|E(G_0)| = O(s)$, and $\Delta(G_0) \le \lceil s^{9/10} \rceil$.

Let $(e_1, \dots, e_K)$ be $1 \le K \le 8 r M$ distinct designated edges of $G_0$ (with assigned bits $x_t := x(e_t) \in \{0, 1\}$) whose ordered edge list is computable from the instance description in $\mathrm{poly}(s)$ bit time and space, and let $w_1, \dots, w_K \in \mathbb{C}$ satisfy $\prod_{t = 1}^K \max(1, |w_t|) \le 2^{C_2 r^2 M}$. For any integer accuracy parameter $1 \le P_1 \le C_3 r M$, set the per-factor rounding precision
$$P_0 := P_1 + (C_1 + 2 C_2 + 10) r^2 M + \lceil \log_2(2 K) \rceil.$$
If a single deterministic MTM<sup>[mtm](mtm_btn.md#mtm_btn::def::mtm)</sup>, given the instance description and $1 \le t \le K$, approximates $w_t$ to additive error $2^{-P_0 - 3}$ in $\mathrm{poly}(s)$ bit time and space, then under [btn_oracle](mtm_btn.md#mtm_btn::as::btn_oracle) (invoked solely at linear modulus precision $O(s)$), a deterministic MTM computes a dyadic approximation $\widehat{S} \in 2^{-K P_0} (\mathbb{Z} + i \mathbb{Z})$ satisfying
$$\Biggl| \widehat{S} - \sum_{x \in \mathcal{D}} \prod_{t = 1}^K w_t^{x_t} \Biggr| \le 2^{-P_1}$$
in bit time $2^{O(s / \sqrt{\log s})}$ and working space $\mathrm{poly}(s)$ bits, with implied constants depending only on $r$, $C_1$, $C_2$, $C_3$, the graph-size constant of $\mathcal{N}_0$, and the polynomial time and space bounds of the uniform base-network, edge-list, and weight evaluators.

**Proof.**

1. **Uniformly scaled exact integer numerators.**
   Represent each complex number $u + i v \in \mathbb{C}$ ($u, v \in \mathbb{R}$) by the multiplicative $2 \times 2$ real matrix

   $$\Phi(u + i v) := \begin{pmatrix} u & -v \\ v & u \end{pmatrix},$$

   whose first column is $(u, v)^\top$. Approximate each $w_t$ to additive error $2^{-P_0 - 3}$ in $\mathrm{poly}(s)$ bit time and space, so $2^{P_0} \mathrm{Re}(w_t)$ and $2^{P_0} \mathrm{Im}(w_t)$ are known to additive error at most $1/8$, and round each approximation to a nearest integer $u_t, v_t \in \mathbb{Z}$, breaking ties deterministically (rounding half upward). Setting $\widehat{w}_t := (u_t + i v_t) 2^{-P_0}$ gives $|u_t - 2^{P_0} \mathrm{Re}(w_t)| \le 5/8$, $|v_t - 2^{P_0} \mathrm{Im}(w_t)| \le 5/8$, and

   <a id="quadrature_engine::ineq::w_round"></a>`ineq::w_round`
   $$|\widehat{w}_t - w_t| \le \frac{5 \sqrt{2}}{8} 2^{-P_0} < 2^{-P_0}.$$

   Define $A_t(0) := 2^{P_0} I_2$ and $A_t(1) := \Phi(u_t + i v_t) = 2^{P_0} \Phi(\widehat{w}_t)$ for $1 \le t \le K$. Because every $x \in \mathcal{D}$ carries the same Hamming-weight-independent global factor $2^{K P_0}$, the exact integer numerators

   <a id="quadrature_engine::eq::matrix_contractions"></a>`eq::matrix_contractions`
   $$Z_\beta := \sum_{x \in \mathcal{D}} \bigl(A_K(x_K) \cdots A_1(x_1)\bigr)_{\beta, 0} \in \mathbb{Z} \qquad (\beta \in \{0, 1\})$$

   satisfy

   $$Z_0 + i Z_1 = 2^{K P_0} \sum_{x \in \mathcal{D}} \prod_{t = 1}^K \widehat{w}_t^{x_t}.$$

   By [w_round](#quadrature_engine::ineq::w_round), $|\widehat{w}_t| \le \max(1, |w_t|) (1 + 2^{-P_0})$. Since $K 2^{-P_0} < 1/2$, we obtain

   <a id="quadrature_engine::ineq::hat_prod"></a>`ineq::hat_prod`
   $$\prod_{t = 1}^K \max\bigl(1, |\widehat{w}_t|\bigr) \le (1 + 2^{-P_0})^K 2^{C_2 r^2 M} \le e^{1/2} 2^{C_2 r^2 M} < 2 \cdot 2^{C_2 r^2 M}.$$

   Setting the signed reconstruction bit-budget $P_{\mathrm{rec}} := K P_0 + (C_1 + 2 C_2 + 10) r^2 M = O(r^3 M^2)$, the signed integers in [matrix_contractions](#quadrature_engine::eq::matrix_contractions) satisfy

   <a id="quadrature_engine::ineq::Z_bound"></a>`ineq::Z_bound`
   $$|Z_\beta| \le 2^{K P_0} |\mathcal{D}| \cdot 2^{C_2 r^2 M + 1} \le 2^{K P_0 + (C_1 + C_2) r^2 M + 1} < 2^{P_{\mathrm{rec}} - 2}.$$

2. **CRT block-grouped reduction to linear modulus precision.**
   To compute $Z_0$ and $Z_1$ using only linear modulus precision $P_{\mathrm{lin}} = O(s)$ in [btn_oracle](mtm_btn.md#mtm_btn::as::btn_oracle), scan integers sequentially by trial division in $\mathrm{poly}(P_{\mathrm{rec}}) = \mathrm{poly}(s)$ bit time and space to generate the first $N_{\mathrm{CRT}} := P_{\mathrm{rec}} + 1$ primes $q_1 < q_2 < \dots < q_{N_{\mathrm{CRT}}}$.

   Since every prime is at least $2$, their product obeys $Q_{\mathrm{CRT}} := \prod_{m = 1}^{N_{\mathrm{CRT}}} q_m \ge 2^{P_{\mathrm{rec}} + 1} > 2^{P_{\mathrm{rec}}}$; by Chebyshev's prime counting bound<sup>[Montgomery_Vaughan_2007](references.md#references::ref::Montgomery_Vaughan_2007)</sup>, the largest prime satisfies $q_{N_{\mathrm{CRT}}} = O(P_{\mathrm{rec}} \log(P_{\mathrm{rec}} + 2)) = \mathrm{poly}(s)$, so every prime $q$ in the list obeys $\log_2 q = O(\log s)$.

   Fix $\beta \in \{0, 1\}$ and a prime $q$ from this list. Partition the $K \le 8 r M = O(s)$ matrix sites into $B := \lceil K / b_{\mathrm{blk}} \rceil = O(s / \log s)$ contiguous blocks $I_1, \dots, I_B$ of size at most $b_{\mathrm{blk}} := \lceil \log_2 s \rceil$.

   Tap each distinct edge $e_t$ of $\mathcal{N}_0$ via a degree-$3$ fanout vertex and at most two degree-$2$ equality subdivisions from part 1 of [basic_gadgets](mtm_btn.md#mtm_btn::lem::basic_gadgets) so all tapped copies lie on the side opposite to the block vertices, and introduce $B - 1$ Boolean state edges $\xi_1, \dots, \xi_{B - 1} \in \{0, 1\}$, subdivided once if needed for bipartiteness (with fixed boundary states $\xi_0 = 0$ and $\xi_B = \beta$).

   For each block $j \in \{1, \dots, B\}$, place a vertex incident to the at most $b_{\mathrm{blk}}$ tapped bit edges $\{e_t : t \in I_j\}$ and boundary states $(\xi_{j - 1}, \xi_j)$, with local tensor

   $$T_j^{(q)}\bigl(x|_{I_j}, \xi_{j - 1}, \xi_j\bigr) := \Biggl(\Biggl(\prod_{t \in I_j}^{\leftarrow} A_t(x_t)\Biggr)_{\xi_j, \xi_{j - 1}} \bmod q\Biggr) \in \{0, 1, \dots, q - 1\},$$

   where the ordered product multiplies $A_t(x_t)$ from largest to smallest $t \in I_j$ modulo $q$ and returns its unique nonnegative residue in $[0, q - 1]$, while all base vertices of $\mathcal{N}_0$ keep entries in $\{0, 1\}$.

   The resulting bipartite network $\mathcal{N}_{q, \beta}$ has edge count $|E(\mathcal{N}_{q, \beta})| = |E(G_0)| + O(K + B) = O(s)$ and, since $s \ge r M \ge 16$ implies $b_{\mathrm{blk}} + 2 = \lceil \log_2 s \rceil + 2 \le \lceil s^{9/10} \rceil$, maximum degree $\Delta(\mathcal{N}_{q, \beta}) \le \max(\Delta(G_0), b_{\mathrm{blk}} + 2, 3) \le \lceil s^{9/10} \rceil$.

   Evaluating any block tensor multiplies at most $b_{\mathrm{blk}}$ explicit $2 \times 2$ integer matrices modulo $q$ (with entries reduced modulo $q$ from $(u_t, v_t)$ in $\mathrm{poly}(s)$ time), so the family $\{\mathcal{N}_{q, \beta}\}$ is uniformly polynomial-time evaluable.

   Because every base entry lies in $\{0, 1\}$ and every block entry lies in $[0, q - 1]$, the exact unreduced nonnegative integer contraction $Z_{\mathrm{unred}}^{(q, \beta)} \in \mathbb{Z}_{\ge 0}$ satisfies

   $$0 \le Z_{\mathrm{unred}}^{(q, \beta)} \le |\mathcal{D}| \cdot 2^{B - 1} \cdot q^B \le 2^{C_1 r M + B (1 + \lceil \log_2 q \rceil)}.$$

   Since $B = O(s / \log s)$ and $\log_2 q = O(\log s)$ give $B (1 + \lceil \log_2 q \rceil) = O(s)$, setting the discrete integer precision

   $$P_{\mathrm{lin}} := C_1 r M + B \bigl(1 + \lceil \log_2 q \rceil\bigr) + 2 = O(s)$$

   obeys the linear-precision hypothesis $1 \le P_{\mathrm{lin}} \le C' s$ of [btn_oracle](mtm_btn.md#mtm_btn::as::btn_oracle). Invoking [btn_oracle](mtm_btn.md#mtm_btn::as::btn_oracle) over $\mathbb{Z} / 2^{P_{\mathrm{lin}}} \mathbb{Z}$ therefore recovers $Z_{\mathrm{unred}}^{(q, \beta)}$ without wrap-around, and reducing modulo $q$ gives $Z_{\mathrm{unred}}^{(q, \beta)} \equiv Z_\beta \pmod q$ because expanding the $B - 1$ state sums over $\xi_1, \dots, \xi_{B - 1}$ reproduces [matrix_contractions](#quadrature_engine::eq::matrix_contractions) modulo $q$.

3. **CRT reconstruction and telescoping error bound.**
   Iterating over all $N_{\mathrm{CRT}} = P_{\mathrm{rec}} + 1 = \mathrm{poly}(s)$ primes $q$ and reconstructing $Z_\beta \bmod Q_{\mathrm{CRT}}$ via the Chinese Remainder Theorem in $\mathrm{poly}(s)$ bit time and space determines the unique signed integer $Z_\beta \in (-2^{P_{\mathrm{rec}} - 1}, 2^{P_{\mathrm{rec}} - 1})$ by [Z_bound](#quadrature_engine::ineq::Z_bound) and $Q_{\mathrm{CRT}} > 2^{P_{\mathrm{rec}}}$. Total bit time across all $2 N_{\mathrm{CRT}}$ oracle calls is $2 N_{\mathrm{CRT}} \cdot 2^{O(s / \sqrt{\log s})} = 2^{O(s / \sqrt{\log s})}$ in $\mathrm{poly}(s)$ working space.

   Setting $\widehat{S} := 2^{-K P_0} (Z_0 + i Z_1) \in 2^{-K P_0} (\mathbb{Z} + i \mathbb{Z})$ recovers $\sum_{x \in \mathcal{D}} \prod_{t = 1}^K \widehat{w}_t^{x_t}$ exactly. Finally, for each $x \in \mathcal{D}$, telescoping across $1 \le j \le K$ and using [w_round](#quadrature_engine::ineq::w_round) and [hat_prod](#quadrature_engine::ineq::hat_prod) (since the index sets $t < j$ and $t > j$ are disjoint) gives

   $$\Biggl| \prod_{t = 1}^K \widehat{w}_t^{x_t} - \prod_{t = 1}^K w_t^{x_t} \Biggr| \le \sum_{j = 1}^K \Biggl(\prod_{t < j} |\widehat{w}_t|^{x_t}\Biggr) |\widehat{w}_j - w_j| \Biggl(\prod_{t > j} |w_t|^{x_t}\Biggr) \le 2 K \cdot 2^{C_2 r^2 M - P_0}.$$

   Summing over all $|\mathcal{D}| \le 2^{C_1 r M} \le 2^{C_1 r^2 M}$ configurations and substituting $P_0$ yields

   $$\Biggl| \widehat{S} - \sum_{x \in \mathcal{D}} \prod_{t = 1}^K w_t^{x_t} \Biggr| \le 2 K \cdot 2^{(C_1 + C_2) r^2 M - P_0} \le 2^{-P_1 - 10 r^2 M} < 2^{-P_1},$$

   completing the proof. $\blacksquare$

---

<a id="quadrature_engine::lem::rounding"></a>`lem::rounding` << [mtm_btn::def::mtm](mtm_btn.md#mtm_btn::def::mtm)

**Lemma (Exact Rational Rounding via Least Common Multiples).**
Let $r \ge 1$, $M \ge 1$ be integers, and write $L_t := \mathrm{lcm}(1, 2, \dots, t)$ (applied at $t = M'$ in search and at $t = M$ in affine counting).

1. *(Size and computability.)* One has $L_M \le 2^{2 M}$, and a deterministic MTM<sup>[mtm](mtm_btn.md#mtm_btn::def::mtm)</sup> computes $L_M$ in $\mathrm{poly}(M)$ bit time and space.
2. *(Unique recovery.)* If $S \in \mathbb{Q}$ and $\widehat{S} \in \mathbb{C}$ satisfy $L_M^r S \in \mathbb{Z}$ and $|\widehat{S} - S| \le 1 / (4 L_M^r)$, then (with $\mathrm{round}(\cdot)$ denoting nearest-integer rounding)

   $$S = L_M^{-r} \mathrm{round}\bigl(L_M^r \mathrm{Re}(\widehat{S})\bigr).$$

**Proof.**

1. **Size and computability.**
   Take integers $1 \le a \le b$ and a prime $p$ with maximal power $p^c \le a + b$. Either $p^c \le b$ (so $p^c \mid L_b$), or $b < p^c \le a + b \le p b$, so $p^{c - 1} \mid L_b$ and adding $a, b < p^c$ creates a base-$p$ carry into position $c$, giving $p \mid \binom{a + b}{a}$ by Kummer's theorem; hence $L_{a + b} \mid L_b \binom{a + b}{a}$.

   Strong induction from $L_1 = 1$ and $L_2 = 2$, using $\binom{2 m}{m} \le 4^m$ and $\binom{2 m + 1}{m} \le 4^m$, yields

   $$L_M \le 4^M = 2^{2 M}$$

   for all $M \ge 1$ (cf. Chebyshev's estimate in [Montgomery_Vaughan_2007](references.md#references::ref::Montgomery_Vaughan_2007)). Computing $L_M$ iteratively via $\ell_1 := 1$ and $\ell_m := \ell_{m - 1} \cdot m / \gcd(\ell_{m - 1}, m)$ for $2 \le m \le M$ performs $M - 1$ Euclidean GCD and multiplication steps on $O(M)$-bit integers, taking $\mathrm{poly}(M)$ bit time and space.

2. **Unique recovery.**
   Because $S \in \mathbb{R}$, we have $|\mathrm{Re}(\widehat{S}) - S| \le |\widehat{S} - S| \le 1 / (4 L_M^r)$, so

   $$\bigl|L_M^r \mathrm{Re}(\widehat{S}) - L_M^r S\bigr| \le \frac{1}{4} < \frac{1}{2}.$$

   Since $L_M^r S \in \mathbb{Z}$, rounding $L_M^r \mathrm{Re}(\widehat{S})$ to the nearest integer recovers $L_M^r S$ uniquely, and dividing by $L_M^r$ returns $S$ exactly. $\blacksquare$
