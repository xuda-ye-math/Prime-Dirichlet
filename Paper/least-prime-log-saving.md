# A logarithmic saving for the least prime: the remaining exceptional classes

Put $q=N$, $h=\varphi(q)$, $L=\log(2q)$, and let $p(q,a)$ be the least prime in the reduced class $a$. All logarithms in this note are natural unless a base is displayed. Fix $0<\eta<2$ and put $X=h^2L^{2-\eta}$. For each modulus we obtain

$$
 \#\{a\in(\mathbb Z/q)^\times:p(q,a)>X\}\ll L^\eta .
$$

The implicit constant can be absolute for $q$ sufficiently large depending on $\eta$. A single exception forces simultaneous large, phase-aligned contributions from the low zeros of many high-conductor characters. The proof below localizes the required zeros to height $O(\log\log(3q))$. It does not eliminate the last exception.

We use the explicit formula on the critical line for Dirichlet characters. The theorem for primitive Dirichlet characters is among the independently checked Lean statements in [Sutherland's verification record, items 4–5](https://math.mit.edu/~drew/grh/). Thus this input can be supplied as a theorem in the sense used in this project. The estimates derived below are paper-and-pencil consequences. The exceptional-set argument is the classical smoothed variance method. See [Sardari, §1.3](https://arxiv.org/pdf/1802.06193#page=7) for the arithmetic-progression antecedent and [Lamzouri–Li–Soundararajan, §2](https://arxiv.org/pdf/1309.3595#page=5) for explicit-formula background.

## A fixed modulus and a rank bound

Choose a fixed nonnegative, nonzero smooth weight $w$ supported on a compact subinterval of $(0,1)$. Write $m_w=\int w(y)\,dy$ and set

$$
 S_a(x)=\sum_{p\equiv a\bmod q}\log p\, w(p/x),\qquad
 A_\chi(x)=\sum_p \log p\,\chi(p)w(p/x),\qquad
 \mu=A_{\chi_0}(x)/h.
$$

For $q^{1/2}\le x\le q^3$, the smoothed explicit formula gives
$A_\chi(x)=\mathbf1_{\chi=\chi_0}m_w x+O_w(\sqrt{x}L)$, uniformly in $\chi$. To see this, write $W(s)=\int w(y)y^{s-1}dy$. The primitive nontrivial zeros contribute $-\sqrt{x}\sum_\rho x^{i\gamma}W(1/2+i\gamma)$. The weight decays faster than any fixed power of $1+|\gamma|$ and the number of zeros in a unit interval about $t$ is $O(\log(2q(2+|t|)))$. The trivial-zero and contour errors are harmless, as seen by shifting to $\Re s=-1/2$. Replacing the primitive character by its induced one costs $O(\log(2q)\log(2x))$, by summing powers of primes dividing $q$. Removing proper prime powers costs $O_w(\sqrt x)$, using Chebyshev's bound on $\sum_{p\le y}\log p$ first for squares and then for the higher powers. In particular $\mu\asymp_w x/h$ throughout this range for all sufficiently large $q$.

Orthogonality and Parseval give the exact identity and its consequence

$$
 V_w(x,q):=\sum_a|S_a(x)-\mu|^2
   =\frac1h\sum_{\chi\ne\chi_0}|A_\chi(x)|^2
   \ll_w xL^2,\qquad
 \#\{a:p(q,a)>x\}\ll_w \frac{h^2L^2}{x}.
$$

Each missed class contributes $\mu^2$ to the left. At $x=X$, the result in the introduction follows. More generally, the $j$-th largest of the $h$ least primes is $\ll h^2L^2/j$ for $1\le j\le h$: take $x=C h^2L^2/j$ with $C$ large enough that fewer than $j$ classes are missing. These scales are in the indicated range for large $q$, since $q/\varphi(q)\ll\log\log(3q)$. A uniform variance bound $V_w(x,q)\ll x L^{2-\delta}$ for some fixed $\delta>0$, even at a single $x\in[X/2,X]$ for each $q$, would eliminate every exception for any fixed $0<\eta<\min(\delta,2)$. This criterion concerns a narrow range of $x$. General conjectures for the variance over unrestricted $q,x$ have counterexamples at much smaller $q$ relative to $x$. See [Fiorilli–Martin](https://ems.press/journals/jems/articles/8095586).

## A low-height certificate forced by a missed class

Here the weight may vary with $q$. Fix a nonnegative smooth function $f$ of integral one supported in $[-1,-1/2]$, and put $b=1/8$, $J=\lceil2\log_2(2+L)\rceil$. Convolve $f$ on the real line with $J$ copies of the uniform probability measure on $[-b/J,b/J]$, obtaining $f_J$. Define $w_J(y)=y^{-1/2}f_J(\log y)$ for $y>0$, with Mellin transform $W_J$. The support remains in the fixed interval $[e^{-1-b},e^{-1/2+b}]\subset(0,1)$. Every fixed derivative of $f_J$ is bounded uniformly by the corresponding derivative bound for $f$. Also

$$
 m_J=\int w_J(y)\,dy=\int e^{v/2} f_J(v)\,dv
 \ \ge\ m_*:=e^{(-1-b)/2}>0 .
$$

At $s=1/2+it$ its transform is exactly

$$
 W_J(1/2+it)=\left(\int f(v)e^{itv}\,dv\right)
                 \left(\frac{\sin(bt/J)}{bt/J}\right)^J .
$$

Set $H=2J/b$. Beyond $|t|>H$ the second factor has magnitude at most $2^{-J}$. The first is $O_f((1+|t|)^{-2})$ by integration by parts. Counting zeros in unit intervals as above gives, uniformly in every character of conductor dividing $q$,

$$
 \sum_{|\gamma|>H}|W_J(1/2+i\gamma)|\ll_f 2^{-J}L=O_f(1/L).
$$

The smoothed explicit formula continues to apply uniformly. All constants needed on the shifted contour involve only finitely many derivatives on a common compact support. Let the zeros below be those of the inducing primitive character, including zeta zeros in the principal case, counted with multiplicity. Write

$$
 Z_\chi(x)=\sum_{|\gamma|\le H} x^{i\gamma}W_J(1/2+i\gamma).
$$

Then $|Z_\chi(x)|\ll_f L$. If $p(q,a)>X$, the prime-only weighted sum in class $a$ vanishes at every $x\in[X/2,X]$. Substitution of the explicit formula into character orthogonality yields

$$
 \frac1h\sum_\chi \Re\big(\overline{\chi(a)} Z_\chi(x)\big)
      =m_J\frac{\sqrt x}{h}+O_f(1).
$$

Indeed the prime-power removal contributes $O_f(1)$ after division by $\sqrt{x}$, and the imprimitive correction is $O(L\log(2x)/\sqrt{x})=o(1)$. This sign uses $-\sqrt x\,Z_\chi$ for the zero term. In particular, for every $x$ in this interval the average on the left is at least $(m_*/\sqrt2-o(1))L^{1-\eta/2}$.

Set $c=m_*/4$. Terms below $cL^{1-\eta/2}$ cannot account for this entire average. The uniform bound $|Z_\chi|\ll_f L$ forces at least $\gg_f h/L^{\eta/2}$ characters with

$$
 \Re\big(\overline{\chi(a)}Z_\chi(x)\big)>cL^{1-\eta/2}.
$$

For every fixed $0<\epsilon<1$ and integer $B\ge2$, the same lower bound remains after requiring conductor $>q^{1-\epsilon}$ and order $>B$. The discarded small-conductor characters number at most $\tau(q)q^{1-\epsilon}$, since conductors divide $q$. Characters of order at most $B$ number $O_B(1)^{\omega(q)+1}$ by the prime-power decomposition of the unit group (at most two cyclic factors at 2). Both counts are $o(h/L^{\eta/2})$.

Consequently, it suffices to show that for each $q,a$ there is even one $x\in[X/2,X]$ where the number of such high-conductor, high-order characters exceeding the displayed directional threshold is $o(h/L^{\eta/2})$, uniformly. The truncation height is $H=O(\log\log(3q))$, and the set of characters exceeding the threshold can depend on $x$. The missing input is this large-values estimate. Low truncation height alone does not give cancellation among the many zeros of each character in this range.

## Why individual bounds leave room for an exception

On a group of $h>1$ classes, take a hypothetical distribution of mass $t$ that gives zero to $a_0$ and $t/(h-1)$ to each other class. Every nonprincipal Fourier coefficient has modulus $t/(h-1)$. For $0<t\le X$ this is $O(\sqrt t\,L^{1-\eta/2})$, within the usual individual allowance $O(\sqrt t\,L)$. The distributions are nonnegative and monotone in the endpoint $t$. This example only describes the information retained by these inequalities. It makes no assertion about the actual prime counts.

[Kandhil–Languasco–Moree, Theorem 5](https://arxiv.org/pdf/2607.14515#page=8) obtain a much smaller horizon under an additional twisted zero pair-correlation hypothesis. That hypothesis remains an additional input. Neither the variance identity nor the low-height reduction above establishes a uniform logarithmic saving for all reduced classes.

## Adaptive scales within one dyadic interval

Write $\delta=\eta/2$, $A=\sqrt X/h=L^{1-\delta}$, $Y=\log X$ and $D=\log 2$. Keep the preceding $W_J$, $m_J$, and $H=O(\log L)$. Write $E_I(u)$ for the real, $\overline{\chi(a)}$-weighted family mean of the zero sum at $Xe^{-u}$ restricted to $|\gamma|\in I$, and $E=E_{[0,H]}$. If $a$ is missed up to $X$, then
$$
 E(u)=m_J A e^{-u/2}+O_f(1)\qquad (0\le u\le D).
$$
The error is uniform. The variation $e^{-u/2}$ carries extra information beyond a large value at the right endpoint.

**A finite-difference consequence.** For $r\ge1$ put $d=D/r$, $b_r=1-e^{-d/2}$ and use the $r+1$ scales $x_j=Xe^{-jd}$. The normalized difference with coefficients $(-1)^j\binom rj/b_r^r$ multiplies the pole profile by one and each zero by
$$
 K_r(\gamma)=\left(\frac{1-e^{-id\gamma}}{b_r}\right)^r .
$$
In particular every central zero vanishes exactly, with arbitrary multiplicity. The new main term is $m_J A$ and the error is $O_f((2/b_r)^r)$. For $|\gamma|\le t_0$ we have $|K_r(\gamma)|\le (3t_0)^r$ since $d/(1-e^{-d/2})<3$. Before differencing the sum of the absolute zero weights in each character is $O_f(L)$. Thus the entire inner band costs at most $O_f(L(3t_0)^r)$, uniformly in the class. For fixed $r$, an inner cutoff $t_0=L^{-\theta}$ with $r\theta>\delta$ makes this $o(A)$ without changing the logarithmic exponent in the large-values threshold.

A growing $r$ permits a substantially wider inner cutoff. Fix $0<\kappa<1-\delta$ and $B>\delta/\kappa$. For sufficiently large $q$ take
$$
 r=\left\lfloor\frac{\kappa\log L}{\log\log L}\right\rfloor,\qquad
 t_0=(\log L)^{-B}.
$$
Then $(2/b_r)^r=L^{\kappa+o(1)}=o(A)$ and $L(3t_0)^r=L^{1-B\kappa+o(1)}=o(A)$. Inverting the finite linear combination by the triangle inequality gives the following necessary condition for a missed class:
$$
 \max_{0\le j\le r}\,(-1)^j E_{(t_0,H]}(jd)
 \ \ge\ (m_*/2)A(b_r/2)^r
 \ =\ L^{1-\delta-\kappa+o(1)} .
$$
The signs arise from the difference. This is a lower bound at some grid point if a class is missed. An upper bound of smaller order at **all** these grid points (or for the normalized difference itself) would exclude that class. The price for removing the wider inner band is the loss $\kappa$ in the exponent of the necessary signal. For instance, when $0<\eta<1$, choose $\kappa=\delta=\eta/2$ and $B=2$. The required signal then has size at least $L^{1-\eta+o(1)}$ from ordinates between $(\log L)^{-2}$ and $O(\log L)$. This uses only scales in the stipulated dyad.

There is a useful variant if earlier prefixes may enter the test weight. Keep the external $x$ anywhere in $[X/2,X]$, but take differences at $x2^{-j}$ with $d=D$ fixed and $0\le j\le r$. Let $b_1=1-2^{-1/2}$, $R=2/b_1$ and $r=\lfloor\kappa\log L/\log R\rfloor$. All auxiliary endpoints exceed $X/L^{O(1)}$ up to a fixed factor; the same uniform explicit formula and $O_f(1)$ normalized error apply under the missing-class hypothesis there. The normalized error is $O_f(R^r)=O_f(L^\kappa)$. For each fixed $t_0<(b_1/D)R^{-\delta/\kappa}$ the entire band $|\gamma|\le t_0$ contributes $O_f(L(t_0D/b_1)^r)=o(A)$. This removes a fixed neighborhood of zero at the same power cost, using the stronger fact that a missed class is empty at every earlier prefix. The auxiliary endpoints for this variant can lie outside $[X/2,X]$.

### A coherent spectrum on the entire dyad

Here is an obstruction to proving the desired scale selection from ordinate locations and local counting information alone. It already occurs for the single test class $a=1$ and arbitrarily large prime $q$. This is an auxiliary model, with no Euler-product assumption. Use angular frequencies in the ordinate variable $t$. Take the reference density $(L+\log(2+|t|))/(2\pi)$ and perturb it to
$$
 d\nu(t)=\frac{dt}{2\pi}\left[L+\log(2+|t|)
     +2A\int_0^2 e^{-s/2}\cos((Y-s)t)\,ds\right].
$$
It is positive for sufficiently large $q$ since $A/L=L^{-\delta}\to0$. The perturbation has integral $O(A/(Y-2))=O(L^{-\delta})$ over **every** bounded interval, by integrating the cosine first. Relative to the reference it changes no Schwartz linear statistic whose Fourier transform is supported in $(-Y+2,Y-2)$. In particular for prime $q$,
$Y-2=2\log q+(2-\eta)\log L-2+O(1/q)>2\log q$ eventually. This last assertion describes the perturbation's Fourier support, not the accuracy or the lower-order terms of a density theorem for actual zeros.

Nevertheless, uniformly for $0\le u\le D$,
$$
 \int e^{i(Y-u)t}W_J(1/2+it)\,d\nu(t)=m_J A e^{-u/2}+O_f(1).
$$
Indeed the constant-density contribution vanishes by Fourier inversion and the support of $f_J$. The reference logarithm contributes $O_f(1)$ by absolute integration (integration by parts also gives $O_f(1/Y)$). Of the two exponentials from the cosine, the branch at $2Y-u-s$ gives zero by support. The other branch gives exactly
$$
 A\int_0^2 e^{-s/2}f_J(u-s)\,ds
   = A e^{-u/2}\int e^{v/2} f_J(v)\,dv ,
$$
because $u-\operatorname{supp}f_J\subset[0,2]$. Restricting to $|t|\le H$ costs $O_f(1/L)$ uniformly, by the same sinc tail as above. Thus the family signal reproduces the pole profile on the continuum of scales, including its change by a factor $\sqrt2$, while the counting perturbation on each ordinate interval tends to zero.

The continuous example can also be made discrete. For the $R_0=(q-3)/2$ conjugate pairs of nonreal characters, set $F(t)=\nu((0,t])$ on $t>0$. For pair $j=1,\ldots,R_0$, use both signs of
$$
 F^{-1}\!\left(n+(j-1/2)/R_0\right),\qquad n=0,1,\ldots .
$$
Each character has simple ordinates, no central zero, and counting discrepancy at most one on positive prefixes relative to $\nu$. Its conjugate has the reflected multiset. The family average has discrepancy $O(1/R_0)$ by interlacing. On $|t|\le H$ the total variation of $e^{i(Y-u)t}W_J(1/2+it)$, including the cutoff jumps, is $O_f(1+Y)$, by the uniform derivative and support bounds for $f_J$. Partial summation therefore changes the integral by $O_f((1+Y)/R_0)=o(1)$ uniformly in $u$. The two real characters have weight $O(1/q)$ and can retain their actual $O_f(L)$ zero sums. This verifies the obstruction for discreteness, conjugation symmetry, and ordinary local bounds as well. These discrete spectra have not been realized as zeros of Dirichlet $L$-functions. The construction rules out an inference from those particular inputs, and gives no counterexample to the desired arithmetic upper bound.

The remaining issue is to bound the actual character-weighted oscillation at angular frequencies near $\log X$ for an individual modulus and class. [Drappeau–Pratt–Radziwiłł](https://arxiv.org/abs/2002.11968) reach normalized support beyond $2$ after averaging over conductors in $[Q/2,Q]$. That averaging and the test functions in their result do not supply the estimate above. No uniform choice of a successful scale for actual zeros has been proved here.
