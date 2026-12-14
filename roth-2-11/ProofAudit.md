# The two-elevenths candidate: detailed proof audit and Lean dependency map

**Status.** This is a human-readable mathematical reconstruction for review, not a certificate, a claim of priority, an external referee report, or a claim that the full theorem has been checked by Lean. The check found no fatal mathematical gap in the specified candidate. The explicit constants below are deliberately loose and were derived here, not copied from the packet. Each unsigned estimate remains subject to verification. The target improves a quantitative bound in Roth's theorem itself; it does not determine the true order of the four-term colouring function.

## Source and target

[Problem #160](https://www.erdosproblems.com/160) concerns the least number $h(N)$ of colours on $[N]=\{1,\ldots,N\}$ such that every $x,x+d,x+2d,x+3d\in[N]$, $d\ge1$, has at least three colours. Let $r_3(N)$ be the largest size of a subset of $[N]$ with no $x,x+d,x+2d$ for $d\ge1$. All logs are natural. The two targets are

1. $\exists c>0,\exists N_0,\forall N\ge N_0,\ r_3(N)\le N\exp(-c(\log N)^{2/11})$.
2. $\exists c'>0,\exists N_1,\forall N\ge N_1,\ h(N)\ge\exp(c'(\log N)^{2/11})$.

The proof below works with **all** admissible colourings, not the colours of a selected construction. Only step 9 uses colourings.

The [GitHub summary, log 33](https://github.com/555tery/quandle-orbit-series/issues/135#issuecomment-7682550696) states the candidates accurately but omits their proof. The actual [Max packet posted to issue #135](https://github.com/555tery/quandle-orbit-series/issues/135#issuecomment-7682770411) has SHA-256 a8eca02b571fb1c080a55313b0b12d10580812d79b236e374c793036cbfed744. Its two key documents match the originals byte for byte:

* Roth-multilevel-2-11.md: a819359dc9972a8fe4caf34c97e0639850d6790d0ea656b77f97db6eac038729.
* E160-max-Roth-audit.md: 629604467f5e63a7fafb62a5a1f68a4831e34045ef362fb8b9db0166c68297ad.

Use the **first** document's parameters consistently. The second uses a different, compatible proof: first sift degree $21q$, tolerance $1/q$, phase loss $11s/q$, heavy restart threshold $4\lambda$; below these are $q,30/q,100s/q,8\lambda$. In particular, $q\ge1000$ alone is insufficient to infer $1-30/q\ge0.999$. Use $q\ge30000$. The inequality with a further $(\log\log N)^{1/11}$ gain mentioned in log 33 needs an extra unproved sifting estimate and is not included here.

The literature provides methods, not a shortcut to the target. See [Raghavan, §4 and Appendix A](https://arxiv.org/pdf/2603.27045v3), [Bloom and Sisask](https://arxiv.org/abs/2302.07211), [Kıral on the spectral split](https://aixiv.online/abs/2611.03316). The calculation below proves the ingredients needed here directly rather than invoking a Roth bound with a smaller exponent.

## 1. Finite model, volume and regularization

Work in $G=\mathbb Z/n\mathbb Z$ for odd $n$, with normalized counting measure, normalized convolution and Fourier transform, and unnormalized sums over characters. Write $\beta_U=|U|/n$, $\mu_U=1_U/\beta_U$, $\widetilde f(x)=f(-x)$, $f\circ g=f*\widetilde g$ for real functions. Thus $\mu_U$ has mean one and $\widehat\mu_U$ is an average over $U$. Only nonempty sets are normalized.

Write $B(\Lambda,\rho)=\{x:\forall\gamma\in\Lambda,\ |1-\gamma(x)|\le\rho\}$, $d=\max(1,|\Lambda|)$, and $B_t=B(\Lambda,t\rho)$. The triangle inequality gives $B_s\pm B_t\subseteq B_{s+t}$. Use $0<\rho\le1$ for each regular base, allowing its dilates to be larger. A regular base satisfies
$$
 \left||B_{1+u}|/|B|-1\right|\le 100d|u|
 \qquad(|u|\le1/(100d)).
$$
The following elementary argument avoids any ambiguity about the metric defining regularity:

* Cover each character circle by at most $8/\rho$ intervals of angle length at most $\rho$. The differences of points in the same product cell lie in $B$. Subtract one point from the largest nonempty cell to get $|B|\ge n(\rho/8)^d$.
* For $0<a\le b\le1.1$, the principal argument of a character on $B(\Lambda,b)$ lies in $[-\pi b/2,\pi b/2]$, since $|1-e^{ix}|\ge2|x|/\pi$ for $|x|\le\pi$. Partition each interval into at most $5b/a$ pieces of length at most $a$. The same difference argument gives $|B(\Lambda,b)|/|B(\Lambda,a)|\le(5b/a)^d$.
* For any $0<r\le1$, put $F(x)=\log|B(\Lambda,r e^x)|$ on $[-\log2-0.02,0.02]$. It is increasing and has variation at most $d\log(10e^{0.04})<2.35d$. Some $x\in[-\log2,0]$ has $|F(x+v)-F(x)|\le20d|v|$ for all $|v|\le0.02/d$. Otherwise, for each such $x$ take its bad closed interval between $x$ and $x+v$. Open concentric doubles cover $[-\log2,0]$; take a finite subcover. Greedily select a longest remaining original interval and discard all intersecting intervals. Every doubled discarded interval lies in the concentric quadruple of the selected one that removed it. The selected intervals are disjoint, so their lengths sum to less than $2.35/20$, contradicting $\log 2\le4\cdot2.35/20$. With $v=\log(1+u)$ this gives regularity at radius $r e^x\in[r/2,r]$, since $|v|\le1.02|u|$ and $|e^y-1|\le2|y|$ for $|y|\le0.21$.

## 2. Density step and its positive moment

Start with any nonempty three-progression-free $A_0\subseteq G$ (equation $x+y=2z$ has only $x=y=z$), $\alpha_0=|A_0|/n$. Fix
$$
 L=\left\lceil\max\{10^{16},\log(2/\alpha_0)\}\right\rceil,\quad
 \kappa=10^{-12},\quad C_0=256,\quad M=10^9,\quad \delta=10^{-3}.
$$
At each step $A\subseteq B$ is a translate of a subset of $A_0$, $B$ regular and $\alpha=|A|/|B|\ge\alpha_0$. Start with the trivial character and $\rho=1$. Take two successive regular contractions $B_1,B_2$ with radii each between $\kappa/(2d)$ and $\kappa/d$ times its parent's radius.

If any translate of either has density at least $(1+10^{-6})\alpha$, pass to this translate's intersection with $A$ and translate back. Otherwise a single centre gives both densities at least $(1-10^{-4})\alpha$: the average over centres in $B_{1+\kappa/d}$ (a dilation of $B$) is $|A|/|B_{1+\kappa/d}|\ge(1-10^{-7})\alpha$ by regularity and $A-B_i\subseteq B_{1+\kappa/d}$. For each $i$ the bad proportion is at most $(10^{-6}+10^{-7})/(10^{-4}+10^{-6})<1/2$. Translate $A$ by minus that centre.

Put $A'=A\cap B_1$, $a=|A'|/|B_1|$, $\beta=\beta_{B_1}$, $E=2\cdot B_2$, $C=2\cdot(A\cap B_2)$. Doubling is an automorphism and preserves regularity, rank and radius by changing the defining characters. We have $a\ge0.9999\alpha\ge e^{-L}$. Stop if $a^2|B_1|\le4$. Otherwise
$$
 \beta(\mu_{A'}*\mu_{A'})(x)=1/(a^2|B_1|)<1/4\qquad (x\in C)
$$
since $B_2\subseteq B_1$ and the only representation of $2z$ is $z+z$.

Let $B_+=(B_1)_{1+10\kappa/d}$, $f=\mu_{A'}-\mu_{B_+}$. Let $D$ be a regular contraction of $E$ by a factor in $[\kappa/(2d),\kappa/d]$. Define
$$
 H_i=D_{1-\kappa/d+i\kappa/(d L^2)}\quad (0\le i\le L^2),
 \qquad \nu=\mu_{H_0}\circ\mu_{H_0}.
$$
All $H_i$ are inside $D$; $|H_0|\ge0.99|D|$. Choose $D_0$ regular inside $D$ with relative radius in $[\kappa/(80dL^2),\kappa/(40dL^2)]$. Then $H_i+10(D_0-D_0)\subseteq H_{i+1}$, including all partial sums, whenever $i<L^2$.

Both $E$ and $\operatorname{supp}\nu\subset E_{2\kappa/d}$ lie in $(B_1)_{2\kappa/d}$: use $|1-\gamma(2x)|\le2|1-\gamma(x)|$ and the contraction defining $B_2$. On this region $\mu_{\pm A'}*\mu_{B_+}=1/\beta_{B_+}$ and $\beta/\beta_{B_+}^2\le \mu_{B_+}*\mu_{B_+}\le1/\beta_{B_+}$ because $B_1\subseteq B_+\cap(x-B_+)$. Regularity gives $1\le\beta_{B_+}/\beta\le1+10^{-9}$. Thus $|\beta(f*f)|\ge1/2$ on $C$, and, with $F=\beta(f\circ f)$ and $\varphi=\beta(\mu_{A'}\circ\mu_{A'})$, one has $|\varphi-(1+F)|\le0.001$ on $\operatorname{supp}\nu$. In addition $0\le\varphi\le1/a$ and $\varphi$ is even.

Since $\mu_E\le2\mu_{E_{1+2\kappa/d}}*\nu$, the even integer $p=2L$ satisfies
$$
 \mathbb E_G \nu F^p\ge\tfrac12\,\mathbb E_G \mu_E|\beta(f*f)|^p
 \ge \tfrac12(1-10^{-4})\alpha\, 2^{-p}\ge4^{-p}.
$$
For the first inequality expand the integral of $(\beta(f*f))^p$ against each translate of $\nu$ in characters. Taking absolute values replaces every $\widehat f^2$ by $|\widehat f|^2$ and removes the translation phase, while $\widehat\nu\ge0$. This gives exactly the corresponding $F^p$ integral against $\nu$. For any integer $j\ge0$, $\mathbb E_G\nu F^j\ge0$ by the same nonnegative Fourier coefficients. Taking $r=16p$ and using $\binom{16p}p\ge16^p$ in the binomial expansion of $(1+F)^r$ gives
$$
 (\mathbb E_G\nu\varphi^r)^{1/r}\ge4^{1/16}-0.001>1.08.
$$

## 3. Two separate sifts

For nonempty $U,V$ write $Q=(\mathbb E_{x\in U,y\in V}\varphi(x-y)^q)^{1/q}$, $q\ge1$ integral. Assume $Q\ge1$. There are subpairs of relative sizes at least $a^q/4$ on both sides for which **either one of the following**, as requested, holds:

1. At most $4(1-\eta)^q$ of pairs have $\varphi(x-y)<(1-\eta)Q$, for any preassigned $0<\eta<1$.
2. The mean is at least $(1-4/q)Q$.

Indeed, intersect both sides with the same $q$ independent random translates of $A'$. For surviving fractions $z_1,z_2$, the mean of each is $(a\beta)^q$; the mean of $z_1z_2$ is $(a^2\beta Q)^q$, by counting surviving pairs. Weight outcomes proportionally to $z_1z_2$. Each event $z_i<a^q/4$ now has probability at most $(a^q/4)\mathbb E z_{3-i}/\mathbb E z_1z_2\le1/4$. The weighted expected bad fraction is bounded by $(1-\eta)^q$. Alternatively the weighted expected mean deficit $(1-\varphi/Q)_+$ is at most $1/q$ since $(1-t)_+t^q\le1/q$ for $t\ge0$ (for $t\le1$ use the geometric sum). Markov's inequality for the selected third event leaves positive weight after all three exclusions.

Use (1) on $H_0,H_0$ with $q=r,\eta=0.005$. The moment above is $Q$ by the definition of $\nu$. Obtain a pair of mean $\lambda\ge1.05$ with costs $\ell(Z)=\log(2|D|/|Z|)\le C_0 L^2$ each: $\ell(Z)\le\log(8/0.99)+rL$. A single subsequent sift costs at most $2Lq+\log4$ per side.

## 4. Selection with threshold levels and controlled restarts

A phase starts with a pair of mean $\lambda$ and maximum cost $F_0\le 2C_0L^2$. The index $i$ counts expansions across all phases of this density step; both sets lie in $H_i$. Write $R_1=e^{\delta\sqrt L}, R_2=e^{\delta\sqrt L\log L}$. For $\lambda<R_1$ take $q=\lceil\sqrt L\rceil$; for $R_1\le\lambda<R_2$ take $q=\lceil\sqrt L/\log L\rceil$. For the heavy case $\lambda\ge R_2$ see below. During a nonheavy phase $q$ is fixed, $30000\le q\le 2\sqrt L$. Put
$$
 v=ML^2/q,\quad w=10Lq,\quad\eta=30/q,\quad
 b=\lambda e^{-100\Sigma/q},
$$
where $\Sigma$ is the sum of indices $s$ of expansions already completed **in this phase**, initially zero. Maintain cross mean at least $b\ge0.995\lambda$. Reorder the pair so $\ell(U)\ge\ell(V)$. Evenness preserves the mean. Sift by (1) with degree $q$ (power mean $Q\ge b>1$), obtaining $W_1,W_2$ with at least $1-10^{-8}$ of differences in $S=\{\varphi\ge(1-\eta)b\}$, since $4e^{-30}<10^{-8}$. If one side has self-mean $\mathbb E_{x,y\in W_j}\varphi(x-y)>8b$, restart with two copies of that side. The new phase mean exceeds $4\lambda$.

Otherwise both self-means are at most $8b$. Put $p(x)=\mathbb P_{y\in W_2}(x-y\in S)$, $P_s=\{x\in H_{i+1}:p(x)\ge e^{-s}\}$ for integers $1\le s\le q$. If no $|P_s|>e^{vs}|W_1|$, proceed to sampling. Otherwise choose such an $s$. For $P_s,W_2$ the $q$-moment root is at least $e^{-s/q}(1-\eta)b>1$, justified below **before** the next sift. Apply (2), obtaining a new pair with mean at least
$$
 (1-4/q)e^{-s/q}(1-30/q)b\ge e^{-100s/q}b
$$
by $\log(1-x)\ge-2x$ for $0\le x\le1/2$ and $s\ge1$. Increment $i$ by one and $\Sigma$ by $s$.

**Why the loop is legal and finite.** Before reordering the new pair its costs are at most $\ell(U)-vs+w,\ell(V)+w$. Indeed the first side expands by a factor $>e^{vs}$ between two sifts, and the two sifts cost at most $4Lq+2\log4$. As $w\le v/8$, the sum of costs drops by at least $vs/2$. Consequently, for each prefix of completed expansions,
$$
 \Sigma\le4F_0/v\le 8C_0q/M,\qquad
 b/\lambda\ge e^{-800C_0/M}>0.995.
$$
The smaller current cost is at most $F_0$ since the sum is at most $2F_0$. The more expensive side decreases on expansion, the other ends at most $F_0+w$. Thus the maximum never exceeds $F_0+w$ until the next sift. After that sift both costs are at most $F_0+2w\le3C_0L^2$. For any proposed expansion $vs<\ell(W_1)$ since $P_s\subseteq D$. Hence $s/q<3C_0/M$ and $e^{-s/q}(1-\eta)b\ge e^{-3C_0/M}0.999\cdot0.995\cdot1.05>1$. This uses only the completed prefix and the proposed set size.

On a restart the new phase's maximum rises by at most $2w$ relative to the preceding phase's initial maximum. The two regimes have at most $1+\delta\sqrt L/\log 4$ and $1+\delta\sqrt L\log L/\log 4$ phases respectively. Hence $\sum_{\rm phases} q\le2\sqrt L+2\sqrt L/\log L+4\delta L/\log4<0.004L$ over nonheavy phases. Thus their total restart cost is at most $20L\sum q<0.08L^2$. This excludes a first violation of $F_0\le2C_0L^2$. The number of expansions is at most $\sum\Sigma\le(8C_0/M)\sum q<L^2-1$. The argument applies to every prefix and excludes a first failure of the buffer bound $i+1\le L^2$.

**Heavy case.** If $\lambda\ge R_2$, stop expanding, use (1) with $q_c=30000$ and $\eta=0.001$, and restart with the offending side duplicated if either self-mean exceeds $8\lambda$. There are at most $1+2L/\log8$ such sifts because $\varphi\le1/a\le e^L$. At exit take $b=\lambda$ and $S=\{\varphi\ge0.999b\}$. In all regimes the following hold:
$$
 \ell(W_j)\le10^6L^2,\quad \mathbb E_{x,y\in W_j}\varphi(x-y)\le8b,\quad
 \mathbb E_{x\in W_1} p(x)\ge1-10^{-8},\quad
 \varphi\ge0.999b\,1_S.
$$
For the heavy cost, $2C_0L^2+(1+2L/\log 8)(2Lq_c+\log4)<10^6L^2$. The nonheavy cost remains at most $3C_0L^2$.

## 5. Sampling, including the tail outside the last level

Put $\epsilon=10^{-6}$ and $m=\lceil64 v/\epsilon^3\rceil$ in a nonheavy regime. For independent uniform samples $Y=(y_1,\ldots,y_m)$ from $W_2$ let $p_Y(x)$ be the empirical fraction satisfying $x-y_j\in S$. At each fixed $x$, the failure probability for $|p_Y(x)-p(x)|>\epsilon$ is at most $2e^{-\epsilon^2m/4}$. Indeed for a centred Bernoulli variable $Z$, $|Z|\le1$ and $\mathbb E e^{uZ}\le1+u^2\le e^{u^2}$ for $|u|\le1$, using $e^z\le1+z+z^2$ on $[-1,1]$. Apply Markov to both exponential signs with $u=\epsilon/2$.

If $p(x)\le e^{-s}$ for integer $s\ge1$, the bound improves to $2e^{-\epsilon^3 s m/8}$. For $s\le2/\epsilon$ use the previous estimate. Otherwise only an upward error is possible and it requires at least $\epsilon m$ successes. A union bound over subsets of the sample positions gives $2^m e^{-s\epsilon m}\le e^{-s\epsilon m/2}$.

Count failures on **all** of $H_{i+1}$, splitting into $P_1$, $P_{s+1}\setminus P_s$ ($1\le s<q$), and the complement of $P_q$. Dividing the expectation by $|W_1|$, the three contributions are bounded by
$$
 2e^{v-\epsilon^2m/4},\quad
 2\sum_{s=1}^{q-1}e^{(s+1)v-8sv},\quad
 2e^{3C_0L^2-8qv}.
$$
Their sum is at most $4e^{-7v}+2e^{-6v}/(1-e^{-7v})<\epsilon/2$, using $v\ge10$ and $qv=ML^2$. In the heavy regime take $m=\lceil64\cdot10^6L^2/\epsilon^3\rceil$ and use the uniform tail directly on $H_{i+1}$, whose size is at most $e^{10^6L^2}|W_1|$. In every regime at least half the tuples have at most $\epsilon |W_1|$ erroneous points in the complete buffer. Call these tuples good. No union bound over dependent shifts is used.

## 6. Collision selection and ten compensated shifts

Every good tuple plus a common $t\in D_0$ lies in $H_{i+1}^m\subseteq D^m$. Some common image $Z$ has a set of witnesses $X=\{t\in D_0:Z-t\text{ is good}\}$ satisfying
$$
 \xi=|X|/|D_0|\ge\tfrac12(|W_2|/|D|)^m.
$$
This is ordinary fibre counting, since fixing $t$ determines the entire tuple. For $t,t'\in X$,
$$
 p_{Z-t}(x)=p_{Z-t'}(x+t-t').
$$
Over a translate of $W_1$ that lies, both before and after the shift, inside $H_{i+1}$, the mean change in $p$ is bounded in absolute value by $4\epsilon$. Each of the two error sets pulls back injectively and has at most $\epsilon|W_1|$ points; off their union the total error is at most $2\epsilon$, and everywhere it is at most one. All partial sums of ten shifts in $X-X$ satisfy the buffer condition. Therefore the success probability after any ten such shifts is at least $1-10^{-8}-40\epsilon$.

Set $\psi=(\mu_X\circ\mu_X)^{*10}$ and $K=\varphi*\mu_{W_1}*\widetilde\mu_{W_2}$. Evenness of $\varphi$ matches the sign in the value at zero. Then
$$
 (\psi*K)(0)\ge0.999 b(1-10^{-8}-40\epsilon)\ge0.998b,\qquad
 \sum_\gamma|\widehat K(\gamma)|\le8b.
$$
Indeed, $\widehat\varphi=\beta|\widehat\mu_{A'}|^2\ge0$ and the squared factors in the weighted Cauchy–Schwarz bound for $\widehat K$ sum to the two self-means. Also $\widehat\psi=|\widehat\mu_X|^{20}$, so outside $\Omega=\{\gamma:|\widehat\mu_X|\ge1/2\}$ the suppressed mass is at most $8\cdot2^{-20}b$.

## 7. Local spectrum lemma and the two increment routes

Let $Y\subseteq D'$ have relative density $\xi>0$ in a regular Bohr set of rank $d$, radius $\rho$. For $0<\theta,\tau\le1$ let $t=\lceil8\theta^{-2}\log(4/\xi)\rceil$. There is a regular Bohr set $B_*\subseteq D'$ of rank at most $d+t$ and radius at least $10^{-18}\rho\tau/(d^2t)$ on which $|1-\gamma(x)|\le\tau$ for every $\gamma$ with $|\widehat\mu_Y(\gamma)|\ge\theta$.

To see this take a regular $D_1$ with relative radius in $[\kappa/(2dt),\kappa/(dt)]$. Select a maximal subfamily of the indicated characters with no nonempty signed sum of distinct members in $\operatorname{Spec}_{1/2}(D_1)=\{|\widehat\mu_{D_1}|\ge1/2\}$, writing characters additively. If there are $t$ members, form their product
$$
 P=\prod_\gamma(1+(\theta/2)\operatorname{Re}(w_\gamma\gamma))
$$
with phases giving real-part average at least $\theta$ on $Y$. By $\log(1+x)\ge x-x^2$ for $|x|\le1/2$ and Jensen, $\mathbb E_Y P\ge e^{t\theta^2/4}>4/\xi$. On the other hand $\mu_{D'}\le2\mu_{D'_{1+\kappa/d}}*\mu_{D_1}^{*t}$ by the support and regularity. Only the empty term contributes to the constant coefficient. Every other term is attenuated by at least the factor $2^{-t}$ in this average and the sum of absolute coefficients before attenuation is at most $(3/2)^t$. Nonnegativity of $P$ yields $\mathbb E_Y P\le(2/\xi)(1+(3/4)^t)\le4/\xi$, a contradiction.

By maximality every required character is a signed sum of at most $t$ selected ones plus an element of $\operatorname{Spec}_{1/2}(D_1)$ (the latter set is symmetric and includes zero). For such a residual character $\chi$ and $x\in(D_1)_{10^{-4}\tau/d}$, translation of the average of $\chi$ over $D_1$ changes it by at most $200\cdot10^{-4}\tau$ by regularity on either side. Since $|\widehat\mu_{D_1}(\chi)|\ge1/2$, we have $|1-\chi(x)|\le0.04\tau$. Add the selected frequencies to the original ones, use the smaller of the last radius and $\tau/(2t)$, then regularize at a loss of at most two. The claimed rank, radius and character control follow.

Use $\tau=10^{-4}$ in each application. The direct route applies the lemma to $X\subseteq D_0$ with $\theta=1/2$. Fourier inversion bounds the change on averaging $\psi*K$ over $B_*$ by $(8\tau+16\cdot2^{-20})b$. Also on this same Bohr set, writing $E_X=\beta\sum_{\gamma\in\Omega}|\widehat\mu_{A'}|^2$, Parseval gives
$$
 \beta\|\mu_{A'}*\mu_{B_*}\|_\infty
 \ge \beta\|\mu_{A'}*\mu_{B_*}\|_2^2
 \ge (1-\tau)^2 E_X .
$$
The first inequality uses nonnegativity and mean one.

Only in the first regime, if $E_X\le T=\sqrt L$, instead apply the lemma to $W_1\subseteq D$ with $\theta=10^{-4}/T$. Within $\Omega$ the now uncontrolled frequencies have total absolute smoothed mass at most $\theta E_X\le10^{-4}$ since $|\widehat\mu_{W_2}|\le1$. This costs at most an extra $2\cdot10^{-4}$ on averaging.

In either route the total loss is below $0.0011 b$, since $b\ge0.995\cdot1.05>1$. All other factors are probability densities, so
$$
 \beta\|\mu_{A'}*\mu_{B_*}\|_\infty
 \ge(\mu_{B_*}*\psi*K)(0)\ge0.9969b.
$$
The maximal relative density of $A'$ on a translate of $B_*$ is $a\beta\|\mu_{A'}*\mu_{B_*}\|_\infty$. This gives a density multiplier at least $0.996b>1.01$ relative to $\alpha$, at least $0.99R_1$ in the second regime and at least $0.99R_2$ in the heavy regime. In the first regime above $T$ the direct route additionally gives a multiplier at least $0.99\sqrt L$. It suffices that the new set is a translated subset of the old one; the new Bohr frequencies need not contain the old ones after the doubling automorphism.

## 8. Explicit rank and radius accounting

The collision estimate gives $\log(4/\xi)\le\log8+10^6 mL^2$. Both nonheavy sample sizes are bounded by $10^{29}L^2/q$, the heavy sample size by $10^{26}L^2$. The cheap route uses $\ell(W_1)\le10^6L^2$ instead. Thus the following loose estimates hold; the counts use the product of density gains being at most $1/\alpha_0\le e^L$.

| Outcome | Upper bound on rank increase | Upper bound on count |
|---|---:|---:|
| Initial local gain | 0 | $2\cdot10^6 L$ |
| First, low mass | $10^{40}L^3$ | $2\cdot10^6 L$ |
| First, high mass | $10^{40}L^{7/2}$ | $3L/\log L$ |
| Second | $10^{40}L^{7/2}\log L$ | $2000\sqrt L$ |
| Heavy | $10^{40}L^4$ | $2000\sqrt L/\log L$ |

The **total** step count is at most $2\cdot10^6L$, using $\log(1+10^{-6})\ge5\cdot10^{-7}$. In particular the iteration terminates. Each prefix has rank at most $10^{47}L^{9/2}/\log L$, since $(\log L)^2\le\sqrt L$. The four regular contractions through $D_0$ lose at most a factor $640d^4 L^2/\kappa^4$; the local spectrum lemma costs at most $10^{18}d^2 t/\tau$ with $t\le10^{40}L^4$. Thus every new radius is at least $10^{-120}(dL)^{-6}$ times its predecessor. The terminal choice of $B_1$ also satisfies this. No internal sift or restart reduces the radius. Including the last contraction,
$$
 \log(1/\rho_{\rm end})\le
 3\cdot10^6 L (120\log10+6(47\log10+5.5\log L))
 \le2\cdot10^8L\log L.
$$
At termination $|B_1|\le4/a^2\le4e^{2L}$, and the volume estimate gives
$$
 \log n\le\log4+2L+d_{\rm end}\log(8/\rho_{\rm end})
 \le10^{56} L^{11/2}.
$$
Equivalently, **$(\log n)^2\le10^{112} L^{11}$**. The squared version uses only integer powers; this is a convenient proof-assistant interface.

## 9. Return to the integers and to the colouring problem

Embed a nonempty three-progression-free $A_0\subseteq [N]$ in $G=\mathbb Z/(2N+1)\mathbb Z$. No new progression appears: $|x+y-2z|\le2N-2<2N+1$. If $\log N\ge10^{145}$, the bound in step 8 forces $L>10^{16}$. Hence
$$
 \log(N/|A_0|)\ge\log(1/\alpha_0)-\log3
 > L-1-\log6 \ge L/2
 \ge 10^{-11}(\log N)^{2/11}.
$$
For the last inequality use $(10^{56})^{2/11}<2\cdot10^{10}$. The empty set obeys the cardinality bound directly. This proves target 1 in the reconstruction with $c=10^{-11}$.

Let $J=\lceil 2N/3\rceil$. For a progression $x,x+d,x+2d\in[J]$ with $d>0$, $x+3d\le J+\lfloor(J-1)/2\rfloor\le N$ (check $N$ modulo three). If a colour occurs on a whole such triple, its extension has at most two colours. Every colour class on $[J]$ is therefore three-progression-free; $J\le k\, r_3(J)$ for any admissible $k$-colouring. If $\log N\ge10^{146}$, then $\log J\ge(\log N)/2\ge10^{145}$. Hence $\log k\ge10^{-11}(\log J)^{2/11}\ge5\cdot10^{-12}(\log N)^{2/11}$. This proves target 2 in the reconstruction.

## Dependency and verification boundary

To certify the result, the proof assistant must connect the following implications, with no imported hypothesis asserting an unproved arrow:

1. Finite cyclic model, regularization and volume → common shift or local increment.
2. Missing nontrivial progressions → positive localized correlation moment → initial pair.
3. Two finite sifts → phase invariant → legal expansion or restart → narrow levels or heavy case.
4. Sample tails and finite count → good tuples → large common fibre → ten valid shifts.
5. Convolution mass and Fourier identities → local spectral control → density gain with the stated costs.
6. Iteration terminates → rank/radius bound → cyclic squared-log inequality.
7. Interval embedding → integer Roth bound → colouring lower bound.

A Lean theorem that assumes the Roth bound, the final budget, or the existence of the requisite density increments establishes only the corresponding implication. Compilation and an axiom check on such an implication do not turn its premise into a theorem. The log thresholds above were chosen for straightforward checking, not practical finite performance.

