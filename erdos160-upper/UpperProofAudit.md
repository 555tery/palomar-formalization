# Erdős–Freud 160: independent audit of the thin-shell upper bound

Source checked: **Thin-shell-log-quarter.md**, SHA-256
`e37425ebb12b765082aee7fa36ca8045437b4ce90bbc4a4a05ba436e6a46c53c`.
All logs below are natural unless a base is written explicitly.

**Verdict.** I find no blocking gap in the stated *mathematical upper bound*.
Here are the details needed to justify the volume, net, carry, probability and
interpolation steps. This is a human-readable proof audit, not a certificate,
claim of priority, or claim to determine the exact asymptotics. It checks the
original fixed-span argument; an implementation can use different and more
elementary mixing matrices, scales and constants for the special case \(H=3\).

## 0. Claim and normalization

In the [modern formulation](https://www.erdosproblems.com/160), \(h(N)\)
is the least palette size with which each positive-step four-term progression
in \(\{1,\ldots,N\}\) receives at least three colours. In particular existence
of a map to a palette of size \(K\) proves \(h(N)\le K\); surjectivity is not
required. Indeed unused colours can just be discarded. The conventions agree
with [the formal-conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/160.lean).

A convention worth stating explicitly: [Erdős (1989), p.143](https://users.renyi.hu/~p_erdos/1989-35.pdf#page=12)
uses the **largest** number of partition classes forcing a 4-AP in the union
of some two classes. For \(N\ge4\), with nonempty classes and \(2\le k\le N\),
that number is \(h(N)-1\). In fact a bad 4-AP uses one or two classes and is
therefore contained in such a union. A successful partition can be refined
one class at a time to any larger number of classes up to \(N\). Two classes
never suffice for \(N\ge4\), and singletons suffice. Thus the original and
modern thresholds are adjacent, **not identical**.

The packet proves the stronger statement for each fixed integer \(H\ge3\):
for all sufficiently large integers \(N\), a colouring with
\[
  \log K\le C_H(\log N)^{3/4}(\log\log N)^{1/4}
\]
has at most one unordered monochromatic pair among the terms in the interval
of any \(u+id\), \(0\le i\le H\), \(d\ne0\), \(u,d\in\mathbb Z\).
At \(H=3\), four terms taking at most two colours have either a triple or
two disjoint equal-colour pairs. This proves the claimed upper bound on \(h\).
The converse implication to the full arbitrary-span claim is not needed.
The Lean challenge specializes to \(H=3\) and to positive steps, which is
sufficient since negative steps reverse such progressions.

## 1. Integer grid and the carry check

Take an integer \(k\to\infty\), and put
\[
 \mu=k^{-2},\qquad c=10^{-4},\qquad n=10^8k^2,\qquad
 m=\lceil k\log k\rceil,\quad D=mn,\quad q=1+H!\,4^k,\quad P=q^D.
\]
Use the \(D\) base-\(q\) digits \(z(x)\) of \(x-1\) for \(1\le x\le P\).
Colour first by \(\|z(x)\|^2\) and, in every digit \(w\), by the four tags
\[
  w\bmod H!,\quad \lfloor 4Hw/q\rfloor,\quad
  \lfloor\log_\gamma(w+1)\rfloor\bmod(2H^2+1),\quad
  \lfloor\log_\gamma(q-w)\rfloor\bmod(2H^2+1),\qquad \gamma=1+1/H .
\]
This is the digit device of [Davis–Codex, §2](https://itsdavis.com/solved-conjectures/results/ruzsa-uniform-progressions/coloring/#2-keeping-equal-pairs-affine-in-digits).
The last two tags prohibit an ordered ratio in \([\gamma,1+2H]\) for
the corresponding arguments: Bernoulli gives \(\gamma^{2H^2}\ge1+2H\),
so that the floors differ by an integer between 1 and \(2H^2\), inclusive.

At one digit, assume that the still-unprocessed integers on the marked
positions belong to an affine progression of integer intercept and slope.
This is initially true. Equal tags force the digit difference within each
equal-colour pair to have absolute value \(<q/(4H)\) and to be divisible by
\(H!\). For three positions \(a<b<c'\) of one colour the congruence
\[
 (b-a)(w_{c'}-w_a)\equiv(c'-a)(w_b-w_a)\pmod q
\]
is an equality because both sides have absolute value \(<q/4\). Thus the
digit values lie on one line of integer slope \(h=(w_b-w_a)/(b-a)\).

For disjoint pairs write \((a,b),(c',e)\) with \(a<b,\ c'<e,\ a<c'\).
No order between \(b\) and \(c'\) is initially assumed. Write \(s=b-a\),
\(t=e-c'\), \(f=c'-a\). Likewise
\(t(w_b-w_a)\equiv s(w_e-w_{c'})\pmod q\) is an equality, yielding a common
integer slope \(h\) on the two pairs. As \(s\mid H!\), \(\gcd(s,q)=1\),
so \(h\) equals the residual slope modulo \(q\), and
\(w_{c'}\equiv w_a+fh\bmod q\).
Reflecting all digits by \(w\mapsto q-1-w\) if necessary, suppose \(h\ge0\).
Reflection swaps the boundary tags and preserves the small-difference bounds;
one need not assume it preserves the actual interval numbers. If \(h=0\)
there is no carry; otherwise \(0<fh<q\). In the only possible carry case
\(w_{c'}=w_a+fh-q\). Put \(R_0=q-w_b\), \(B_0=w_{c'}+1\). They are positive
integers with
\[
 R_0+B_0=(f-s)h+1,\qquad
 (f-s)h/2\le\max(R_0,B_0)\le(f-s)h .
\]
In particular \(f>s\). If the maximum is \(R_0\), the forbidden ratio is
\(1+sh/R_0\) in the first pair; otherwise it is \(1+th/B_0\) in the second.
Indeed \(1\le s,t,f-s\le H\). Thus there is no carry between the two pairs.

Subtract the integer affine digit line from the residual progression. Its
slope difference is divisible by \(q\), by the congruence on the first pair
and the invertibility of its gap. The intercept difference is also divisible
by \(q\), by evaluating at any marked position. Dividing by \(q\) therefore
preserves the induction hypothesis. No assumption on the digits at unmarked
positions is needed. This also takes care of clipped or decreasing progressions.
After all digits, the marked vectors are \(z_i=z_*+i h\) for one
\(h\in\mathbb Z^D\), nonzero by injectivity of the digit representation,
with \(1\le\|h\|\le q\sqrt D\). The squared norm is a strictly convex
quadratic. Three equal values are impossible. Equality at two distinct
indices \(a,b\) forces \((a+b)\|h\|^2=-2\langle z_*,h\rangle\);
hence disjoint equal-norm pairs have equal index sums, and must be nested.
Relabel them \((a,e),(b,f)\) with \(a<b<f<e\).

## 2. Mixing and scale, with an explicit cap estimate

View the coordinates as \(m\) blocks of size \(n\). For any set of at most
\(m/16\) blocks the corresponding coordinate subspace has dimension
\(s\le D/16\). If \(s>0\), greedily form a maximal \(1/10\)-separated
set on its unit sphere. Disjoint open balls of radius \(1/20\) about the
chosen points fit in the radius \(21/20\) ball of this same subspace;
volume comparison bounds the size by \(21^s\), so the greedy process
terminates and gives a \(1/10\)-net. The zero subspace contributes nothing.
The union of all these nets has size at most \(2^m21^{D/16}\).

Here is a direct proof of a cap estimate, without a spherical-density
asymptotic. Take \(D\) independent columns uniform in the Euclidean unit
ball, and orthonormalize them by Gram–Schmidt. The exceptional linearly
dependent tuples have probability zero, since each proper linear subspace
has zero ambient volume and one can condition on the preceding columns.
The resulting orthogonal \(U\) has a left-invariant distribution, by
orthogonal invariance of the input and equivariance of Gram–Schmidt.
For fixed unit \(v\), the probability that
\(\langle Uv,w\rangle\ge0.9\) is constant over unit \(w\) by transitivity.
Average over \(w\) equal to the direction of an independent uniform point
of the unit ball (the origin is negligible). Conditional on \(U\), the
favourable cone inside that ball is contained, in coordinates with axis
\(Uv\), in the cylinder \([0,1]\times B_{D-1}(\sqrt{0.19})\).
The whole ball contains
\([-1/2,1/2]\times B_{D-1}(\sqrt{0.75})\). By Fubini and volume scaling,
the desired probability is at most
\[
 (\sqrt{0.19/0.75})^{D-1} < (3/5)^{D-1}.
\]
Thus all pairs of net points are simultaneously separated for some \(U\):
the union bound is \(2^{2m}21^{D/8}(3/5)^{D-1}=o(1)\), since \(n\ge16\)
implies \(2m\le D/8\) and \(42(3/5)^8<1\).

If a unit vector has fewer than \(m/16\) blocks of squared norm at least
\(c/m\), the squared mass off those blocks is at most \(c\). Its projection
on the selected blocks is nonzero and the distance to the normalized
projection is at most \(\sqrt{2-2\sqrt{1-c}}\le\sqrt{2c}\).
If both \(h/\|h\|\) and \(Uh/\|h\|\) have this defect, two net points
\(v,w\) obey \(\|Uv-w\|\le2(1/10+\sqrt{2c})<0.24\), implying
\(\langle Uv,w\rangle>0.9\), a contradiction. The same \(U\) works
for every \(h\), with a choice \(V\in\{I,U\}\) depending on \(h\).

For \(W=4^i\), choose \(i=\lfloor\log_4(k\|h\|/\sqrt D)\rfloor\).
It lies between \(-\lceil\log_4 D\rceil\) and
\(\lceil\log_4(kq)\rceil\), so there are \(S=O_H(k)\) possible scales and
\(W_{\min}^{-1}\le4D\). We have
\(\mu D\le\|h/W\|^2<16\mu D\).
In the chosen frame \(V\), at least \(m/16\) blocks therefore exceed
or equal the lower threshold \(c\mu n\). Fewer than \(m/32\) can exceed
\(512\mu n\), by summing their squared norms. At least \(m/32\) are
moderate, meaning
\(c\mu n\le\|(Vh/W)_j\|^2\le512\mu n\).

## 3. Finite centre families, including all error terms

Fix \(V,W\). Set \(u(z)=Vz/W\), \(r=\sqrt n\),
\(r_i=\sqrt{(1-c\mu/2)n}\), \(r_d=\sqrt{(1-c\mu)n}\) and
\(R=r+H\sqrt{512\mu n}\). All radius-\(R\) balls around the finitely
many block centres \(u(z)_j\) fit in one cube of positive finite volume.
If \(p\) is the fraction occupied by one radius-\(r\) ball, make
\(M=\lceil1000/p\rceil\) independent uniform draws in the cube for
each of \(L=\lceil e^m\rceil\) families and each of the \(m\) blocks,
all independent. Regard draws as indexed; coincident points do no harm.
Here \(1000\le Mp\le1001\). Boundaries have zero volume, so one may
strengthen goodness to excluding the **closed** radius-\(r_i\) ball.

* For a fixed vertex, family and block, the probability of missing the
  radius-\(r\) ball is at most \(e^{-Mp}\le e^{-1000}\); that of hitting
  the radius-\(r_i\) ball is at most
  \(Mp(1-c\mu/2)^{n/2}\le1001 e^{-c\mu n/4}=1001 e^{-2500}\).
  Their sum is \(<e^{-500}\). Block independence gives probability
  at least \((1-e^{-500})^m\ge e^{-m/2}\) that the family is good in
  every block. Family independence then bounds the probability that
  no family works by \(\exp(-e^{m/2})\).
* Declare a family dangerous at a vertex if at least \(m/32\) blocks
  have a centre in the radius-\(r_d\) ball. For a fixed block the chance
  is at most \(1001 e^{-c\mu n/2}<e^{-500}\). Union over subsets of
  \(\lceil m/32\rceil\) blocks bounds the chance of danger for one
  family by \(2^m e^{-500m/32}<e^{-14m}\). For \(J=kD\), union over
  \(J\)-subsets of families gives probability at most
  \(L^J e^{-14mJ}\le e^{-12mJ}\) of \(J\) or more dangerous families.
  If \(J>L\) the event is empty.
* The number \(Y\) of draws within distance \(R\) of any specified
  vertex-block in any specified family has binomial mean
  \(Mp(R/r)^n\le1001\exp(H\sqrt{512}\,n/k)\).
  With \(B=\lceil\exp((H\sqrt{512}+10)n/k)\rceil\), if \(B\le M\) union
  over \(B\)-subsets gives
  \(\Pr(Y\ge B)\le(\mathbb EY)^B/B!\le(e\mathbb EY/B)^B\le 2^{-B}\)
  for large \(k\). Here \(B!\ge(B/e)^B\) follows from the term of degree
  \(B\) in the series for \(e^B\). For \(B>M\) the event is empty.

Summing all errors gives the upper bound
\[
  2SP\left(\exp(-e^{m/2})+e^{-12mJ}+mL\,2^{-B}\right)=o(1).
\]
Indeed \(\log P=O_H(kD)=O_H(k^4\log k)\); \(e^{m/2}\) and \(B\)
outgrow that polynomial times \(\log k\), \(mJ/(kD)=m\to\infty\),
and \(\log L=O(m)\). No independence between different vertices is used.
Thus centres with the three required properties can be fixed simultaneously.

## 4. Local hashes and a single list across all scales

At every vertex and frame-scale choose a good family, and in each block
any of its indexed centres at distance at most \(r\); a nearest point
works but minimality is unnecessary. For each frame, scale, family and
block fix a table of \(F=\lceil10\log(2P)\rceil\) functions from its
centre indices to an alphabet of size \(2B\). Such tables can be chosen
to isolate the selected index from all other indices at distance at most
\(R\) for each relevant vertex. In one uniform function a fixed different
index collides with probability \(1/(2B)\); fewer than \(B\) competitors
give failure probability at most \(1/2\). With independent functions the
chance all fail at a vertex is at most \(2^{-F}\), and \(P2^{-F}<1\).
Choose tables separately for each group after fixing the centre indices.
Only a successful function's index and value, not the table, are stored.

Equality of two coarse labels includes equality of the family, function
index and value. If two block vectors have distance at most \(R-r\),
the second selected centre is in the first vector's radius-\(R\) ball,
so isolation at the first vertex forces an identical centre. This is a
**local** implication; it does not assert global injectivity.

Now fix just a vertex and frame. Across all \(S\) scales there are at most
\(SJ\) dangerous pairs (scale, family). For each, the set of blocks with
a radius-\(r_d\) hit occupies at least \(1/32\) of the blocks. A list of
\(\ell=\lceil32\log(2SJ)\rceil\) independent uniform block indices, with
replacement, misses any such set with probability \(\le e^{-\ell/32}\).
The union bound is at most \(1/2\); a successful list can be fixed
**separately at each vertex and frame**. In the colour store the ordered
list, and at its blocks store the coordinatewise floor of \(Vz/\eta\)
with \(\eta=c\mu W_{\min}/(16H)>0\). There is no division by the
currently selected \(W\) here. Equality of bins implies real differences
strictly below \(\eta\) in absolute value, including for negative entries.

The Lean modules **HashCover** and **LocalLabels** implement this part by
finite cardinality counting. Their interfaces use \(P<2^F\) and
\(SJ\exp(-\ell/32)<1\), allowing different roundings or larger budgets.

## 5. Excluding nested pairs

For nested pairs \((a,e),(b,f)\) choose the frame and scale in §2. In
each moderate block the outer separation is at most
\(H\sqrt{512\mu n}=R-r\), hence the outer vertices use a common centre
\(Z\) there and a common good family \(t\). Write \(y_i=u(z_i)_j\),
\(v=(Vh/W)_j\), \(\lambda=(b-a)/(e-a)\). The exact identity
\[
 \|y_b-Z\|^2=(1-\lambda)\|y_a-Z\|^2+\lambda\|y_e-Z\|^2
             -(b-a)(e-b)\|v\|^2
\]
gives \(\|y_b-Z\|^2\le n-2c\mu n\), since \(a<b<f<e\).
Thus the outer family \(t\) is dangerous at \(b\).

Use the list of \(b\) to hit the dangerous set of \(t\) at this scale;
the block \(j\) obtained **need not be moderate**. The colours at \(b,f\)
agree, so the same slot contains the same index and matching fine bins.
Therefore \((f-b)\|(Vh)_j\|\le\eta\sqrt n\), and hence
\(\|(Vh/W)_j\|\le c\mu\sqrt n/(16H)\). The distance from \(b\) to \(a\)
in this block is at most \(c\mu\sqrt n/16\). A centre within \(r_d\)
at \(b\) is strictly closer than \(r_i\) at \(a\), because
\[
 r_i-r_d=\frac{(c\mu/2)n}{r_i+r_d}\ge c\mu\sqrt n/4.
\]
This contradicts goodness at \(a\). Neither coincident choices of the
outer and inner families nor a moderate list hit were assumed.

## 6. Palette and interpolation

Each scalar coordinate bin belongs to an interval of at most
\(Q=2\lceil q\sqrt D/\eta\rceil+1\) integers, since
\(\|Vz\|=\|z\|\le q\sqrt D\). A palette size bound is
\[
 [H!\,4H(2H^2+1)^2]^D [D(q-1)^2+1]
 \left\{[L(2BF)^m]^S\,(m Q^n)^\ell\right\}^{2}.
\]
One has \(\log Q=O_H(k)\), \(\log L=O(m)\), \(\log F=O_H(\log k)\),
\(\log B=O_H(n/k)\), \(S=O_H(k)\), \(\ell=O_H(\log k)\).
Taking logs, the coarse part costs
\(O_H(km+km\log k+mn)=O_H(D)\), and the list part costs
\(O_H((\log m+nk)\log k)=O_H(D)\). The leading digit and norm terms
cost \(O_H(D+k+\log D)=O_H(D)\). Thus \(\log K\le C'_H D\).

Take the **least** integer \(k\) beyond a fixed validity threshold with
\(P(k)\ge N\). For sufficiently large \(N\), minimality implies
\(\log N>\log P(k-1)\gg_H k^4\log k\) and
\(\log\log N\gg\log k\). Since \(D\asymp k^3\log k\), this proves
\(D\ll_H(\log N)^{3/4}(\log\log N)^{1/4}\). Restriction to \([1,N]\)
preserves the property and requires no new colours. This establishes
the asserted bound, not a matching lower bound.

