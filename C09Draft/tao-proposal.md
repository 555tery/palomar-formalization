# Draft proposal: Prime plateau constant for mixed van der Waerden numbers

## Description

For a prime p, let r_p(n) denote the maximum cardinality of a subset of
{1,...,n} containing no p-term arithmetic progression of positive step.
Define D(p) to be the first positive integer j for which
r_p(p(p-1)+j) > (p-1)^2.

Define the optimal lower asymptotic coefficient K_- as
liminf_{p -> infinity, p prime} D(p) ln(p)/p.
Equivalently, it is the supremum of c such that D(p) >= c p/ln(p)
for every sufficiently large prime p.

The companion upper coefficient K_+ is the corresponding limsup.
Whether K_-=K_+ remains open.

## Known bounds (draft; registration and source audit pending)

| Bound | Reference | Comments |
| --- | --- | --- |
| K_- >= 1/800 | [PrimePlateau2026] | Explicit lower bound in two_sided_wait. |
| K_+ < infinity | [PrimePlateau2026] | Uniform absolute upper bound; no numerical optimized coefficient claimed. |

Together these bounds give 0 < K_- <= K_+ < infinity. The normalizing
scale p/ln(p) is a theorem, not an assumption.

## Motivation

The plateau arises from the mixed van der Waerden family with one long
monochromatic progression and other colors constrained to singleton
classes. Maran et al. (2018), Conjecture 4.2, concerns a fixed offset
in this same plateau. The new asymptotic problem concerns the entire
unrestricted interval of offsets rather than the fixed offset alone.
A precise threshold correspondence is stated in the upstream
sharp_range theorem. The prime restriction and growing progression
length are essential to the formulation.

## References

- Maran, Reddy, Sharma, Tripathi (2018), Some Results on a Class of
  Mixed van der Waerden Numbers, Rocky Mountain J. Math. 48, 885–904.
  https://web.iitd.ac.in/~atripath/publications/mixed_van_der_Waerden.pdf
- [PrimePlateau2026] 555tery and igor9silva, research logs and external
  Lean development. Mathematical upper construction and lower strategy
  credited to 555tery in the pinned source; Lean formalization by igor9silva.
  https://github.com/igor9silva/open-math-agents/blob/d6daa9b524bfafebc25fcf1b134e06305f833095/research/erdos142/prime-row-rigidity/lean/OrdemDaEsperaNosPrimos.lean
  https://github.com/555tery/quandle-orbit-series/issues/84
  https://github.com/lefttosolve2/open-math-agents/pull/116939#issuecomment-7265059068

## Contribution notes

Drafted with AI assistance; human review, upstream licence/permission,
independent replay and Palomar submission remain pending. Do not submit
this draft as an independently verified result before these checks.
No claimed sharp numerical bounds or eponym.
