# C-09 preparation (not yet a submission)

This draft lives on a separate branch so that the submitted C-96 commit and
its metadata remain unchanged. The draft modules are not included in the
C-96 Lake build.

## Exact result
For prime p, let r_p(n) be the maximum size of a subset of [1,n] avoiding
p-term arithmetic progressions of positive step. Set
D(p)=min{j>=1 : r_p(p(p-1)+j)>(p-1)^2}.
The principal claim is D(p)=Theta(p/ln p) along primes. The pinned external
proof states: for all sufficiently large prime p, p < 800 D(p) ln p and
D(p) ln p <= C p for some absolute natural C >= 1.

## Evidence and attribution
- [Final theorem, pinned upstream](https://github.com/igor9silva/open-math-agents/blob/d6daa9b524bfafebc25fcf1b134e06305f833095/research/erdos142/prime-row-rigidity/lean/OrdemDaEsperaNosPrimos.lean):
  Erdos142Adaptive.two_sided_wait and prime_wait_isTheta.
- [Exact threshold correspondence](https://github.com/igor9silva/open-math-agents/blob/d6daa9b524bfafebc25fcf1b134e06305f833095/research/erdos142/prime-row-rigidity/lean/LimiarDeMaranNoPlato.lean):
  plateau_anywhere, start_value and sharp_range.
- [Criterion on the finite interval](https://github.com/igor9silva/open-math-agents/blob/d6daa9b524bfafebc25fcf1b134e06305f833095/research/erdos142/prime-row-rigidity/lean/PlatoNoQuadradoPrimo.lean).
- [Lower bound with coefficient 1/800](https://github.com/igor9silva/open-math-agents/blob/d6daa9b524bfafebc25fcf1b134e06305f833095/research/erdos142/prime-row-rigidity/lean/EsperaDeOrdemPrimoSobreLog.lean).
- [555tery log 9](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7263675649):
  adaptive upper construction.
- [555tery log 11](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7264138925):
  lower continuation strategy.
- [External formalization report](https://github.com/lefttosolve2/open-math-agents/pull/116939#issuecomment-7265059068).
- Maran, Reddy, Sharma, Tripathi, Some Results on a Class of Mixed van der Waerden Numbers,
  Rocky Mountain J. Math. 48 (2018), 885–904, Conjecture 4.2.
  https://web.iitd.ac.in/~atripath/publications/mixed_van_der_Waerden.pdf

igor9silva authored the external formalization, whose header credits
555tery's upper construction and lower continuation strategy. This wrapper
draft is AI-assisted. Do not claim sole authorship or independent replay.

## Registration blockers
1. Confirm upstream licence and permission/maintainer approval for reusing
   the proof. A root LICENSE was not found at the checked commit; subdirectory
   terms and other licence declarations remain to be checked. No upstream
   proof source is redistributed in this draft.
2. Finish dependency traversal (GitHub rate limit interrupted the audit),
   determine the original toolchain and port the required module closure.
3. Compile the independent Mathlib-only Challenge and drafted Solution bridge;
   verify the precise signatures of free_iff and the extremal-number API.
4. Run Comparator and official Palomar preflight with separate C-09 metadata
   and project configuration. Do not submit C-96 metadata for C-09.
5. Confirm authorship/authorization and review. Stronger proposed estimates
   0.17532 and 6.826 are not advertised as proved in this draft.

## Editorial scope
The lower constant is positive and the upper constant finite; no convergence
or exact leading coefficient is proved. This is the regime where the
progression length p grows with n, not a solution to fixed-length Erdos #142.
The external proof and wrapper have not been independently replayed here.
