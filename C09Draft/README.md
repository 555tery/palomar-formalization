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
2. Audit the exact dependency closure using the pinned upstream manifest and
   port the required modules from Lean 4.33.1 to a Palomar-supported version.
3. Compile the independent Mathlib-only Challenge and drafted Solution bridge;
   the `free_iff` signature has been confirmed in the pinned Seven source;
   the extremal-number bridge still needs compilation.
4. Run Comparator and official Palomar preflight with separate C-09 metadata
   and project configuration. Do not submit C-96 metadata for C-09.
5. Confirm authorship/authorization and review. Stronger proposed estimates
   0.17532 and 6.826 are not advertised as proved in this draft.

## Editorial scope
The lower constant is positive and the upper constant finite; no convergence
or exact leading coefficient is proved. This is the regime where the
progression length p grows with n, not a solution to fixed-length Erdos #142.
The external proof and wrapper have not been independently replayed here.

## Original environment and independent replay plan

The pinned upstream [modules.tsv](https://github.com/igor9silva/open-math-agents/blob/d6daa9b524bfafebc25fcf1b134e06305f833095/research/erdos142/prime-row-rigidity/modules.tsv)
lists 218 source modules (195 up to and including the asymptotic endpoint).
The manifest contains two external modules, Erdos142Product (witeg4) and Seven
(connoranderson). Their pinned SHA256 hashes are checked by the replay script.
The exact transitive closure is computed from imports rather than assuming that
all 218 modules are required.

The original [verify.py](https://github.com/igor9silva/open-math-agents/blob/d6daa9b524bfafebc25fcf1b134e06305f833095/research/erdos142/prime-row-rigidity/verify.py)
requires Lean 4.33.1 and formal-conjectures at 9097e2f90e66d2f6244209cb1c07f7120d17ec53.
Palomar's current minimum is 4.35.0-rc2 (toolchains.json).
The branch CI checks the standalone Challenge on 4.36.0 and separately replays
the original endpoint and the wrapper on 4.33.1. The original source is
checked out only in the CI workspace; no upstream proof files are committed
or uploaded as artifacts. The old-version replay is not a substitute for
Comparator on the final port.

[Workflow](../.github/workflows/c09-replay.yml) · [Replay script](replay_upstream.py)

## Permission request draft (not sent)

Would you be willing to collaborate on a Palomar Registry submission of the
prime-plateau asymptotic order theorem? The intended entry would preserve your
formalization credit and cite the 555tery strategies from logs 9 and 11. We
would need to clarify the licence of the required source modules, including
the two externally sourced modules, and your approval for the submission or
your participation as a responsible maintainer. We plan to port the necessary
proof closure to a Palomar-supported Lean version and use a Mathlib-only
Challenge. No permission or endorsement is assumed.
