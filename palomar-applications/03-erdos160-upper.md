# An upper bound for Erdős problem 160 via thin shells

**Draft only: this branch does not yet contain the complete proof development. Do not submit the current revision.**

Repository: `555tery/palomar-formalization`. Commit: final complete public SHA after independent verification. Existing Palomar ID: blank for a new result. Confirm the submitter's authorization and the final author/license metadata before submission.

- Project directory: `erdos160-upper`
- Comparator: `comparator.json`
- Declaration: `E160Upper.erdos160_upper`

For some absolute C > 0 and every sufficiently large integer N, {1,...,N} admits a colouring with at most exp(C (log N)^(3/4) (log log N)^(1/4)) colours such that each nonconstant four-term arithmetic progression uses at least three distinct colours. The existential finite palette and colouring are equivalent to an upper bound for the minimum palette h(N).

The supplied proof adapts a thin-shell construction and the Davis digit-carry argument, with sign-projection mixing, local labels, nested palettes, and interpolation to all sufficiently large N. It addresses only the four-term case, not a general bounded-span result. Compare the exp(O(log N/log log N)) bound reported by Davis–Codex; no exhaustive priority claim is made.

The supplied archive reports successful local Lean 4.35.0 Comparator replay and the three standard axioms only. This staging branch has not been replayed and is not registry-verified. No independent human peer review or confirmed priority is claimed.
