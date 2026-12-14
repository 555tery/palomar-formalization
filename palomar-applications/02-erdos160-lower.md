# A lower bound for Erdős problem 160 with exponent 2/11

**Draft only: this branch does not yet contain the complete proof development. Do not submit the current revision.**

Repository: `555tery/palomar-formalization`. Commit: final complete public SHA after independent verification. Existing Palomar ID: blank for a new result. Confirm the submitter's authorization and the final author/license metadata before submission.

- Project directory: `roth-2-11`
- Comparator: `comparator-160-lower.json`
- Declaration: `PalomarRoth.erdos160_lower`

For some absolute c > 0 and every sufficiently large integer N, any k-colouring of {1,...,N} in which every nonconstant four-term arithmetic progression has at least three distinct colours satisfies k >= exp(c (log N)^(2/11)). This bounds h(N) from below. The Lean function from the naturals to Fin k is equivalent to an interval colouring for N >= 1; the cardinality of the finite set of four colours counts distinct labels.

This is a corollary of the quantitative Roth bound in the same project, not an independent proof of a new Roth estimate. On the first ceil(2N/3) points each colour class is 3-AP-free since any increasing 3-AP there extends to a 4-AP in [1,N]. Cross-reference the separate Roth entry if registered. This is only a lower bound, not exact asymptotics.

The supplied archive reports successful local Lean 4.35.0 Comparator replay and the three standard axioms only. This staging branch has not been replayed and is not registry-verified. No independent human peer review or confirmed priority is claimed.
