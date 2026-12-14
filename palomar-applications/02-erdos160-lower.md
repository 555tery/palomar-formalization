# A lower bound for Erdős problem 160 with exponent 2/11

## Form values

- Repository: `555tery/palomar-formalization`
- Commit: insert actual full 40-character SHA of the approved public revision.
- Comparator configuration (relative to the repository root): `roth-2-11/comparator-160-lower.json`.
- Project directory: `roth-2-11`.
- Formalization metadata: default `formalization.yaml` in the selected project.
- Existing Palomar ID: blank (new result, unless an actual existing entry for this exact result is established).
- Authorization: select the truthful author/maintainer or approved-submitter option only after confirmation.
- Selected declaration: `PalomarRoth.erdos160_lower`

## Informal statement

For some absolute c > 0 and every sufficiently large integer N, any k-colouring of {1,...,N} in which every nonconstant four-term arithmetic progression uses at least three distinct colours satisfies k >= exp(c (log N)^(2/11)). This bounds the minimum palette h(N) from below. The Lean function from the naturals to Fin k is equivalent to an interval colouring for N >= 1; the cardinality of the finite set of four colours counts distinct labels.

## Notes — copy into the submission form

For some absolute c > 0 and every sufficiently large integer N, any k-colouring of {1,...,N} in which every nonconstant four-term arithmetic progression uses at least three distinct colours satisfies k >= exp(c (log N)^(2/11)). This bounds the minimum palette h(N) from below. The Lean function from the naturals to Fin k is equivalent to an interval colouring for N >= 1; the cardinality of the finite set of four colours counts distinct labels.

This is a corollary of the quantitative Roth bound in the same substantive project, not an independent proof of a new Roth estimate. On the first ceil(2N/3) points each colour class is 3-AP-free because an increasing 3-AP extends to a 4-AP in [1,N]. The resulting finite inequality transfers the exponent. The submitted declaration is unconditional; no density-increment or Roth premise appears in its type. This is only a lower bound, not exact asymptotics. Please cross-reference the separate Roth entry if registered.

The supplied archive reports a successful local Lean 4.35.0 Comparator replay and the three standard axioms only. This staging preparation has not performed a fresh replay or obtained registry acceptance. The final public commit must undergo Palomar verification. No independent human peer review or confirmed priority is asserted.
