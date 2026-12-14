# An upper bound for Erdős problem 160 via thin shells

## Form values

- Repository: `555tery/palomar-formalization`
- Commit: insert actual full 40-character SHA of the approved public revision.
- Comparator configuration (relative to the repository root): `erdos160-upper/comparator.json`.
- Project directory: `erdos160-upper`.
- Formalization metadata: default `formalization.yaml` in the selected project.
- Existing Palomar ID: blank (new result, unless an actual existing entry for this exact result is established).
- Authorization: select the truthful author/maintainer or approved-submitter option only after confirmation.
- Selected declaration: `E160Upper.erdos160_upper`

## Informal statement

For some absolute C > 0 and every sufficiently large integer N, {1,...,N} admits a colouring with at most exp(C (log N)^(3/4) (log log N)^(1/4)) colours such that each nonconstant four-term arithmetic progression uses at least three distinct colours. The existential finite palette and colouring are equivalent to an upper bound for the minimum palette h(N).

## Notes — copy into the submission form

For some absolute C > 0 and every sufficiently large integer N, {1,...,N} admits a colouring with at most exp(C (log N)^(3/4) (log log N)^(1/4)) colours such that each nonconstant four-term arithmetic progression uses at least three distinct colours. The existential finite palette and colouring are equivalent to an upper bound for the minimum palette h(N).

The proof adapts a thin-shell construction and the Davis digit-carry argument, with sign-projection mixing, local labels, nested palettes, and interpolation to all sufficiently large N. It addresses only the four-term case, not the general bounded-span result. The asymptotic exponent improves on the exp(O(log N/log log N)) comparison bound reported by Davis–Codex for the four-term consequence; no exhaustive priority claim is made. Please review the statement and verify the proof independently.

The supplied archive reports a successful local Lean 4.35.0 Comparator replay and the three standard axioms only. This staging preparation has not performed a fresh replay or obtained registry acceptance. The final public commit must undergo Palomar verification. No independent human peer review or confirmed priority is asserted.
