# An upper bound for Erdős problem 160

For all sufficiently large integers N there is a colouring of [1,N] with at
most exp(C (log N)^(3/4) (log log N)^(1/4)) colours, with C absolute, in which
each nonconstant four-term arithmetic progression uses at least three colours.

This is the modern minimum-palette form of [Erdős #160](https://www.erdosproblems.com/160)
and only its upper direction. It does not assert an exact rate or an upper
bound for all progression lengths. The separately formalized Roth 2/11 result
is not an input and does not prove this upper bound.

## How to read the proof

* Digits: coarse bins, parity and dyadic tags lift any two monochromatic
  pairs to a digit progression without carries. The norm colour rules out
  all but the nested-pair case.
* Mixing and Scale: choose 1024 sign matrix systems using elementary
  exponential moments and a Euclidean sphere net of size ≤201^D. In one
  system, a suitable lattice scale has sufficiently many blocks of
  moderate displacement. This replaces the Haar-orthogonal-pair route in
  the original mathematical notes.
* Centres, CentreMeasure and CentreSelection: push normalized ball volume
  to a finite sample space of exact distance masks, and prove simultaneously
  existence of a good family, a bound on the number of dangerous families
  and a bound on local multiplicity. There is no postulated probability
  lemma standing in for these conclusions.
* LocalLabels and Nested: hashes identify the common nearby centre; one
  short list hits every dangerous family at every scale. The nested-pair
  Euclidean identity and the fine quantization then contradict goodness.
* CentreGlue, FullProof, BlockPalette and Interpolation: instantiate the
  centre budgets on the exact digit grid, count the palette with dyadic
  parameters, and cover all sufficiently large integer interval lengths.

`E160Upper.upper` is the project theorem. The independent interface for
verification is `E160Upper.erdos160_upper` in `Solution.lean`.
`Challenge.lean` contains only its statement and the deliberate
statement-only placeholder required by Comparator. The proof does not
import it. Only standard Lean axioms are permitted.

`UpperProofAudit.md` is a hand audit of the original longer-pattern,
Haar-based proof sketch, not the source of the Lean proof. `README-PALOMAR.md`
identifies earlier work and describes the submission checks. No external
priority, review, submission, or registration is implied by these files.

## Attribution, licence and review

Danil Pokulevskii (GitHub: 555tery) is the author and responsible maintainer
for this submission. This project is distributed under Apache-2.0; see the
[repository licence](../LICENSE).

ChatGPT agents assisted with mathematical development, Lean formalization
and editing. Original model and run identifiers, hardware, elapsed time and
cost are not independently verified. Before submission, separate ChatGPT
agent passes compared the Lean statement with the original problem, checked
that the proof has no conditional mathematical premise, and compared prior
upper bounds for the same four-term problem. No independent human peer
review is documented. See [the comparison and scope](README-PALOMAR.md).

`formalization.yaml` is the active metadata. `formalization.draft.yaml`,
`LICENSE.proposed` and the [import instructions](../palomar-applications/README.md)
are historical staging material, not pending approval instructions or
alternative metadata for this submission.

## Local reproduction

Install the Lean toolchain in lean-toolchain, then run lake exe cache get,
lake build, and scripts/verify-palomar-comparator.sh on Linux. Use the
exact Mathlib revision and transitive pins in lake-manifest.json.


## Verified snapshot

The full project built on Lean 4.35.0. The official local Comparator matched
the statement and accepted it with the Lean default kernel, NanoDa, and
con-ron. The logs and manifests record the proof snapshot; this editorial revision does not claim a fresh replay. The local
sandbox used an extra offline namespace to accommodate the host; neither
Comparator nor the proof sources were patched. This local replay is mechanical verification, not peer review or evidence of a hosted Palomar run.
