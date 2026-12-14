# A quantitative Roth bound with exponent 2/11

This development proves, for an absolute c>0 and all sufficiently large N,

* r₃(N) ≤ N exp(−c (log N)^(2/11)), where r₃ is the maximum size of a subset of [1,N] with no nonconstant three-term arithmetic progression;
* h(N) ≥ exp(c′ (log N)^(2/11)) for an absolute c′>0 in Erdős Problem #160.

The second theorem is derived from the first using an exact finite coloring inequality. Neither statement determines the asymptotic order of h(N) or claims a solution of all of #160.

## Verified local builds

The Lean v4.35.0 proof-checking build succeeded with the exact Mathlib revision in `lake-manifest.json`. The same Lean source also passed a clean build on v4.33.1. Both exported declarations in `Solution.lean` use only `propext`, `Classical.choice`, and `Quot.sound`. All 43 project proof modules are in `Erdos160/`; the closing argument is `Erdos160/FullProof.lean`. The two deliberate statement holes are only in the independent `Challenge.lean`, as required by the Comparator format. The Challenge is not imported by the Solution.

From a new extraction with `elan` installed:

```sh
lake exe cache get
lake build
lake build Challenge Solution
```

The check logs and `SHA256SUMS` record this snapshot. No public repository or Palomar submission is implied by this package.

## Registration and catalogue boundary

The pinned Lean v4.35.0 is a supported Palomar release. The evidence folder records which local verification steps actually ran. Reproduce the Comparator with `scripts/verify-palomar-comparator.sh` after obtaining the pinned dependencies. The exact independent statement and solution files, configuration, and draft narrative are provided. The responsible author must approve attribution, licensing, and the final public snapshot; the metadata is deliberately named `formalization.draft.yaml` here. If the proposed Apache‑2.0 licence is approved, use LICENSE.proposed as the root LICENSE and rename the reviewed metadata to formalization.yaml. `Publication.md` includes the catalogue proposal and does not change the Behrend constant C4c.

`ProofAudit.md` is the separately written hand audit and mathematical overview. The actual checked Lean development is authoritative for its precise constants, definitions and rounding choices.

Both declarations passed the local Lean 4.35.0 Comparator, including its
Lean default, NanoDa, and con-ron kernels. The verification log is in the
evidence folder. The sandboxed run used an additional offline namespace
to accommodate the cloud host; neither the Comparator nor any proof
source was patched. This is not a public Palomar verification or entry.
