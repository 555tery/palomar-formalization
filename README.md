# Palomar Formalization

Research-level Lean 4 formalizations for the [Palomar Registry](https://palomar-registry.org/).

## Index

| ID | Result | Challenge / Solution | Status |
| --- | --- | --- | --- |
| C-96 | Historical improvement of the Behrend constant | [Challenge](C96/Challenge.lean) / [Solution](C96/Solution.lean) | Official mechanical verification passed on prior submission; metadata correction prepared for resubmission |

## C-96: mathematical statement

Let r₃(N) be the largest size of a subset of {1,...,N} with no nontrivial three-term arithmetic progression. For every C > 2√ln(250/73), eventually r₃(N) ≥ N exp(-C√ln N). Equivalently the base-2 Behrend coefficient is at most 2√log₂(250/73), approximately 2.665303. This strictly improves the 2024 coefficient based on 7/24 because 73/250 > 7/24. It does not claim the current record; subsequent stronger bounds exist. It does not solve Erdős #142.

The original proof is by Danil Pokulevskii (GitHub: 555tery) with AI assistance. [Original theorem at pinned commit](https://github.com/555tery/quandle-orbit-series/blob/b5741cbf519bfdd39a075be5c543ffe9eed05ffa/lean/QuandleResearch/Proofs/Erdos142/Geometry.lean#L1754), [Cairn C-58](https://cairn-commons.com/claims/C-58), [Tao's catalog 4c](https://github.com/teorth/optimizationproblems/blob/main/constants/4c.md), [reported independent replay of the original](https://github.com/0thernes/erdos-142-atlas/blob/9cb3ee91a9c1da3fe4e3defa05c9cd80ec6c29b8/seats/astra-constant-replay.md).

The original source blob is a56518e9dc1e6b91aae8fbb7b7f33f868bc5bbb1. The port adds the module header, public visibility and provenance; the mathematical proof is preserved. The Challenge intentionally uses sorry; the Solution must not depend on sorryAx or any unpermitted axiom. The port passed compilation and Comparator at commit a87c5a35c5a7239085dcf8e013042365aef65e1d; Lean, con-ron (18,950 declarations) and NanoDa all accepted the solution. Only `propext`, `Classical.choice`, and `Quot.sound` occur in the target's axiom closure.

## Verification

Lean 4.36.0; Mathlib pinned to fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

```sh
lake exe cache get
lake build
bash scripts/verify_c96.sh
```

See [CI](https://github.com/555tery/palomar-formalization/actions). The [official Palomar preflight](.github/workflows/palomar-preflight.yml) calls the registry's pinned reusable verification pipeline in full mode. The original submission passed [official mechanical verification](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/48825081218). Submission authorization is provided by Danil Pokulevskii (GitHub: 555tery), the responsible maintainer of the substantive formalization and this port. No independent human review of the mathematical statement or proof is documented. Submit the exact corrected commit and comparator.json to https://submit.palomar-registry.org/ after confirming the applicable submission declarations. No Palomar registration is claimed yet.
