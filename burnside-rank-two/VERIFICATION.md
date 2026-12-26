# Verification gates

The independent challenge contains only allowlisted Mathlib imports. The pinned Palomar v1 provenance audit rejects candidate-local imports into Challenge, so the solution-side definitions are duplicated exactly in Statement. The local verifier checks that the two copies remain identical and the final target and axiom allowlist do not drift.

Local conditional self-test only (before final mathematical assembly):

    lake exe cache get
    bash scripts/verify_burnside.sh --wrapper-only

This checks the conditional recurrence wrapper, not the theorem in Challenge. The temporary comparator challenge is removed after use. No Solution or final metadata is created by the self-test.

After the unconditional proof is installed in BurnsideRankTwo/Solution.lean and truthful final metadata is saved as formalization.yaml:

    lake exe cache get
    bash scripts/verify_burnside.sh

This builds independent challenge/solution declarations, checks the exact target's transitive axiom closure, and runs Lean Comparator with NanoDa and con-ron under the pinned toolchain. Do not import Challenge into Solution or any of its dependencies.

Official mechanical preflight should separately use the exact verified commit, pinned reusable workflow at e6254aed82dfc3bace3b4a7109c2c29a1cca56e8, and these repository-relative paths:

    project_path: burnside-rank-two
    comparator_config_path: burnside-rank-two/comparator.json
    formalization_metadata_path: burnside-rank-two/formalization.yaml

The root comparator and metadata are for C-96, not this project. The official pipeline also checks the Challenge dependency provenance; a local wrapper self-test does not replace that gate. No official submission or registration is triggered by the local script. Final metadata must reflect actual scope, verification, AI assistance, provenance, source attribution and review status without claiming independent human review unless it occurred.

The unconditional exact target passed the local verifier at [CI 51942506024](https://github.com/555tery/palomar-formalization/actions/runs/51942506024), including Comparator, Lean default kernel, con-ron and NanoDa. This run used a temporary non-submission metadata fixture. The repository now includes the actual project metadata; the dedicated `palomar-burnside-preflight.yml` runs the current pinned full Palomar reusable workflow against an immutable commit without filing a registry submission.
