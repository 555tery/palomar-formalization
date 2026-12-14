# Historical staging guide: import into 555tery/palomar-formalization

This guide records the original branch import. It is not the current submission plan or a pending approval checklist. For the active Erdős 160 upper-bound packet, see [the project README](../erdos160-upper/README.md).

The existing root project C96 and its Lean 4.36.0 toolchain remain untouched. The two nested Lake projects retain their pinned Lean 4.35.0 toolchain. The existing Apache-2.0 root licence applies; review the prepared author/provenance metadata before publishing. The historical SHA256SUMS and proof/evidence files remain unchanged. The staging notes inside the projects predate the monorepo decision; use this guide for repository layout.

From a terminal authenticated to GitHub (e.g. a Codespace), unpack this ZIP and run `bash import.sh /path/to/clean/clone`. If no clone path is given, the script clones the target repository to `./palomar-formalization`. It checks the origin, clean status, branch and path collisions, creates a branch and commits the import. It does NOT push unless `--push` is passed as the second argument. With `--push` it pushes the new branch, without force; open and merge a PR after review. Verify both nested projects at the final commit, then submit three separate configurations (see applications/).

| Result | Project directory | Comparator configuration |
|---|---|---|
| Quantitative Roth (142) | roth-2-11 | comparator-roth.json |
| Erdős 160 lower | roth-2-11 | comparator-160-lower.json |
| Erdős 160 upper | erdos160-upper | comparator.json |

Use the same public repository for all three and the exact full SHA of the final public commit. Do not claim verification based solely on historical logs. The new one-theorem configurations require fresh verification. Palomar submission still requires the responsible submitter to confirm authorization.
