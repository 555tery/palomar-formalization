# Erdős #160 / Roth: publication checklist

**Submission draft.** Both stated bounds have been proved in Lean. The accompanying proof, the named declarations in Solution.lean, and the verification logs are the evidence. This note does not make a blanket literature-priority claim or report a public submission.

## Exact target and a decisive test

Let $r_3(N)$ be the largest size of a subset of $\{1,\ldots,N\}$ with no three distinct terms $a,a+d,a+2d$ for positive integer $d$. Let $h(N)$ be the least number of colours such that each $a,a+d,a+2d,a+3d$ in this interval, $d>0$, has at least three different colours. Compare [Erdős #160](https://www.erdosproblems.com/160) and the [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/160.lean). The latter is a statement, not a proof.

With natural logarithms and real exponents, the two proved bounds are

$$
\exists c>0\,\exists N_0\,\forall N\ge N_0:\quad
r_3(N)\le N\exp(-c(\log N)^{2/11}),
$$

$$
\exists c'>0\,\exists N_1\,\forall N\ge N_1:\quad
h(N)\ge\exp(c'(\log N)^{2/11}).
$$

The Roth upper bound is the main theorem; the colouring lower bound is a consequence. For $J=\lceil 2N/3\rceil$, any three-term progression in $[J]$ extends to the right in $[N]$, since its step is at most $\lfloor(J-1)/2\rfloor$. Thus $J\le h(N)r_3(J)$. The implication alone does **not** establish either unconditional target. A theorem assuming a density increment, a terminal parameter budget, or the Roth bound itself must name that hypothesis. If a Lean endpoint uses an equivalent power inequality or quantifies over colourings directly, supply the equivalence and explain the constants before making the stronger claim.

Compare [Kelley–Meka](https://arxiv.org/abs/2302.05537), [Bloom–Sisask](https://arxiv.org/abs/2309.02353), and [Raghavan v3, Theorem 1.4, p. 2](https://arxiv.org/pdf/2603.27045v3#page=2), whose saving is $\Omega((\log N/\log\log N)^{1/6})$ in the exponent. Also investigate the [indexed Kiral preprint](https://aixiv.online/abs/2611.03316) on the spectral split before claiming novelty: its linked Zenodo source was unavailable during this check. Do not treat the index abstract as verification.

## Palomar

[Submission guide](https://palomar-registry.org/how-to-submit) · [Binding requirements](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md) · [Starter](https://github.com/PalomarRegistry/PalomarTemplate) · [Related entry for the opposite inequality on h](https://palomar-registry.org/entry?id=PALOMAR-2026-12-10-000007&version=1).

- Use one public GitHub snapshot at a full 40-character commit SHA, at most 500 MiB. Prefer a dedicated repository: source checks extend to unused Lean files even in a nested project. Include one full accepted licence at repository root; the author must select it and its SPDX identifier must match the metadata.
- Commit a pinned `lean-toolchain`, one Lakefile and `lake-manifest.json`. Check the [live minimum](https://github.com/PalomarRegistry/PalomarSubmission/blob/main/toolchains.json): v4.35.0-rc2 at review, so v4.33.1 is not sufficient. Prefer a stable [supported renderer version](https://github.com/PalomarRegistry/PalomarSubmission/blob/main/verso-toolchains.json), with Mathlib's exact matching toolchain. Rebuild, do not merely edit the pin.
- Every regular Lean source uses `module` and has at most 10,000 physical lines; the Lakefile is exempt only from the header. Keep `Challenge.lean` within 1,000 lines / 100 KiB (prefer 300 / 32 KiB). Use Mathlib-only imports, ordinary audited definitions, precise declaration docs and deliberate `sorry` only in Challenge. Do not import project proofs into Challenge.
- Supply matching names and types in `Solution.lean`. In [comparator.json](https://github.com/PalomarRegistry/PalomarTemplate/blob/main/comparator.json), name the two modules and every headline theorem. Leave `definition_names` empty for fully specified definitions; it is for definition holes. Permit only `propext`, `Classical.choice` and `Quot.sound`. No `sorryAx`, `native_decide` or custom axioms in the proof closure.
- Perform a clean Lake build, inspect `#print axioms` on every claim, and run the [official Comparator replay](https://github.com/PalomarRegistry/PalomarTemplate/blob/main/scripts/verify-comparator.sh) with its required tools. Record the results against the submitted SHA. Local build success is not registry acceptance.
- Use [formalization.yaml v0.4](https://github.com/PalomarRegistry/PalomarTemplate/blob/main/formalization.yaml). Give a factual description, responsible human authors and maintainers, licence, classifications (e.g. math.CO, math.NT; 11B25, 05D10), sources and their roles, relevant prior formalizations, AI role, actual review and limitations. Cite the proof notes as a source if the result was previously presented there. Document each hypothesis and the proof's exact scope. Do not label an assumption a proof or a private draft independent review.
- A responsible author or authorized maintainer must approve submission. Verification inputs and logs are public. After mechanical and editorial review, registration is a separate, permanent choice. Only cite a real registered entry with a versioned link. It verifies formal claims, not novelty.

**Conditional draft language, only if the corresponding implication passes:** “For the specified 3-term progression-free set estimate, we formalize the transfer to a lower bound for the minimum number of colours in Erdős problem 160. The progression-free estimate is a hypothesis, not a conclusion of this theorem.” Do not submit a routine transfer alone as a research breakthrough.

## Tao repositories

[Optimization catalogue instructions](https://github.com/teorth/optimizationproblems/blob/main/CONTRIBUTING.md) · [C4c, row 0](https://github.com/teorth/optimizationproblems/blob/main/constants/4c.md#known-lower-bounds) · [Template for new pages](https://github.com/teorth/optimizationproblems/blob/main/template.md).

**Only after the unconditional Roth theorem is checked:** the narrowest proposal is a historical note in the existing C4c lower-bound **comment** beside the previous Roth exponents. The ratio $(\log N)^{2/11}/\sqrt{\log N}$ tends to zero, so this estimate would give no positive lower bound for the Behrend constant. Keep the numerical row at $0$, all construction bounds and the README leaderboard unchanged.

Draft addition for that future revision: “The upper bound on $r\_3(N)$ with exponent $2/11$ [REF] also has exponent strictly below $1/2$ and therefore does not establish a positive lower bound for $C\_{4c}$.” Replace [REF] with a unique, checked citation to a public, immutable source. Do not use this sentence for a conditional proof.

A separate proposal, subject to maintainer interest, could instead track the Roth saving exponent $\sup\{\alpha\ge0:\exists c>0,\ \forall N\gg1,\ r_3(N)\le N\exp(-c(\log N)^\alpha)\}$. The target would imply **at least** $2/11$, not equality; Behrend gives at most $1/2$. This is not an existing catalogue number. Do not assign one without checking current pages and pending submissions.

- Keep proof files outside Tao's repository. Use Markdown only; include full-SHA links and any actual versioned Palomar link in References. Preserve existing dates, credit and asterisks. Cite AI use and have the human contributor verify all AI-supplied information and references before submitting.
- Start from fresh main and identify overlaps in the PR description. At this check [#792](https://github.com/teorth/optimizationproblems/pull/792) and [#793](https://github.com/teorth/optimizationproblems/pull/793) also touch 4c. Recheck before filing. Run `python scripts/check_pages.py`, inspect warnings and verify rendered mathematics.
- [teorth/erdosproblems](https://github.com/teorth/erdosproblems/blob/main/CONTRIBUTING.md#discussion-of-potential-solutions-to-erd%C5%91s-problems) is a different project. Its policy routes improved bounds to Thomas Bloom, not GitHub issues. Do not change problem 160 to “solved” on the basis of a one-sided estimate.

