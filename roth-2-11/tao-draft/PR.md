# Update the Roth-bound discussion in C4c

**Draft only.** Pin the public formalization and any registered Palomar entry
before submitting. The numerical lower bound 0, the upper-bound table, and
the README must remain unchanged.

## Why this belongs here

The C4c lower-bound discussion already cites quantitative upper bounds for
r₃(N). The new proof gives r₃(N) ≤ N exp(−c (log N)^(2/11)) for all sufficiently
large N. This is stronger at the exponent level than the previous 1/6-scale
comparison. It still has 2/11 < 1/2, so it does not show C4c > 0.

The independent Erdős #160 application is another theorem of the proof
package; it is not itself a Behrend-constant improvement.

## Proposed edit

In the comment for the row with lower bound 0, retain [KM2023], [BS2023] and
[Rag2026], and append `and $2/11$ in the Lean formalization [Pok2026Roth]`
within the list of quantitative improvements.

Add to References:

> [Pok2026Roth] Pokulevskii, D. *A quantitative Roth bound with exponent 2/11
> and an application to Erdős 160.* Lean 4 proof and standalone theorem
> statements. [immutable public proof link] · [versioned Palomar entry if
> registered].

Add transparent AI disclosure in Contribution notes. State that Astra
assisted with proof development, Lean checks and PR editing; add a claim of
human review only after the actual contributor has reviewed and approved
the final changes. Do not say that the catalogue or Palomar has accepted
the estimate before this has actually happened.

Rebase onto the then-current main, then run the checks described in
teorth/optimizationproblems CONTRIBUTING.md.

Use the optional local generator after attaching the immutable proof link:

    python3 make_patch.py /path/to/optimizationproblems --proof FULL_PERMALINK > roth-2-11.patch

If Palomar registers the entry, supply its versioned URL with --palomar.
Use --human-reviewed only once the human contributor actually reviewed it.
The script refuses to guess if the upstream text has changed.
