# Statement review: An upper bound for Erdős problem 160

**Scope.** The conclusion is an unconditional upper bound for the minimum
number of colours in [the modern problem](https://www.erdosproblems.com/160).
It does not determine the growth rate or prove a lower bound. The source
note `Thin-shell-log-quarter.md` (SHA-256
`e37425ebb12b765082aee7fa36ca8045437b4ce90bbc4a4a05ba436e6a46c53c`)
considers general fixed spans and even partially intersecting progressions.
The comparison asks only for the four-term consequence. For the historical
maximum-forcing convention, the threshold is one smaller for $N\ge4$.

## Quantifier and definition checks

* In `E160Upper.erdos160_upper`, the single positive real $C$ precedes
  `∀ᶠ N : ℕ in atTop`. Thus it works for every sufficiently large integer,
  not just the construction lengths. The bound is
  $\exp(C (\log N)^{3/4}(\log\log N)^{1/4})$ with natural logarithms and
  **real**, not natural-number, division in both exponents.
* For each such $N$ the witnesses are a natural palette size and a function
  from the naturals to that finite palette. Restrict it to $[1,N]$. Conversely
  any colouring there extends by the colour of 1, for $N\ge1$. Unused labels
  may be deleted. A minimum exists by well-ordering since distinct labels
  suffice, so this witness formulation gives exactly an upper bound on $h(N)$.
* The constraints $1\le a$, $0<d$, $a+3d\le N$ enumerate every ascending
  four-term arithmetic progression in the interval, including those touching
  either endpoint. Descending progressions reverse the order. The finite set
  of the four colours discards duplicates: its cardinality must be at least
  three. Equivalently, at most one unordered equal-colour pair can occur.

## How the proof discharges the finite construction

1. `E160Upper.blocks_at_scale` in `FullProof.lean` fixes
   $j\ge10$, $k=2^j$, $q=1+6\cdot4^k$, $m=kj$, $n=10^8k^2$, $D=mn$.
   `Mixing.mixing_exists` supplies 1024 systems of sign projections, not the
   two Haar-orthogonal systems of the note. A Euclidean net and exponential
   moments justify this alternative. `labels_at_scale` and `nested_palette`
   provide the colouring that forbids equal outer and equal inner labels on
   a nonconstant grid progression.
2. `digitColoring` uses the digits of $x-1$ on $[1,q^D]$. The
   [Davis digit argument](https://itsdavis.com/solved-conjectures/results/ruzsa-uniform-progressions/coloring/)
   is specialized to 16 bins, parity and two binary-log residues modulo 3.
   The digit stamps and norm rule out triples and the other pair patterns;
   `AvoidsNested` excludes the remaining pattern. For auxiliary palette size
   $B$ the complete size is $288^D(Dq^2+1)B$.
3. `upper_of_blocks` combines this with `block_palette_budget` and
   `scales_of_digit_palette`. The resulting `UpperScales` is proved, not
   assumed. In `upper_of_scales`, choose $s$ with
   $2^{4s}s\le\log N<2^{4(s+1)}(s+1)$. The next scale covers the interval;
   restriction and the interpolation inequality cost a factor 16 in the
   exponent constant. `E160Upper.upper` supplies the finite premise.

## Evidence and limits

The theorem types in `Challenge.lean`, `Solution.lean` and
`E160Upper/FullProof.lean` agree after whitespace normalization.
`Solution.lean` uses `E160Upper.upper` directly. The Lean 4.33.1 build
reports only `propext`, `Classical.choice` and `Quot.sound` for both
declarations. The intended statement hole occurs only in the separate
Challenge module. This is an automated fidelity review, not an independent
human review, official Comparator attestation, registration or priority claim.
