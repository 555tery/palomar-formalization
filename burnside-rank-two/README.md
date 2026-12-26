# Rank-two metabelian Burnside groups — Palomar preparation (DRAFT)

**Not a verified result and not a submission-ready snapshot.** The prospective comparator target is deliberately unproved in Challenge.lean. No Solution.lean is included until the actual proof is constructed. Arithmetic checks are not checks of the group cardinality.

## Claim

For every prime p and integer k≥1, let n=p^k and M(2,n) be the quotient of the free group on two generators by all nth powers and its second derived subgroup. The proposed theorem is

    |M(2,p^k)| = p^f(p,k)
    f(p,k) = k*p^(2k)/2 - (p^k-1)*(p^k+2p)/(2*(p-1)) + 3*k.

Challenge uses the standard free group quotient presentation and explicitly states finiteness and the cleared-denominator identity for f. This excludes accidental flooring or truncation in natural-number division. No additional hypotheses about the norm ideal or matrix rank appear in the target. The source comparison is with the formula in [log 4](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7242120397), not the unresolved arbitrary-generator-rank problem.

## Evidence and attribution

- Danil Pokulevskii, AI-assisted research public since 28 November 2026: [issue 80](https://github.com/555tery/quandle-orbit-series/issues/80); [log 4](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7242120397); [log 26](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7243610088) (all four orders and Smith factors); [log 33](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7244580842); [log 55](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7252751304).
- Jonathan Ariel Barmak, Invariants for metabelian groups of prime power exponent, colorings, and stairs, Canadian J. Math. 75 (2023), 267–297, [arXiv:2003.04392](https://arxiv.org/abs/2003.04392), Remark 14. Background, not proof of this formula.
- Aldo Roberto Pessolano, [four computed orders and commutator decompositions](https://hexagonmath.org/2612.02882v1), Dec 16, 2026, [Palomar 000017](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-16-000017&version=1). Four formalized special cases; distinct independent contribution; the full universal statement is not established by these finite certificates. His Challenge provides a comparison of the standard group definitions. The reusable general Schreier-index proof and torus identification from his Apache-2.0 Lean development are vendored at the pinned commit 5b796565d6fd57460197cf26dd07de9510eb94dc in `BurnsideRankTwo/Pessolano/`. They are credited here and in the draft metadata. This is reuse of the presentation formalization, not a proof of the universal formula, and no claim of earlier mathematical dependence or priority.
- No independent human review of the universal proof has been documented. Record actual AI assistance and final proof/metadata review before submitting.

## Proof work

See PROOF_PLAN.md. At commit a8877be680e95f087adea7b608df94c5da5518c6, [CI 51922508555](https://github.com/555tery/palomar-formalization/actions/runs/51922508555) checked the exact group-to-analytic-cycle-index bridge (`order_eq_analytic_index`, standard three axioms), the exact rational recurrence solution, the conditional final assembly, the cyclic character kernel classification and count, and periodic pullback. The central analytic calculation of the relative index remains unproved; the target theorem in Challenge is not certified. The proof target is the full group, not only its commutator, a finite list of cases, or a conditional formula.

## Reproduction

Pin Lean v4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

    lake exe cache get
    lake build BurnsideRankTwo

This checks Challenge elaboration, arithmetic specializations, and purely rational polynomial identities for the proposed two-step recurrences. Those identities do not prove that the group orders satisfy the recurrences. Do not run official Palomar submission until the verified Solution and final metadata are present. The Comparator configuration is preparatory.
