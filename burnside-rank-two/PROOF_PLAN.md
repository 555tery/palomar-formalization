# Universal proof plan and audit gates

Source: [log 55](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7252751304), with the independent proposed argument in [log 33](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7244580842) and scalar transfer in [log 18](https://github.com/555tery/quandle-orbit-series/issues/80#issuecomment-7243056988).

All mathematical proof stages below remain to be implemented and independently audited. The first two layers require more than a finite computation.

1. **Exact presentation.** Establish the isomorphism between the derived subgroup of the specified free metabelian Burnside group and the quotient of the integral Cayley-graph cycle module Lambda by the span S of canonical nth-power chains and norm multiples of cycles. Prove the abelianization is C_n² and finiteness. The reusable Pessolano `Binary.metabelian` and `OMA.stepOrder` give an exact finite Schreier relation index for arbitrary n>0, now imported and wrapped by `Presentation.order_eq_row_index` (CI pending). The remaining task of identifying this index with the integral cycle-lattice index in our proof must still be done. No numerical certificate is reused. The two upstream files have pinned source attribution and Apache-2.0 license.
2. **Integral scalar transfer.** For n=p^k, m=n/p, l=n/p² (k≥2), prove I_n ∩ tau(R_m) = tau(I_l R_m). Here I_n is the weighted cyclic norm ideal and tau is literal pullback along coordinate reduction. Audit the assertion that primitive characters have unique cyclic kernels, the integral periodicity of each primitive-direction summand, and the p-to-one lifting of lower cyclic directions. Rational Fourier equality is insufficient. The general geometric character evaluation of weighted cyclic norms (zero or n) is in `CharacterNorm.lean` (CI pending). The integral pointwise coefficient identity for a p-slope cluster from log 33 is now expressed in `Incidence.lean` (CI pending); it counts all lifts with a nonzero first residue exactly once and the origin p times. This is not yet the full scalar/graph lattice transfer.
3. **Primitive top saturation.** Prove primitive projection of scalar I_n is n times the product of cyclotomic integer rings, and primitive projection of S_n equals n times the product of maximal integral cycle kernels. This is specific to rank two. The reduction of a power path at the character's uniformizer must be nonzero.
4. **Periodic graph intersection and defect vanishing.** Prove S_n ∩ tau(Lambda_m) = tau(F_(m,1)), by the scalar identity and the contraction of the p×p residue grid. Verify the integral change of basis and both directions of power-path transfer. The graph central defect must be shown zero, not assumed.
5. **Index calculation.** Let a_k = log_p |R_n/I_n| and c_k = log_p |Lambda_n/S_n|, with a_0=c_0=0, a_1=p(p-1)/2, c_1=(p-1)(p-2)/2. The general multiplicative index splitting under a surjective additive map and its exponent-additive consequence are in `LatticeIndex.lean` (CI pending). Specialize to the primitive projection with its integral image as codomain. Verify the primitive top lattice indices and derive:
   
       T_k = [k(p²−1)−(p−1)] (p^(k−1))² / 2
       a_k = p² a_(k−2) + T_k
       c_k = c_(k−2) + (p²−1) a_(k−2) + T_k − (p+1)p^(k−1) + 2.
   
   Treat k=1 separately. The difference w_k=a_k−c_k then obeys w_k=w_(k−2)+(p+1)p^(k−1)−2.
6. **Arithmetic closure.** Solve both recurrences by two-step induction, yielding a_k=k n²/2−n(n−1)/(2(p−1)), w_k=p(n−1)/(p−1)−k, and f=2k+c_k. Prefer integer identities before conversion to Nat and prove the cleared-denominator equation.
7. **Mechanical gates.** Independent statement audit, all proof holes removed, compare in Lean's Comparator with only propext, Classical.choice, Quot.sound; run full Palomar preflight, record exact immutable commit, and complete accurate formalization.yaml. Do not claim the theorem has been formalized until all gates pass. Human understanding and manuscript review remain separate from CI.

The four exact previously published Smith decompositions in log 26 are useful cross-checks of the calculation but cannot prove the universal formula.
