# Rank-two graph contraction branch

This isolated branch formalizes the contraction step of issue #80 log 55.
It is not a proof of the complete rank-two order formula; in particular
the complete scalar/graph recurrence is not asserted here.

## Verified milestones

- `GraphContractionPaths.lean` built in CI 51926941181 at ab4db9820586cb8b198e4a0ec7f2450e015fc769. Correct state-dependent edge replacement induces a chain map, transports all word paths, maps cycles to cycles, and transports repeated blocks to powers whenever residue labels have the block period.
- `TreeElimination.lean` built in CI 51927089963 at 6833be6a5ff9db5cb1830a8e7cfb73cb0dee1a6b. Explicit integral triangular basis change, kernel decomposition, exact preservation of coefficient subgroup intersections.
- `ResidueTree.lean` built in CI 51927367933 at 2d1788ca1cfedc5bcb409f5ec5b0a5ddbff70663. The rooted p×p forest has explicit integral inverse for its root-deleted incidence matrix, by terminating parent-path sums.
- `CoefficientNorm.lean` built in CI 51928059516 at 5a4ab32dd6ff6b5c0d5f8fd0cbdf73204ece12b3. Equivariant maps preserve the norm-generated coefficient ideal; surjective ones hit the lower norm lattice; product actions split ideals exactly.
- `GridContraction.lean` built in CI 51928006662 at e5d16f4a20534fe836535b59031be3335e0f7ba0. Actual modular coordinate block decomposition, wrap edge labels, exact endpoint compatibility, invariance under coarse translations.
- `ResidueEdges.lean`, `GridPowerTransfer.lean`, and `GraphPowerSpan.lean` built in CI 51928319026 at 9763a0dc1aa5b2da64dcf89dc78a8e45fafd5569. Residue edge partition has p²−1 extra edges. Every fine p·l-power row contracts to an l-power, with the original lower displacement; both inclusions of the contracted lower power lattice modulo the lower norm-cycle lattice are exact.

These runs were partially failing overall because subsequent modules were
still being developed. The listed built modules are the verified subset,
not an assertion that the whole workflow was green.

## Remaining assembly

- `ChainCoordinates`, `VertexCoordinates`, `TreeBoundaryConcrete`:
  instantiate the triangular coordinates with actual fine vertex/edge
  free abelian groups. Need match the edge-coordinate inverse generators
  and prove the tree, distinguished wraps, and coarse boundary blocks.
- `GridCycleLift`: explicit p-step lift of coarse edges, chain-map
  compatibility and surjectivity of contraction on cycles.
- `InducedPowerNorms`: all fine p·l-power chains lie in the coarse
  induced coefficient ideal on fine edges.
- `ContractionAssembly`: generic triangular cycle decomposition from
  actual generator-block checks.
- `GraphRelationSplit`: generic exact relation-lattice product and
  index once coarse projection and extra coefficient control are known.

The actual coefficient ideal comparison still needs coarse equivariance
of the coordinate maps and connection to the scalar norm-ideal transfer.
The final periodic graph intersection and defect vanishing are not yet
claimed in this branch.
