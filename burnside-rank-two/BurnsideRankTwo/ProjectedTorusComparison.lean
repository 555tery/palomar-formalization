module

public import BurnsideRankTwo.TorusBoundaryExactness
public import BurnsideRankTwo.PrimitiveIndexComparison

@[expose] public section

namespace BurnsideRankTwo

variable {B : Type*} [AddCommGroup B]

theorem projected_torus_kernel_exact (n m p : ℕ) [NeZero n] [NeZero m]
    (hp : p≠0) (q : ZMod n →+ ZMod m) (hq : Function.Surjective q) (h1 : q 1=1)
    (hfiber : ∀ b : ZMod m, Nat.card {a : ZMod n // q a=b}=p)
    (proj : ((ZMod n × ZMod n) → ℤ) →+ B)
    (d : (B×B) →+ B)
    (hker : proj.ker=periodicFunctions (pairedProjection q))
    (hcomm : d.comp (pairedProjection proj)=proj.comp (torusForwardBoundary n)) :
    (torusForwardBoundary n).ker.map (pairedProjection proj)=proj.range.prod proj.range ⊓ d.ker := by
  let q2 := pairedProjection q
  let pull : ((ZMod m × ZMod m) → ℤ) →+ ((ZMod n × ZMod n) → ℤ) :=
    periodicPullback q2
  have hpull : pull.range=periodicFunctions q2 :=
    pullback_range q2 (pairedProjection_surjective q hq)
  have he : (pairedProjection proj).ker=(pairedProjection pull).range := by
    rw [pairedProjection_ker,pairedProjection_range,hker,hpull]
  have hv : proj.ker=pull.range := hker.trans hpull.symm
  have haug : ∀ a : (ZMod m×ZMod m) → ℤ,
      topAugmentation (ZMod n×ZMod n) (pull a)=
        ((p^2 : ℕ) : ℤ)*topAugmentation (ZMod m×ZMod m) a :=
    topAugmentation_pullback_uniform q2 (p^2) (pairedProjection_fiber_card q p hfiber)
  have hc : (torusForwardBoundary n).range ⊓ proj.ker ≤
      (pairedProjection proj).ker.map (torusForwardBoundary n) :=
    periodic_boundary_lifts (pairedProjection proj) proj (torusForwardBoundary n)
      (torusForwardBoundary m) (pairedProjection pull) pull
      (topAugmentation _) (topAugmentation _) ((p^2 : ℕ) : ℤ)
      (by exact_mod_cast pow_ne_zero 2 hp) he hv
      (torusForwardBoundary_range n) (torusForwardBoundary_range m) haug
      (torusForwardBoundary_pullback n m q h1)
  rw [← pairedProjection_range]
  exact projected_kernel_exact (pairedProjection proj) proj
    (torusForwardBoundary n) d hcomm hc

theorem projected_torus_boundary_relative_index (n m p : ℕ) [NeZero n] [NeZero m]
    (q : ZMod n →+ ZMod m) (hq : Function.Surjective q)
    (hfiber : ∀ b : ZMod m, Nat.card {a : ZMod n // q a=b}=p)
    (proj : ((ZMod n × ZMod n) → ℤ) →+ B) (d : (B×B) →+ B)
    (hker : proj.ker=periodicFunctions (pairedProjection q))
    (hcomm : d.comp (pairedProjection proj)=proj.comp (torusForwardBoundary n)) :
    ((proj.range.prod proj.range).map d).relIndex proj.range=p^2 := by
  rw [← pairedProjection_range,projected_boundary_image _ _ _ _ hcomm,torusForwardBoundary_range]
  exact projected_plane_augmentation_index proj q hq p hfiber hker

theorem projected_torus_boundary_le (n : ℕ)
    (proj : ((ZMod n × ZMod n) → ℤ) →+ B) (d : (B×B) →+ B)
    (hcomm : d.comp (pairedProjection proj)=proj.comp (torusForwardBoundary n)) :
    (proj.range.prod proj.range).map d≤proj.range := by
  rw [← pairedProjection_range,projected_boundary_image _ _ _ _ hcomm]
  exact AddSubgroup.map_le_range _ _

theorem projected_torus_graph_exponent (n m p P T : ℕ) [NeZero n] [NeZero m]
    (hp : p.Prime) (hP : 2≤P) (q : ZMod n →+ ZMod m)
    (hq : Function.Surjective q)
    (hfiber : ∀ b : ZMod m, Nat.card {a : ZMod n // q a=b}=p)
    (proj : ((ZMod n×ZMod n) → ℤ) →+ B) (d : (B×B) →+ B)
    (hker : proj.ker=periodicFunctions (pairedProjection q))
    (hcomm : d.comp (pairedProjection proj)=proj.comp (torusForwardBoundary n))
    (I : AddSubgroup B) (S : AddSubgroup (B×B))
    (hU : proj.range.index≠0) (hI : I≤proj.range)
    (hS : S≤proj.range.prod proj.range ⊓ d.ker)
    (hscale : S.relIndex d.ker=I.index)
    (hb : d.range.index=p^P) (hscalar : I.relIndex proj.range=p^T) :
    P-2≤T ∧ S.relIndex (proj.range.prod proj.range ⊓ d.ker)=p^(T-(P-2)) :=
  primitive_graph_exponent proj.range I d S
    (projected_torus_boundary_le n proj d hcomm) hU hI hS hscale p P T hp hP
    (projected_torus_boundary_relative_index n m p q hq hfiber proj d hker hcomm)
    hb hscalar

#print axioms projected_torus_kernel_exact
#print axioms projected_torus_boundary_relative_index
#print axioms projected_torus_graph_exponent

end BurnsideRankTwo
