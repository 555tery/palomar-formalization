module

public import Mathlib

@[expose] public section

namespace BurnsideRankTwo
namespace CoefficientNorm

open scoped BigOperators

variable {Q M N : Type*} [Group Q] [AddCommGroup M] [AddCommGroup N]

def cyclicNorm (rho : Q → M →+ M) (n : ℕ) (t g : Q) : M →+ M :=
  ∑ j ∈ Finset.range n, rho (t*g^j)

def normLattice (rho : Q → M →+ M) (n : ℕ) : AddSubgroup M :=
  AddSubgroup.closure {x | ∃ t g : Q, ∃ y : M, x = cyclicNorm rho n t g y}

theorem cyclicNorm_apply (rho : Q → M →+ M) (n : ℕ) (t g : Q) (x : M) :
    cyclicNorm rho n t g x = ∑ j ∈ Finset.range n, rho (t*g^j) x := by
  induction n with
  | zero => simp [cyclicNorm]
  | succ n ih =>
    unfold cyclicNorm at ih ⊢
    simp only [Finset.sum_range_succ,AddMonoidHom.add_apply,ih]

theorem norm_natural (rho : Q → M →+ M) (sig : Q → N →+ N)
    (f : M →+ N) (hf : ∀ t x, f (rho t x) = sig t (f x))
    (n : ℕ) (t g : Q) (x : M) :
    f (cyclicNorm rho n t g x) = cyclicNorm sig n t g (f x) := by
  rw [cyclicNorm_apply,cyclicNorm_apply,map_sum]
  exact Finset.sum_congr rfl fun j _ => hf _ _

/-- Coefficient ideal lattices are functorial under coarse translation
equivariant integral maps. No division in the coefficient ring occurs. -/
theorem normLattice_map_le (rho : Q → M →+ M) (sig : Q → N →+ N)
    (f : M →+ N) (hf : ∀ t x, f (rho t x) = sig t (f x)) (n : ℕ) :
    (normLattice rho n).map f ≤ normLattice sig n := by
  rw [AddSubgroup.map_le_iff_le_comap, normLattice, AddSubgroup.closure_le]
  rintro _ ⟨t,g,x,rfl⟩
  change f (cyclicNorm rho n t g x) ∈ normLattice sig n
  rw [norm_natural rho sig f hf]
  exact AddSubgroup.subset_closure ⟨t,g,f x,rfl⟩

theorem normLattice_map_eq (rho : Q → M →+ M) (sig : Q → N →+ N)
    (e : M ≃+ N) (he : ∀ t x, e (rho t x) = sig t (e x)) (n : ℕ) :
    (normLattice rho n).map e.toAddMonoidHom = normLattice sig n := by
  apply le_antisymm (normLattice_map_le rho sig _ he n)
  have he' : ∀ t x, e.symm (sig t x) = rho t (e.symm x) := by
    intro t x
    apply e.injective
    simp [he]
  have hi := normLattice_map_le sig rho e.symm.toAddMonoidHom he' n
  intro x hx
  have hh : e.symm x ∈ normLattice rho n := hi ⟨x,hx,rfl⟩
  exact ⟨e.symm x,hh,e.apply_symm_apply x⟩

def prodAction (rho : Q → M →+ M) (sig : Q → N →+ N) (t : Q) :
    (M × N) →+ (M × N) where
  toFun x := (rho t x.1,sig t x.2)
  map_zero' := by simp
  map_add' x y := by simp

/-- A surjective equivariant map hits the entire lower norm lattice.
This is the equality needed when the fine cycle module contracts onto
coarse cycles. -/
theorem normLattice_map_eq_of_surjective
    (rho : Q → M →+ M) (sig : Q → N →+ N)
    (f : M →+ N) (hf : ∀ t x, f (rho t x) = sig t (f x))
    (hs : Function.Surjective f) (n : ℕ) :
    (normLattice rho n).map f = normLattice sig n := by
  apply le_antisymm (normLattice_map_le rho sig f hf n)
  rw [normLattice, AddSubgroup.closure_le]
  rintro _ ⟨t,g,y,rfl⟩
  obtain ⟨x,rfl⟩ := hs y
  refine ⟨cyclicNorm rho n t g x,AddSubgroup.subset_closure ⟨t,g,x,rfl⟩,?_⟩
  exact norm_natural rho sig f hf n t g x

/-- Norm-generated coefficient ideal on a direct sum is exactly the
product of the two respective ideal lattices. -/
theorem normLattice_prod (rho : Q → M →+ M) (sig : Q → N →+ N) (n : ℕ) :
    normLattice (prodAction rho sig) n =
      (normLattice rho n).prod (normLattice sig n) := by
  apply le_antisymm
  · intro x hx
    constructor
    · exact normLattice_map_le (prodAction rho sig) rho (AddMonoidHom.fst M N)
        (fun _ _ => rfl) n ⟨x,hx,rfl⟩
    · exact normLattice_map_le (prodAction rho sig) sig (AddMonoidHom.snd M N)
        (fun _ _ => rfl) n ⟨x,hx,rfl⟩
  · intro x hx
    have hl := normLattice_map_le rho (prodAction rho sig) (AddMonoidHom.inl M N)
      (by intro t x; change (rho t x,0) = (rho t x,sig t 0); simp) n
    have hr := normLattice_map_le sig (prodAction rho sig) (AddMonoidHom.inr M N)
      (by intro t x; change (0,sig t x) = (rho t 0,sig t x); simp) n
    have h1 : (x.1,0) ∈ normLattice (prodAction rho sig) n :=
      hl ⟨x.1,hx.1,rfl⟩
    have h2 : (0,x.2) ∈ normLattice (prodAction rho sig) n :=
      hr ⟨x.2,hx.2,rfl⟩
    simpa using (normLattice (prodAction rho sig) n).add_mem h1 h2

end CoefficientNorm
end BurnsideRankTwo
