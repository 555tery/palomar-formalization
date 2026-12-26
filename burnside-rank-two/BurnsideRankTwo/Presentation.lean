module

public import BurnsideRankTwo.Pessolano.Torus

@[expose] public section

namespace BurnsideRankTwo

theorem order_eq_row_index (n : ℕ) [NeZero n] :
    Nat.card ((FreeGroup (Fin 2) ⧸ Subgroup.normalClosure
      (Set.range fun w : FreeGroup (Fin 2) => w ^ n)) ⧸
      Subgroup.derivedSeries
        (FreeGroup (Fin 2) ⧸ Subgroup.normalClosure
          (Set.range fun w : FreeGroup (Fin 2) => w ^ n)) 2) =
      n * n * (Binary.rel n).index := by
  change Nat.card (OMA.S_mo_485088.H 2 n 2) = _
  exact Binary.metabelian n

#print axioms order_eq_row_index

end BurnsideRankTwo
