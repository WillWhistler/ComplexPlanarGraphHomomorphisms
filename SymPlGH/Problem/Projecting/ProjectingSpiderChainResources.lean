module

public import SymPlGH.Problem.Projecting.ProjectingSpiderChainGraph
public import SymPlGH.Problem.Projecting.ProjectingSpiderGlobalPhysical

/-!
# Leg orders and resource bounds for spider-chain graphs

The graph construction accepts any order of the edge occurrences at a
right vertex. A plane construction must supply their cyclic order from
the drawing. The bounds here charge every graph object to an input
vertex or edge occurrence.
-/

@[expose] public section

namespace SymPlGH.ProjectingSpider

open PlanarCounting.Statement

variable {L R E : Type}

/-- An ordered enumeration of the edge occurrences at each right vertex. -/
structure ChainLegOrder (I : Incidence L R E) where
  legs : R → List E
  nodup : ∀ r, (legs r).Nodup
  mem_iff : ∀ r e, e ∈ legs r ↔ I.right e = r

variable [Fintype R] [Fintype E]

omit [Fintype R] in theorem ChainLegOrder.toFinset_eq_rightFibre
    [DecidableEq E]
    {I : Incidence L R E} (order : ChainLegOrder I) (r : R) :
    (order.legs r).toFinset = I.rightFibre r := by
  classical
  ext e
  simp [order.mem_iff, Incidence.rightFibre]

omit [Fintype R] in theorem ChainLegOrder.length_eq_rightFibre_card
    {I : Incidence L R E} (order : ChainLegOrder I) (r : R) :
    (order.legs r).length = (I.rightFibre r).card := by
  classical
  rw [← order.toFinset_eq_rightFibre r]
  exact (List.toFinset_card_of_nodup (order.nodup r)).symm

end SymPlGH.ProjectingSpider
