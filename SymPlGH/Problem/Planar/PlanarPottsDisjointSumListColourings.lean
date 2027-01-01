module

public import SymPlGH.Problem.Planar.PlanarPottsDisjointSumList
public import SymPlGH.Problem.Planar.PlanarPottsDisjointSumJoin

/-!
# Proper colourings of a finite disjoint plane-map forest

The numbered disjoint sum has exactly the Cartesian product of the
proper colourings of its components. This is the counting baseline for
subsequent port equalities in a mixed-join trace; it applies before the
forest becomes a connected official query.
-/

@[expose] public section

namespace SymPlGH.Problem.Potts

open SymPlGH.Source
open SymPlGH.Problem
open scoped Classical

abbrev Colourings (code : MapCode) :=
  {colour : Fin code.dartCount → Fin 3 // ProperThreeColouring code colour}

/-- The exact colouring equivalence for two numbered components. -/
def properThreeColouringDisjointSumEquiv (left right : MapCode) :
    Colourings (left.disjointSum right) ≃
      Colourings left × Colourings right where
  toFun colour :=
    let pair := disjointSumColourEquiv left right (Fin 3) colour.1
    let hpair := (properThreeColouring_disjointSum_iff left right colour.1).mp
      colour.2
    (⟨pair.1, hpair.1⟩, ⟨pair.2, hpair.2⟩)
  invFun pair := by
    let equiv := disjointSumColourEquiv left right (Fin 3)
    let colour := equiv.symm (pair.1.1, pair.2.1)
    refine ⟨colour, (properThreeColouring_disjointSum_iff
      left right colour).mpr ?_⟩
    have hpair : equiv colour = (pair.1.1, pair.2.1) :=
      equiv.apply_symm_apply _
    change ProperThreeColouring left (equiv colour).1 ∧
      ProperThreeColouring right (equiv colour).2
    rw [hpair]
    exact ⟨pair.1.2, pair.2.2⟩
  left_inv colour := by
    apply Subtype.ext
    exact (disjointSumColourEquiv left right (Fin 3)).left_inv colour.1
  right_inv pair := by
    apply Prod.ext <;> apply Subtype.ext
    · exact congrArg Prod.fst
        ((disjointSumColourEquiv left right (Fin 3)).right_inv
          (pair.1.1, pair.2.1))
    · exact congrArg Prod.snd
        ((disjointSumColourEquiv left right (Fin 3)).right_inv
          (pair.1.1, pair.2.1))

end SymPlGH.Problem.Potts
