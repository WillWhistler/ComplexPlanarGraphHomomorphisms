module

public import SymPlGH.Problem.Planar.PlanarThreeColouringOneInThreeOpenShape

/-!
# Internal connectivity of the open one-in-three cell

The closed 40-dart map has an artificial outer boundary vertex. Its
connectedness alone does not show that the actual 11 internal vertices
stay connected when this outer vertex is removed. Here the actual
internal edges give a rank-decreasing spanning tree. Each of the three
free boundary ends is paired to a vertex in that same tree.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Diagram

/-- An actual internal edge of the open cell, oriented from one
internal vertex to another. Boundary flags cannot witness this. -/
def OneInThreeOpenInternalStep (source target : Fin 11) : Prop :=
  ∃ dart : Fin 40,
    oneInThreeClauseOpenAttach dart = Sum.inl source ∧
    oneInThreeClauseOpenAttach
      (oneInThreeClauseOpenPairing dart) = Sum.inl target

instance (source target : Fin 11) :
    Decidable (OneInThreeOpenInternalStep source target) :=
  inferInstanceAs (Decidable (∃ dart : Fin 40,
    oneInThreeClauseOpenAttach dart = Sum.inl source ∧
    oneInThreeClauseOpenAttach
      (oneInThreeClauseOpenPairing dart) = Sum.inl target))

end SymPlGH.Problem
