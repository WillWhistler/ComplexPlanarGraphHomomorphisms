module

public import SymPlGH.Problem.BooleanAdjacency
public import SymPlGH.Problem.GHPottsRationalPresentation

/-!
# The four-colour bilinear GH factor

This is the `Q((x,y),(u,v)) = (-1)^(xv+yu)` factor, in the public fixed-field GH presentation. Its value is the
mod-two adjacency-kernel count proved for labelled multigraphs.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.BooleanBilinear

open PlanarCounting.Statement
open SymPlGH.GHStatement
open scoped Classical BigOperators

private abbrev Colour := ZMod 2 × ZMod 2
private abbrev ColourCount := Fintype.card Colour

private def colourEquiv : Colour ≃ Fin ColourCount :=
  Fintype.equivFin Colour

private def splitAssignment {V : Type} :
    (V → Fin ColourCount) ≃
      (V → ZMod 2) × (V → ZMod 2) where
  toFun assignment :=
    (fun vertex => (colourEquiv.symm (assignment vertex)).2,
      fun vertex => (colourEquiv.symm (assignment vertex)).1)
  invFun pair vertex := colourEquiv (pair.2 vertex, pair.1 vertex)
  left_inv assignment := by
    funext vertex
    simp
  right_inv pair := by
    cases pair
    simp

end SymPlGH.BooleanBilinear
