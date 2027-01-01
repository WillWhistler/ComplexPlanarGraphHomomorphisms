module

public import SymPlGH.Bridge.PaletteActual.PaletteActualAdjacentTwoPortBoxFirst
public import SymPlGH.Diagram.CodeRawBackedBoundaryTwoPortAdjacentInsertionMachine
public import SymPlGH.Diagram.CodeBoundaryRelabelIsomorphism
public import SymPlGH.Diagram.CodeDisjoint
public import SymPlGH.Diagram.HalfEdgeIsomorphismComposition
public import SymPlGH.Diagram.HalfEdgeIsomorphismDisjoint
public import SymPlGH.Diagram.CodeBoundaryTwoPortInsertIndices
public import SymPlGH.Source.BoundaryTwoPortAdjacentInsertion
public import SymPlGH.Source.Permutation.PermutationCycleJoin
public import SymPlGH.Diagram.CodeGlueDenotation
public import SymPlGH.Diagram.HalfEdgeIsomorphismGlueOpen
public import SymPlGH.Diagram.Glue
public import SymPlGH.Diagram.CodeGlueFourBoundaryCarrier
public import SymPlGH.Diagram.CodeBoundaryAfterPairValue
public import SymPlGH.Diagram.CodeBoundaryRelabelNaturality
public import SymPlGH.Diagram.CodeBoundaryRelabel
public import SymPlGH.Diagram.CodeGlue
public import Mathlib.GroupTheory.Perm.Fin
public import SymPlGH.Source.BoundaryRotation
public import SymPlGH.Diagram.CodeBoundaryRelabelDenotation
/-!
# Shape comparison for actual binary palette attachment

The palette construction and the costed adjacent insertion use the
same backward host rotation, consecutive pair glue, and final forward
boundary rotation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram

variable {F : Type} [Field F] {d : ℕ}

namespace PaletteFormalBoundary

private theorem relabelColour_gadget
    {n : ℕ} {palette : Palette F d}
    {word newWord : Fin n → Bool}
    (diagram : PaletteFormalBoundary palette word)
    (h : word = newWord) :
    (diagram.relabelColour h).gadget = diagram.gadget := by
  cases h
  rfl

end PaletteFormalBoundary
end SymPlGH.Bridge
