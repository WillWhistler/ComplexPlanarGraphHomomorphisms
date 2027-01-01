module

public import SymPlGH.Problem.Numbered.NumberedRootShoreReads
public import SymPlGH.Problem.Checkerboard.CheckerboardReplaySeed

/-!
# A retained decoder in every live numbered root

The entrance places one decoder at each root. Retiring a corner
does not erase the root's old decoders. The merged degree-two row
keeps the decoders on both contours.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.NativeOwner SymPlGH.UnitEquation
open SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold SymPlGH.TwoSorted

/-- Every live contour carries a decoder slot. -/
def RootRosterHasDecoder (roots : RootRoster) : Prop :=
  ∀ row ∈ roots, ∃ id : ℕ, (true,id) ∈ row

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

private abbrev Input := FieldedEvenEdgefulInput R
private abbrev source (x : Input (R := R)) := publicBlockFaceMap x.val.val.graph
private abbrev trace (x : Input (R := R)) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram
  degreeTwoStepRootRosterProgram fieldedCheckerboardNumberedRootMoveProgram

variable (D : FramedProductData P R)

private abbrev Connected := FieldedNonzeroConnectedInput D.residuePalette

end SymPlGH.Record
