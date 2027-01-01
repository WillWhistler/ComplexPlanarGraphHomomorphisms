module

public import SymPlGH.Problem.PhysicalCopiedRootLayout
public import SymPlGH.Problem.Terminal.TerminalCopiedRootLayouts

/-!
# Read both original COPY contours in the final host

The two fresh root layouts use the decoder addresses in the selected
contours. The other slots keep their measured layouts and owner reads.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Record.BoundHostSlot

private abbrev baseSite (input : SelectedHostRecipeInput) :=
  checkerboardBlackSocketPair input.1.2 (foldedWhiteStepSlotsProgram.run input.1.1).1

private abbrev tipSite (input : SelectedHostRecipeInput) :=
  checkerboardBlackSocketPair input.1.2 (foldedWhiteStepSlotsProgram.run input.1.1).2.1

open SymPlGH.Source SymPlGH.Algorithm.Pfaffian SymPlGH.TwoSorted SymPlGH.Record.SavedHostTree

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

private abbrev Input := FieldedEvenEdgefulInput R
private abbrev source (x : Input R) := publicBlockFaceMap x.val.val.graph
private abbrev trace (x : Input R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

end SymPlGH.Record
