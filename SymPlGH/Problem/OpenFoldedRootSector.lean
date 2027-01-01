module

public import SymPlGH.Problem.OpenFoldedHostFaceGeometry
public import SymPlGH.Problem.Live.LiveRootContourOrbit
public import SymPlGH.Complexity.Structured.FramedListFilter

/-!
# Read the inward fringe sector of a folded white petal

The entry and exit are on one decorated hub contour. Between
them the only geometric flag is the other petal dart at the hub.
The fringe decoder addresses in that sector stay in contour order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.PermutationSystem
open SymPlGH.Complexity.Structured SymPlGH.TwoSorted Equiv.Perm

abbrev N_openFoldedRootSector := natBitEncoding
abbrev B_openFoldedRootSector := boolBitEncoding
abbrev OpenFoldedRootSector.Slot := physicalRootPortBits
open OpenFoldedRootSector
abbrev Row_openFoldedRootSector := listBitEncoding Slot
abbrev Step_openFoldedRootSector := fieldedCheckerboardStepBits
abbrev Input_openFoldedRootSector := prodBitEncoding Step_openFoldedRootSector rootRosterBits

/-- Rotate the actual hub contour at the entry. Read its inward
fringes and the complementary decorated row following the exit. -/
def foldedWhiteRootSectorProgram : Program (FieldedCheckerboardStep × RootRoster)
    (List DecoratedRootSlot × List DecoratedRootSlot) Input_openFoldedRootSector (prodBitEncoding Row_openFoldedRootSector Row_openFoldedRootSector) := by
  let step := projectFirst Step_openFoldedRootSector rootRosterBits
  let flags := foldedWhiteStepSlotsProgram.comp step
  let entry := (projectFirst N_openFoldedRootSector (prodBitEncoding N_openFoldedRootSector (prodBitEncoding N_openFoldedRootSector B_openFoldedRootSector))).comp flags
  let tail := (projectSecond N_openFoldedRootSector (prodBitEncoding N_openFoldedRootSector (prodBitEncoding N_openFoldedRootSector B_openFoldedRootSector))).comp flags
  let exit := (projectFirst N_openFoldedRootSector B_openFoldedRootSector).comp ((projectSecond N_openFoldedRootSector (prodBitEncoding N_openFoldedRootSector B_openFoldedRootSector)).comp tail)
  let atFlag (address : Program _ ℕ Input_openFoldedRootSector N_openFoldedRootSector) := (constant Input_openFoldedRootSector B_openFoldedRootSector false).fanout address
  let roots := projectSecond Step_openFoldedRootSector rootRosterBits
  let hub := (rootWordContainingPortProgram Slot).comp ((atFlag entry).fanout roots)
  let turn := (degreeTwoPhysicalVisitsProgram Slot).comp (hub.fanout (atFlag entry))
  let boundary := (firstIndexFramedList Slot).comp ((atFlag exit).fanout turn)
  let inward := (takeFramedList Slot).comp (boundary.fanout turn)
  let outward := (dropVariableFramedList Slot).comp ((successor.comp boundary).fanout turn)
  exact ((filterFramedList (projectFirst B_openFoldedRootSector N_openFoldedRootSector)).comp inward).fanout outward

attribute [local irreducible] foldedWhiteStepSlotsProgram rootWordContainingPortProgram degreeTwoPhysicalVisitsProgram

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

private abbrev GraphInput := FieldedEvenEdgefulInput R
private abbrev source (x : GraphInput R) := publicBlockFaceMap x.val.val.graph
private abbrev trace (x : GraphInput R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram foldedWhiteRootSectorProgram

end SymPlGH.Record
