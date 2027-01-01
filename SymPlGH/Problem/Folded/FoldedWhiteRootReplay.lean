module

public import SymPlGH.Problem.Chronological.ChronologicalFoldedWhiteLeaf
public import SymPlGH.Problem.Chronological.ChronologicalBlackLeafRootSuccessor
public import SymPlGH.Problem.Chronological.ChronologicalBigonRoots

/-!
# Carry the folded white petal's root roster

The folded hub receives one paid decoder in the retired entry
slot. Only the tip row is removed at an open hub. In the
two-corner terminal case both roots go to the closed component.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.PermutationSystem
open SymPlGH.Source.Permutation SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.Structured SymPlGH.TwoSorted

abbrev N_foldedWhiteRootReplay := natBitEncoding
abbrev B_foldedWhiteRootReplay := boolBitEncoding
abbrev FoldedWhiteRootReplay.Slot := physicalRootPortBits
open FoldedWhiteRootReplay
abbrev Row_foldedWhiteRootReplay := listBitEncoding Slot
abbrev Rows_foldedWhiteRootReplay := listBitEncoding Row_foldedWhiteRootReplay
abbrev Step_foldedWhiteRootReplay := fieldedCheckerboardStepBits
abbrev FoldedWhiteRootReplay.Roots := prodBitEncoding Step_foldedWhiteRootReplay (prodBitEncoding N_foldedWhiteRootReplay Rows_foldedWhiteRootReplay)

/-- The same original folded row determines the tip, the paid
hub socket and the case of an empty successor. -/
def foldedWhiteStepRootRosterProgram :
    Program (FieldedCheckerboardStep × (ℕ × List (List DecoratedRootSlot))) (List (List DecoratedRootSlot))
      Roots Rows_foldedWhiteRootReplay := by
  let step := projectFirst Step_foldedWhiteRootReplay (prodBitEncoding N_foldedWhiteRootReplay Rows_foldedWhiteRootReplay)
  let input := projectSecond Step_foldedWhiteRootReplay (prodBitEncoding N_foldedWhiteRootReplay Rows_foldedWhiteRootReplay)
  let roots := (projectSecond N_foldedWhiteRootReplay Rows_foldedWhiteRootReplay).comp input
  let ref := (projectFirst N_foldedWhiteRootReplay Rows_foldedWhiteRootReplay).comp input
  let slots := foldedWhiteStepSlotsProgram.comp step
  let entry := (projectFirst N_foldedWhiteRootReplay (prodBitEncoding N_foldedWhiteRootReplay (prodBitEncoding N_foldedWhiteRootReplay B_foldedWhiteRootReplay))).comp slots
  let rest := (projectSecond N_foldedWhiteRootReplay (prodBitEncoding N_foldedWhiteRootReplay (prodBitEncoding N_foldedWhiteRootReplay B_foldedWhiteRootReplay))).comp slots
  let tip := (projectFirst N_foldedWhiteRootReplay (prodBitEncoding N_foldedWhiteRootReplay B_foldedWhiteRootReplay)).comp rest
  let terminal := (projectSecond N_foldedWhiteRootReplay B_foldedWhiteRootReplay).comp ((projectSecond N_foldedWhiteRootReplay (prodBitEncoding N_foldedWhiteRootReplay B_foldedWhiteRootReplay)).comp rest)
  let stays := retainedFramedFilter Roots Row_foldedWhiteRootReplay roots (by
    let state := projectFirst Roots Row_foldedWhiteRootReplay
    let place := (constant Roots B_foldedWhiteRootReplay false).fanout tip
    let selected := (rootWordHasPortProgram Slot).comp ((place.comp state).fanout (projectSecond Roots Row_foldedWhiteRootReplay))
    exact (ofFiniteDomain B_foldedWhiteRootReplay B_foldedWhiteRootReplay Bool.not).comp selected)
  let graft := (singletonFramedList (prodBitEncoding N_foldedWhiteRootReplay N_foldedWhiteRootReplay)).comp (entry.fanout ref)
  let update := bigonStepRootRosterProgram.comp ((step.fanout graft).fanout stays)
  exact (selectByBool Rows_foldedWhiteRootReplay).comp (terminal.fanout ((constant Roots Rows_foldedWhiteRootReplay []).fanout update))

attribute [local irreducible] foldedWhiteStepSlotsProgram bigonStepRootRosterProgram

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

private abbrev Input := FieldedEvenEdgefulInput R
private abbrev source (x : Input R) := publicBlockFaceMap x.val.val.graph
private abbrev trace (x : Input R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

end SymPlGH.Record
