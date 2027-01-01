module

public import SymPlGH.Problem.Folded.FoldedRawContourCaps

/-!
# Seal the cap frames from the original component plan

Each frame is computed from its emitted final graft word and the
same marked original incidence. The recipe keeps the open
and closed component orders and their measured insertion code.
-/

@[expose] public section

noncomputable section
set_option maxRecDepth 2600

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured
open PlanarHom.Complexity PairProjectionMachines

abbrev N_foldedRegionRecipeFromPlan := PlanarHom.Complexity.BitEncoding.nat
abbrev FoldedRegionRecipeFromPlan.SL := N_foldedRegionRecipeFromPlan.list
open FoldedRegionRecipeFromPlan
abbrev Edit_foldedRegionRecipeFromPlan := N_foldedRegionRecipeFromPlan.prod (N_foldedRegionRecipeFromPlan.prod SL)
abbrev FoldedRegionRecipeFromPlan.Trace := (SL.prod Edit_foldedRegionRecipeFromPlan.list).toFinEncoding
abbrev FoldedRegionRecipeFromPlan.Handle := listBitEncoding natBitEncoding
abbrev HandleRead := prodBitEncoding Handle (optionBitEncoding Handle)
private abbrev Rim := rationalRimBodyInputEncoding
abbrev FoldedRegionRecipeFromPlan.Read := foldedRegionComponentReadBits
abbrev Marked_foldedRegionRecipeFromPlan := markedBodyIncidenceCode.toFinEncoding

/-- Compute the cap frame from the selected original half-edges
and the cell's own final raw graft contour. -/
def foldedRegionCapFrameFromMarksProgram :
    Program (MarkedBodyIncidence × FoldedRegionComponentRead) FoldedRegionCapFrame
      (prodBitEncoding Marked_foldedRegionRecipeFromPlan Read) foldedRegionCapFrameBits := by
  let marked := projectFirst Marked_foldedRegionRecipeFromPlan Read
  let part := (projectSecond foldedRegionComponentRootBits (prodBitEncoding Trace HandleRead)).comp
    (projectSecond Marked_foldedRegionRecipeFromPlan Read)
  let contour := (projectFirst Trace HandleRead).comp part
  have markedFP := (FP.ofLocalProgram marked).transportOutput (ec := markedBodyIncidenceCode) (fun _ => rfl)
  have traceFP := (FP.ofLocalProgram contour).transportOutput (ec := SL.prod Edit_foldedRegionRecipeFromPlan.list) (fun _ => rfl)
  have raw := traceFP.comp (fp_fst SL Edit_foldedRegionRecipeFromPlan.list)
  let feed := (markedFP.pair raw).toLocalProgram (markedBodyIncidenceCode.prod SL).toFinEncoding (fun _ => rfl)
  exact foldedRawContourCapFrameProgram.comp feed

abbrev FoldedRegionRecipeFromPlan.Shared := foldedRegionSharedBodyBits
abbrev FoldedRegionRecipeFromPlan.Plan := foldedRegionOwnerPlanBits
abbrev FoldedRegionRecipeFromPlan.CellRows := listBitEncoding Read
abbrev FoldedRegionRecipeFromPlan.End := prodBitEncoding CellRows Edit_foldedRegionRecipeFromPlan.list.toFinEncoding

/-- Seal the actual cap and coefficient rows from a numbered
component plan on the same marked body. -/
def foldedRegionRecipeRowsFromPlanProgram :
    Program (MarkedBodyIncidence × FoldedRegionOwnerPlan) (Option FoldedRegionRecipeRows)
      (prodBitEncoding Marked_foldedRegionRecipeFromPlan Plan) (optionBitEncoding foldedRegionRecipeRowsBits) := by
  let marks := projectFirst Marked_foldedRegionRecipeFromPlan Plan
  let plan := projectSecond Marked_foldedRegionRecipeFromPlan Plan
  let opened := (projectFirst CellRows End).comp plan
  let tail := (projectSecond CellRows End).comp plan
  let closed := (projectFirst CellRows Edit_foldedRegionRecipeFromPlan.list.toFinEncoding).comp tail
  let insert := (projectSecond CellRows Edit_foldedRegionRecipeFromPlan.list.toFinEncoding).comp tail
  let frame := (projectSecond Marked_foldedRegionRecipeFromPlan Read).fanout foldedRegionCapFrameFromMarksProgram
  let cap := retainedWordRow frame
  let openCaps := cap.comp (marks.fanout opened)
  let closedCaps := cap.comp (marks.fanout closed)
  exact foldedRegionRecipeRowsProgram.comp (openCaps.fanout (closedCaps.fanout insert))

/-- Save the computed cap rows with the context kept in the archive. -/
def foldedRegionRecipeBodyFromPlanProgram :
    Program (FoldedRegionSharedBody × FoldedRegionOwnerPlan) (Option FoldedRegionRecipeBody)
      (prodBitEncoding Shared Plan) (optionBitEncoding foldedRegionRecipeBodyBits) := by
  let shared := projectFirst Shared Plan
  let marks := (projectFirst Marked_foldedRegionRecipeFromPlan SL.list.toFinEncoding).comp shared
  let rows := foldedRegionRecipeRowsFromPlanProgram.comp (marks.fanout (projectSecond Shared Plan))
  exact attachFoldedRegionRecipeRowsProgram.comp (rows.fanout shared)

/-- The recipe body program builds the recipe rows from the plan and, if they exist, pairs them
    with the shared body. -/
theorem foldedRegionRecipeBodyFromPlanProgram_fromRows (shared : FoldedRegionSharedBody)
    (plan : FoldedRegionOwnerPlan) :
    foldedRegionRecipeBodyFromPlanProgram.run (shared,plan) =
      (foldedRegionRecipeRowsFromPlanProgram.run (shared.1,plan)).map
        (fun rows => (shared,rows)) :=
  attachFoldedRegionRecipeRowsProgram_run _ _

end SymPlGH.Record
