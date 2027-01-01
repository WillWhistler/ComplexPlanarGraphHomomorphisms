module

public import SymPlGH.Problem.Folded.FoldedRegionRecipeBody
public import SymPlGH.Problem.Folded.FoldedRegionComponentReads
public import SymPlGH.Problem.Swept.SweptRegionCapBody

/-!
# Compute residual cap frames from the original graft contour

The marked incidence distinguishes the two ends of a residual
interior half-edge from an exposed inward lead. The original
address of an exterior lead is written above the raw half-edge range.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured
open PlanarHom PlanarHom.Complexity PairProjectionMachines PlanarHom.RadialPotts.Numeric

abbrev N_foldedRawContourCaps := PlanarHom.Complexity.BitEncoding.nat
abbrev L_foldedRawContourCaps := N_foldedRawContourCaps.list
private abbrev Flag := PlanarHom.Complexity.BitEncoding.bool
private abbrev Mark := Flag.prod (N_foldedRawContourCaps.prod N_foldedRawContourCaps)
private abbrev Marks := Mark.list
abbrev Code_foldedRawContourCaps := markedBodyIncidenceCode.prod L_foldedRawContourCaps

/-- The selected interior mark is shared with the forest scan. -/
def readFoldedInteriorHalf (marks : List BodyEdgeMark) (n : ℕ) : Bool :=
  (marks.getD n (false,0,0)).1

/-- Each residual edge in the final contour is charged once.
The exterior offset cannot identify it with an interior endpoint. -/
def foldedRawContourCapFrame (input : MarkedBodyIncidence × List ℕ) : FoldedRegionCapFrame :=
  let marks := input.1.2
  let raw := input.2
  (numberedDistinctLabels ((raw.map (·/2)).filter (readFoldedInteriorHalf marks)),
    raw.map (fun a => if readFoldedInteriorHalf marks (a/2) then a else 2*marks.length+a))

private theorem fp_readFoldedInteriorHalf : FP (Marks.prod N_foldedRawContourCaps) Flag
    (fun input => readFoldedInteriorHalf input.1 input.2) := by
  exact (PlanarHom.FisherCodeMachines.fp_getD Mark (false,0,0)).comp
    (fp_fst Flag (N_foldedRawContourCaps.prod N_foldedRawContourCaps))

theorem fp_foldedRawContourCapFrame :
    FP Code_foldedRawContourCaps (L_foldedRawContourCaps.prod L_foldedRawContourCaps) foldedRawContourCapFrame := by
  let marks := (fp_fst markedBodyIncidenceCode L_foldedRawContourCaps).comp
    (fp_snd PlanarHom.Complexity.BitEncoding.unaryNat Marks)
  let raw := fp_snd markedBodyIncidenceCode L_foldedRawContourCaps
  let half := fp_div (fp_id N_foldedRawContourCaps) (fp_const N_foldedRawContourCaps N_foldedRawContourCaps 2)
  let halves := raw.comp (ListMapMachines.fp_map N_foldedRawContourCaps N_foldedRawContourCaps _ half)
  let live := (marks.pair halves).comp (ListContextFilterMachines.fp_filterWithContext Marks N_foldedRawContourCaps _
    fp_readFoldedInteriorHalf)
  let residual := live.comp fp_numberedDistinctLabels
  let atRow := fp_snd Marks N_foldedRawContourCaps
  let inside := ((fp_fst Marks N_foldedRawContourCaps).pair (atRow.comp half)).comp fp_readFoldedInteriorHalf
  let length := (fp_fst Marks N_foldedRawContourCaps).comp (ListCodecMachines.fp_length Mark)
  let exterior := fp_add (fp_add length length) atRow
  have marked : FP (Marks.prod N_foldedRawContourCaps) Flag (fun input => decide (readFoldedInteriorHalf input.1 (input.2/2) = true)) := by
    apply inside.congr
    intro input
    change readFoldedInteriorHalf input.1 (input.2/2) = _
    simp
  let patched := (marks.pair raw).comp (ListContextMachines.fp_mapWithContext Marks N_foldedRawContourCaps N_foldedRawContourCaps _
    (marked.ite atRow exterior))
  apply (residual.pair patched).congr
  intro input
  unfold foldedRawContourCapFrame
  change (numberedDistinctLabels ((input.2.map (fun a => a/2)).filter (readFoldedInteriorHalf input.1.2)),
    input.2.map (fun a => if readFoldedInteriorHalf input.1.2 (a/2) then a else
      input.1.2.length+input.1.2.length+a)) = _
  congr 1
  apply List.map_congr_left
  intro a _
  congr 1
  omega

/-- Compile the cap frame from the actual incidence and final
graft contour. No residual occurrence list is supplied. -/
def foldedRawContourCapFrameProgram :
    Program (MarkedBodyIncidence × List ℕ) FoldedRegionCapFrame Code_foldedRawContourCaps.toFinEncoding foldedRegionCapFrameBits :=
  Program.ofPolytime _ _ foldedRawContourCapFrame fp_foldedRawContourCapFrame

end SymPlGH.Record

namespace PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision

open SymPlGH SymPlGH.Record Kasteleyn Set PlaneDrawing
open scoped Classical

variable {V E B : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
  {chart W : Plane ≃ₜ Plane} {boundary : B → Set Plane} [Fintype E] [Fintype B]
  {old : SweptSegmentChart chart (fun e : E => range (D.curve e))}
  {gates : SweptSegmentChart chart boundary} (M : old.SweptWindowSubdivision gates W)
  {n : ℕ} (site : V ≃ Fin n) (edges : Fin (Fintype.card E) ≃ E)

local notation "Half" => (M.cuts.Piece × Bool)
local notation "CutDrawing" => M.cuts.drawing D
local notation "CutPort" => PlaneDrawing.SweptCutPort CutDrawing W
local notation "number" => M.originalHalfEdgeNumber edges
local notation "halfRow" => M.originalHalfEdgeRow edges
local notation "inside" => (PlaneDrawing.sweptRegionBody CutDrawing W)

variable [DecidableEq M.cuts.Piece] [DecidableEq ((M.cuts.drawing D).SweptCutPort W)]

end PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision
