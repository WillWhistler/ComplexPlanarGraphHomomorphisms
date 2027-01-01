module

public import SymPlGH.Bridge.XZZExplicitExponentWordsProgram
public import SymPlGH.Complexity.Structured.FramedUnaryIndices

/-!
# Source-paid marker pairs for the XZZ cap query grid

The replacement graph printer takes physical unit-marker lists, whereas
the coefficient readout indexes its query grid by binary naturals.
Each unary index below is charged to the framed exponent-word row
that generated it. The two grids have exactly the same row-major order.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.XZZ
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev U_xZZPaidCapMarkerGrid := listBitEncoding unitBitEncoding
abbrev XZZPaidCapMarkerGrid.W := (List Unit × List Unit) × List Unit
open XZZPaidCapMarkerGrid
abbrev XZZPaidCapMarkerGrid.WE := prodBitEncoding (prodBitEncoding U_xZZPaidCapMarkerGrid U_xZZPaidCapMarkerGrid) U_xZZPaidCapMarkerGrid
abbrev XZZPaidCapMarkerGrid.WL := listBitEncoding WE
abbrev XZZPaidCapMarkerGrid.UU := prodBitEncoding U_xZZPaidCapMarkerGrid U_xZZPaidCapMarkerGrid

/-- Print every zero-based row number as a physical marker list. -/
noncomputable def xzzExponentWordRowMarkerProgram :
    Program (List W) (List (List Unit)) WL (listBitEncoding U_xZZPaidCapMarkerGrid) :=
  (mapFramedList unaryMarkers).comp (framedUnaryIndices WE)

/-- The row marker program lists the row markers of the exponent words. -/
@[simp] theorem xzzExponentWordRowMarkerProgram_run
    (words : List W) :
    xzzExponentWordRowMarkerProgram.run words =
      (List.range words.length).map
        (fun index => List.replicate index ()) := by
  simp [xzzExponentWordRowMarkerProgram, unaryMarkers]

/-- The two source degree lists generate the complete physical cap grid. -/
noncomputable def xzzCapMarkerGridFromMarkersProgram :
    Program (List Unit × List Unit)
      (List (List Unit × List Unit)) UU (listBitEncoding UU) := by
  let cycle := (xzzExponentWordRowMarkerProgram.comp
    xzzExplicitExponentWordsFromMarkersProgram).comp
      (projectFirst U_xZZPaidCapMarkerGrid U_xZZPaidCapMarkerGrid)
  let cross := (xzzExponentWordRowMarkerProgram.comp
    xzzExplicitExponentWordsFromMarkersProgram).comp
      (projectSecond U_xZZPaidCapMarkerGrid U_xZZPaidCapMarkerGrid)
  exact (cartesianFramedList U_xZZPaidCapMarkerGrid U_xZZPaidCapMarkerGrid).comp (cycle.fanout cross)

/-- On marker lists of lengths `nCycle` and `nCross`, the cap marker grid program returns all pairs
    of marker lists whose lengths are indices of the explicit degree-three index lists. -/
theorem xzzCapMarkerGridFromMarkersProgram_explicit
    (nCycle nCross : ℕ) :
    xzzCapMarkerGridFromMarkersProgram.run
      (List.replicate nCycle (), List.replicate nCross ()) =
      ((List.range (explicitDegreeThreeIndices nCycle).length).map
        (fun index => List.replicate index ())) ×ˢ
      ((List.range (explicitDegreeThreeIndices nCross).length).map
        (fun index => List.replicate index ())) := by
  simp only [xzzCapMarkerGridFromMarkersProgram,
    Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run,
    xzzExponentWordRowMarkerProgram_run,
    xzzExplicitExponentWordsFromMarkersProgram_explicit,
    List.length_ofFn, cartesianFramedList_run]
  rfl

/-- One framed entry per source edge pays for every physical cap pair. -/
noncomputable def xzzCapMarkerGridFromEdgeFramesProgram
    {Edge : Type} (edgeEncoding : BitEncoding Edge) :
    Program (List Edge) (List (List Unit × List Unit))
      (listBitEncoding edgeEncoding) (listBitEncoding UU) :=
  xzzCapMarkerGridFromMarkersProgram.comp
    (xzzSourceEdgeDegreeMarkersProgram edgeEncoding)

/-- The cap marker grid program on edge frames returns the explicit grid of marker lists for the
    degree-three indices of `4` times the number of edges. -/
theorem xzzCapMarkerGridFromEdgeFramesProgram_explicit
    {Edge : Type} (edgeEncoding : BitEncoding Edge)
    (edges : List Edge) :
    (xzzCapMarkerGridFromEdgeFramesProgram edgeEncoding).run edges =
      ((List.range (explicitDegreeThreeIndices
        (4 * edges.length)).length).map
          (fun index => List.replicate index ())) ×ˢ
      ((List.range (explicitDegreeThreeIndices
        (2 * edges.length)).length).map
          (fun index => List.replicate index ())) := by
  rw [xzzCapMarkerGridFromEdgeFramesProgram, Program.comp_run,
    xzzSourceEdgeDegreeMarkersProgram_run]
  exact xzzCapMarkerGridFromMarkersProgram_explicit
    (4 * edges.length) (2 * edges.length)

private theorem mapPairProduct
    {α β γ δ : Type*} (first : List α) (second : List β)
    (f : α → γ) (g : β → δ) :
    (first.map f) ×ˢ (second.map g) =
      (first ×ˢ second).map
        (fun pair => (f pair.1, g pair.2)) := by
  induction first with
  | nil => simp
  | cons entry rest ih =>
      simp [List.product_cons, List.map_append,
        List.map_map, ih, Function.comp_def]

/-- The literal marker grid is the binary cap grid with each index
expanded to exactly that many unit markers, in the same row order. -/
theorem xzzCapMarkerGridFromEdgeFramesProgram_eq_paidCapGrid
    {Edge : Type} (edgeEncoding : BitEncoding Edge)
    (edges : List Edge) :
    (xzzCapMarkerGridFromEdgeFramesProgram edgeEncoding).run edges =
      ((xzzCapGridFromEdgeFramesProgram edgeEncoding).run edges).map
        (fun pair =>
          (List.replicate pair.1 (), List.replicate pair.2 ())) := by
  rw [xzzCapMarkerGridFromEdgeFramesProgram_explicit,
    xzzCapGridFromEdgeFramesProgram_explicit]
  exact mapPairProduct _ _
    (fun index => List.replicate index ())
    (fun index => List.replicate index ())

end SymPlGH.Bridge
