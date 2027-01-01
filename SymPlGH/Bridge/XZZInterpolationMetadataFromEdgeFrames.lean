module

public import SymPlGH.Bridge.XZZCapTriplesSourceProgram

/-!
# Complete source-paid XZZ interpolation metadata

The physically framed source edge list pays for both degree markers,
both exponent-word lists, both exact rational cap-row lists, and the
selected coefficient positions. The graph-answer list is supplied
separately by the public planar query writer.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.XZZ
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev U_xZZInterpolationMetadataFromEdgeFrames := listBitEncoding unitBitEncoding
abbrev XZZInterpolationMetadataFromEdgeFrames.W := (List Unit × List Unit) × List Unit
open XZZInterpolationMetadataFromEdgeFrames
abbrev XZZInterpolationMetadataFromEdgeFrames.WE := prodBitEncoding (prodBitEncoding U_xZZInterpolationMetadataFromEdgeFrames U_xZZInterpolationMetadataFromEdgeFrames) U_xZZInterpolationMetadataFromEdgeFrames
abbrev XZZInterpolationMetadataFromEdgeFrames.WL := listBitEncoding WE
abbrev XZZInterpolationMetadataFromEdgeFrames.T := (ℚ × ℚ) × ℚ
abbrev XZZInterpolationMetadataFromEdgeFrames.TE := prodBitEncoding
  (prodBitEncoding ratBitEncoding ratBitEncoding)
  ratBitEncoding
abbrev XZZInterpolationMetadataFromEdgeFrames.Grid := List W × List T
abbrev XZZInterpolationMetadataFromEdgeFrames.GE := prodBitEncoding WL (listBitEncoding TE)
abbrev XZZInterpolationMetadataFromEdgeFrames.Metadata := List ℕ × (Grid × Grid)
abbrev XZZInterpolationMetadataFromEdgeFrames.ME := prodBitEncoding (listBitEncoding natBitEncoding)
  (prodBitEncoding GE GE)

/-- Standard-TM2 printer for every non-answer input field of the
physical XZZ selected-coefficient readout. -/
noncomputable def xzzInterpolationMetadataFromEdgeFramesProgram
    {Edge : Type} (edgeEncoding : BitEncoding Edge) :
    Program (List Edge) Metadata
      (listBitEncoding edgeEncoding) ME := by
  let markers := xzzSourceEdgeDegreeMarkersProgram edgeEncoding
  let cycleMarkers := (projectFirst U_xZZInterpolationMetadataFromEdgeFrames U_xZZInterpolationMetadataFromEdgeFrames).comp markers
  let crossMarkers := (projectSecond U_xZZInterpolationMetadataFromEdgeFrames U_xZZInterpolationMetadataFromEdgeFrames).comp markers
  let cycleWords := xzzExplicitExponentWordsFromMarkersProgram.comp
    cycleMarkers
  let cycleCaps := xzzCapTriplesFromMarkersProgram.comp
    cycleMarkers
  let crossWords := xzzExplicitExponentWordsFromMarkersProgram.comp
    crossMarkers
  let crossCaps := xzzCapTriplesFromMarkersProgram.comp
    crossMarkers
  let selected := xzzSelectedPositionsFromEdgeFramesProgram
    edgeEncoding
  exact selected.fanout
    ((cycleWords.fanout cycleCaps).fanout
      (crossWords.fanout crossCaps))

/-- Every metadata field has exactly the semantic degree and order
required by the two-grid interpolation endpoint. -/
theorem xzzInterpolationMetadataFromEdgeFramesProgram_explicit
    {Edge : Type} (edgeEncoding : BitEncoding Edge)
    (edges : List Edge) :
    (xzzInterpolationMetadataFromEdgeFramesProgram
      edgeEncoding).run edges =
      ((explicitSelectedCoefficientIndices
          (4 * edges.length) (2 * edges.length)).map Fin.val,
        ((List.ofFn (xzzExplicitExponentWords (4 * edges.length)),
          List.ofFn (xzzExplicitCapTriple (4 * edges.length))),
         (List.ofFn (xzzExplicitExponentWords (2 * edges.length)),
          List.ofFn (xzzExplicitCapTriple (2 * edges.length))))) := by
  simp only [xzzInterpolationMetadataFromEdgeFramesProgram,
    Program.fanout_run, Program.comp_run,
    xzzSourceEdgeDegreeMarkersProgram_run,
    projectFirst_run, projectSecond_run,
    xzzExplicitExponentWordsFromMarkersProgram_explicit,
    xzzCapTriplesFromMarkersProgram_explicit,
    xzzSelectedPositionsFromEdgeFramesProgram_explicit]

end SymPlGH.Bridge
