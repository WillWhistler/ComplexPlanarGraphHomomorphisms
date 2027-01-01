module

public import SymPlGH.Bridge.XZZInterpolationMetadataFromEdgeFrames

/-!
# XZZ interpolation readout from source edge frames and oracle answers

All non-answer fields are printed from the physical source edge list.
The answer list is the sole remaining input to the standard-TM2
interpolation and selected-coefficient sum.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.XZZ
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open PlanarHom
open PlanarHom.MultiGraph
open PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization

abbrev U_xZZSourcePaidPhysicalReadoutProgram := listBitEncoding unitBitEncoding
private abbrev W := (List Unit × List Unit) × List Unit
abbrev XZZSourcePaidPhysicalReadoutProgram.WE := prodBitEncoding (prodBitEncoding U_xZZSourcePaidPhysicalReadoutProgram U_xZZSourcePaidPhysicalReadoutProgram) U_xZZSourcePaidPhysicalReadoutProgram
open XZZSourcePaidPhysicalReadoutProgram
abbrev XZZSourcePaidPhysicalReadoutProgram.WL := listBitEncoding WE
abbrev QL_xZZSourcePaidPhysicalReadoutProgram := listBitEncoding ratBitEncoding
abbrev XZZSourcePaidPhysicalReadoutProgram.TE := prodBitEncoding
  (prodBitEncoding ratBitEncoding ratBitEncoding)
  ratBitEncoding
abbrev XZZSourcePaidPhysicalReadoutProgram.GE := prodBitEncoding WL (listBitEncoding TE)
private abbrev ME := prodBitEncoding (listBitEncoding natBitEncoding)
  (prodBitEncoding GE GE)

/-- The complete paid rational readout. The ordered oracle-answer
list is paired with metadata printed from actual source edge frames. -/
noncomputable def xzzSourcePaidPhysicalReadoutProgram
    {Edge : Type} (edgeEncoding : BitEncoding Edge) :
    Program (List Edge × List ℚ) ℚ
      (prodBitEncoding (listBitEncoding edgeEncoding) QL_xZZSourcePaidPhysicalReadoutProgram)
      ratBitEncoding := by
  let E := listBitEncoding edgeEncoding
  let edges := projectFirst E QL_xZZSourcePaidPhysicalReadoutProgram
  let answers := projectSecond E QL_xZZSourcePaidPhysicalReadoutProgram
  let metadata :=
    (xzzInterpolationMetadataFromEdgeFramesProgram
      edgeEncoding).comp edges
  let selected := (projectFirst
    (listBitEncoding natBitEncoding) (prodBitEncoding GE GE)).comp
      metadata
  let grids := (projectSecond
    (listBitEncoding natBitEncoding) (prodBitEncoding GE GE)).comp
      metadata
  exact xzzPhysicalSelectedCoefficientSumProgram.comp
    (selected.fanout (grids.fanout answers))

/-- The physical readout program recovers the value from the answers. -/
@[simp] theorem xzzSourcePaidPhysicalReadoutProgram_run
    {Edge : Type} (edgeEncoding : BitEncoding Edge)
    (edges : List Edge) (answers : List ℚ) :
    (xzzSourcePaidPhysicalReadoutProgram edgeEncoding).run
        (edges, answers) =
      let metadata :=
        (xzzInterpolationMetadataFromEdgeFramesProgram
          edgeEncoding).run edges
      xzzPhysicalSelectedCoefficientSumProgram.run
        (metadata.1, (metadata.2, answers)) := by
  simp [xzzSourcePaidPhysicalReadoutProgram]

end SymPlGH.Bridge
