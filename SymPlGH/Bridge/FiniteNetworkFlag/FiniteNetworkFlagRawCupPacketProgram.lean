module

public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawCompactBLPProgram
public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawTriangleRowProgram
public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawEdgeMarkersProgram
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Source-paid flag cup packet

The packet has the exact physical input type consumed by the compact
rational cup solver. All large frames are generated from source-paid
physical lists, and every row is produced by a standard-TM2 client.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Diagram
open SymPlGH.Complexity.Structured

abbrev N_finiteNetworkFlagRawCupPacketProgram := natBitEncoding
abbrev U_finiteNetworkFlagRawCupPacketProgram := unitBitEncoding
abbrev Q_finiteNetworkFlagRawCupPacketProgram := ratBitEncoding
abbrev FiniteNetworkFlagRawCupPacketProgram.LN := listBitEncoding N_finiteNetworkFlagRawCupPacketProgram
open FiniteNetworkFlagRawCupPacketProgram
abbrev FiniteNetworkFlagRawCupPacketProgram.NN := prodBitEncoding N_finiteNetworkFlagRawCupPacketProgram N_finiteNetworkFlagRawCupPacketProgram
abbrev FiniteNetworkFlagRawCupPacketProgram.ThreeEdges := prodBitEncoding NN N_finiteNetworkFlagRawCupPacketProgram
abbrev Annotation_finiteNetworkFlagRawCupPacketProgram := prodBitEncoding N_finiteNetworkFlagRawCupPacketProgram Q_finiteNetworkFlagRawCupPacketProgram
abbrev Row_finiteNetworkFlagRawCupPacketProgram := prodBitEncoding ThreeEdges Annotation_finiteNetworkFlagRawCupPacketProgram
abbrev FiniteNetworkFlagRawCupPacketProgram.LRow := listBitEncoding Row_finiteNetworkFlagRawCupPacketProgram
abbrev FiniteNetworkFlagRawCupPacketProgram.EdgeWord := listBitEncoding ThreeEdges
abbrev AnnotationWord := listBitEncoding Annotation_finiteNetworkFlagRawCupPacketProgram
abbrev FiniteNetworkFlagRawCupPacketProgram.WireCell := prodBitEncoding NN N_finiteNetworkFlagRawCupPacketProgram
abbrev FiniteNetworkFlagRawCupPacketProgram.WireRow := prodBitEncoding NN (listBitEncoding WireCell)
abbrev FiniteNetworkFlagRawCupPacketProgram.Compact := prodBitEncoding
  (prodBitEncoding (listBitEncoding U_finiteNetworkFlagRawCupPacketProgram) LN)
  (prodBitEncoding (listBitEncoding U_finiteNetworkFlagRawCupPacketProgram) (listBitEncoding WireRow))
abbrev FiniteNetworkFlagRawCupPacketProgram.Topology := prodBitEncoding (listBitEncoding U_finiteNetworkFlagRawCupPacketProgram) EdgeWord
abbrev TopologyVariables :=
  prodBitEncoding Topology (listBitEncoding U_finiteNetworkFlagRawCupPacketProgram)
abbrev FiniteNetworkFlagRawCupPacketProgram.Data := prodBitEncoding Compact TopologyVariables
abbrev FiniteNetworkFlagRawCupPacketProgram.Packet := prodBitEncoding Data AnnotationWord
abbrev Raw_finiteNetworkFlagRawCupPacketProgram := finiteNetworkFlagRawInputEncoding
abbrev FiniteNetworkFlagRawCupPacketProgram.SourceRow := prodBitEncoding N_finiteNetworkFlagRawCupPacketProgram LN
abbrev FiniteNetworkFlagRawCupPacketProgram.SourceRows := listBitEncoding SourceRow
abbrev FiniteNetworkFlagRawCupPacketProgram.Tail := prodBitEncoding
  (listBitEncoding U_finiteNetworkFlagRawCupPacketProgram) SourceRows

/-- Physical cup packet assembled from the actual raw source word. -/
noncomputable def finiteNetworkFlagRawCupPacketProgram :
    Program FiniteNetworkFlagRawInput
      ((((List Unit × List ℕ) ×
          (List Unit ×
            List ((ℕ × ℕ) × List ((ℕ × ℕ) × ℕ)))) ×
          ((List Unit × List ((ℕ × ℕ) × ℕ)) × List Unit)) ×
        List (ℕ × ℚ))
      Raw_finiteNetworkFlagRawCupPacketProgram Packet := by
  let compact : Program _ _ Raw_finiteNetworkFlagRawCupPacketProgram Compact :=
    finiteNetworkFlagRawCompactBLPProgram
  let denseRows : Program _ _ Raw_finiteNetworkFlagRawCupPacketProgram LRow :=
    finiteNetworkFlagRawDenseTriangleRowsProgram
  let triangles : Program _ _ Raw_finiteNetworkFlagRawCupPacketProgram EdgeWord :=
    (mapFramedList (projectFirst ThreeEdges Annotation_finiteNetworkFlagRawCupPacketProgram)).comp denseRows
  let annotations : Program _ _ Raw_finiteNetworkFlagRawCupPacketProgram AnnotationWord :=
    (mapFramedList (projectSecond ThreeEdges Annotation_finiteNetworkFlagRawCupPacketProgram)).comp denseRows
  let edgeMarkers : Program _ _ Raw_finiteNetworkFlagRawCupPacketProgram (listBitEncoding U_finiteNetworkFlagRawCupPacketProgram) :=
    finiteNetworkFlagRawEdgeMarkersProgram
  let sourceRows : Program _ _ Raw_finiteNetworkFlagRawCupPacketProgram SourceRows :=
    (projectSecond (listBitEncoding U_finiteNetworkFlagRawCupPacketProgram) SourceRows).comp
      (projectSecond ShapeCode.rawBackedBitEncoding Tail)
  let tupleMarkers : Program _ _ Raw_finiteNetworkFlagRawCupPacketProgram (listBitEncoding U_finiteNetworkFlagRawCupPacketProgram) :=
    (finiteNetworkFlagEraseFrameProgram SourceRow).comp sourceRows
  let topology : Program _ _ Raw_finiteNetworkFlagRawCupPacketProgram Topology :=
    edgeMarkers.fanout triangles
  let topologyVariables : Program _ _ Raw_finiteNetworkFlagRawCupPacketProgram TopologyVariables :=
    topology.fanout tupleMarkers
  let data : Program _ _ Raw_finiteNetworkFlagRawCupPacketProgram Data :=
    compact.fanout topologyVariables
  exact data.fanout annotations

end SymPlGH.Bridge
