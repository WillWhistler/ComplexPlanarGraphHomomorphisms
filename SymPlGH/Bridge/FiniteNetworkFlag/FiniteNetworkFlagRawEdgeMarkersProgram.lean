module

public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawTriangleCandidatesProgram
public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawRotationProgram
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListCartesian
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Physical edge marker frame for a closed flag complex

The three edge ranges are printed as Cartesian products of existing
physical frames. This pays for each edge by source word length and
keeps the order aligned with the explicit physical edge indices.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Diagram
open SymPlGH.Source
open SymPlGH.Complexity.Structured

abbrev N_finiteNetworkFlagRawEdgeMarkersProgram := natBitEncoding
abbrev B_finiteNetworkFlagRawEdgeMarkersProgram := boolBitEncoding
abbrev U_finiteNetworkFlagRawEdgeMarkersProgram := unitBitEncoding
abbrev LN_finiteNetworkFlagRawEdgeMarkersProgram := listBitEncoding N_finiteNetworkFlagRawEdgeMarkersProgram
abbrev Row_finiteNetworkFlagRawEdgeMarkersProgram := prodBitEncoding N_finiteNetworkFlagRawEdgeMarkersProgram LN_finiteNetworkFlagRawEdgeMarkersProgram
abbrev FiniteNetworkFlagRawEdgeMarkersProgram.LRow := listBitEncoding Row_finiteNetworkFlagRawEdgeMarkersProgram
open FiniteNetworkFlagRawEdgeMarkersProgram
abbrev Raw_finiteNetworkFlagRawEdgeMarkersProgram := finiteNetworkFlagRawInputEncoding
abbrev FiniteNetworkFlagRawEdgeMarkersProgram.Tail := prodBitEncoding (listBitEncoding U_finiteNetworkFlagRawEdgeMarkersProgram) LRow
abbrev FiniteNetworkFlagRawEdgeMarkersProgram.NB := prodBitEncoding N_finiteNetworkFlagRawEdgeMarkersProgram B_finiteNetworkFlagRawEdgeMarkersProgram

/-- One unit marker for every element of a physical framed list. -/
noncomputable def finiteNetworkFlagEraseFrameProgram
    {α : Type} (encoding : BitEncoding α) :
    Program (List α) (List Unit)
      (listBitEncoding encoding) (listBitEncoding U_finiteNetworkFlagRawEdgeMarkersProgram) :=
  mapFramedList (constant encoding U_finiteNetworkFlagRawEdgeMarkersProgram ())

/-- The erase frame program replaces each entry by a marker. -/
@[simp] theorem finiteNetworkFlagEraseFrameProgram_run
    {α : Type} (encoding : BitEncoding α)
    (values : List α) :
    (finiteNetworkFlagEraseFrameProgram encoding).run values =
      List.replicate values.length () := by
  change values.map
      (fun value => (constant encoding U_finiteNetworkFlagRawEdgeMarkersProgram ()).run value) = _
  simp

/-- The source-paid unit list for all physical edges in the order
end-tuple, side-label, corner-tuple. -/
noncomputable def finiteNetworkFlagRawEdgeMarkersProgram :
    Program FiniteNetworkFlagRawInput (List Unit)
      Raw_finiteNetworkFlagRawEdgeMarkersProgram (listBitEncoding U_finiteNetworkFlagRawEdgeMarkersProgram) := by
  let shape : Program _ _ Raw_finiteNetworkFlagRawEdgeMarkersProgram ShapeCode.rawBackedBitEncoding :=
    projectFirst ShapeCode.rawBackedBitEncoding Tail
  let tail : Program _ _ Raw_finiteNetworkFlagRawEdgeMarkersProgram Tail :=
    projectSecond ShapeCode.rawBackedBitEncoding Tail
  let markers : Program _ _ Raw_finiteNetworkFlagRawEdgeMarkersProgram (listBitEncoding U_finiteNetworkFlagRawEdgeMarkersProgram) :=
    (projectFirst (listBitEncoding U_finiteNetworkFlagRawEdgeMarkersProgram) LRow).comp tail
  let wireEnds : Program _ _ Raw_finiteNetworkFlagRawEdgeMarkersProgram (listBitEncoding NB) :=
    finiteNetworkFlagRawWireEndsProgram
  let tuples : Program _ _ Raw_finiteNetworkFlagRawEdgeMarkersProgram LN_finiteNetworkFlagRawEdgeMarkersProgram :=
    finiteNetworkFlagRawTupleIndicesProgram
  let flags : Program _ _ Raw_finiteNetworkFlagRawEdgeMarkersProgram LN_finiteNetworkFlagRawEdgeMarkersProgram :=
    finiteNetworkShapeRotationTableProgram.comp shape
  let endEdges : Program _ _ Raw_finiteNetworkFlagRawEdgeMarkersProgram (listBitEncoding U_finiteNetworkFlagRawEdgeMarkersProgram) :=
    (finiteNetworkFlagEraseFrameProgram
      (prodBitEncoding NB N_finiteNetworkFlagRawEdgeMarkersProgram)).comp
      ((cartesianFramedList NB N_finiteNetworkFlagRawEdgeMarkersProgram).comp
        (wireEnds.fanout tuples))
  let sideEdges : Program _ _ Raw_finiteNetworkFlagRawEdgeMarkersProgram (listBitEncoding U_finiteNetworkFlagRawEdgeMarkersProgram) :=
    (finiteNetworkFlagEraseFrameProgram
      (prodBitEncoding NB U_finiteNetworkFlagRawEdgeMarkersProgram)).comp
      ((cartesianFramedList NB U_finiteNetworkFlagRawEdgeMarkersProgram).comp
        (wireEnds.fanout markers))
  let cornerEdges : Program _ _ Raw_finiteNetworkFlagRawEdgeMarkersProgram (listBitEncoding U_finiteNetworkFlagRawEdgeMarkersProgram) :=
    (finiteNetworkFlagEraseFrameProgram
      (prodBitEncoding N_finiteNetworkFlagRawEdgeMarkersProgram N_finiteNetworkFlagRawEdgeMarkersProgram)).comp
      ((cartesianFramedList N_finiteNetworkFlagRawEdgeMarkersProgram N_finiteNetworkFlagRawEdgeMarkersProgram).comp
        (flags.fanout tuples))
  let firstTwo : Program _ _ Raw_finiteNetworkFlagRawEdgeMarkersProgram (listBitEncoding U_finiteNetworkFlagRawEdgeMarkersProgram) :=
    (appendFramedList U_finiteNetworkFlagRawEdgeMarkersProgram).comp (endEdges.fanout sideEdges)
  exact (appendFramedList U_finiteNetworkFlagRawEdgeMarkersProgram).comp
    (firstTwo.fanout cornerEdges)

/-- The edge markers program writes one marker per edge. -/
@[simp] theorem finiteNetworkFlagRawEdgeMarkersProgram_run
    (input : FiniteNetworkFlagRawInput) :
    finiteNetworkFlagRawEdgeMarkersProgram.run input =
      List.replicate
        (2 * input.1.pairingWireList.length * input.2.2.length +
          2 * input.1.pairingWireList.length * input.2.1.length +
          input.1.flag_count * input.2.2.length) () := by
  have hwireEnds :
      (finiteNetworkFlagRawWireEndsProgram.run input).length =
        2 * input.1.pairingWireList.length := by
    simp [finiteNetworkFlagRawWireEndsProgram,
      finiteNetworkFlagRawWireIndicesProgram_run,
      finiteNetworkFlagRawSideProgram,
      List.length_flatMap]
    ring
  have hlabels :
      (((projectFirst (listBitEncoding U_finiteNetworkFlagRawEdgeMarkersProgram) LRow).comp
        (projectSecond ShapeCode.rawBackedBitEncoding Tail)).run
          input).length = input.2.1.length := rfl
  have hflags :
      ((finiteNetworkShapeRotationTableProgram.comp
        (projectFirst ShapeCode.rawBackedBitEncoding Tail)).run
          input).length = input.1.flag_count := by
    simp [finiteNetworkShapeRotationTableProgram_run,
      rawClosedRotationTable, RawShapeCode.ofShapeCode]
  simp [finiteNetworkFlagRawEdgeMarkersProgram,
    finiteNetworkFlagEraseFrameProgram_run,
    List.length_flatMap]
  rw [hwireEnds]
  have hlabelsMul := congrArg
    (fun count : ℕ =>
      2 * input.1.pairingWireList.length * count) hlabels
  have hflagsMul := congrArg
    (fun count : ℕ => count * input.2.2.length) hflags
  exact congrArg₂ Nat.add
    (congrArg₂ Nat.add rfl hlabelsMul) hflagsMul

end SymPlGH.Bridge
