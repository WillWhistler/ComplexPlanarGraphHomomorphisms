module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryLocalPacketProgram
public import SymPlGH.Bridge.Gaussian.GaussianCanonicalWireRecordProgram
public import SymPlGH.Bridge.Gaussian.GaussianPlacedChartBlocksProgram

/-!
# Input-paid ordinary Boolean wire modes

One physical mode pair belongs to each public edge. The left-port
occurrences pay for its two mode identifiers and its oriented unit
wire record. On an official input every edge has exactly one left
port occurrence, so these frames enumerate precisely the edge count.
This stage asserts no planar matchgate contraction identity.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Bridge.ClosedPortTableUniform
open SymPlGH.Algorithm.Pfaffian.Gaussian
open SymPlGH.Problem.Matching
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

noncomputable def flatSideOrdinaryPortTokensProgram :
    Program (List FlatRow) (List Unit)
      (listBitEncoding flatRowEncoding)
      (listBitEncoding unitBitEncoding) := by
  let ports := projectSecond natBitEncoding
    (listBitEncoding natBitEncoding)
  let allPorts := (flattenFramedList natBitEncoding).comp
    (mapFramedList ports)
  let one := constant natBitEncoding unitBitEncoding ()
  exact (mapFramedList one).comp allPorts

/-- The port tokens program lists one token per port. -/
@[simp] theorem flatSideOrdinaryPortTokensProgram_run
    (rows : List FlatRow) :
    flatSideOrdinaryPortTokensProgram.run rows =
      (rows.flatMap Prod.snd).map (fun _ => ()) := by
  change ((rows.map Prod.snd).flatten).map (fun _ => ()) = _
  rfl

/-- The public left port frames pay for exactly one physical Boolean
mode pair per edge on valid inputs. -/
noncomputable def rawCodeOrdinaryEdgeTokensProgram :
    Program RawCode (List Unit)
      rawCodeBitEncoding (listBitEncoding unitBitEncoding) :=
  flatSideOrdinaryPortTokensProgram.comp
    ((projectFirst
      (listBitEncoding flatRowEncoding)
      (listBitEncoding flatRowEncoding)).comp
        rawCodeFlatSidesProgram)

/-- The edge tokens program lists one token per left port. -/
theorem rawCodeOrdinaryEdgeTokensProgram_run
    (code : RawCode) :
    rawCodeOrdinaryEdgeTokensProgram.run code =
      (sidePorts code.left).map (fun _ => ()) := by
  rw [rawCodeOrdinaryEdgeTokensProgram,
    Program.comp_run]
  change flatSideOrdinaryPortTokensProgram.run
      (code.left.map flattenRow) = _
  rw [flatSideOrdinaryPortTokensProgram_run]
  simp [sidePorts, List.flatMap_def, flattenRow,
    List.map_map, Function.comp_def]

/-- There is one edge token per edge of a well-formed code. -/
theorem rawCodeOrdinaryEdgeTokensProgram_length
    {P : Presentation 2}
    (code : RawCode)
    (hwell : code.WellFormed P.palette) :
    (rawCodeOrdinaryEdgeTokensProgram.run code).length =
      code.edgeCount := by
  rw [rawCodeOrdinaryEdgeTokensProgram_run,
    List.length_map]
  exact sidePorts_length_of_count_one code.left hwell.2.2.1

/-- Oriented unit-weight wire records at `(2e, 2e+1)` in the public
edge numbering. This orientation fixes the convention for a global
sign theorem. -/
noncomputable def rawCodeOrdinaryWireRecordsProgram
    (P : Presentation 2) :
    Program RawCode (List (NumericWeightedEdge P.K))
      rawCodeBitEncoding
      (listBitEncoding
        (prodBitEncoding
          (prodBitEncoding natBitEncoding natBitEncoding)
          P.bitEncoding)) :=
  (canonicalUnitWireRecordsProgram P).comp
    rawCodeOrdinaryEdgeTokensProgram

/-- The wire records program lists the canonical wire edges. -/
theorem rawCodeOrdinaryWireRecordsProgram_run
    (P : Presentation 2) (code : RawCode) :
    (rawCodeOrdinaryWireRecordsProgram P).run code =
      canonicalWireEdges
        (sidePorts code.left).length
        (fun _ => (1 : P.K)) := by
  rw [rawCodeOrdinaryWireRecordsProgram,
    Program.comp_run,
    canonicalUnitWireRecordsProgram_run,
    rawCodeOrdinaryEdgeTokensProgram_run,
    List.length_map]

/-- On the code of a plane input, the wire records program writes the canonical wire edges, one per
    edge, all with weight one. -/
theorem rawCodeOrdinaryWireRecordsProgram_official
    (P : Presentation 2) (input : PlaneInput P) :
    (rawCodeOrdinaryWireRecordsProgram P).run input.val =
      canonicalWireEdges input.val.edgeCount
        (fun _ => (1 : P.K)) := by
  rw [rawCodeOrdinaryWireRecordsProgram_run,
    sidePorts_length_of_count_one input.val.left
      input.property.1.2.2.1]

end SymPlGH.Bridge.Gaussian
