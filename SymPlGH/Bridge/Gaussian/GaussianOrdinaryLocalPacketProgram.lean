module

public import SymPlGH.Core.GaussianOrdinaryMatchgateChart
public import SymPlGH.Core.GaussianBorderedForcedAuxSupportEquiv
public import SymPlGH.Complexity.Structured.NaturalListSum
public import SymPlGH.Bridge.Gaussian.GaussianCanonicalWireRecordProgram

/-!
# Costed local blocks of an ordinary Boolean matchgate palette

The ordinary bordered chart has physical modes indexed by the ordered
ports of its Boolean signature. Every chart determines a finite list of
upper-triangular weighted edges for its bordered skew matrix. This
module prints those lists with the chart scalar and auxiliary count in the public input's left-then-right vertex
order using fixed finite lookup tables. It does not assign global mode
indices or assert a planar Pfaffian identity.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Core.Gaussian
open SymPlGH.Algorithm.Pfaffian.Gaussian
open SymPlGH.Problem.Matching
open SymPlGH.Bridge.ClosedPortTableUniform
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {P : Presentation 2}

noncomputable abbrev ordinaryLocalEdgeEncoding
    (P : Presentation 2) :=
  prodBitEncoding
    (prodBitEncoding natBitEncoding natBitEncoding)
    P.bitEncoding

noncomputable abbrev ordinaryLocalBlockEncoding
    (P : Presentation 2) :=
  listBitEncoding (ordinaryLocalEdgeEncoding P)

/-- Every upper-pair coefficient of a supplied ordinary bordered chart
as an exact-field weighted edge in the chart's local port/auxiliary
numbering. -/
noncomputable def ordinaryLocalBorderedBlock
    {s : SymPlGH.Statement.Signature P.K 2}
    (chart : OrdinaryBorderedMatchgateChart P s) :
    List (NumericWeightedEdge P.K) :=
  physicalGaussianEdges
    (skewMatrixEdges
      (borderedQuadratic chart.quadratic chart.linear))

/-- A local record cannot refer outside the chart's physical and
auxiliary modes. -/
theorem ordinaryLocalBorderedBlock_endpoints_lt
    {s : SymPlGH.Statement.Signature P.K 2}
    (chart : OrdinaryBorderedMatchgateChart P s)
    (record : NumericWeightedEdge P.K)
    (hrecord : record ∈ ordinaryLocalBorderedBlock chart) :
    record.1.1 < s.arity + chart.auxiliaryCount ∧
      record.1.2 < s.arity + chart.auxiliaryCount := by
  unfold ordinaryLocalBorderedBlock physicalGaussianEdges at hrecord
  obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hrecord
  exact ⟨(skewMatrixEdges
      (borderedQuadratic chart.quadratic chart.linear) index).source.isLt,
    (skewMatrixEdges
      (borderedQuadratic chart.quadratic chart.linear) index).target.isLt⟩

/-- Upper-pair records are genuinely off diagonal, including records
whose coefficient happens to be zero. -/
theorem ordinaryLocalBorderedBlock_offDiagonal
    {s : SymPlGH.Statement.Signature P.K 2}
    (chart : OrdinaryBorderedMatchgateChart P s) :
    EdgeListOffDiagonal (ordinaryLocalBorderedBlock chart) := by
  intro record hrecord
  unfold ordinaryLocalBorderedBlock physicalGaussianEdges at hrecord
  obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hrecord
  exact Fin.val_ne_of_ne
    (skewMatrixEdges
      (borderedQuadratic chart.quadratic chart.linear) index).distinct

/-- The numeric record list reconstructs every exact bordered-matrix
cell, even when the local number of modes is odd. In particular, no
Pfaffian convention is hidden in the printer. -/
theorem ordinaryLocalBorderedBlock_cell
    {s : SymPlGH.Statement.Signature P.K 2}
    (chart : OrdinaryBorderedMatchgateChart P s)
    (i j : Fin (s.arity + chart.auxiliaryCount)) :
    numericSkewCell (i.val, j.val)
        (ordinaryLocalBorderedBlock chart) =
      borderedQuadratic chart.quadratic chart.linear i j := by
  letI : CharZero P.K := Algebra.charZero_of_charZero ℚ P.K
  rw [ordinaryLocalBorderedBlock, physicalGaussianEdges,
    numericSkewCell_finEdges]
  exact congrFun (congrFun
    (skewAdjacency_skewMatrixEdges_of_charZero
      (borderedQuadratic chart.quadratic chart.linear)
      (borderedQuadratic_skew chart.quadratic chart.linear
        chart.skew)) i) j

/-! ## Complete local bordered packets -/

/-- The auxiliary dimension, exact scalar, and complete local
upper-pair record list of one ordinary bordered chart. -/
abbrev OrdinaryLocalBorderedPacket (P : Presentation 2) :=
  ℕ × (P.K × List (NumericWeightedEdge P.K))

/-- The bit encoding of local bordered packets. -/
noncomputable abbrev ordinaryLocalPacketEncoding
    (P : Presentation 2) :=
  prodBitEncoding natBitEncoding
    (prodBitEncoding P.bitEncoding (ordinaryLocalBlockEncoding P))

/-- The bit encoding of lists of local bordered packets. -/
noncomputable abbrev ordinaryLocalPacketsEncoding
    (P : Presentation 2) :=
  listBitEncoding (ordinaryLocalPacketEncoding P)

/-- The local bordered packet of a matchgate chart. -/
noncomputable def ordinaryLocalBorderedPacket
    {s : SymPlGH.Statement.Signature P.K 2}
    (chart : OrdinaryBorderedMatchgateChart P s) :
    OrdinaryLocalBorderedPacket P :=
  (chart.auxiliaryCount, chart.scalar,
    ordinaryLocalBorderedBlock chart)

noncomputable def fixedOrdinaryLocalPackets
    (tables : OrdinaryBorderedMatchgatePalette P)
    (right : Bool) : List (OrdinaryLocalBorderedPacket P) :=
  if right then
    List.ofFn fun label : Fin P.palette.right.length =>
      ordinaryLocalBorderedPacket (tables.right label)
  else
    List.ofFn fun label : Fin P.palette.left.length =>
      ordinaryLocalBorderedPacket (tables.left label)

/-- The local packet table at a left label holds the chart block of that label. -/
theorem fixedOrdinaryLocalPackets_left_get
    (tables : OrdinaryBorderedMatchgatePalette P)
    (label : Fin P.palette.left.length) :
    (fixedOrdinaryLocalPackets tables false)[label.val]?.getD
        (0, 0, []) =
      ordinaryLocalBorderedPacket (tables.left label) := by
  simp [fixedOrdinaryLocalPackets]

/-- The local packet table at a right label holds the chart block of that label. -/
theorem fixedOrdinaryLocalPackets_right_get
    (tables : OrdinaryBorderedMatchgatePalette P)
    (label : Fin P.palette.right.length) :
    (fixedOrdinaryLocalPackets tables true)[label.val]?.getD
        (0, 0, []) =
      ordinaryLocalBorderedPacket (tables.right label) := by
  simp [fixedOrdinaryLocalPackets]

/-- One source row selects its entire fixed local packet in standard
polynomial time. An invalid label selects a harmless default packet. -/
noncomputable def flatRowOrdinaryLocalPacketProgram
    (tables : OrdinaryBorderedMatchgatePalette P)
    (right : Bool) :
    Program FlatRow (OrdinaryLocalBorderedPacket P)
      flatRowEncoding (ordinaryLocalPacketEncoding P) := by
  let label := projectFirst natBitEncoding
    (listBitEncoding natBitEncoding)
  let table := constant flatRowEncoding
    (ordinaryLocalPacketsEncoding P)
    (fixedOrdinaryLocalPackets tables right)
  exact (selectFramedListGetD
    (ordinaryLocalPacketEncoding P) (0, 0, [])).comp
      (label.fanout table)

/-- The local packet program looks up the chart block of the row's label. -/
@[simp] theorem flatRowOrdinaryLocalPacketProgram_run
    (tables : OrdinaryBorderedMatchgatePalette P)
    (right : Bool) (row : FlatRow) :
    (flatRowOrdinaryLocalPacketProgram tables right).run row =
      (fixedOrdinaryLocalPackets tables right)[row.1]?.getD
        (0, 0, []) := rfl

/-- The program printing the local packets of the rows of a side. -/
noncomputable def flatSideOrdinaryLocalPacketsProgram
    (tables : OrdinaryBorderedMatchgatePalette P)
    (right : Bool) :
    Program (List FlatRow)
      (List (OrdinaryLocalBorderedPacket P))
      (listBitEncoding flatRowEncoding)
      (ordinaryLocalPacketsEncoding P) :=
  mapFramedList (flatRowOrdinaryLocalPacketProgram tables right)

/-- The program printing the local packets of all rows of a flat code. -/
noncomputable def flatCodeOrdinaryLocalPacketsProgram
    (tables : OrdinaryBorderedMatchgatePalette P) :
    Program (ℕ × (List FlatRow × List FlatRow))
      (List (OrdinaryLocalBorderedPacket P))
      flatCodeEncoding (ordinaryLocalPacketsEncoding P) := by
  let sides := projectSecond natBitEncoding flatSidesEncoding
  let left := (projectFirst
    (listBitEncoding flatRowEncoding)
    (listBitEncoding flatRowEncoding)).comp sides
  let right := (projectSecond
    (listBitEncoding flatRowEncoding)
    (listBitEncoding flatRowEncoding)).comp sides
  exact (appendFramedList (ordinaryLocalPacketEncoding P)).comp
    (((flatSideOrdinaryLocalPacketsProgram tables false).comp left).fanout
      ((flatSideOrdinaryLocalPacketsProgram tables true).comp right))

/-- Public code to exact local packets, in left-then-right chart order.
The fixed palette data contributes only constant advice to this TM2. -/
noncomputable def rawCodeOrdinaryLocalPacketsProgram
    (tables : OrdinaryBorderedMatchgatePalette P) :
    Program RawCode
      (List (OrdinaryLocalBorderedPacket P))
      rawCodeBitEncoding (ordinaryLocalPacketsEncoding P) where
  run := fun code =>
    (flatCodeOrdinaryLocalPacketsProgram tables).run
      (flattenCode code)
  outputSize := PolynomialOutputSize.transport_encoding
    (inputMap := flattenCode)
    (function := fun code : RawCode =>
      (flatCodeOrdinaryLocalPacketsProgram tables).run
        (flattenCode code))
    flattenCode_encode_eq (fun _ => rfl)
    (flatCodeOrdinaryLocalPacketsProgram tables).outputSize
  polytime := PolytimeComputable.transport_encoding
    (inputMap := flattenCode)
    (function := fun code : RawCode =>
      (flatCodeOrdinaryLocalPacketsProgram tables).run
        (flattenCode code))
    flattenCode_encode_eq (fun _ => rfl)
    (flatCodeOrdinaryLocalPacketsProgram tables).polytime

/-- The local packets program writes the local packet of each row. -/
@[simp] theorem rawCodeOrdinaryLocalPacketsProgram_run
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode) :
    (rawCodeOrdinaryLocalPacketsProgram tables).run code =
      (code.left.map fun row =>
        (fixedOrdinaryLocalPackets tables false)[row.label]?.getD
          (0, 0, [])) ++
      (code.right.map fun row =>
        (fixedOrdinaryLocalPackets tables true)[row.label]?.getD
          (0, 0, [])) := by
  change
    (flatSideOrdinaryLocalPacketsProgram tables false).run
        (code.left.map flattenRow) ++
      (flatSideOrdinaryLocalPacketsProgram tables true).run
        (code.right.map flattenRow) = _
  simp [flatSideOrdinaryLocalPacketsProgram,
    flattenRow, List.map_map, Function.comp_def]

/-- The same costed packet printer on the official problem domain. -/
noncomputable def planeInputOrdinaryLocalPacketsProgram
    (tables : OrdinaryBorderedMatchgatePalette P) :
    Program (PlaneInput P)
      (List (OrdinaryLocalBorderedPacket P))
      (planeInputBitEncoding P)
      (ordinaryLocalPacketsEncoding P) :=
  (rawCodeOrdinaryLocalPacketsProgram tables).comp
    (Program.ofPolytime
      (planeInputBitEncoding P)
      rawCodeBitEncoding Subtype.val
      (SymPlGH.Bridge.ClosedOfficialEncoding.planeInput_rawCode_polytime
        P))

/-- The local packets program computes the local packets of the input code. -/
@[simp] theorem planeInputOrdinaryLocalPacketsProgram_run
    (tables : OrdinaryBorderedMatchgatePalette P)
    (input : PlaneInput P) :
    (planeInputOrdinaryLocalPacketsProgram tables).run input =
      (rawCodeOrdinaryLocalPacketsProgram tables).run input.val := by
  rfl

end SymPlGH.Bridge.Gaussian
