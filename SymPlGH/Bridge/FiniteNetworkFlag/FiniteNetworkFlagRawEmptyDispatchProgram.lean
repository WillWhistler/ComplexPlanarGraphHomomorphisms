module

public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawFullCheckProgram
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkClosedShapeCupSolver
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListLength

/-!
# Source-paid empty-tuple branch of a raw flag-LP input

The branch checks a closed well-formed shape with at least one
occurrence vertex and no tuple rows. Its exact semantic answer is
infeasibility, even if the encoded label-marker list is empty.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Diagram
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_finiteNetworkFlagRawEmptyDispatchProgram := natBitEncoding
abbrev FiniteNetworkFlagRawEmptyDispatchProgram.LN := listBitEncoding N_finiteNetworkFlagRawEmptyDispatchProgram
open FiniteNetworkFlagRawEmptyDispatchProgram
abbrev Row_finiteNetworkFlagRawEmptyDispatchProgram := prodBitEncoding N_finiteNetworkFlagRawEmptyDispatchProgram LN
abbrev FiniteNetworkFlagRawEmptyDispatchProgram.LRow := listBitEncoding Row_finiteNetworkFlagRawEmptyDispatchProgram
abbrev FiniteNetworkFlagRawEmptyDispatchProgram.Tail := prodBitEncoding
  (listBitEncoding unitBitEncoding) LRow
abbrev Raw_finiteNetworkFlagRawEmptyDispatchProgram := finiteNetworkFlagRawInputEncoding

/-- Read the prospective vertex count from the raw-backed shape
header, using its literal singleton field. -/
noncomputable def finiteNetworkShapeVertexCountProgram :
    Program ShapeCode ℕ ShapeCode.rawBackedBitEncoding N_finiteNetworkFlagRawEmptyDispatchProgram :=
  (selectFramedListGetD N_finiteNetworkFlagRawEmptyDispatchProgram 0).comp
    ((constant ShapeCode.rawBackedBitEncoding N_finiteNetworkFlagRawEmptyDispatchProgram 0).fanout
      (finiteNetworkShapeFieldProgram 1))

/-- The vertex count program returns the number of vertices of a shape. -/
@[simp] theorem finiteNetworkShapeVertexCountProgram_run
    (code : ShapeCode) :
    finiteNetworkShapeVertexCountProgram.run code =
      code.vertexCount := by
  simp [finiteNetworkShapeVertexCountProgram,
    RawShapeCode.serialise, RawShapeCode.ofShapeCode]

/-- Read the shape's vertex count directly from the full raw word. -/
noncomputable def finiteNetworkFlagRawVertexCountProgram :
    Program FiniteNetworkFlagRawInput ℕ Raw_finiteNetworkFlagRawEmptyDispatchProgram N_finiteNetworkFlagRawEmptyDispatchProgram :=
  finiteNetworkShapeVertexCountProgram.comp
    (projectFirst ShapeCode.rawBackedBitEncoding Tail)

/-- The vertex count program returns the number of vertices of the raw input. -/
@[simp] theorem finiteNetworkFlagRawVertexCountProgram_run
    (input : FiniteNetworkFlagRawInput) :
    finiteNetworkFlagRawVertexCountProgram.run input =
      input.1.vertexCount := by
  exact finiteNetworkShapeVertexCountProgram_run input.1

/-- Count the physically framed tuple rows, including the empty
list. -/
noncomputable def finiteNetworkFlagRawTupleCountProgram :
    Program FiniteNetworkFlagRawInput ℕ Raw_finiteNetworkFlagRawEmptyDispatchProgram N_finiteNetworkFlagRawEmptyDispatchProgram :=
  (lengthFramedList Row_finiteNetworkFlagRawEmptyDispatchProgram).comp
    ((projectSecond (listBitEncoding unitBitEncoding) LRow).comp
      (projectSecond ShapeCode.rawBackedBitEncoding Tail))

/-- The tuple count program returns the number of tuples. -/
@[simp] theorem finiteNetworkFlagRawTupleCountProgram_run
    (input : FiniteNetworkFlagRawInput) :
    finiteNetworkFlagRawTupleCountProgram.run input =
      input.2.2.length := rfl

/-- The source-paid degenerate-branch guard. Shape validity is tested
before its semantic cup-solver theorem is used. -/
noncomputable def finiteNetworkFlagRawEmptyDispatchProgram :
    Program FiniteNetworkFlagRawInput Bool Raw_finiteNetworkFlagRawEmptyDispatchProgram boolBitEncoding := by
  let zero : Program FiniteNetworkFlagRawInput ℕ Raw_finiteNetworkFlagRawEmptyDispatchProgram N_finiteNetworkFlagRawEmptyDispatchProgram :=
    constant Raw_finiteNetworkFlagRawEmptyDispatchProgram N_finiteNetworkFlagRawEmptyDispatchProgram 0
  let nonemptyVertices : Program FiniteNetworkFlagRawInput Bool
      Raw_finiteNetworkFlagRawEmptyDispatchProgram boolBitEncoding :=
    lessThan.comp (zero.fanout finiteNetworkFlagRawVertexCountProgram)
  let emptyRows : Program FiniteNetworkFlagRawInput Bool
      Raw_finiteNetworkFlagRawEmptyDispatchProgram boolBitEncoding :=
    equal.comp (finiteNetworkFlagRawTupleCountProgram.fanout zero)
  exact andBoolProgram.comp
    ((andBoolProgram.comp
      (finiteNetworkFlagRawShapeCheckProgram.fanout
        nonemptyVertices)).fanout emptyRows)

/-- The empty dispatch test checks that the shape is well formed and closed, has at least one
    vertex, and that there are no tuples. -/
@[simp] theorem finiteNetworkFlagRawEmptyDispatchProgram_run
    (input : FiniteNetworkFlagRawInput) :
    finiteNetworkFlagRawEmptyDispatchProgram.run input =
      ((decide (input.1.WellFormed ∧ input.1.boundaryCount = 0) &&
        decide (0 < input.1.vertexCount)) &&
          decide (input.2.2.length = 0)) := by
  simp [finiteNetworkFlagRawEmptyDispatchProgram]

end SymPlGH.Bridge
