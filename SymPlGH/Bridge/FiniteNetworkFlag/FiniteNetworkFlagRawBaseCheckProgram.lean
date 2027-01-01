module

public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawShapeCheckProgram

/-!
# Source-paid base validation of a raw flag-LP input

The complete base condition consists of closed shape incidence,
nonempty label markers, and bounds on every tuple row. Each piece has
a standard-TM2 program. Their conjunction recognizes exactly the
certificate from which the raw tuple table is decoded. Literal
self-loop agreement is a separate finite scan.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Diagram
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev RowEncoding_finiteNetworkFlagRawBaseCheckProgram :=
  prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)
abbrev FiniteNetworkFlagRawBaseCheckProgram.RawTailEncoding :=
  prodBitEncoding (listBitEncoding unitBitEncoding)
    (listBitEncoding RowEncoding_finiteNetworkFlagRawBaseCheckProgram)
open FiniteNetworkFlagRawBaseCheckProgram

/-- The physical number of labels is the length of the unit-marker
list, already paid by the source word. -/
noncomputable def finiteNetworkFlagRawLabelCountProgram :
    Program FiniteNetworkFlagRawInput ℕ
      finiteNetworkFlagRawInputEncoding natBitEncoding :=
  (lengthFramedList unitBitEncoding).comp
    ((projectFirst (listBitEncoding unitBitEncoding)
      (listBitEncoding RowEncoding_finiteNetworkFlagRawBaseCheckProgram)).comp
        (projectSecond ShapeCode.rawBackedBitEncoding
          RawTailEncoding))

/-- The label count program returns the number of labels. -/
@[simp] theorem finiteNetworkFlagRawLabelCountProgram_run
    (input : FiniteNetworkFlagRawInput) :
    finiteNetworkFlagRawLabelCountProgram.run input =
      input.2.1.length := rfl

/-- One source-paid strict comparison tests the nonempty marker
condition used to totalize off-occurrence labels. -/
noncomputable def finiteNetworkFlagRawLabelNonemptyProgram :
    Program FiniteNetworkFlagRawInput Bool
      finiteNetworkFlagRawInputEncoding boolBitEncoding :=
  lessThan.comp
    ((constant finiteNetworkFlagRawInputEncoding
      natBitEncoding 0).fanout
        finiteNetworkFlagRawLabelCountProgram)

/-- The label test checks that there is at least one label. -/
@[simp] theorem finiteNetworkFlagRawLabelNonemptyProgram_run
    (input : FiniteNetworkFlagRawInput) :
    finiteNetworkFlagRawLabelNonemptyProgram.run input =
      decide (0 < input.2.1.length) := rfl

/-- The base validator combines the raw-shape,
row and nonempty-label machines. -/
noncomputable def finiteNetworkFlagRawBaseCheckProgram :
    Program FiniteNetworkFlagRawInput Bool
      finiteNetworkFlagRawInputEncoding boolBitEncoding :=
  andBoolProgram.comp
    ((andBoolProgram.comp
      (finiteNetworkFlagRawShapeCheckProgram.fanout
        finiteNetworkFlagRawRowsCheckProgram)).fanout
      finiteNetworkFlagRawLabelNonemptyProgram)

/-- The base check program checks well-formedness, the boundary count and the label data. -/
@[simp] theorem finiteNetworkFlagRawBaseCheckProgram_run
    (input : FiniteNetworkFlagRawInput) :
    finiteNetworkFlagRawBaseCheckProgram.run input =
      ((decide (input.1.WellFormed ∧
        input.1.boundaryCount = 0) &&
        finiteNetworkFlagRawRowsCheckProgram.run input) &&
        decide (0 < input.2.1.length)) := by
  change
    ((finiteNetworkFlagRawShapeCheckProgram.run input &&
      finiteNetworkFlagRawRowsCheckProgram.run input) &&
      finiteNetworkFlagRawLabelNonemptyProgram.run input) = _
  rw [finiteNetworkFlagRawShapeCheckProgram_run,
    finiteNetworkFlagRawLabelNonemptyProgram_run]

end SymPlGH.Bridge
