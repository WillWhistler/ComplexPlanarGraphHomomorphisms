module

public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawCupPacketFinite
public import SymPlGH.Bridge.Rational.RationalNetworkFlagCupSolverFinite
public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagZeroLabelNullary
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkClosedShapeCupSolver
public import SymPlGH.Diagram.CodePairingWireEnumeration
public import Mathlib.Data.Finset.Card
public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagZeroLabelNullaryProgram
public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagZeroLabelPositiveArityProgram
public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawEmptyDispatchProgram
public import SymPlGH.Complexity.Structured.FramedListAnyBool

/-!
# Checked physical raw cup dispatch

The source word has one of two valid label formats. A positive label
alphabet uses the checked raw decoder, including the literal self-loop
test. An empty label alphabet uses the same closed-shape and row-bounds
checks; its all-nullary case has a separate decoder, while any positive
arity forces a missing unit-mass equation. The zero-vertex and
positive-vertex empty-tuple cases have explicit outputs.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev Raw_finiteNetworkFlagRawCheckedCupDispatchProgram := finiteNetworkFlagRawInputEncoding
abbrev B_finiteNetworkFlagRawCheckedCupDispatchProgram := boolBitEncoding
abbrev N_finiteNetworkFlagRawCheckedCupDispatchProgram := natBitEncoding
abbrev FiniteNetworkFlagRawCheckedCupDispatchProgram.Out := optionBitEncoding (listBitEncoding ratBitEncoding)
open FiniteNetworkFlagRawCheckedCupDispatchProgram

/-- The common physical validity condition. Self-loop equality is
required only when the label alphabet is inhabited. -/
structure FiniteNetworkFlagRawCommonValid
    (input : FiniteNetworkFlagRawInput) : Prop where
  shapeWell : input.1.WellFormed
  closed : input.1.boundaryCount = 0
  rows : ∀ tuple : Fin input.2.2.length,
    FiniteNetworkFlagRawRowBounds input tuple
  labelCase : input.2.1.length = 0 ∨
    FiniteNetworkFlagRawValid input

/-- A costed Boolean test for exactly the common raw validity
condition, including the label-dependent loop check. -/
noncomputable def finiteNetworkFlagRawCommonCheckProgram :
    Program FiniteNetworkFlagRawInput Bool Raw_finiteNetworkFlagRawCheckedCupDispatchProgram B_finiteNetworkFlagRawCheckedCupDispatchProgram :=
  andBoolProgram.comp
    ((andBoolProgram.comp
      (finiteNetworkFlagRawShapeCheckProgram.fanout
        finiteNetworkFlagRawRowsCheckProgram)).fanout
      (orBoolProgram.comp
        (finiteNetworkFlagRawNoLabelsProgram.fanout
          finiteNetworkFlagRawFullCheckProgram)))

/-- Test the zero-vertex header in the same physical raw encoding. -/
noncomputable def finiteNetworkFlagRawZeroVertexProgram :
    Program FiniteNetworkFlagRawInput Bool Raw_finiteNetworkFlagRawCheckedCupDispatchProgram B_finiteNetworkFlagRawCheckedCupDispatchProgram :=
  equal.comp (finiteNetworkFlagRawVertexCountProgram.fanout
    (constant Raw_finiteNetworkFlagRawCheckedCupDispatchProgram N_finiteNetworkFlagRawCheckedCupDispatchProgram 0))

/-- The zero vertex test checks that the shape has no vertices. -/
@[simp] theorem finiteNetworkFlagRawZeroVertexProgram_run
    (input : FiniteNetworkFlagRawInput) :
    finiteNetworkFlagRawZeroVertexProgram.run input =
      decide (input.1.vertexCount = 0) := rfl

/-- The checked source-paid cup machine. Invalid raw words return
`none`; on valid words the output branches are selected by physical
header and row tests. The positive-label and zero-label all-nullary
cases call the same cup solver. -/
noncomputable def finiteNetworkFlagRawCheckedCupDispatchProgram :
    Program FiniteNetworkFlagRawInput (Option (List ℚ)) Raw_finiteNetworkFlagRawCheckedCupDispatchProgram Out := by
  let absent : Program FiniteNetworkFlagRawInput
      (Option (List ℚ)) Raw_finiteNetworkFlagRawCheckedCupDispatchProgram Out := constant Raw_finiteNetworkFlagRawCheckedCupDispatchProgram Out none
  let empty : Program FiniteNetworkFlagRawInput
      (Option (List ℚ)) Raw_finiteNetworkFlagRawCheckedCupDispatchProgram Out := constant Raw_finiteNetworkFlagRawCheckedCupDispatchProgram Out (some [])
  let decoded : Program FiniteNetworkFlagRawInput Bool Raw_finiteNetworkFlagRawCheckedCupDispatchProgram B_finiteNetworkFlagRawCheckedCupDispatchProgram :=
    orBoolProgram.comp
      (finiteNetworkFlagRawFullCheckProgram.fanout
        finiteNetworkFlagRawZeroLabelNullaryProgram)
  let decodedAnswer : Program FiniteNetworkFlagRawInput
      (Option (List ℚ)) Raw_finiteNetworkFlagRawCheckedCupDispatchProgram Out :=
    (selectByBool Out).comp
      (decoded.fanout
        (finiteNetworkFlagRawCupSolverProgram.fanout absent))
  let arityAnswer : Program FiniteNetworkFlagRawInput
      (Option (List ℚ)) Raw_finiteNetworkFlagRawCheckedCupDispatchProgram Out :=
    (selectByBool Out).comp
      (finiteNetworkFlagRawZeroLabelPositiveArityProgram.fanout
        (absent.fanout decodedAnswer))
  let tupleAnswer : Program FiniteNetworkFlagRawInput
      (Option (List ℚ)) Raw_finiteNetworkFlagRawCheckedCupDispatchProgram Out :=
    (selectByBool Out).comp
      (finiteNetworkFlagRawEmptyDispatchProgram.fanout
        (absent.fanout arityAnswer))
  let vertexAnswer : Program FiniteNetworkFlagRawInput
      (Option (List ℚ)) Raw_finiteNetworkFlagRawCheckedCupDispatchProgram Out :=
    (selectByBool Out).comp
      (finiteNetworkFlagRawZeroVertexProgram.fanout
        (empty.fanout tupleAnswer))
  exact (selectByBool Out).comp
    (finiteNetworkFlagRawCommonCheckProgram.fanout
      (vertexAnswer.fanout absent))

end SymPlGH.Bridge
