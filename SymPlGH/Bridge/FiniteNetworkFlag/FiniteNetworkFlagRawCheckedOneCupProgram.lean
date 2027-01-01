module

public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawCheckedCupDispatchProgram
public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawOneCupSolver

/-!
# Checked direct one-witness raw cup dispatch

The source checks and degenerate branches are retained. On
valid positive-vertex inputs, the dispatcher calls the direct
one-witness cup client.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev Raw_finiteNetworkFlagRawCheckedOneCupProgram := finiteNetworkFlagRawInputEncoding
abbrev B_finiteNetworkFlagRawCheckedOneCupProgram := boolBitEncoding
abbrev FiniteNetworkFlagRawCheckedOneCupProgram.Out := optionBitEncoding (listBitEncoding ratBitEncoding)
open FiniteNetworkFlagRawCheckedOneCupProgram

/-- Invalid raw words return `none`. Valid zero-vertex words return
the unique empty answer before the normalized cup client is called. -/
noncomputable def finiteNetworkFlagRawCheckedOneCupProgram :
    Program FiniteNetworkFlagRawInput (Option (List ℚ)) Raw_finiteNetworkFlagRawCheckedOneCupProgram Out := by
  let absent : Program FiniteNetworkFlagRawInput
      (Option (List ℚ)) Raw_finiteNetworkFlagRawCheckedOneCupProgram Out := constant Raw_finiteNetworkFlagRawCheckedOneCupProgram Out none
  let empty : Program FiniteNetworkFlagRawInput
      (Option (List ℚ)) Raw_finiteNetworkFlagRawCheckedOneCupProgram Out := constant Raw_finiteNetworkFlagRawCheckedOneCupProgram Out (some [])
  let decoded : Program FiniteNetworkFlagRawInput Bool Raw_finiteNetworkFlagRawCheckedOneCupProgram B_finiteNetworkFlagRawCheckedOneCupProgram :=
    orBoolProgram.comp
      (finiteNetworkFlagRawFullCheckProgram.fanout
        finiteNetworkFlagRawZeroLabelNullaryProgram)
  let decodedAnswer : Program FiniteNetworkFlagRawInput
      (Option (List ℚ)) Raw_finiteNetworkFlagRawCheckedOneCupProgram Out :=
    (selectByBool Out).comp
      (decoded.fanout
        (finiteNetworkFlagRawOneCupSolverProgram.fanout absent))
  let arityAnswer : Program FiniteNetworkFlagRawInput
      (Option (List ℚ)) Raw_finiteNetworkFlagRawCheckedOneCupProgram Out :=
    (selectByBool Out).comp
      (finiteNetworkFlagRawZeroLabelPositiveArityProgram.fanout
        (absent.fanout decodedAnswer))
  let tupleAnswer : Program FiniteNetworkFlagRawInput
      (Option (List ℚ)) Raw_finiteNetworkFlagRawCheckedOneCupProgram Out :=
    (selectByBool Out).comp
      (finiteNetworkFlagRawEmptyDispatchProgram.fanout
        (absent.fanout arityAnswer))
  let vertexAnswer : Program FiniteNetworkFlagRawInput
      (Option (List ℚ)) Raw_finiteNetworkFlagRawCheckedOneCupProgram Out :=
    (selectByBool Out).comp
      (finiteNetworkFlagRawZeroVertexProgram.fanout
        (empty.fanout tupleAnswer))
  exact (selectByBool Out).comp
    (finiteNetworkFlagRawCommonCheckProgram.fanout
      (vertexAnswer.fanout absent))

end SymPlGH.Bridge
