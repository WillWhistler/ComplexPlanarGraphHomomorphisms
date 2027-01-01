module

public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawLoopCheckProgram

/-!
# Complete source-paid validity of a raw flag-LP word

The raw shape, marker count, tuple-row bounds and literal self-loop
agreements are checked by standard-TM2 programs on the same
source encoding. Their conjunction recognizes exactly the decoder's
`FiniteNetworkFlagRawValid` resource.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- The full Boolean validity machine for a raw flag-LP source. -/
noncomputable def finiteNetworkFlagRawFullCheckProgram :
    Program FiniteNetworkFlagRawInput Bool
      finiteNetworkFlagRawInputEncoding boolBitEncoding :=
  andBoolProgram.comp
    (finiteNetworkFlagRawBaseCheckProgram.fanout
      finiteNetworkFlagRawLoopCheckProgram)

/-- The full check is the conjunction of the base check and the loop check. -/
@[simp] theorem finiteNetworkFlagRawFullCheckProgram_run
    (input : FiniteNetworkFlagRawInput) :
    finiteNetworkFlagRawFullCheckProgram.run input =
      (finiteNetworkFlagRawBaseCheckProgram.run input &&
        finiteNetworkFlagRawLoopCheckProgram.run input) := by
  simp [finiteNetworkFlagRawFullCheckProgram]

end SymPlGH.Bridge
