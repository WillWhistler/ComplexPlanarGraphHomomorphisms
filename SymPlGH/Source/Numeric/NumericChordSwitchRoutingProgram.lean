module

public import SymPlGH.Source.Numeric.NumericChordRoutingPrefixSize
public import SymPlGH.Complexity.Structured.CappedThreadFold
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget

/-!
# Bounded TM2 routing on the printed mate tables

The input clock supplies one marker per round. The unary size cap
is paid by the complete input word. Each tick produces its next
state once before the cap reads that state's encoding.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Diagram
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

private abbrev N := natBitEncoding
private abbrev U := unitBitEncoding
abbrev NumericChordSwitchRoutingProgram.Unary := unaryNatBitEncoding
open NumericChordSwitchRoutingProgram
private abbrev Clock := listBitEncoding U
private abbrev Tables := numericChordSwitchTablesBits
abbrev NumericChordSwitchRoutingProgram.State := numericChordRoutingStateBits
abbrev NumericChordSwitchRoutingProgram.Capped := prodBitEncoding Unary State
private abbrev Input := numericChordRoutingInputBits

def numericChordRoutingReset : NumericChordRoutingState :=
  (((([],[]),[]),([],[])),0)

noncomputable def numericChordRoutingKeepWithinCapProgram :
    Program (ℕ × NumericChordRoutingState) (ℕ × NumericChordRoutingState) Capped Capped := by
  let cap := projectFirst Unary State
  let state := projectSecond Unary State
  let size := (physicalEncodingSizeUnary State).comp state
  let oversized := lessThan.comp ((unaryToBinary.comp cap).fanout (unaryToBinary.comp size))
  let reset := constant Capped State numericChordRoutingReset
  let selected := (selectByBool State).comp (oversized.fanout (reset.fanout state))
  exact cap.fanout selected

@[simp] theorem numericChordRoutingKeepWithinCapProgram_run (cap : ℕ) (state : NumericChordRoutingState) :
    numericChordRoutingKeepWithinCapProgram.run (cap,state) =
      (cap,if cap < State.size state then numericChordRoutingReset else state) := by
  simp only [numericChordRoutingKeepWithinCapProgram,Program.comp_run,Program.fanout_run,projectFirst_run,
    projectSecond_run,constant_run,physicalEncodingSizeUnary_run,unaryToBinary_run,lessThan_run,selectByBool_run,
    decide_eq_true_eq]

end SymPlGH.Source
