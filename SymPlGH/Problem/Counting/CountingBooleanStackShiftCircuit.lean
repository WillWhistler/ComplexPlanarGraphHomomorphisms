module

public import SymPlGH.Problem.Counting.CountingBooleanExpressionFiniteLookup

/-!
# Constant-size Boolean formulas for stack push and pop slots

The first `width` entries of a finite stack are encoded as optional
one-hot symbols. Pushing copies the preceding slot into each nonzero
slot; popping copies the following slot, with a blank final slot when
the original stack fits inside `width`. Each output bit is one input
wire or a constant, hence one expression node and two circuit gates
including the standard seed gate.
-/

@[expose] public section

namespace SymPlGH.Problem.BooleanStackShiftCircuit

open SymPlGH.Problem.BooleanExpression
open scoped Classical

/-- First `width` stack slots, with `none` padding. -/
def paddedSlots {Symbol : Type*}
    (width : ℕ) (storage : List Symbol) :
    Fin width → Option Symbol :=
  fun index => storage[index.val]?

end SymPlGH.Problem.BooleanStackShiftCircuit
