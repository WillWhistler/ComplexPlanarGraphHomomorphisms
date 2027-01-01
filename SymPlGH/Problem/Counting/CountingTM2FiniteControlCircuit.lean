module

public import SymPlGH.Problem.Counting.CountingTM2FiniteBitCoding
public import SymPlGH.Problem.Counting.CountingBooleanExpressionFiniteLookup

/-!
# Boolean circuits for finite TM2 control-state functions

The bounded configuration code is one-hot on its finite control state.
The finite-table expression compiler therefore realizes every fixed
function of that state, with a constant gate count independent of
tableau width. This is one component of a whole-step circuit.
-/

@[expose] public section

namespace SymPlGH.Problem.TM2FiniteControlCircuit

open scoped Classical
open SymPlGH.Problem.TM2FiniteBitCoding
open SymPlGH.Problem.BooleanExpression

/-- Wire number of a tagged field bit in the standard `Fin n` vector. -/
noncomputable def wire
    (tm : Turing.FinTM2) (width : ℕ)
    (bit : BitIndex tm width) :
    Fin (@Fintype.card (BitIndex tm width)
      (bitIndexFintype tm width)) := by
  letI : Fintype (BitIndex tm width) :=
    bitIndexFintype tm width
  exact (Fintype.equivFin _) bit

/-- The bit vector of a configuration at the wire of a bit index is that bit of the configuration. -/
theorem bitVector_wire
    (tm : Turing.FinTM2) (width : ℕ)
    (cfg : BoundedCfg tm width) (bit : BitIndex tm width) :
    bitVector tm width cfg (wire tm width bit) =
      bits tm width cfg bit := by
  simp [wire, bitVector]

/-- Input wire for one candidate internal state. -/
noncomputable def stateWire
    (tm : Turing.FinTM2) (width : ℕ) (state : tm.σ) :
    Fin (@Fintype.card (BitIndex tm width)
      (bitIndexFintype tm width)) :=
  wire tm width (.inr (.inl state))

/-- One-hot input wire for a candidate symbol at the top of a fixed
physical stack. The positive-width hypothesis supplies slot zero. -/
noncomputable def topWire
    (tm : Turing.FinTM2) (width : ℕ) (hwidth : 0 < width)
    (k : tm.K)
    (candidate : Option (ReachableStackSymbol tm k)) :
    Fin (@Fintype.card (BitIndex tm width)
      (bitIndexFintype tm width)) :=
  wire tm width (.inr (.inr ⟨k, ⟨0, hwidth⟩, candidate⟩))

end SymPlGH.Problem.TM2FiniteControlCircuit
