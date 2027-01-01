module

public import SymPlGH.Problem.Counting.CountingTM2FiniteControlCircuit
public import SymPlGH.Problem.Counting.CountingBooleanStackShiftCircuit

/-!
# Stack-shift circuits on actual bounded TM2 configuration codes

The supported physical stack is retyped over its finite reachable
alphabet. Its optional slots coincide with the slots in the fixed-width
Boolean code. Hence the generic constant-size push/pop expressions
apply directly to actual TM2 configuration input bits.
-/

@[expose] public section

namespace SymPlGH.Problem.TM2StackShiftCircuit

open scoped Classical
open SymPlGH.Problem.TM2FiniteBitCoding
open SymPlGH.Problem.TM2FiniteControlCircuit
open SymPlGH.Problem.BooleanStackShiftCircuit
open SymPlGH.Problem.BooleanExpression

/-- Physical symbols, with proofs that they belong to the fixed
machine's finite reachable alphabet. -/
def typedStack
    (tm : Turing.FinTM2) (width : ℕ)
    (cfg : BoundedCfg tm width) (k : tm.K) :
    List (ReachableStackSymbol tm k) :=
  (cfg.val.stk k).attach.map
    (fun symbol =>
      ⟨symbol.val,
        cfg.property.1 k symbol.val symbol.property⟩)

/-- The typed stack has the length of the corresponding stack of the configuration. -/
@[simp]
theorem typedStack_length
    (tm : Turing.FinTM2) (width : ℕ)
    (cfg : BoundedCfg tm width) (k : tm.K) :
    (typedStack tm width cfg k).length =
      (cfg.val.stk k).length := by
  simp [typedStack]

/-- A stack slot of a bounded configuration is the corresponding entry of its padded slots. -/
theorem slot_eq_paddedSlots
    (tm : Turing.FinTM2) (width : ℕ)
    (cfg : BoundedCfg tm width)
    (k : tm.K) (index : Fin width) :
    slot tm width cfg k index =
      paddedSlots width (typedStack tm width cfg k) index := by
  simp [slot, typedStack, paddedSlots, List.getElem?_map]

/-- Standard Boolean wire for one candidate value of one physical
stack slot. -/
noncomputable def stackWire
    (tm : Turing.FinTM2) (width : ℕ) (k : tm.K)
    (index : Fin width)
    (candidate : Option (ReachableStackSymbol tm k)) :
    Fin (@Fintype.card (BitIndex tm width)
      (bitIndexFintype tm width)) :=
  wire tm width (.inr (.inr ⟨k, index, candidate⟩))

/-- The stack wires are one-hot. -/
theorem stackWire_oneHot
    (tm : Turing.FinTM2) (width : ℕ)
    (cfg : BoundedCfg tm width) (k : tm.K)
    (index : Fin width)
    (candidate : Option (ReachableStackSymbol tm k)) :
    bitVector tm width cfg
        (stackWire tm width k index candidate) =
      decide (slot tm width cfg k index = candidate) := by
  simpa [stackWire, bits] using
    (bitVector_wire tm width cfg
      (Sum.inr (Sum.inr ⟨k, index, candidate⟩) :
        BitIndex tm width))

end SymPlGH.Problem.TM2StackShiftCircuit
