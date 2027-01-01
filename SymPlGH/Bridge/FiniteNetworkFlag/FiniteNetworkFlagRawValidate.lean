module

public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawTupleDecode

/-!
# Executable validity conditions for a raw flag-LP input

The shape, vertex indices, row lengths, labels and self-loop entries
are finite data. This module turns their semantic validity conditions
into decidable Boolean tests and proves their exact logical meaning.
It does not assign a TM2 running-time bound to these tests; the physical
checker is a separate program obligation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Diagram

/-- A raw tuple row names an existing vertex, has precisely that
vertex's port arity, and uses only available label indices. -/
def FiniteNetworkFlagRawRowBounds
    (input : FiniteNetworkFlagRawInput)
    (tuple : Fin input.2.2.length) : Prop :=
  if h : (finiteNetworkFlagRawTuple input tuple).1 < input.1.vertexCount then
    (finiteNetworkFlagRawTuple input tuple).2.length =
        input.1.arity
          ⟨(finiteNetworkFlagRawTuple input tuple).1, h⟩ ∧
      ∀ label ∈ (finiteNetworkFlagRawTuple input tuple).2,
        label < input.2.1.length
  else False

instance (input : FiniteNetworkFlagRawInput)
    (tuple : Fin input.2.2.length) :
    Decidable (FiniteNetworkFlagRawRowBounds input tuple) := by
  unfold FiniteNetworkFlagRawRowBounds
  infer_instance

/-- All finite source-side conditions except self-loop agreement. -/
def FiniteNetworkFlagRawBaseConditions
    (input : FiniteNetworkFlagRawInput) : Prop :=
  input.1.WellFormed ∧
    input.1.boundaryCount = 0 ∧
    0 < input.2.1.length ∧
    ∀ tuple : Fin input.2.2.length,
      FiniteNetworkFlagRawRowBounds input tuple

instance (input : FiniteNetworkFlagRawInput) :
    Decidable (FiniteNetworkFlagRawBaseConditions input) := by
  unfold FiniteNetworkFlagRawBaseConditions
  infer_instance

instance (input : FiniteNetworkFlagRawInput)
    (B : FiniteNetworkFlagRawBase input) :
    Decidable B.RawLoopConsistent := by
  unfold FiniteNetworkFlagRawBase.RawLoopConsistent
  infer_instance

end SymPlGH.Bridge
