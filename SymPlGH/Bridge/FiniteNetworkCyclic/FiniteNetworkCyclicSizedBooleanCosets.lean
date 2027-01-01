module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSizedOneVariableRows

/-!
# Canonical cosets for one Boolean cyclic variable

The three nonempty solution sets in `ZMod 2` have fixed encoded
offset-and-generator words. The membership statements use the same
total `CosetContains` predicate as the sized Smith contract.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

/-- The coset `{0}` of a Boolean variable. -/
def booleanZeroCoset : CosetWord :=
  (1, ([0], []))

/-- The coset `{1}` of a Boolean variable. -/
def booleanOneCoset : CosetWord :=
  (1, ([1], []))

/-- The full coset `{0, 1}` of a Boolean variable. -/
def booleanFullCoset : CosetWord :=
  (1, ([0], [[1]]))

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
