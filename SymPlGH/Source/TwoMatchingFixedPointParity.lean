module

public import SymPlGH.Source.FinitePairing
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.PNat.Basic
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Tactic.DSimpPercent
/-!
# Colour parity at the two loose ends of a paired finite set

The edge involution pairs every point; the mate involution may fix two
points. A colour which toggles under every nontrivial pairing has
opposite values at those two fixed points. This is a finite counting
fact and does not use planarity.
-/

@[expose] public section

namespace SymPlGH.Source

open scoped Classical BigOperators

instance lowerEndpointFinite
    {X : Type*} [Fintype X] [LinearOrder X]
    (pairing : X → X) :
    Finite (FinitePairing.LowerEndpoint pairing) :=
  Finite.of_injective Subtype.val Subtype.val_injective

noncomputable instance lowerEndpointFintype
    {X : Type*} [Fintype X] [LinearOrder X]
    (pairing : X → X) :
    Fintype (FinitePairing.LowerEndpoint pairing) :=
  Fintype.ofFinite _

end SymPlGH.Source
