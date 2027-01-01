module

public import SymPlGH.Bridge.Palette.PaletteAdjacentGlue
public import SymPlGH.Bridge.BinaryLastJoinKernel
public import SymPlGH.Bridge.Group.GroupRightProductFanTernaryActual
public import SymPlGH.Core.Finite.FiniteGroupCopyOuterCapStep
public import SymPlGH.Bridge.Palette.PalettePositiveTailMerge
public import SymPlGH.Bridge.OuterPairContractionKernel
public import SymPlGH.Core.Finite.FiniteGroupNeutralCable
/-!
# Actual left neutral-cable readout from named group gadgets

When the named copy-fan arity is `R = N + steps + 3`, the physical
product bundle leaves `N` inverse-labelled cable ports and one final
positive output. Divisibility by the group exponent makes that output
equal to the negative input. The arity condition records the boxes
required by this construction.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical

variable {G F : Type} [Group G] [Field F] {d : ℕ}

/-- Ordered table for the left readout: negative input, `N` inverse
cable legs, then the original positive output. -/
def LeftNeutralCableCondition (basis : G ≃ Domain d)
    (N : ℕ) (head : Fin (N+1) → Domain d)
    (out : Domain d) : Prop :=
  (∀ i : Fin N,
    head i.succ = basis ((basis.symm (head 0))⁻¹)) ∧
  out = head 0

end SymPlGH.Bridge
