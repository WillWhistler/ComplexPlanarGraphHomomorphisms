module

public import SymPlGH.Bridge.Group.GroupActualPartialPassageRecordRotation
public import SymPlGH.Bridge.PaletteActual.PaletteActualBlockRotation
public import SymPlGH.Bridge.Palette.PaletteBoundaryItemCount
public import SymPlGH.Bridge.Palette.PaletteFourFanHub
public import SymPlGH.Bridge.Palette.PaletteOppositeParallelBundle
public import SymPlGH.Bridge.Group.GroupNamedActualRecordCore
public import SymPlGH.Bridge.Palette.PalettePositiveNegativePositiveBundleSum
public import SymPlGH.Bridge.Palette.PalettePositiveNegativePositiveBundle
public import SymPlGH.Bridge.Group.GroupNamedChargedPassageResources
public import SymPlGH.Bridge.Group.GroupActualFirstPassageAfterReadout
public import SymPlGH.Bridge.Group.GroupActualCyclicPassageCodeState
public import SymPlGH.Bridge.Group.GroupActualPhysicalProductStep
public import SymPlGH.Bridge.Group.GroupActualUnaryTailRecord
public import SymPlGH.Bridge.Group.GroupActualPhysicalProductFoldTable
/-!
# One physical face-lens passage across an existing record cable

Rotate a positive boundary so that an exterior physical strand and
one adjacent neutral cable are its final block. The named mirror
charged gate moves the physical strand past the cable. Rotating the
cut back restores the untouched suffix. The coefficient-one law is
the group-product update on the cable label.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical

variable {G F : Type} [Group G] [Field F] {d : ℕ}

private theorem append_assoc_cast
    {α : Type} {a b c : ℕ}
    (first : Fin a → α) (middle : Fin b → α)
    (last : Fin c → α) :
    (Fin.append (Fin.append first middle) last) ∘
      Fin.cast (by omega : a+(b+c) = (a+b)+c) =
    Fin.append first (Fin.append middle last) := by
  funext i
  have h := congrFun (Fin.append_assoc first middle last)
    (Fin.cast (by omega : a+(b+c) = (a+b)+c) i)
  simpa only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self] using h

/-- One fixed item budget for a charged passage gate. -/
def faceLensPassageItemBound
    {palette : Palette F d} {basis : G ≃ Domain d}
    {k R : ℕ}
    (resources : ActualChargedPassageResources palette basis k R) : ℕ :=
  resources.hubLeft.gadget.itemCount +
  resources.cap.gadget.itemCount +
  resources.fanEast.gadget.itemCount +
  resources.fanNorth.gadget.itemCount +
  resources.coordinateCup.gadget.itemCount +
  resources.inverseCup.gadget.itemCount

namespace GroupNamedActualRecordCore

variable [Fintype G] {palette : Palette F d}
    {basis : G ≃ Domain d} {k R : ℕ}

end GroupNamedActualRecordCore

end SymPlGH.Bridge
