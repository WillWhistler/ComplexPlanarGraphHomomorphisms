module

public import SymPlGH.Problem.Native.NativeOwnerPaidExpansion
public import SymPlGH.Core.Native.NativeOwnerCouponCompletion
/-!
# The second filled state of the paired reader

Bend the paid first reader using the occupied cup. The same
cap recovers the first filled state, so a nonzero input stays
nonzero under this bending.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedOwnerCut

open SymPlGH.NativeOwner SymPlGH.PhysicalPassage
open CategoryTheory MonoidalCategory ExactPairing
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {embed : P.field.K →+* ℂ} {A M Y : MarkedOwnerCut.Category R embed}
  [ExactPairing A M]

local notation "E" => MarkedOwnerCut.Category R embed

end SymPlGH.TwoSorted.MarkedOwnerCut
