module

public import SymPlGH.Bridge.Gadget.GadgetSubstitutionCircleFree

/-!
# Circle-free fixed-palette substitution

If every supplied actual replacement has no free circle, certified
foreign-label elimination preserves the host's free-circle count.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

/-- Each actual replacement in the family is free of closed strands. -/
def FixedPaletteSubstitution.ZeroCircles
    {d : ℕ} (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d))
    (family : FixedPaletteSubstitution P newLeft newRight) : Prop :=
  ∀ (arity : ℕ) (label : Bool × ℕ)
      (hvalid : PaletteLabelValid
        (P.palette.extend newLeft newRight) arity label)
      (hforeign : IsForeignLabel P.palette label),
    (family.realization arity label hvalid hforeign).gadget.shape.circles = 0

end SymPlGH.Bridge
