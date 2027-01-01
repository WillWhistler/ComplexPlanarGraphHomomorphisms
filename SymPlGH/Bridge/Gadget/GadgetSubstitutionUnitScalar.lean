module

public import SymPlGH.Bridge.Gadget.GadgetSubstitutionFamily

/-!
# Unit-scalar gadget elimination

When every actual replacement has exact scalar one, repeated foreign-label
elimination has no projective correction. The statement is independent of
the shapes and number of replacement gadgets.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

/-- A fixed substitution family whose every local table law has scalar one. -/
def FixedPaletteSubstitution.UnitScalar
    {d : ℕ} (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d))
    (family : FixedPaletteSubstitution P newLeft newRight) : Prop :=
  ∀ (arity : ℕ) (label : Bool × ℕ)
      (hvalid : PaletteLabelValid
        (P.palette.extend newLeft newRight) arity label)
      (hforeign : IsForeignLabel P.palette label),
    (family.realization arity label hvalid hforeign).scalar = 1

end SymPlGH.Bridge
