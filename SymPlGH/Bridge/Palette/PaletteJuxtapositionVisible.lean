module

public import SymPlGH.Bridge.Palette.PaletteJuxtapositionPairing
public import SymPlGH.Bridge.Palette.PaletteVisibleComparisonRotation

/-!
# Actual contexts for juxtaposed boundaries

The right factor of a juxtaposition can be closed against the initial
block of an arbitrary entangled context. The residual context is an
actual planar palette diagram, so a kernel element on the left remains
invisible after tensoring by an actual right factor.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH SymPlGH.Statement

variable {F : Type} [Field F] {d m n : ℕ}

namespace PaletteFormalBoundary

variable {K L : Type} [Field K] [Field L] {d n : ℕ}
variable {first : Palette K d} {word : Fin n → Bool}

/-- Read the same labelled planar diagram under another palette with
the same indexed signature arities. -/
def reinterpret (target : Palette L d)
    (hprofile : SamePaletteArityProfile first target)
    (diagram : PaletteFormalBoundary first word) :
    PaletteFormalBoundary target word where
  gadget := diagram.cert.reinterpretedGadget target
  planar := diagram.cert.reinterpretedGadget_isComponentwiseOuterPlane
    target diagram.planar
  cert := diagram.cert.reinterpret target hprofile
  word := by
    rw [PaletteFlagGadget.reinterpret_typedColour]
    exact diagram.word

/-- Reinterpreting a diagram in a palette with the same arity profile gives the target-palette
    value of the same diagram. -/
@[simp] theorem sourceValue_reinterpret
    (target : Palette L d)
    (hprofile : SamePaletteArityProfile first target)
    (diagram : PaletteFormalBoundary first word) :
    (diagram.reinterpret target hprofile).sourceValue =
      diagram.targetValue target := rfl

end PaletteFormalBoundary

end SymPlGH.Bridge
