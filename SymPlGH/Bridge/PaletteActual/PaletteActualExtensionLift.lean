module

public import SymPlGH.Bridge.Group.GroupCopyCableShuffle
public import SymPlGH.Bridge.Gadget.GadgetSubstitutionSemantics

/-!
# Existing actual gadgets in an extended ordinary palette

Appending signatures preserves the old label indices and their tensor
tables. A physical gadget and its alternating boundary certificate can
therefore be read over the extended palette without changing its code,
ordered tensor value, or projective scalar.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget

variable {F : Type} [Field F] {d : ℕ}
variable (palette : Palette F d)
variable (newLeft newRight : List (Statement.Signature F d))

/-- Reuse a full flag and boundary-colour certificate after appending
signatures; its physical labels and flag colours are unchanged. -/
def PaletteFlagGadget.extend
    {n : ℕ} {gadget : OrderedGadget F d n}
    (cert : PaletteFlagGadget palette gadget) :
    PaletteFlagGadget (palette.extend newLeft newRight) gadget where
  labels := cert.labels
  supported := PaletteSupported.extend palette newLeft newRight
    cert.labelledCode cert.supported
  decoded := by
    intro vertex
    rw [cert.decoded]
    exact (closedPaletteSignature_extend_of_valid
      palette newLeft newRight (cert.labels vertex)
      (cert.supported vertex)).symm
  flagColour := cert.flagColour
  boundaryColour := cert.boundaryColour
  alternating := cert.alternating
  vertexColour := cert.vertexColour
  boundaryColour_eq := cert.boundaryColour_eq

/-- Extending the palette keeps a gadget standard. -/
@[simp] theorem PaletteFlagGadget.extend_isStandard
    {input output : ℕ}
    {gadget : OrderedGadget F d (input + output)}
    (cert : PaletteFlagGadget palette gadget)
    (hstandard : cert.IsStandard) :
    (cert.extend palette newLeft newRight).IsStandard := by
  exact hstandard

/-- Every old admitted actual rectangular gadget remains admitted
over an appended palette, with exactly the same ordered gadget code. -/
theorem paletteRectangularGadgetClass_allowed_extend
    {input output : ℕ}
    (gadget : OrderedGadget F d (input + output))
    (hactual : gadget ∈
      (paletteRectangularGadgetClass palette).allowed input output) :
    gadget ∈
      (paletteRectangularGadgetClass
        (palette.extend newLeft newRight)).allowed input output := by
  obtain ⟨hplane, cert, hstandard⟩ := hactual
  exact ⟨hplane,
    ⟨cert.extend palette newLeft newRight,
      cert.extend_isStandard palette newLeft newRight hstandard⟩⟩

/-- A one-strand copying code retains its actual table and scalar in
the larger palette. -/
def ActualOneStrandCopy.extend
    (one : ActualOneStrandCopy palette) :
    ActualOneStrandCopy (palette.extend newLeft newRight) where
  code := one.code
  actual := paletteRectangularGadgetClass_allowed_extend
    palette newLeft newRight one.code one.actual
  scalar := one.scalar
  table := one.table

/-- A physical cable shuffle retains its ordered table and scalar. -/
def ActualCableCopyShuffle.extend
    {width : ℕ}
    (shuffle : ActualCableCopyShuffle palette width) :
    ActualCableCopyShuffle (palette.extend newLeft newRight) width where
  code := shuffle.code
  actual := paletteRectangularGadgetClass_allowed_extend
    palette newLeft newRight shuffle.code shuffle.actual
  scalar := shuffle.scalar
  table := shuffle.table

end SymPlGH.Bridge
