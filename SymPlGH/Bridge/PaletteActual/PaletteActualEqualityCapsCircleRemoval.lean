module

public import SymPlGH.Bridge.PaletteActual.PaletteActualBoundaryMirrorTurnCycle
public import SymPlGH.Diagram.OrderedGadgetCircles

/-!
# Removing free circles from actual equality caps

The free-circle counter does not affect the palette labels, flag colours,
boundary word or planar map. Removing it from an actual cap gives another
actual cap diagram. Its tensor is related to the original by the explicit
domain-size scalar.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open scoped BigOperators

variable {F : Type} [Field F] {d n : ℕ}

theorem canonicalMap_withoutCircles_eq
    (gadget : OrderedGadget F d n) :
    Source.canonicalMap gadget.withoutCircles.shape
      gadget.withoutCircles.wellFormed =
    Source.canonicalMap gadget.shape gadget.wellFormed := by
  have hslot :
      Source.flagSlotEquiv gadget.withoutCircles.shape
        gadget.withoutCircles.wellFormed =
      Source.flagSlotEquiv gadget.shape gadget.wellFormed := by
    apply Equiv.ext
    intro slot
    cases slot <;> rfl
  have hpredecessor :
      Source.slotPredecessor gadget.withoutCircles.shape =
      Source.slotPredecessor gadget.shape := by
    rfl
  unfold Source.canonicalMap Source.canonicalEmbeddedShapeCode
    Source.EmbeddedShapeCode.toMapCode
  dsimp
  congr 1
  unfold Source.canonicalRotation
  rw [hslot, hpredecessor]
  rfl

/-- Removing free circles preserves the actual palette and flag-colour
certificate. -/
noncomputable def PaletteFlagGadget.withoutCircles
    {palette : Palette F d} {gadget : OrderedGadget F d n}
    (cert : PaletteFlagGadget palette gadget) :
    PaletteFlagGadget palette gadget.withoutCircles where
  labels := cert.labels
  supported := cert.supported
  decoded := cert.decoded
  flagColour := cert.flagColour
  boundaryColour := cert.boundaryColour
  alternating := cert.alternating
  vertexColour := cert.vertexColour
  boundaryColour_eq := cert.boundaryColour_eq

/-- A circle-free presentation of the same actual labelled boundary
diagram. -/
noncomputable def PaletteFormalBoundary.withoutCircles
    {palette : Palette F d} {colour : Fin n → Bool}
    (diagram : PaletteFormalBoundary palette colour) :
    PaletteFormalBoundary palette colour where
  gadget := diagram.gadget.withoutCircles
  planar := by
    have hmap := canonicalMap_withoutCircles_eq diagram.gadget
    rw [OrderedGadget.IsComponentwiseOuterPlane, hmap]
    exact diagram.planar
  cert := diagram.cert.withoutCircles
  word := diagram.word

/-- A boundary with its circles removed has no closed circles. -/
@[simp] theorem PaletteFormalBoundary.withoutCircles_circles
    {palette : Palette F d} {colour : Fin n → Bool}
    (diagram : PaletteFormalBoundary palette colour) :
    diagram.withoutCircles.gadget.shape.circles = 0 := rfl

/-- The exact scalar lost by deleting the free circles. -/
theorem PaletteFormalBoundary.sourceValue_eq_circleFactor
    {palette : Palette F d} {colour : Fin n → Bool}
    (diagram : PaletteFormalBoundary palette colour)
    (assignment : Fin n → Domain d) :
    diagram.sourceValue assignment =
      (d : F) ^ diagram.gadget.shape.circles *
        diagram.withoutCircles.sourceValue assignment :=
  diagram.gadget.evaluate_eq_circleFactor assignment

end SymPlGH.Bridge
