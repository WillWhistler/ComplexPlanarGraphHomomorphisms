module

public import SymPlGH.Bridge.Palette.PaletteFormalBoundary

/-!
# Transport an actual diagram across a label remapping

This changes the indexed palette labels at vertices while retaining
the physical ordered gadget, its alternating flag colours, and every
boundary value. The hypotheses require the replacement label to
have the same side and the same decoded ordered tensor at each
particular vertex. Global agreement between the palettes is not
needed, which permits remapping a small fixed copy palette into a
larger input-paid direct-copy palette.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram

variable {F : Type} [Field F] {d n : ℕ}

/-- Relabel only the vertices of an actual physical boundary diagram.
The same ordered gadget and flag colouring witness the target palette. -/
def PaletteFormalBoundary.relabelPalette
    {first second : Palette F d}
    {colour : Fin n → Bool}
    (diagram : PaletteFormalBoundary first colour)
    (labels : Fin diagram.gadget.shape.vertexCount → Bool × ℕ)
    (hvalid : ∀ vertex,
      PaletteLabelValid second (diagram.gadget.shape.arity vertex)
        (labels vertex))
    (hside : ∀ vertex,
      (labels vertex).1 = (diagram.cert.labels vertex).1)
    (hdecoder : ∀ vertex,
      closedPaletteSignature second
          (diagram.gadget.shape.arity vertex) (labels vertex) =
        closedPaletteSignature first
          (diagram.gadget.shape.arity vertex)
          (diagram.cert.labels vertex)) :
    PaletteFormalBoundary second colour := by
  let cert : PaletteFlagGadget second diagram.gadget := {
    labels := labels
    supported := hvalid
    decoded := by
      intro vertex
      rw [hdecoder vertex]
      exact diagram.cert.decoded vertex
    flagColour := diagram.cert.flagColour
    boundaryColour := diagram.cert.boundaryColour
    alternating := diagram.cert.alternating
    vertexColour := by
      intro vertex port
      change diagram.cert.flagColour
          (diagram.gadget.shape.portFlag vertex port) =
        (labels vertex).1
      rw [hside vertex]
      exact diagram.cert.vertexColour vertex port
    boundaryColour_eq := diagram.cert.boundaryColour_eq }
  exact {
    gadget := diagram.gadget
    planar := diagram.planar
    cert := cert
    word := diagram.word }

end SymPlGH.Bridge
