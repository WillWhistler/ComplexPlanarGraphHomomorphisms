module

public import SymPlGH.Bridge.Palette.PaletteFlagGadget

/-!
# From a uniform typed boundary to an actual host-side interface

A uniform flag colour prevents a free strand from reaching the
boundary twice. Alternation then forces each boundary edge to end at
a vertex on the opposite palette shore. This is the stronger condition
required by actual gadget substitution.
-/

@[expose] public section

namespace SymPlGH.Bridge.PaletteFlagGadget

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget

variable {F : Type} [Field F] {d n : ℕ}
variable {palette : Palette F d} {gadget : OrderedGadget F d n}

/-- If every boundary port has typed colour opposite to `side`, the boundary meets the host side
    `side`. -/
theorem boundaryMeetsSide_of_uniformTypedColour
    (cert : PaletteFlagGadget palette gadget) (side : Bool)
    (huniform : ∀ port : Fin n, cert.typedColour port = !side) :
    BoundaryMeetsSide cert.labelledCode side := by
  intro boundary
  change Fin gadget.shape.boundaryCount at boundary
  let other := gadget.shape.pairing
    (gadget.shape.boundaryFlag boundary)
  have hstart : cert.flagColour
      (gadget.shape.boundaryFlag boundary) = !side := by
    rw [cert.boundaryColour_eq]
    have h := huniform (gadget.boundaryEquiv boundary)
    simpa only [PaletteFlagGadget.typedColour, OrderedGadget.codePort,
      Equiv.symm_apply_apply] using h
  have hother : cert.flagColour other = side := by
    have h := cert.alternating
      (gadget.shape.boundaryFlag boundary)
    change cert.flagColour other ≠
      cert.flagColour (gadget.shape.boundaryFlag boundary) at h
    rw [hstart] at h
    cases side <;> cases hv : cert.flagColour other <;> simp_all
  cases hattach : gadget.shape.attach other with
  | inl vertex =>
      obtain ⟨port, hport⟩ := gadget.wellFormed.portFlag_complete
        vertex other hattach
      refine ⟨vertex, port, hport.symm, ?_⟩
      have hvertex := cert.vertexColour vertex port
      rw [hport] at hvertex
      exact hvertex.symm.trans hother
  | inr second =>
      have hboundary := gadget.wellFormed.boundaryFlag_complete
        second other hattach
      have hsecond : cert.flagColour
          (gadget.shape.boundaryFlag second) = !side := by
        rw [cert.boundaryColour_eq]
        have h := huniform (gadget.boundaryEquiv second)
        simpa only [PaletteFlagGadget.typedColour, OrderedGadget.codePort,
          Equiv.symm_apply_apply] using h
      rw [hboundary] at hother
      rw [hsecond] at hother
      cases side <;> contradiction

end SymPlGH.Bridge.PaletteFlagGadget
