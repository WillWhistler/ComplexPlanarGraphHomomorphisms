module

public import SymPlGH.Diagram.CodeFlagColour
public import SymPlGH.Diagram.OrderedGadgetCircleFreeBoundary

/-!
# Uniform boundary colour forces physical vertex ends

An alternating two-coloured structural strand has opposite-coloured
boundary endpoints. Consequently, if all boundary endpoints have one
colour, every boundary leg reaches a physical vertex. This excludes the
circle-creating strand case in a later interface glue.
-/

@[expose] public section

namespace SymPlGH.Diagram.ShapeCode

/-- A code with uniform boundary colour has every boundary point ended at a vertex. -/
theorem boundaryVertexEnded_of_uniformBoundaryColour
    (code : ShapeCode) (hwell : code.WellFormed)
    (flagColour : Fin code.flag_count → Bool)
    (boundaryColour : Fin code.boundaryCount → Bool)
    (halt : code.AlternatingFlagColour flagColour)
    (hboundary : code.BoundaryFlagColour flagColour boundaryColour)
    (huniform : ∀ first second, boundaryColour first =
      boundaryColour second) :
    code.BoundaryVertexEnded := by
  intro boundary
  let far := code.pairing (code.boundaryFlag boundary)
  cases hattach : code.attach far with
  | inl vertex =>
      obtain ⟨port, hport⟩ :=
        hwell.portFlag_complete vertex far hattach
      exact ⟨vertex, port, hport.symm⟩
  | inr other =>
      have hfar : far = code.boundaryFlag other :=
        hwell.boundaryFlag_complete other far hattach
      have hopposite := halt (code.boundaryFlag boundary)
      change flagColour far ≠ flagColour (code.boundaryFlag boundary)
        at hopposite
      rw [hfar, hboundary other, hboundary boundary,
        huniform boundary other] at hopposite
      exact False.elim (hopposite rfl)

end SymPlGH.Diagram.ShapeCode
