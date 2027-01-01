module

public import SymPlGH.Bridge.Palette.PaletteFormalBoundary

/-!
# Endpoint ownership for all-negative physical boundaries

In a flag-coloured bipartite gadget, every exposed negative flag has a
positive mate. If every exposed flag is negative, its mate cannot be
another boundary flag; it must be an ordered port of a right vertex.
This is the geometric input for interpreting an actual right gadget
as an open CSP constraint witness.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram

variable {F : Type} [Field F] {d n : ℕ}

/-- Every physical boundary flag has the prescribed negative colour,
including when read at the shape's own boundary index. -/
theorem PaletteFormalBoundary.allNegative_flagColour
    {palette : Palette F d}
    (diagram : PaletteFormalBoundary palette
      (fun _ : Fin n => false))
    (boundary : Fin diagram.gadget.shape.boundaryCount) :
    diagram.cert.flagColour
      (diagram.gadget.shape.boundaryFlag boundary) = false := by
  have hword := congrFun diagram.word
    (diagram.gadget.boundaryEquiv boundary)
  have hboundary :
      diagram.cert.boundaryColour boundary = false := by
    simpa [PaletteFlagGadget.typedColour,
      OrderedGadget.codePort] using hword
  exact (diagram.cert.boundaryColour_eq boundary).trans hboundary

/-- Each ordered right-vertex port is incident either to an internal
left vertex or to a numbered external boundary variable. The first
alternative records the opposite vertex colour. -/
theorem PaletteFormalBoundary.allNegative_rightPortEndpoint
    {palette : Palette F d}
    (diagram : PaletteFormalBoundary palette
      (fun _ : Fin n => false))
    (right : Fin diagram.gadget.shape.vertexCount)
    (hright : (diagram.cert.labels right).1 = true)
    (port : Fin (diagram.gadget.shape.arity right)) :
    (∃ (left : Fin diagram.gadget.shape.vertexCount)
        (leftPort : Fin (diagram.gadget.shape.arity left)),
        (diagram.cert.labels left).1 = false ∧
          diagram.gadget.shape.pairing
              (diagram.gadget.shape.portFlag right port) =
            diagram.gadget.shape.portFlag left leftPort) ∨
      (∃ boundary : Fin diagram.gadget.shape.boundaryCount,
        diagram.gadget.shape.pairing
            (diagram.gadget.shape.portFlag right port) =
          diagram.gadget.shape.boundaryFlag boundary) := by
  let mate := diagram.gadget.shape.pairing
    (diagram.gadget.shape.portFlag right port)
  cases hattach : diagram.gadget.shape.attach mate with
  | inl left =>
      obtain ⟨leftPort, hport⟩ :=
        diagram.gadget.wellFormed.portFlag_complete
          left mate hattach
      left
      refine ⟨left, leftPort, ?_, hport.symm⟩
      have halt := diagram.cert.alternating
        (diagram.gadget.shape.portFlag right port)
      have hrightColour :
          diagram.cert.flagColour
            (diagram.gadget.shape.portFlag right port) = true := by
        rw [diagram.cert.vertexColour]
        exact hright
      have hside : diagram.cert.flagColour mate ≠ true := by
        simpa only [hrightColour] using halt
      rw [← hport, diagram.cert.vertexColour left leftPort] at hside
      cases h : (diagram.cert.labels left).1 <;> simp_all
  | inr boundary =>
      right
      exact ⟨boundary,
        (diagram.gadget.wellFormed.boundaryFlag_complete
          boundary mate hattach)⟩

/-- Orient an arbitrary flag to the positive endpoint of its edge.
On an all-negative boundary this positive endpoint is always an
ordered port of a right vertex. -/
def PaletteFormalBoundary.positiveMateFlag
    {palette : Palette F d}
    (diagram : PaletteFormalBoundary palette
      (fun _ : Fin n => false))
    (flag : Fin diagram.gadget.shape.flag_count) :
    Fin diagram.gadget.shape.flag_count :=
  if diagram.cert.flagColour flag then flag
  else diagram.gadget.shape.pairing flag

/-- The mate flag of a flag is coloured `true`. -/
theorem PaletteFormalBoundary.positiveMateFlag_colour
    {palette : Palette F d}
    (diagram : PaletteFormalBoundary palette
      (fun _ : Fin n => false))
    (flag : Fin diagram.gadget.shape.flag_count) :
    diagram.cert.flagColour
      (diagram.positiveMateFlag flag) = true := by
  cases hcolour : diagram.cert.flagColour flag with
  | true => simp [PaletteFormalBoundary.positiveMateFlag, hcolour]
  | false =>
      have halt := diagram.cert.alternating flag
      have hmate :
          diagram.cert.flagColour
            (diagram.gadget.shape.pairing flag) = true := by
        cases h : diagram.cert.flagColour
            (diagram.gadget.shape.pairing flag) <;> simp_all
      simpa [PaletteFormalBoundary.positiveMateFlag, hcolour]
        using hmate

/-- Both flags of an edge select the same positive endpoint. -/
theorem PaletteFormalBoundary.positiveMateFlag_pairing
    {palette : Palette F d}
    (diagram : PaletteFormalBoundary palette
      (fun _ : Fin n => false))
    (flag : Fin diagram.gadget.shape.flag_count) :
    diagram.positiveMateFlag
        (diagram.gadget.shape.pairing flag) =
      diagram.positiveMateFlag flag := by
  cases hcolour : diagram.cert.flagColour flag with
  | true =>
      have hmate : diagram.cert.flagColour
          (diagram.gadget.shape.pairing flag) = false := by
        have halt := diagram.cert.alternating flag
        cases h : diagram.cert.flagColour
            (diagram.gadget.shape.pairing flag) <;> simp_all
      simp [PaletteFormalBoundary.positiveMateFlag,
        hcolour, hmate]
      exact diagram.gadget.wellFormed.pairing_involutive flag
  | false =>
      have hmate : diagram.cert.flagColour
          (diagram.gadget.shape.pairing flag) = true := by
        have halt := diagram.cert.alternating flag
        cases h : diagram.cert.flagColour
            (diagram.gadget.shape.pairing flag) <;> simp_all
      simp [PaletteFormalBoundary.positiveMateFlag,
        hcolour, hmate]

/-- Every positive endpoint selected from any flag belongs to a
right vertex. This includes flags originally attached to a left
vertex or to the external boundary. -/
theorem PaletteFormalBoundary.positiveMateFlag_rightPort
    {palette : Palette F d}
    (diagram : PaletteFormalBoundary palette
      (fun _ : Fin n => false))
    (flag : Fin diagram.gadget.shape.flag_count) :
    ∃ (right : Fin diagram.gadget.shape.vertexCount)
        (port : Fin (diagram.gadget.shape.arity right)),
      (diagram.cert.labels right).1 = true ∧
        diagram.positiveMateFlag flag =
          diagram.gadget.shape.portFlag right port := by
  let positive := diagram.positiveMateFlag flag
  have hpositive := diagram.positiveMateFlag_colour flag
  change diagram.cert.flagColour positive = true at hpositive
  cases hattach : diagram.gadget.shape.attach positive with
  | inl right =>
      obtain ⟨port, hport⟩ :=
        diagram.gadget.wellFormed.portFlag_complete
          right positive hattach
      refine ⟨right, port, ?_, hport.symm⟩
      rw [← hport, diagram.cert.vertexColour right port] at hpositive
      exact hpositive
  | inr boundary =>
      have hboundary :=
        diagram.gadget.wellFormed.boundaryFlag_complete
          boundary positive hattach
      rw [hboundary, diagram.allNegative_flagColour boundary]
        at hpositive
      exact False.elim (Bool.false_ne_true hpositive)

end SymPlGH.Bridge
