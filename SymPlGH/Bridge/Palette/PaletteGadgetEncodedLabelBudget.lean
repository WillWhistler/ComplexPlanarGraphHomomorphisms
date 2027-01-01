module

public import SymPlGH.Bridge.Palette.PalettePositiveWordActual

/-!
# Uniform vertex-label budget for one fixed palette

Every vertex of an actual fixed-palette gadget is the physical reversal
of one of finitely many supplied signatures. The complete signature
encoding can therefore be bounded uniformly, even though the gadget
may contain an input-dependent number of vertices.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget

variable {F : Type} [Field F] {d : ℕ}

/-- All side-tagged positions in the fixed palette. -/
abbrev PaletteSignaturePosition (palette : Palette F d) :=
  Σ side : Bool, Fin (paletteSide palette side).length

/-- Maximum printed size of the physically ordered signature at any
valid palette position. This is a fixed constant for a fixed palette
and fixed signature encoding. -/
noncomputable def paletteSignatureEncodedBound
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) : ℕ := by
  classical
  exact (Finset.univ : Finset (PaletteSignaturePosition palette)).sup
    (fun position =>
      let arity := ((paletteSide palette position.1).get position.2).arity
      (signatureEncoding arity).size
        (closedPaletteSignature palette arity
          (position.1, position.2.val)))

/-- Each actual palette vertex obeys the same bound, independently of
the number of vertices or the ambient boundary word. -/
theorem PaletteFlagGadget.signature_encodedSize_le
    {palette : Palette F d} {ports : ℕ}
    {gadget : OrderedGadget F d ports}
    (cert : PaletteFlagGadget palette gadget)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (vertex : Fin gadget.shape.vertexCount) :
    (signatureEncoding (gadget.shape.arity vertex)).size
        (gadget.signature vertex) ≤
      paletteSignatureEncodedBound palette signatureEncoding := by
  classical
  obtain ⟨index, hindex, harity⟩ := cert.supported vertex
  let position : PaletteSignaturePosition palette :=
    ⟨(cert.labels vertex).1, index⟩
  have hsup := Finset.le_sup
    (s := (Finset.univ : Finset (PaletteSignaturePosition palette)))
    (f := fun position =>
      let arity := ((paletteSide palette position.1).get position.2).arity
      (signatureEncoding arity).size
        (closedPaletteSignature palette arity
          (position.1, position.2.val)))
    (Finset.mem_univ position)
  have hsignature := cert.decoded vertex
  rw [hsignature]
  change (signatureEncoding (gadget.shape.arity vertex)).size
      (closedPaletteSignature palette (gadget.shape.arity vertex)
        (cert.labels vertex)) ≤ _
  rw [← harity]
  simpa [paletteSignatureEncodedBound, position, hindex] using hsup

/-- The largest structural size of a finite family of actual square
generators is a fixed constant for that family. -/
noncomputable def paletteGeneratorItemBound
    {A : Type} [Fintype A]
    (palette : Palette F d) (width : ℕ)
    (generators : A →
      {gadget : OrderedGadget F d (width + width) //
        gadget ∈ (paletteRectangularGadgetClass palette).allowed width width}) : ℕ := by
  classical
  exact (Finset.univ : Finset A).sup
    (fun a => (generators a).1.itemCount)

end SymPlGH.Bridge
