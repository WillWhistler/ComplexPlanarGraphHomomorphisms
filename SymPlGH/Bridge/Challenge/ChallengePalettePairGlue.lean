module

public import SymPlGH.Bridge.Challenge.ChallengePaletteBipartite
public import SymPlGH.Diagram.CodeGlueBipartite

/-!
# Colour-safe pair gluing of palette-labelled codes

The numeric pair-gluing operation retains every vertex and its arity.
For side-tag and palette-index labels, it therefore retains the complete
label table literally. This module states the colour conditions needed
to turn two exposed legs into a valid bipartite internal edge.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram

/-- An explicit colour for the vertex reached by every exposed boundary
wire. This excludes boundary-to-boundary strands and supplies the data
needed to certify each pair of an interface fold. -/
def BoundaryColoured
    (code : LabelledCode (fun _ => Bool × ℕ))
    (boundaryColour : Fin code.shape.boundaryCount → Bool) : Prop :=
  ∀ boundary,
    code.shape.BoundaryEndColour
      (fun vertex => (code.signatureCode vertex).1)
      boundary (boundaryColour boundary)

/-- Glue two boundary labels of one palette-labelled code, retaining
its vertex labels and their order. -/
def gluePairPalette
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (first second : Fin code.shape.boundaryCount)
    (hdistinct : first ≠ second) :
    LabelledCode (fun _ => Bool × ℕ) where
  shape := code.shape.gluePair hwell first second hdistinct
  signatureCode := code.signatureCode

/-- Gluing a pair keeps a labelled code supported by the palette. -/
theorem gluePairPalette_supported
    {K : Type} {d : ℕ} (palette : Palette K d)
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (first second : Fin code.shape.boundaryCount)
    (hdistinct : first ≠ second)
    (hsupported : PaletteSupported palette code) :
    PaletteSupported palette
      (gluePairPalette code hwell first second hdistinct) := by
  intro vertex
  change Fin code.shape.vertexCount at vertex
  change PaletteLabelValid palette
    ((code.shape.gluePair hwell first second hdistinct).arity vertex)
    (code.signatureCode vertex)
  rw [ShapeCode.gluePair_arity]
  exact hsupported vertex

end SymPlGH.Bridge
