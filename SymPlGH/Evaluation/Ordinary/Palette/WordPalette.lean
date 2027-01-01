module

public import SymPlGH.Evaluation.Ordinary.Palette.LineRoles
public import SymPlGH.Evaluation.Ordinary.Record.PhysCoords

/-!
# The palette read on its realized words

Theorem 17.23 and Lemma 17.27 (realized words: the opening is applied to the generated maps between
these words with the extras of Lemma 17.9, and then restricted to the read projections), Lemma 17.7.
The record tables read every letter of the palette on
the whole word of its realization: the strand for `A`, the pair for `X` and `Xᵛ` (not the range of the
presentation `j`), the word of the state for a line, the pair for the code. The alphabet of these
words (`wordPalette`) has one letter per letter of the palette, of dimension the number of coordinates
of its realized word, and its maps are the generated maps of the code alphabet with the extras of the
palette between the realized words, read through the enumeration of the coordinates
(`wordPaletteIdx`). Every generator of the palette, expanded by the charts, is a map of this alphabet
(`expandGen_mem_wordPalette`, from `paletteHostsGenerated`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.Palette

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural
open PlanarHom SymPlGH SymPlGH.Assembly SymPlGH.FiniteType
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter CompiledRole LineLetter)

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

/-- The word of the code alphabet of a letter of the record tables (`physWordOf`): the strand, the
pair, the word of the state of a line; the pair for the code. -/
def physLetterWord : PLetter L.period → Word Unit
  | some c => TypedRecord.physWordOf L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀ c
  | none => .tensor (.letter ()) (.letter ())

/-- The word of a letter of the record tables is its realized word. -/
def physLetterEquiv : ∀ a : PLetter L.period,
    Index (fun _ : Unit => L.order) (physLetterWord P a) ≃ Index (fun _ : Unit => L.order) (letterWordL P a)
  | some .even => Equiv.refl _
  | some (.odd _) => Equiv.refl _
  | some (.line _ _) => Equiv.refl _
  | none => Equiv.refl _

/-- The dimension of a letter read on its realized word: the number of coordinates of the word. -/
def wordDim (a : PLetter L.period) : ℕ := Fintype.card (Index (fun _ : Unit => L.order) (physLetterWord P a))

/-- The coordinates of a word of letters are those of its realized word. -/
def wordPaletteIdx : ∀ X : Word (PLetter L.period),
    Index (wordDim P) X ≃ Index (fun _ : Unit => L.order) (rL P words X)
  | .empty => Equiv.refl Unit
  | .letter a => (Fintype.equivFin (Index (fun _ : Unit => L.order) (physLetterWord P a))).symm.trans
      (physLetterEquiv P a)
  | .tensor X Y => Equiv.prodCongr (wordPaletteIdx X) (wordPaletteIdx Y)

/-- **The palette read on its realized words**: the letters of the palette with the dimensions of
their realized words, and as maps the generated maps of the code alphabet with the extras between
the realized words. -/
def wordPalette : Alphabet (PLetter L.period) where
  dim := wordDim P
  Gen X Y := {f : Mat (lineExtAlph P words).dim (rL P words X) (rL P words Y) //
    f ∈ (lineExtAlph P words).homSpan (rL P words X) (rL P words Y)}
  read {X Y} g := g.1.submatrix (wordPaletteIdx P words Y) (wordPaletteIdx P words X)

end SymPlGH.Evaluation.Ordinary.Palette
