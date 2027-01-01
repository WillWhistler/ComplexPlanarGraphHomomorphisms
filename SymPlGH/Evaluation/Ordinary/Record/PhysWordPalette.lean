module

public import SymPlGH.Evaluation.Ordinary.Palette.WordPalette
public import SymPlGH.Evaluation.Ordinary.Record.PhysRecordTables
public import SymPlGH.Evaluation.Ordinary.Record.Physical

/-!
# The physical record tables are read in the palette on its realized words

See Lemma 17.27. The physical record tables read the compiled letters on their words of
the code alphabet (`physWordOf`). These are the realized words of the letters of the palette of the
same lift and reference residue (`physPaletteData`), so the letters of the tables are letters of the
palette read on its realized words (`physσ`) with the same dimensions (`physWord_hdim`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Ordinary.Palette (PaletteData PLetter wordPalette)

variable {q : ℕ} {P : Presentation q}
  (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
  (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
  (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table))
  {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0)

/-- The palette data of the lift and the reference residue of the physical record tables. -/
def physPaletteData : PaletteData Lf where
  hdiag := hdiag
  scale := scale
  r₀ := r₀
  odd₀ := hr₀
  lt₀ := hrh₀
  live₀ := hW₀
  frt := frt

/-- The letter of the palette of a letter of the physical record tables. -/
def physσ (a : Fin (Fintype.card (CompiledLetter Lf.period))) : PLetter Lf.period :=
  some ((compiledLetterIdx Lf.period).symm a)

variable {Lf hdiag scale frt hr₀ hrh₀ hW₀} (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype

end SymPlGH.Evaluation.Ordinary.TypedRecord
