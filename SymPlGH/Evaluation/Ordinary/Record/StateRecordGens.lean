module

public import SymPlGH.Evaluation.Ordinary.Record.PhysStateTables
public import SymPlGH.Evaluation.Ordinary.Record.StateGens
public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordPalette

/-!
# The atoms of the physical record tables are maps of the record palette

See Lemma 17.27. The map of the state palette of a matrix on two lists of letters
(`stateGenMat`) is ray-realized in the record palette when the matrix, read on the realized words, is a multiple of a
generated map of the code alphabet with the extras whose compression is ray-realized there, read along equalities of
the palette words (`stateGenMat_record_rReal`). For the physical record tables:

* the map of every coupon of correct parity is a multiple of the reading of the generator of its role
  (`physStateCoupon_rReal`), the presented matrix of the role being a multiple of the expansion of its host
  (`presRole_expand`);
* the readers on the strands and the vacuum leg of the code on every word are readings of diagrams of the record
  palette (`recordPalette_rReal_readA`, `recordPalette_rReal_readX`, `recordPalette_rReal_vacuumLeg`), and so is the
  zero map (`recordPalette_rReal_zero`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Ordinary.Palette (PaletteData PLetter letterWordL rL roleWord lineExtAlph statePalette
  stateChartL stateDim expandGen PalGen RoleParity recordPalette RecordGen statePaletteGen stateCodeVacuum)
open SymPlGH.OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

section Generic

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))
  {n : ℕ} (σ : Fin n → PLetter L.period) (dW : Fin n → ℕ)
  (eL : ∀ x, Fin (dW x) ≃ Index (lineExtAlph P words).dim (letterWordL P (σ x)))

end Generic

section Physical

variable {q : ℕ} {P : Presentation q}
  (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
  (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
  (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table))
  {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0)

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype

/-- The palette word of a list of compiled letters, read through the enumeration of the compiled letters, is its
right-nested word. -/
theorem ofList_physσ_map : ∀ l : List (CompiledLetter Lf.period),
    ofList (physσ Lf) (l.map (compiledLetterIdx Lf.period)) = roleWord l
  | [] => rfl
  | a :: l => by
    change Word.tensor (.letter (some ((compiledLetterIdx Lf.period).symm (compiledLetterIdx Lf.period a)))) _ =
      Word.tensor (.letter (some a)) _
    rw [(compiledLetterIdx Lf.period).symm_apply_apply a]
    exact congrArg (Word.tensor _) (ofList_physσ_map l)

namespace Ribbon

variable {Lf hdiag scale frt hr₀ hrh₀ hW₀} (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ}
  (R : PhysRecordField P (physCover T extra))

end Ribbon

end Physical

end SymPlGH.Evaluation.Ordinary.TypedRecord
