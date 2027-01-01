module

public import SymPlGH.Evaluation.Ordinary.Record.PhysWordGen
public import SymPlGH.Evaluation.Ordinary.Record.StateCharts
public import SymPlGH.Evaluation.Ordinary.Record.Strands.TableAtoms
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelledRecordFrames
public import SymPlGH.Evaluation.Ordinary.Record.PhysFrameEvaluation

/-!
# The physical record tables read in the state coordinates

A field line is left untagged, and its right label specifies its left label and its one homogeneous coordinate;
the actual bounded arrays are used, projected to the selected input and output (Lemma 17.27). The
physical record tables give a field line the coordinates of its code word; the palette with every field line on the
range of its state (`statePalette`) gives it one coordinate. A letter of the tables, read on the realized word of its
palette letter (`physLetterIdx`), has the chart of `StateCharts` into the state coordinates (`physChart`); the
realized coordinates of a list of letters are those of its palette word (`stateRealIdx_physLetterIdx`).

A coupon of correct parity, read on the realized words, is a generated map of the code alphabet with the extras
(`physPres_real_mem`, `physStateAtom_coupon_mem`); so is a reader when the tags of its letter are
(`physStateAtom_reader_mem`). The maps of the state palette of the atoms of the tables at a tuple of tags are
`physStateGen`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Ordinary.Palette (PaletteData PLetter letterWordL rL roleWord wordPaletteIdx expandGen
  lineExtAlph PalGen RoleParity statePalette)
open Matrix
open scoped Matrix Kronecker

variable {q : ℕ} {P : Presentation q}
  (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
  (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
  (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table))
  {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0)

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype

/-! ## The coordinates of the letters on their realized words -/

/-- The coordinates of the tables on a letter, read on the realized word of its palette letter. -/
def physLetterIdx (x : Fin (Fintype.card (CompiledLetter Lf.period))) :
    Fin (presDim Lf.period (physDimC Lf hdiag scale frt hr₀ hrh₀ hW₀) x) ≃
      Index (lineExtAlph (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
        (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)).dim
        (letterWordL (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physσ Lf x)) :=
  wordPaletteIdx (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (.letter (physσ Lf x))

/-- The coordinates of the tables on a list of letters, read in the palette and then on its realized word. -/
def physRealIdx (w : List (Fin (Fintype.card (CompiledLetter Lf.period)))) :
    WordIdx (presDim Lf.period (physDimC Lf hdiag scale frt hr₀ hrh₀ hW₀)) w ≃
      Index (lineExtAlph (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
        (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)).dim
        (rL (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)
          (ofList (physσ Lf) w)) :=
  (physIdxF Lf hdiag scale frt hr₀ hrh₀ hW₀ (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀) w).trans
    (wordPaletteIdx (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (ofList (physσ Lf) w))

/-- **The realized coordinates of a list of letters are those of its palette word.** -/
theorem stateRealIdx_physLetterIdx : ∀ w : List (Fin (Fintype.card (CompiledLetter Lf.period))),
    stateRealIdx (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)
        (physσ Lf) (presDim Lf.period (physDimC Lf hdiag scale frt hr₀ hrh₀ hW₀))
        (physLetterIdx Lf hdiag scale frt hr₀ hrh₀ hW₀) w =
      physRealIdx Lf hdiag scale frt hr₀ hrh₀ hW₀ w
  | [] => Equiv.ext fun _ => rfl
  | _ :: w => Equiv.ext fun ⟨_, j⟩ => Prod.ext rfl (DFunLike.congr_fun (stateRealIdx_physLetterIdx w) j)

/-! ## The coupons read on the realized words -/

/-- **A presented role of correct parity, read on the realized words of its palette words in the coordinates of the
tables, is a generated map of the code alphabet with the extras**: it is a multiple of the expansion of its palette
generator (`presRole_expand`, `paletteHostsGenerated`), read along the equalities of realized words (`rL_ofList`,
`wordTransport_symm`). -/
theorem physPres_real_mem (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (hk : RoleParity k) :
    (physPres Lf hdiag scale frt hr₀ hrh₀ hW₀ k).submatrix
        (stateRealIdx (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)
          (physσ Lf) (presDim Lf.period (physDimC Lf hdiag scale frt hr₀ hrh₀ hW₀))
          (physLetterIdx Lf hdiag scale frt hr₀ hrh₀ hW₀)
          ((k.output (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)).map (compiledLetterIdx Lf.period))).symm
        (stateRealIdx (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)
          (physσ Lf) (presDim Lf.period (physDimC Lf hdiag scale frt hr₀ hrh₀ hW₀))
          (physLetterIdx Lf hdiag scale frt hr₀ hrh₀ hW₀) (k.input.map (compiledLetterIdx Lf.period))).symm ∈
      (lineExtAlph (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
        (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)).homSpan
        (rL (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)
          (ofList (physσ Lf) (k.input.map (compiledLetterIdx Lf.period))))
        (rL (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)
          (ofList (physσ Lf) ((k.output (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)).map
            (compiledLetterIdx Lf.period)))) := by
  rw [stateRealIdx_physLetterIdx, stateRealIdx_physLetterIdx]
  obtain ⟨s, h⟩ := Palette.presRole_expand (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀) P.field k hk
  have h' : (physPres Lf hdiag scale frt hr₀ hrh₀ hW₀ k).submatrix
      ⇑(Palette.wordTransport (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
        (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀) (k.output (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀))).symm
      ⇑(Palette.wordTransport (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
        (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀) k.input).symm =
      s • expandGen (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)
        (PalGen.role k hk) := h
  have hmem : (physPres Lf hdiag scale frt hr₀ hrh₀ hW₀ k).submatrix
      ⇑(Palette.wordTransport (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
        (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀) (k.output (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀))).symm
      ⇑(Palette.wordTransport (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
        (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀) k.input).symm ∈
      (lineExtAlph (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
        (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)).homSpan
        _ _ := by
    rw [h']
    exact Submodule.smul_mem _ s (Palette.paletteHostsGenerated (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀) (PalGen.role k hk))
  have hG := homSpan_word_eq
    (rL_ofList Lf hdiag scale frt hr₀ hrh₀ hW₀ (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀) k.input).symm
    (rL_ofList Lf hdiag scale frt hr₀ hrh₀ hW₀ (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (k.output (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀))).symm hmem
  convert hG using 1
  ext y x
  exact congrArg₂ (fun a b => physPres Lf hdiag scale frt hr₀ hrh₀ hW₀ k a b)
    (wordTransport_symm Lf hdiag scale frt hr₀ hrh₀ hW₀ (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀) _ y).symm
    (wordTransport_symm Lf hdiag scale frt hr₀ hrh₀ hW₀ (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀) _ x).symm

/-! ## The atoms of the physical record tables -/

namespace Ribbon

section Tables

variable {Lf hdiag scale frt hr₀ hrh₀ hW₀} (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ}
  (R : PhysRecordField P (physCover T extra))

/-- The compiled letter of a letter of the physical record tables. -/
abbrev physLetterT (x : Fin (physTables T R).letters) : CompiledLetter Lf.period :=
  (compiledLetterIdx Lf.period).symm x

/-- The coordinates of the tables on a letter, read on the realized word of its palette letter (`physLetterIdx`),
for the letters of the tables. -/
abbrev physLetterIdxT (x : Fin (physTables T R).letters) :
    Fin ((physTables T R).dim x) ≃
      Index (lineExtAlph (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
        (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)).dim
        (letterWordL (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (someL (physLetterT T R) x)) :=
  physLetterIdx Lf hdiag scale frt hr₀ hrh₀ hW₀ x

/-- **The chart of a letter of the physical record tables into the state coordinates** (`stateChart`). -/
abbrev physChart : ∀ x : Fin (physTables T R).letters,
    Matrix (Fin ((physTables T R).dim x))
      (Fin (physDim (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
        (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)) (someL (physLetterT T R)) x)) ℂ :=
  stateChart (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (someL (physLetterT T R)) (physTables T R).dim (physLetterIdxT T R)

/-- The coupon matrices of the physical record tables, read in `ℂ`. -/
def physMatC (k : Fin (physTables T R).signature.coupons) :
    Matrix (WordIdx (physTables T R).dim ((physTables T R).signature.output k))
      (WordIdx (physTables T R).dim ((physTables T R).signature.input k)) ℂ :=
  ((physTables T R).mat k).map R.L.complexEmbedding

end Tables

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
