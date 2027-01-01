module

public import SymPlGH.Evaluation.Ordinary.Record.PhysWordPalette
public import SymPlGH.Evaluation.Ordinary.Palette.PresentedExpand

/-!
# The coupons of the physical record tables are maps of the palette on its realized words

See Lemma 17.27. The
coordinates of a list of letters of the physical record tables are those of the realized word of the
corresponding word of the palette (`wordTransport`, letter by letter through the enumeration of the
compiled letters). A presented role that is a multiple of the expansion of its palette generator is a
map of the palette read on its realized words (`presEntry_mem_of_smul`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Ordinary.Palette (PaletteData PLetter wordPalette letterWordL rL roleWord
  physLetterEquiv wordPaletteIdx expandGen lineExtAlph PalGen RoleParity)

/-! ## Transport of coordinates along an equality of words -/

section Cast

variable {d : Unit → ℕ}

/-- Casting an index of a tensor word along an equality of words. -/
theorem castIdx_tensor {A B A' B' : Word Unit} (h : Word.tensor A B = Word.tensor A' B')
    (y : Index d A × Index d B) :
    Equiv.cast (congrArg (Index d) h) y =
      (Equiv.cast (congrArg (Index d) (Word.tensor.inj h).1) y.1,
        Equiv.cast (congrArg (Index d) (Word.tensor.inj h).2) y.2) := by
  obtain ⟨hA, hB⟩ := Word.tensor.inj h
  subst hA hB
  rfl

end Cast

/-- **A generated map read along equalities of words is generated.** -/
theorem homSpan_word_eq {E : Alphabet Unit} {X X' Y Y' : Word Unit} (hX : X = X') (hY : Y = Y')
    {f : Mat E.dim X Y} (hf : f ∈ E.homSpan X Y) :
    f.submatrix (Equiv.cast (congrArg (Index E.dim) hY)).symm (Equiv.cast (congrArg (Index E.dim) hX)).symm ∈
      E.homSpan X' Y' := by
  subst hX hY
  exact hf

variable {q : ℕ} {P : Presentation q}
  (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
  (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
  (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table))
  {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0)

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype

/-- The realized word of a list of letters of the tables is the realized word of the palette word. -/
theorem rL_ofList {W : Type} (words : W → List (LineLetter Lf.period)) :
    ∀ l : List (CompiledLetter Lf.period),
      rL (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) words (ofList (physσ Lf) (l.map (compiledLetterIdx Lf.period))) =
        rL (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) words (roleWord l)
  | [] => rfl
  | a :: l => by
    change Word.tensor (letterWordL (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
        (some ((compiledLetterIdx Lf.period).symm (compiledLetterIdx Lf.period a)))) _ =
      Word.tensor (letterWordL (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (some a)) _
    rw [(compiledLetterIdx Lf.period).symm_apply_apply a]
    exact congrArg (Word.tensor _) (rL_ofList words l)

/-- The coordinates of a list of letters of the tables, read in the palette on its realized words. -/
def physIdxF {W : Type} (words : W → List (LineLetter Lf.period)) (w : List (Fin (Fintype.card (CompiledLetter Lf.period)))) :
    WordIdx (presDim Lf.period (physDimC Lf hdiag scale frt hr₀ hrh₀ hW₀)) w ≃
      Index (wordPalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) words).dim (ofList (physσ Lf) w) :=
  wordEquiv (wordPalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) words) (physσ Lf) w

/-- **The three readings of the coordinates agree**: through the palette on its realized words and
the equality of words, and through `wordTransport`. -/
theorem wordTransport_eq {W : Type} (words : W → List (LineLetter Lf.period)) :
    ∀ (l : List (CompiledLetter Lf.period)) (x : WordIdx (presDim Lf.period (physDimC Lf hdiag scale frt hr₀ hrh₀ hW₀))
        (l.map (compiledLetterIdx Lf.period))),
      Equiv.cast (congrArg (Index (fun _ : Unit => Lf.order)) (rL_ofList Lf hdiag scale frt hr₀ hrh₀ hW₀ words l))
          (wordPaletteIdx (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) words
            (ofList (physσ Lf) (l.map (compiledLetterIdx Lf.period)))
            (physIdxF Lf hdiag scale frt hr₀ hrh₀ hW₀ words (l.map (compiledLetterIdx Lf.period)) x)) =
        Palette.wordTransport (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) words l x
  | [], x => rfl
  | a :: l, ⟨i, x⟩ => by
    exact (castIdx_tensor (rL_ofList Lf hdiag scale frt hr₀ hrh₀ hW₀ words (a :: l)) _).trans
      (Prod.ext rfl (wordTransport_eq words l x))

/-- The inverse word transport of the physical palette, evaluated on an index. -/
theorem wordTransport_symm {W : Type} (words : W → List (LineLetter Lf.period)) (l : List (CompiledLetter Lf.period))
    (y : Index (fun _ : Unit => Lf.order)
      (rL (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) words (ofList (physσ Lf) (l.map (compiledLetterIdx Lf.period))))) :
    (Palette.wordTransport (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) words l).symm
        (Equiv.cast (congrArg (Index (fun _ : Unit => Lf.order)) (rL_ofList Lf hdiag scale frt hr₀ hrh₀ hW₀ words l)) y) =
      (physIdxF Lf hdiag scale frt hr₀ hrh₀ hW₀ words (l.map (compiledLetterIdx Lf.period))).symm
        ((wordPaletteIdx (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) words
          (ofList (physσ Lf) (l.map (compiledLetterIdx Lf.period)))).symm y) := by
  refine (Equiv.symm_apply_eq _).mpr ((congrArg (Equiv.cast _) ?_).trans
    (wordTransport_eq Lf hdiag scale frt hr₀ hrh₀ hW₀ words l _))
  exact ((congrArg (wordPaletteIdx (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) words
      (ofList (physσ Lf) (l.map (compiledLetterIdx Lf.period))))
    (Equiv.apply_symm_apply (physIdxF Lf hdiag scale frt hr₀ hrh₀ hW₀ words (l.map (compiledLetterIdx Lf.period))) _)).trans
    (Equiv.apply_symm_apply _ y)).symm

/-- The collected words of the physical record tables. -/
abbrev physWords : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀ → List (LineLetter Lf.period) := Subtype.val

/-- The presented matrix of a role, in the coordinates of the physical record tables. -/
abbrev physPres (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)) :=
  presEntryMat P.field (physDimC Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (Subtype.val : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀ → List (LineLetter Lf.period))
    (physSv Lf hdiag scale frt hr₀ hrh₀ hW₀) (physLv Lf hdiag scale frt hr₀ hrh₀ hW₀) (physU Lf) (physWt Lf) k

variable {Lf hdiag scale frt hr₀ hrh₀ hW₀} (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

/-- The complex reading of a coupon of the physical record tables is the presented matrix of its role. -/
theorem physTables_mat_map (c : Fin (physTables T R).signature.coupons) :
    ((physTables T R).mat c).map R.L.complexEmbedding =
      physPres Lf hdiag scale frt hr₀ hrh₀ hW₀ (physRoleOf T R c) := by
  ext i j
  exact R.hf _ (Finset.mem_union_left _ (Finset.mem_union_left _ (mem_presEntries P.field (physDimC Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (Subtype.val : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀ → List (LineLetter Lf.period))
    (physSv Lf hdiag scale frt hr₀ hrh₀ hW₀) (physLv Lf hdiag scale frt hr₀ hrh₀ hW₀) (physU Lf) (physWt Lf)
    (physRoleOf T R c) i j)))

end SymPlGH.Evaluation.Ordinary.TypedRecord
