module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutSwapLaws
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutLineAlphaAlg

/-!
# The exchange of the strand past a line at the cut is natural for the maps of the strand

See Lemmas 17.8 and 17.16.

At the cut the exchange of the strand past a line, read in the ranges of its letters, is the exchange of the reading
conjugated by the unitary inclusions of the ranges (`cutSwapRead_eq_conj`). The exchange of the reading is natural for
every map of the strand of the palette (`Palette.swapRead_natural`), so the generated exchange at the cut is natural for
every such map read in the range of `A` (`cutSwapG_natural`): The naturality of the line exchange
for a map of the strand, in particular for the
vacuum projection.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural
open SymPlGH.Evaluation.Odd.Record LabelProp Strand CodeLegs
open SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity statePalette)
open PlanarCounting.Statement SymPlGH.GHStatement

namespace Ribbon

universe u v

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (Rd : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]

/-- **The exchange past a line at the cut is the exchange of the reading conjugated in the ranges.** -/
theorem cutSwapRead_eq_conj (ℓ : LineLetter Lf.period) (o : Bool) :
    cutSwapRead pd Rd ℓ o _ _ _ _ rfl rfl rfl rfl =
      (cutIncl pd Rd _ ⊗ₘ cutIncl pd Rd _) ≫ Palette.swapRead Rd ℓ o ≫ (cutOut pd Rd _ ⊗ₘ cutOut pd Rd _) := by
  have io : ∀ c : CompiledLetter Lf.period, cutIncl pd Rd c ≫ cutOut pd Rd c = 𝟙 _ := fun c =>
    Rd.rangeIncl_out (Palette.stateZRealization (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀) pd.Z) (Palette.stateZRealization_expands pd.Z) _
  have oi : ∀ c : CompiledLetter Lf.period, cutOut pd Rd c ≫ cutIncl pd Rd c = 𝟙 _ := fun c =>
    cutOut_incl (pd := pd) (Rd := Rd) c
  have ha : (DaggerKaroubi.monoidalDagger d).adjoint (cutIncl pd Rd .even ≫ Palette.cupReadX _ _ Rd o ≫
      (cutOut pd Rd (.odd o) ⊗ₘ cutOut pd Rd (.odd (!o)))) = (cutIncl pd Rd (.odd o) ⊗ₘ cutIncl pd Rd (.odd (!o))) ≫
        (DaggerKaroubi.monoidalDagger d).adjoint (Palette.cupReadX _ _ Rd o) ≫ cutOut pd Rd .even := by
    rw [(DaggerKaroubi.monoidalDagger d).adjoint_comp, (DaggerKaroubi.monoidalDagger d).adjoint_comp,
      adjoint_tensorHom_dk, adjoint_cutOut, adjoint_cutOut, adjoint_cutIncl, Category.assoc]
  change (_ ◁ (cutIncl pd Rd .even ≫ Palette.cupReadX _ _ Rd o ≫
      (cutOut pd Rd (.odd o) ⊗ₘ cutOut pd Rd (.odd (!o))))) ≫ (α_ _ _ _).inv ≫
    (((cutIncl pd Rd (.line ℓ.1 ℓ.2) ⊗ₘ cutIncl pd Rd (.odd o)) ≫ Palette.exchRead Rd ℓ o ≫
      (cutOut pd Rd (.odd o) ⊗ₘ cutOut pd Rd (.line ℓ.1 ℓ.2))) ▷ _) ≫ (α_ _ _ _).hom ≫
    (_ ◁ ((cutIncl pd Rd (.line ℓ.1 ℓ.2) ⊗ₘ cutIncl pd Rd (.odd (!o))) ≫ Palette.exchRead Rd ℓ (!o) ≫
      (cutOut pd Rd (.odd (!o)) ⊗ₘ cutOut pd Rd (.line ℓ.1 ℓ.2)))) ≫ (α_ _ _ _).inv ≫
    ((DaggerKaroubi.monoidalDagger d).adjoint (cutIncl pd Rd .even ≫ Palette.cupReadX _ _ Rd o ≫
      (cutOut pd Rd (.odd o) ⊗ₘ cutOut pd Rd (.odd (!o)))) ▷ _) = _
  rw [ha, swap_conj (cutIncl pd Rd _) (cutOut pd Rd _) (cutIncl pd Rd .even) (cutOut pd Rd .even) (io _) (oi _)
    (cutIncl pd Rd _) (cutOut pd Rd _) (cutIncl pd Rd _) (cutOut pd Rd _) (oi _) (oi _) (io _) (io _),
    ← Palette.swapRead_eq]

/-- **The exchange past a line at the cut is natural for every map of the strand read in the range
of `A`** (Lemma 17.19). -/
theorem cutSwapRead_natural (ℓ : LineLetter Lf.period) (o : Bool) (cL cA cX cY : CompiledLetter Lf.period)
    (hL : cL = .line ℓ.1 ℓ.2) (hA : cA = .even) (hX : cX = .odd o) (hY : cY = .odd (!o))
    (x : (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)).homSpan
      (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even))) :
    (_ ◁ strandConjAt pd Rd cA hA (Rd.G x)) ≫ cutSwapRead pd Rd ℓ o cL cA cX cY hL hA hX hY =
      cutSwapRead pd Rd ℓ o cL cA cX cY hL hA hX hY ≫ (strandConjAt pd Rd cA hA (Rd.G x) ▷ _) := by
  subst hL hA hX hY
  have io : ∀ c : CompiledLetter Lf.period, cutIncl pd Rd c ≫ cutOut pd Rd c = 𝟙 _ := fun c =>
    Rd.rangeIncl_out (Palette.stateZRealization (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀) pd.Z) (Palette.stateZRealization_expands pd.Z) _
  have oi : ∀ c : CompiledLetter Lf.period, cutOut pd Rd c ≫ cutIncl pd Rd c = 𝟙 _ := fun c =>
    cutOut_incl (pd := pd) (Rd := Rd) c
  have hn := Palette.swapRead_natural Rd ℓ o x
  rw [cutSwapRead_eq_conj]
  simp only [strandConjAt]
  calc (_ ◁ (cutIncl pd Rd .even ≫ Rd.G x ≫ cutOut pd Rd .even)) ≫
        (cutIncl pd Rd _ ⊗ₘ cutIncl pd Rd _) ≫ Palette.swapRead Rd ℓ o ≫ (cutOut pd Rd _ ⊗ₘ cutOut pd Rd _)
      = (cutIncl pd Rd _ ⊗ₘ cutIncl pd Rd _) ≫ ((_ ◁ Rd.G x) ≫ Palette.swapRead Rd ℓ o) ≫
          (cutOut pd Rd _ ⊗ₘ cutOut pd Rd _) := by
        simp only [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.assoc, oi,
          Category.comp_id]
    _ = (cutIncl pd Rd _ ⊗ₘ cutIncl pd Rd _) ≫ (Palette.swapRead Rd ℓ o ≫ (Rd.G x ▷ _)) ≫
          (cutOut pd Rd _ ⊗ₘ cutOut pd Rd _) := by rw [hn]
    _ = ((cutIncl pd Rd _ ⊗ₘ cutIncl pd Rd _) ≫ Palette.swapRead Rd ℓ o ≫ (cutOut pd Rd _ ⊗ₘ cutOut pd Rd _)) ≫
          ((cutIncl pd Rd .even ≫ Rd.G x ≫ cutOut pd Rd .even) ▷ _) := by
        simp only [← tensorHom_id, tensorHom_comp_tensorHom, Category.assoc, reassoc_of% (oi .even),
          Category.id_comp, Category.comp_id]

variable (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (Rf : PhysRecordField P (physCover T extra))

/-- **The generated exchange of the strand past a line at the cut reads as the exchange read in the ranges.** -/
theorem G_cutSwapG (ℓ : LineLetter Lf.period) (o : Bool)
    (hcu : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon (.cup o))))
    (he : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon (.exch ℓ o))))
    (hf : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon (.exch ℓ (!o)))))
    (hc₁ : cutSigIn T Rf (.cup o) = [(physRoles T Rf).letter .even])
    (hc₂ : cutSigOut T Rf (.cup o) = [(physRoles T Rf).letter (.odd o), (physRoles T Rf).letter (.odd (!o))])
    (he₁ : cutSigIn T Rf (.exch ℓ o) = [(physRoles T Rf).letter (.line ℓ.1 ℓ.2), (physRoles T Rf).letter (.odd o)])
    (he₂ : cutSigOut T Rf (.exch ℓ o) = [(physRoles T Rf).letter (.odd o), (physRoles T Rf).letter (.line ℓ.1 ℓ.2)])
    (hf₁ : cutSigIn T Rf (.exch ℓ (!o)) =
      [(physRoles T Rf).letter (.line ℓ.1 ℓ.2), (physRoles T Rf).letter (.odd (!o))])
    (hf₂ : cutSigOut T Rf (.exch ℓ (!o)) =
      [(physRoles T Rf).letter (.odd (!o)), (physRoles T Rf).letter (.line ℓ.1 ℓ.2)]) :
    (cutReadingB pd Rd).G (cutSwapG pd T Rf ℓ o hcu he hf hc₁ hc₂ he₁ he₂ hf₁ hf₂) =
      ((cutReadingB pd Rd).e _ _).hom ≫ cutSwapRead pd Rd ℓ o _ _ _ _ (cutL_eq (.line ℓ.1 ℓ.2)) (cutL_eq .even)
        (cutL_eq (.odd o)) (cutL_eq (.odd (!o))) ≫ ((cutReadingB pd Rd).e _ _).inv :=
  G_swapMat _ _ _ _ _ _ _ (G_gen12 _ _ _ _ _ _ _ _ _ _ _ (cutReadingB_G_cup_words pd Rd T Rf o hcu hc₁ hc₂))
    (G_gen22 _ _ _ _ _ _ _ _ _ _ (cutReadingB_G_exch_words pd Rd T Rf ℓ o he he₁ he₂))
    (G_gen22 _ _ _ _ _ _ _ _ _ _ (cutReadingB_G_exch_words pd Rd T Rf ℓ (!o) hf hf₁ hf₂))

/-- **The generated exchange of the strand past a line at the cut is natural for every map of the strand read in the
range of `A`** Lemma 17.8, in the form `σ (G ⊗ 1) = (1 ⊗ G) σ` through the tensor comparisons. -/
theorem cutSwapG_natural (ℓ : LineLetter Lf.period) (o : Bool)
    (hcu : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon (.cup o))))
    (he : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon (.exch ℓ o))))
    (hf : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon (.exch ℓ (!o)))))
    (hc₁ : cutSigIn T Rf (.cup o) = [(physRoles T Rf).letter .even])
    (hc₂ : cutSigOut T Rf (.cup o) = [(physRoles T Rf).letter (.odd o), (physRoles T Rf).letter (.odd (!o))])
    (he₁ : cutSigIn T Rf (.exch ℓ o) = [(physRoles T Rf).letter (.line ℓ.1 ℓ.2), (physRoles T Rf).letter (.odd o)])
    (he₂ : cutSigOut T Rf (.exch ℓ o) = [(physRoles T Rf).letter (.odd o), (physRoles T Rf).letter (.line ℓ.1 ℓ.2)])
    (hf₁ : cutSigIn T Rf (.exch ℓ (!o)) =
      [(physRoles T Rf).letter (.line ℓ.1 ℓ.2), (physRoles T Rf).letter (.odd (!o))])
    (hf₂ : cutSigOut T Rf (.exch ℓ (!o)) =
      [(physRoles T Rf).letter (.odd (!o)), (physRoles T Rf).letter (.line ℓ.1 ℓ.2)])
    (x : (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)).homSpan
      (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even))) :
    (cutReadingB pd Rd).G (cutSwapG pd T Rf ℓ o hcu he hf hc₁ hc₂ he₁ he₂ hf₁ hf₂) ≫
        (((cutReadingB pd Rd).e _ _).hom ≫ (strandConj pd Rd (Rd.G x) ⊗ₘ 𝟙 _) ≫ ((cutReadingB pd Rd).e _ _).inv) =
      (((cutReadingB pd Rd).e _ _).hom ≫ (𝟙 _ ⊗ₘ strandConj pd Rd (Rd.G x)) ≫ ((cutReadingB pd Rd).e _ _).inv) ≫
        (cutReadingB pd Rd).G (cutSwapG pd T Rf ℓ o hcu he hf hc₁ hc₂ he₁ he₂ hf₁ hf₂) := by
  have hn := cutSwapRead_natural pd Rd ℓ o _ _ _ _ (cutL_eq (.line ℓ.1 ℓ.2)) (cutL_eq .even) (cutL_eq (.odd o))
    (cutL_eq (.odd (!o))) x
  rw [G_cutSwapG pd Rd T Rf ℓ o hcu he hf hc₁ hc₂ he₁ he₂ hf₁ hf₂]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, tensorHom_id, id_tensorHom]
  rw [reassoc_of% hn]

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
