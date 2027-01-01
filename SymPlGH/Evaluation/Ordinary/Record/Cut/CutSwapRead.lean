module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutSwapLaws
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The reading of the generated exchange of the strand past a line at the cut

See Lemmas 17.9 and 17.19.

The composite of the cup and the exchanges read in the ranges of their letters is the exchange of the strand past the
line of the reading conjugated in the ranges (`cutSwapRead_eq`). Hence a generated exchange whose coupons read as the
cup and the exchanges in the ranges of their letters reads as the exchange of the reading conjugated in the ranges
(`cutReadingB_G_genSwap_of`, for any numbering of the letters), in particular the generated exchange of the coupons at
refined tags (`cutReadingB_G_genSwap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity statePalette stateGenH statePaletteGen PalGen)
open PlanarCounting.Statement SymPlGH.GHStatement

universe u v

namespace Ribbon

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

open scoped Notation.PD_PW

/-- **The exchange of the strand past a line at the cut is the exchange of the reading conjugated in the ranges of its
letters.** -/
theorem cutSwapRead_eq (ℓ : LineLetter Lf.period) (o : Bool) (cL cA cX cY : CompiledLetter Lf.period)
    (hL : cL = .line ℓ.1 ℓ.2) (hA : cA = .even) (hX : cX = .odd o) (hY : cY = .odd (!o)) :
    cutSwapRead pd Rd ℓ o cL cA cX cY hL hA hX hY =
      conjAt22 pd Rd cL _ hL cA _ hA cA _ hA cL _ hL (Palette.swapRead Rd ℓ o) := by
  subst hL hA hX hY
  have io : ∀ c : CompiledLetter Lf.period, cutIncl pd Rd c ≫ cutOut pd Rd c = 𝟙 _ := fun c =>
    Rd.rangeIncl_out (Palette.stateZRealization (PD) (PW) pd.Z) (Palette.stateZRealization_expands pd.Z) _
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
      (cutOut pd Rd (.odd o) ⊗ₘ cutOut pd Rd (.odd (!o)))) ▷ _) =
    (cutIncl pd Rd _ ⊗ₘ cutIncl pd Rd _) ≫ Palette.swapRead Rd ℓ o ≫ (cutOut pd Rd _ ⊗ₘ cutOut pd Rd _)
  rw [ha, swap_conj (cutIncl pd Rd _) (cutOut pd Rd _) (cutIncl pd Rd .even) (cutOut pd Rd .even) (io _) (oi _)
    (cutIncl pd Rd _) (cutOut pd Rd _) (cutIncl pd Rd _) (cutOut pd Rd _) (oi _) (oi _) (io _) (io _),
    ← Palette.swapRead_eq]

/-- **A generated exchange whose coupons read as the cup and the exchanges in the ranges of their letters reads as the
exchange of the strand past the line of the reading conjugated in the ranges**, for any numbering `τ` of the letters. -/
theorem cutReadingB_G_genSwap_of {n : ℕ} (τ : Fin n → CompiledLetter Lf.period) (ℓ : LineLetter Lf.period)
    (o : Bool) (wc₁ wc₂ we₁ we₂ wf₁ wf₂ : List (Fin n)) (l a x y : Fin n) (hc₁ : wc₁ = [a]) (hc₂ : wc₂ = [x, y])
    (he₁ : we₁ = [l, x]) (he₂ : we₂ = [x, l]) (hf₁ : wf₁ = [l, y]) (hf₂ : wf₂ = [y, l])
    (hL : τ l = .line ℓ.1 ℓ.2) (hA : τ a = .even) (hX : τ x = .odd o) (hY : τ y = .odd (!o))
    (cc : (cutPalB pd).homSpan (ofList (someL τ) wc₁) (ofList (someL τ) wc₂))
    (ce : (cutPalB pd).homSpan (ofList (someL τ) we₁) (ofList (someL τ) we₂))
    (cf : (cutPalB pd).homSpan (ofList (someL τ) wf₁) (ofList (someL τ) wf₂))
    (hcc : (cutReadingB pd Rd).G cc = (wordOne (cutReadingB pd Rd) (someL τ) _ _ hc₁).hom ≫
      conjAt12 pd Rd (τ a) _ hA (τ x) _ hX (τ y) _ hY (Palette.cupReadX _ _ Rd o) ≫
      (wordTwo (cutReadingB pd Rd) (someL τ) _ _ _ hc₂).inv)
    (hce : (cutReadingB pd Rd).G ce = (wordTwo (cutReadingB pd Rd) (someL τ) _ _ _ he₁).hom ≫
      conjAt22 pd Rd (τ l) _ hL (τ x) _ hX (τ x) _ hX (τ l) _ hL (Palette.exchRead Rd ℓ o) ≫
      (wordTwo (cutReadingB pd Rd) (someL τ) _ _ _ he₂).inv)
    (hcf : (cutReadingB pd Rd).G cf = (wordTwo (cutReadingB pd Rd) (someL τ) _ _ _ hf₁).hom ≫
      conjAt22 pd Rd (τ l) _ hL (τ y) _ hY (τ y) _ hY (τ l) _ hL (Palette.exchRead Rd ℓ (!o)) ≫
      (wordTwo (cutReadingB pd Rd) (someL τ) _ _ _ hf₂).inv) :
    (cutReadingB pd Rd).G (genSwap (F := cutPalB pd) (someL τ) wc₁ wc₂ we₁ we₂ wf₁ wf₂ l a x y hc₁ hc₂ he₁ he₂ hf₁
        hf₂ cc ce cf) =
      ((cutReadingB pd Rd).e _ _).hom ≫ conjAt22 pd Rd (τ l) _ hL (τ a) _ hA (τ a) _ hA (τ l) _ hL
        (Palette.swapRead Rd ℓ o) ≫ ((cutReadingB pd Rd).e _ _).inv := by
  rw [← cutSwapRead_eq pd Rd ℓ o (τ l) (τ a) (τ x) (τ y) hL hA hX hY]
  exact G_swapMat _ _ _ _ _ _ _ (G_gen12 _ _ _ _ _ _ _ _ _ _ _ hcc) (G_gen22 _ _ _ _ _ _ _ _ _ _ hce)
    (G_gen22 _ _ _ _ _ _ _ _ _ _ hcf)

variable (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

/-- **The generated exchange of the strand past a line of the coupons at refined tags reads at the cut as the exchange
of the reading conjugated in the ranges of its letters** (scale one). -/
theorem cutReadingB_G_genSwap (ℓ : LineLetter Lf.period) (o : Bool)
    (hcu : RoleParity (physRoleOf T R ((physRoles T R).coupon (.cup o))))
    (he : RoleParity (physRoleOf T R ((physRoles T R).coupon (.exch ℓ o))))
    (hf : RoleParity (physRoleOf T R ((physRoles T R).coupon (.exch ℓ (!o)))))
    (hc₁ : cutSigIn T R (.cup o) = [(physRoles T R).letter .even])
    (hc₂ : cutSigOut T R (.cup o) = [(physRoles T R).letter (.odd o), (physRoles T R).letter (.odd (!o))])
    (he₁ : cutSigIn T R (.exch ℓ o) = [(physRoles T R).letter (.line ℓ.1 ℓ.2), (physRoles T R).letter (.odd o)])
    (he₂ : cutSigOut T R (.exch ℓ o) = [(physRoles T R).letter (.odd o), (physRoles T R).letter (.line ℓ.1 ℓ.2)])
    (hf₁ : cutSigIn T R (.exch ℓ (!o)) =
      [(physRoles T R).letter (.line ℓ.1 ℓ.2), (physRoles T R).letter (.odd (!o))])
    (hf₂ : cutSigOut T R (.exch ℓ (!o)) =
      [(physRoles T R).letter (.odd (!o)), (physRoles T R).letter (.line ℓ.1 ℓ.2)]) :
    (cutReadingB pd Rd).G (genSwap (F := cutPalB pd) (someL (physLetterT T R)) _ _ _ _ _ _ _ _ _ _ hc₁ hc₂ he₁ he₂
        hf₁ hf₂
        ⟨gRZ T R pd.Z ((physRoles T R).coupon (.cup o)) hcu, (gRZ_rRealB pd T R _ hcu).mem⟩
        ⟨gRZ T R pd.Z ((physRoles T R).coupon (.exch ℓ o)) he, (gRZ_rRealB pd T R _ he).mem⟩
        ⟨gRZ T R pd.Z ((physRoles T R).coupon (.exch ℓ (!o))) hf, (gRZ_rRealB pd T R _ hf).mem⟩) =
      ((cutReadingB pd Rd).e _ _).hom ≫ conjAt22 pd Rd _ _ (cutL_eq (.line ℓ.1 ℓ.2)) _ _ (cutL_eq .even) _ _
        (cutL_eq .even) _ _ (cutL_eq (.line ℓ.1 ℓ.2)) (Palette.swapRead Rd ℓ o) ≫ ((cutReadingB pd Rd).e _ _).inv :=
  cutReadingB_G_genSwap_of pd Rd (physLetterT T R) ℓ o _ _ _ _ _ _ _ _ _ _ hc₁ hc₂ he₁ he₂ hf₁ hf₂
    (cutL_eq (.line ℓ.1 ℓ.2)) (cutL_eq .even) (cutL_eq (.odd o)) (cutL_eq (.odd (!o))) _ _ _
    (cutReadingB_G_cup_words pd Rd T R o hcu hc₁ hc₂) (cutReadingB_G_exch_words pd Rd T R ℓ o he he₁ he₂)
    (cutReadingB_G_exch_words pd Rd T R ℓ (!o) hf hf₁ hf₂)

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
