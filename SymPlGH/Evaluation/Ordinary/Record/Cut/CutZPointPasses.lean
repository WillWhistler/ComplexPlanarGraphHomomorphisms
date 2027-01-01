module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutEdgeSourceFibre
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutEdgeSourceMaps
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutNeutralSector
public import SymPlGH.Evaluation.Ordinary.Record.Q.QCutActX
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutGradeFibre
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutUnitLawsX
public import SymPlGH.Evaluation.Ordinary.Palette.StateCentrePoints
public import SymPlGH.Evaluation.Symmetric.FermionHalfBraiding
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# Points of the strand pass the crossings of the palette of the record

See Lemmas 17.19, 17.20 and 17.16. The palette of
the record reads every word on the range of its chart, and its crossing of the strand past an odd strand is the
crossing of the palette cut down by the inclusions and projections of the ranges (`stateZReading_G_cutZMap`). So a
point of the strand that passes the crossing of the palette literally passes the crossing
of the record literally (`crossZ_pointPasses`), and an odd point passing with a half-braiding passes with the same
half-braiding (`crossZ_oddPointPasses`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Ordinary CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (statePalette stateZPalette stateZReading PLetter stateGenH codeFree)
open PlanarCounting.Statement SymPlGH.GHStatement
open Matrix

universe u v

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]

open scoped Notation.PD_PW

/-- **A point passing a crossing passes it cut down to ranges**: if `u ≫ o ≫ i = u` and `i' ≫ o' = 𝟙`, a point
`u` passing `e₁ ≫ c ≫ e₂` literally makes `u ≫ o` pass `(i ⊗ i') ≫ e₁ ≫ c ≫ e₂ ≫ (o' ⊗ o)` literally. -/
theorem cut_whisker_passes {Q' : Type*} [Category Q'] [MonoidalCategory Q'] {A A' B B' S S' : Q'}
    {u : 𝟙_ Q' ⟶ A} {o : A ⟶ A'} {i : A' ⟶ A} {i' : B' ⟶ B} {o' : B ⟶ B'} {e₁ : A ⊗ B ⟶ S} {c : S ⟶ S'}
    {e₂ : S' ⟶ B ⊗ A} (hu : (u ▷ B) ≫ e₁ ≫ c ≫ e₂ = (λ_ B).hom ≫ (ρ_ B).inv ≫ (B ◁ u)) (hr : (u ≫ o) ≫ i = u)
    (hio : i' ≫ o' = 𝟙 B') :
    ((u ≫ o) ▷ B') ≫ (i ⊗ₘ i') ≫ e₁ ≫ c ≫ e₂ ≫ (o' ⊗ₘ o) = (λ_ B').hom ≫ (ρ_ B').inv ≫ (B' ◁ (u ≫ o)) := by
  have h1 : ((u ≫ o) ▷ B') ≫ (i ⊗ₘ i') = (𝟙_ Q' ◁ i') ≫ (u ▷ B) := by
    rw [MonoidalCategory.tensorHom_def, ← comp_whiskerRight_assoc, hr, whisker_exchange]
  rw [reassoc_of% h1, reassoc_of% hu, leftUnitor_naturality_assoc, rightUnitor_inv_naturality_assoc,
    ← MonoidalCategory.tensorHom_def_assoc, MonoidalCategory.tensorHom_comp_tensorHom, hio,
    MonoidalCategory.id_tensorHom]

/-- **An odd point passing a crossing with a half-braiding passes it cut down to ranges** with the same
half-braiding. -/
theorem cut_whisker_oddPasses {Q' : Type*} [Category Q'] [MonoidalCategory Q'] {f A A' B B' S S' : Q'}
    (β : HalfBraiding f) {v : f ⟶ A} {o : A ⟶ A'} {i : A' ⟶ A} {i' : B' ⟶ B} {o' : B ⟶ B'} {e₁ : A ⊗ B ⟶ S}
    {c : S ⟶ S'} {e₂ : S' ⟶ B ⊗ A} (hv : (v ▷ B) ≫ e₁ ≫ c ≫ e₂ = (β.β B).hom ≫ (B ◁ v))
    (hr : (v ≫ o) ≫ i = v) (hio : i' ≫ o' = 𝟙 B') :
    ((v ≫ o) ▷ B') ≫ (i ⊗ₘ i') ≫ e₁ ≫ c ≫ e₂ ≫ (o' ⊗ₘ o) = (β.β B').hom ≫ (B' ◁ (v ≫ o)) := by
  have h1 : ((v ≫ o) ▷ B') ≫ (i ⊗ₘ i') = (f ◁ i') ≫ (v ▷ B) := by
    rw [MonoidalCategory.tensorHom_def, ← comp_whiskerRight_assoc, hr, whisker_exchange]
  rw [reassoc_of% h1, reassoc_of% hv, β.naturality_assoc, ← MonoidalCategory.tensorHom_def_assoc,
    MonoidalCategory.tensorHom_comp_tensorHom, hio, MonoidalCategory.id_tensorHom]

/-- Conjugating a composite by two isomorphisms and cancelling them. -/
theorem inv_conj_hom_cancel {Q' : Type*} [Category Q'] {A B C₁ C₂ C₃ C₄ A' B' : Q'} (e : A ≅ B) (a₁ : B ⟶ C₁)
    (a₂ : C₁ ⟶ C₂) (b : C₂ ⟶ C₃) (c : C₃ ⟶ C₄) (d : C₄ ⟶ A') (e' : B' ≅ A') :
    e.inv ≫ ((e.hom ≫ a₁ ≫ a₂) ≫ b ≫ c ≫ (d ≫ e'.inv)) ≫ e'.hom = a₁ ≫ a₂ ≫ b ≫ c ≫ d := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- **The crossing of the record is the crossing of the palette between the ranges of the letters.** -/
theorem stateZReading_G_crossZ (o : Bool) :
    ((stateZReading pd.Z R).e _ _).inv ≫ (stateZReading pd.Z R).G (crossZ pd o .even rfl (.odd o) rfl) ≫
        ((stateZReading pd.Z R).e _ _).hom =
      (cutIncl pd R .even ⊗ₘ cutIncl pd R (.odd o)) ≫ (R.e _ _).inv ≫
        R.G (Palette.stateLetterCross (PD) (PW) (some CompiledLetter.even) (some (CompiledLetter.odd o))) ≫
          (R.e _ _).hom ≫ (cutOut pd R (.odd o) ⊗ₘ cutOut pd R .even) := by
  rw [stateZReading_G_cutZMap, Palette.castMap_rfl,
    Palette.inclW_tensor pd.Z R _ _ (codeFree_letter _) (codeFree_letter _),
    Palette.outW_tensor pd.Z R _ _ (codeFree_letter _) (codeFree_letter _),
    cutInclW_letter, cutInclW_letter, cutOutW_letter, cutOutW_letter]
  exact inv_conj_hom_cancel _ _ _ _ _ _ _

/-- **A point of the strand passing the crossing of the palette literally passes the
crossing of the record literally** (Lemmas 17.19 and 17.20). -/
theorem crossZ_pointPasses (o : Bool) (ca : CompiledLetter Lf.period) (ha : ca = .even)
    (cx : CompiledLetter Lf.period) (hx : cx = .odd o)
    {u : 𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))}
    (hu : R.PointPasses u
      (R.G (Palette.stateLetterCross (PD) (PW) (some CompiledLetter.even) (some (CompiledLetter.odd o))))) :
    (stateZReading pd.Z R).PointPasses (u ≫ cutOutEven pd R ca ha)
      ((stateZReading pd.Z R).G (crossZ pd o ca ha cx hx)) := by
  have hr : u ≫ cutOutEven pd R ca ha ≫ cutInclEven pd R ca ha = u := by
    rw [cutOutEven_incl, Category.comp_id]
  subst ha hx
  have hr' : (u ≫ cutOut pd R .even) ≫ cutIncl pd R .even = u := by
    rw [Category.assoc]; exact hr
  have hc := stateZReading_G_crossZ pd R o
  unfold GeneratedReading.PointPasses at hu ⊢
  change ((u ≫ cutOut pd R .even) ▷ _) ≫ (((stateZReading pd.Z R).e _ _).inv ≫
    (stateZReading pd.Z R).G (crossZ pd o .even rfl (.odd o) rfl) ≫ ((stateZReading pd.Z R).e _ _).hom) = _
  refine (congrArg (fun t => ((u ≫ cutOut pd R .even) ▷
    (stateZReading pd.Z R).w (.letter (some (CompiledLetter.odd o)))) ≫ t) hc).trans ?_
  exact cut_whisker_passes hu hr' (cutIncl_out pd R _)

/-- **An odd point of the strand passing the crossing of the palette with a half-braiding
passes the crossing of the record with the same half-braiding** (Lemma 17.16). -/
theorem crossZ_oddPointPasses (o : Bool) (ca : CompiledLetter Lf.period) (ha : ca = .even)
    (cx : CompiledLetter Lf.period) (hx : cx = .odd o) {f : DaggerKaroubi d.toComplexDagger} (β : HalfBraiding f)
    {v : f ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))}
    (hv : R.OddPointPasses β v
      (R.G (Palette.stateLetterCross (PD) (PW) (some CompiledLetter.even) (some (CompiledLetter.odd o))))) :
    (stateZReading pd.Z R).OddPointPasses β (v ≫ cutOutEven pd R ca ha)
      ((stateZReading pd.Z R).G (crossZ pd o ca ha cx hx)) := by
  have hr : v ≫ cutOutEven pd R ca ha ≫ cutInclEven pd R ca ha = v := by
    rw [cutOutEven_incl, Category.comp_id]
  subst ha hx
  have hr' : (v ≫ cutOut pd R .even) ≫ cutIncl pd R .even = v := by
    rw [Category.assoc]; exact hr
  have hc := stateZReading_G_crossZ pd R o
  unfold GeneratedReading.OddPointPasses at hv ⊢
  change ((v ≫ cutOut pd R .even) ▷ _) ≫ (((stateZReading pd.Z R).e _ _).inv ≫
    (stateZReading pd.Z R).G (crossZ pd o .even rfl (.odd o) rfl) ≫ ((stateZReading pd.Z R).e _ _).hom) = _
  refine (congrArg (fun t => ((v ≫ cutOut pd R .even) ▷
    (stateZReading pd.Z R).w (.letter (some (CompiledLetter.odd o)))) ≫ t) hc).trans ?_
  exact cut_whisker_oddPasses β hv hr' (cutIncl_out pd R _)

/-- **Points of the strand passing the crossings of the palette pass the crossings of the record past the odd
strands** (Lemmas 17.19 and 17.20), at the letters read back through the numbering. -/
theorem crossZ_pointsPass {m : ℕ} {U : Fin m → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even :
      PLetter Lf.period)))} (hpu : Palette.PointsPass R U) (o : Bool) (i : Fin m) :
    (stateZReading pd.Z R).PointPasses (U i ≫ cutOutEven pd R _ cutL_even_eq)
      ((stateZReading pd.Z R).G (crossZ pd o _ (cutL_eq .even) _ (cutL_eq (.odd o)))) :=
  crossZ_pointPasses pd R o _ cutL_even_eq _ (cutL_eq (.odd o)) (hpu _ i)

/-- **Odd points of the strand passing the crossings of the palette with a half-braiding pass the crossings of the
record past the odd strands with it** (Lemma 17.16), at the letters read back through the numbering. -/
theorem crossZ_oddPointsPass {f : DaggerKaroubi d.toComplexDagger} (β : HalfBraiding f) {m : ℕ}
    {V : Fin m → (f ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))}
    (hq : ∀ o j, R.OddPointPasses β (V j)
      (R.G (Palette.stateLetterCross (PD) (PW) (some CompiledLetter.even) (some (CompiledLetter.odd o)))))
    (o : Bool) (j : Fin m) :
    (stateZReading pd.Z R).OddPointPasses β (V j ≫ cutOutEven pd R _ cutL_even_eq)
      ((stateZReading pd.Z R).G (crossZ pd o _ (cutL_eq .even) _ (cutL_eq (.odd o)))) :=
  crossZ_oddPointPasses pd R o _ cutL_even_eq _ (cutL_eq (.odd o)) β (hq o j)

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
