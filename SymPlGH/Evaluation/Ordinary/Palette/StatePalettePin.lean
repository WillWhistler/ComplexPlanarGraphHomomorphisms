module

public import SymPlGH.Evaluation.Ordinary.Palette.StateReadAmbient
public import SymPlGH.Evaluation.Ordinary.Palette.StateCodePoints
public import SymPlGH.Evaluation.Symmetric.CodePinned
public import SymPlGH.Evaluation.Symmetric.PaletteGenerator

/-!
# The grade reader of the strand pinned at an opened point, in the palette with the extras

See Theorem 13.16 and Lemmas 17.16 and 17.27. The grade reader of the strand
of the palette with field lines on states, pinned at the opened point `i` of the code in the palette with
the extras, is the image of the adjoint reader of the code pinned at the opened point in the first opening,
conjugated by the identification of the strand ranges (`statePalette_pin`): the pin is carried through the
extended opening (`Extension.readingToOpened₂_pin`, by the ambient identity `stateAmbient_readA`) and along
the projection onto the component and the inclusion into its projections (`pin_map`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Symmetric.CodeOpeningData SymPlGH.CompactOpening
open SymPlGH.Tensor.Opening SymPlGH.ComplexDagger SymPlGH.Evaluation.Structural
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear openedBraided
  openedRightRigid Extension.openedMonoidal₂ Extension.mapOMonoidal
attribute [local instance] component_congruence component_whisker_stable componentPreadditive componentLinear
  componentMonoidal componentBraided component_monoidal_preadditive component_monoidal_linear
  componentRightRigid componentLeftRigid
attribute [local instance] extended_congruence nullRel_whiskerStable component₂Preadditive
  component₂Linear component₂Monoidal component₂MonoidalPreadditive component₂MonoidalLinear
  to_component₂additive to_component₂linear toComponent₂Monoidal
attribute [local instance] IdempotentCompletion.monoidal IdempotentCompletion.braided karoubiLinear
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] paletteProjectionMonoidal palette₂ProjectionMonoidal paletteInclusionMonoidal
attribute [local instance] projectionInclMonoidal

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))
  {Φ : TypedFamily (liftAlph L P.hdiag P.frt)} {Kin : Structural.CodeOpeningInput Φ.passage}
  (Kc : CodeOpeningData Φ Kin)
  (hG : ∀ A, PassesExtras (Φ := Φ) (E := LineExtra P words) (t := lineExtraMat P words)
    ((centralImage Kc.J).obj A))
  (char : letI := (Kc.extensionOfPassing (LineExtra P words) (lineExtraMat P words) hG).openedMonoidal₂
      UnitCharacter (Kc.extensionOfPassing (LineExtra P words) (lineExtraMat P words) hG).openedDagger₂)
  (D₁ : LetterDuals (liftAlph L P.hdiag P.frt)) (hK : Kin.code = codePK P.atoms)

local notation "κ" => (Word.letter (none : PLetter L.period))
local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))
local notation "χ" => stateDatum P words Kc hG char

set_option maxHeartbeats 1000000 in
/-- **The grade reader pinned at an opened point, in the component with the extras.** -/
theorem stateComponent_pin (hr : Kin.reader = codeReader P.atoms) (i : Fin (Fintype.card Kc.Point)) :
    pin (component₂Dagger (χ))
        ((stateComponentReading P words Kc hG char D₁).G (stateReadA P words) ≫
          ((stateComponentReading P words Kc hG char D₁).e κ αA).hom)
        ((stateComponentPoints P words Kc hG char D₁ hK).pt i) =
      (toComponent₂ (χ)).map ((Extension.ι₂ (χ).ext).map (strandRangeIso (Φ := Φ) P words).inv) ≫
        (toExtended (χ)).map (pin Kc.openedDagger Kc.openedReaderAdj
            (Kc.openedPoint ((Fintype.equivFin Kc.Point).symm i))) ≫
          (toComponent₂ (χ)).map ((Extension.ι₂ (χ).ext).map (strandRangeIso (Φ := Φ) P words).hom) := by
  have hm : (stateComponentReading P words Kc hG char D₁).G (stateReadA P words) ≫
      ((stateComponentReading P words Kc hG char D₁).e κ αA).hom =
      (toComponent₂ (χ)).map (((Extension.readingToOpened₂ (χ).ext D₁ (χ).char (stateAmbientReading P words)).G
          (stateReadA P words)) ≫
        ((Extension.readingToOpened₂ (χ).ext D₁ (χ).char (stateAmbientReading P words)).e κ αA).hom) ≫
        (Functor.Monoidal.μIso (toComponent₂ (χ)) _ _).inv := by
    rw [Functor.map_comp, Category.assoc]
    rfl
  have hpin := pin_map (χ).ext.openedDagger₂ (toComponent₂ (χ)) (toComponent₂_daggerTensor (χ)).map_adjoint
    (toComponent₂_daggerTensor (χ)).ε_unitary
    (((Extension.readingToOpened₂ (χ).ext D₁ (χ).char (stateAmbientReading P words)).G (stateReadA P words)) ≫
      ((Extension.readingToOpened₂ (χ).ext D₁ (χ).char (stateAmbientReading P words)).e κ αA).hom)
    (((χ).ext.codePoints₂ (codeRangeIso P words hK) (codeRangeIso_unitary P words hK)).pt i)
  have h₂ := Extension.readingToOpened₂_pin (χ).ext D₁ (χ).char (stateAmbientReading P words) (codeRangeIso P words hK)
    (codeRangeIso_unitary P words hK) (strandRangeIso P words) (stateReadA P words)
    (stateAmbient_readA P words hK hr) i
  exact (congrArg (fun m => pin (component₂Dagger (χ)) m ((stateComponentPoints P words Kc hG char D₁ hK).pt i))
      hm).trans
    (hpin.symm.trans ((congrArg (toComponent₂ (χ)).map h₂).trans (((toComponent₂ (χ)).map_comp _ _).trans
      (congrArg ((toComponent₂ (χ)).map ((Extension.ι₂ (χ).ext).map (strandRangeIso (Φ := Φ) P words).inv) ≫ ·)
        ((toComponent₂ (χ)).map_comp _ _)))))

/-- **The grade reader pinned at an opened point, in the palette with the extras.** -/
theorem statePalette_pin (hr : Kin.reader = codeReader P.atoms) (i : Fin (Fintype.card Kc.Point)) :
    pin (paletteDagger₂ (χ))
        ((statePaletteReading P words Kc hG char D₁).G (stateReadA P words) ≫
          ((statePaletteReading P words Kc hG char D₁).e κ αA).hom)
        ((statePalettePoints P words Kc hG char D₁ hK).pt i) =
      (projectionIncl (component₂Dagger (χ))).map
        ((toComponent₂ (χ)).map ((Extension.ι₂ (χ).ext).map (strandRangeIso (Φ := Φ) P words).inv) ≫
          (toExtended (χ)).map
            (pin Kc.openedDagger Kc.openedReaderAdj (Kc.openedPoint ((Fintype.equivFin Kc.Point).symm i))) ≫
            (toComponent₂ (χ)).map ((Extension.ι₂ (χ).ext).map (strandRangeIso (Φ := Φ) P words).hom)) := by
  have hm : (statePaletteReading P words Kc hG char D₁).G (stateReadA P words) ≫
      ((statePaletteReading P words Kc hG char D₁).e κ αA).hom =
      (projectionIncl (component₂Dagger (χ))).map
        ((stateComponentReading P words Kc hG char D₁).G (stateReadA P words) ≫
          ((stateComponentReading P words Kc hG char D₁).e κ αA).hom) ≫
        (Functor.Monoidal.μIso (projectionIncl (component₂Dagger (χ))) _ _).inv := by
    rw [Functor.map_comp, Category.assoc]
    rfl
  have hpin := pin_map (component₂Dagger (χ)) (projectionIncl (component₂Dagger (χ)))
    (projectionIncl_daggerTensor (component₂Dagger (χ))).map_adjoint
    (projectionIncl_daggerTensor (component₂Dagger (χ))).ε_unitary
    ((stateComponentReading P words Kc hG char D₁).G (stateReadA P words) ≫
      ((stateComponentReading P words Kc hG char D₁).e κ αA).hom)
    ((stateComponentPoints P words Kc hG char D₁ hK).pt i)
  exact (congrArg (fun m => pin (paletteDagger₂ (χ)) m ((statePalettePoints P words Kc hG char D₁ hK).pt i)) hm).trans
    (hpin.symm.trans (congrArg (projectionIncl (component₂Dagger (χ))).map
      (stateComponent_pin P words Kc hG char D₁ hK hr i)))

section Grades

attribute [local instance] OpenedGrades.group OpenedGrades.fintype OpenedGrades.decEq

/-- The strand of the palette, included in the palette with the extras, is the strand of the component with
the extras, by the identity corner. -/
def paletteStrandIso :
    (paletteInclusion (χ)).obj (paletteStrand (χ)) ≅
      (projectionIncl (component₂Dagger (χ))).obj ((toExtComponent (χ)).obj ((toComponent (χ)).obj Kc.openedStrand)) :=
  (projectionProperty (component₂Dagger (χ)).toComplexDagger).isoMk
    (IdempotentCompletion.cornerIso (Iso.refl _) (by
      change (toExtComponent (χ)).map (𝟙 _) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
      rw [(toExtComponent (χ)).map_id]))

/-- **The grade projector of the strand, read with the extras, is the included grade projector of the
palette**, through the identity corner. -/
theorem paletteInclusion_grade (G : Kc.OpenedGrades (χ)) (g : G.Γ) :
    (projectionIncl (component₂Dagger (χ))).map
        ((toExtComponent (χ)).map ((G.grades.projection g).app ((toComponent (χ)).obj Kc.openedStrand))) =
      (paletteStrandIso P words Kc hG char).inv ≫
        (paletteInclusion (χ)).map ((G.paletteGrades.projection g).app (paletteStrand (χ))) ≫
          (paletteStrandIso P words Kc hG char).hom := by
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  change (toExtComponent (χ)).map ((G.grades.projection g).app ((toComponent (χ)).obj Kc.openedStrand)) =
    (𝟙 _ ≫ 𝟙 _) ≫ (toExtComponent (χ)).map (𝟙 _ ≫ (G.grades.projection g).app ((toComponent (χ)).obj Kc.openedStrand)) ≫
      ((toExtComponent (χ)).map (𝟙 _) ≫ 𝟙 _)
  rw [(toExtComponent (χ)).map_id]
  simp only [Category.id_comp, Category.comp_id]

end Grades

end SymPlGH.Evaluation.Ordinary.Palette
