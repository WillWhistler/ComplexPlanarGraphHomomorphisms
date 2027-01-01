module

public import SymPlGH.Evaluation.Ordinary.Palette.StateCutPin
public import SymPlGH.Paper.Section17SlotsCutCoisometry

/-!
# Lemma 17.15(a) at the pointed cut category of a selected orbit, from the palette, on the projection completion

`karCo_from_reading`: for a reading of the palette and opened points, read at the pointed cut category of a selected
orbit, the scaled pins at the cut are a scaled coisometry for the product of the strand read there when the scaled
pins of the palette are one (Lemma 17.15(a) along the functor to the cut, `comp_coisometry`, and the pins at the cut,
`stateCut_pinned_pin`), stated on the projection completion of the quotient of the orbit (`KarCo`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Ordinary.Palette
open SymPlGH.Evaluation.Ordinary.TypedRecord (LineLetter CompiledLetter)

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

variable {C : Type} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {paletteDagger : MonoidalDagger C}
variable {E : Type} [Category.{0} E] [MonoidalCategory E] [BraidedCategory E] [Preadditive E] [Linear ℂ E]
  [RightRigidCategory E] {dE : MonoidalDagger E}
  {J' : E ⥤ Center C} [J'.Braided] {F : E ⥤ ModuleCat.{0} ℂ} [F.LaxBraided]
  (Kf : DaggerFibre dE paletteDagger (centralImage J') F)
  (passageUnitary : ∀ (X : E) (Y : C), paletteDagger.adjoint (centralPassage J' X Y).hom =
    (centralPassage J' X Y).inv)

attribute [local instance] readingCutOpenedMonoidal readingCutOpenedPreadditive readingCutOpenedLinear
  readingCutInclusion

variable (N : CStarNorm (daggerMonoidalOpened Kf passageUnitary).toComplexDagger) [T : N.TensorContractive]

attribute [local instance] readingCutCompletedMonoidal readingCutCompletedPreadditive readingCutCompletedLinear
  readingCutToCompleted readingCutNKaroubiLinear readingCutNKaroubiMonoidal readingCutNKaroubiPreadditive
  readingCutNKaroubiMonoidalLinear readingCutProjectionMonoidal readingCutProjectionIncl
  readingCutDCProjectionMonoidal readingCutProjectionContractive readingCutProjectionCompleted
  readingCutProjectionCompletedPreadditive readingCutProjectionCompletedLinear readingCutProjectionToCompleted

variable {Ab : Type} [Group Ab] (S : CompletedOrbitSelection (completedProjectionNorm N) Ab)

attribute [local instance] readingCutResolves readingCutCongruence readingCutQuotientMonoidal
  readingCutQuotientProjection readingCutQuotientPreadditive readingCutQuotientLinear readingCutKaroubiMonoidal
  readingCutKaroubiLinear readingCutKaroubiPreadditive readingCutKaroubiMonoidalLinear
  readingCutCutProjectionMonoidal readingCutCutIncl paletteOrbitCutMonoidal
attribute [local instance] paletteOrbitCut_additive paletteOrbitCut_linear

variable (R : GeneratedReading paletteDagger (statePalette P words)) (hR : R.UnitDetects)
  {D : ℕ} (O : OpenedPoints paletteDagger (R.w (.letter none)) D)

set_option hygiene false in
local notation "SRg" => stateCutReading P words Kf passageUnitary N S R hR
set_option hygiene false in
local notation "SOg" => stateCutPoints P words Kf passageUnitary N S R hR O
set_option hygiene false in
local notation "Fc" => paletteOrbitCut Kf passageUnitary N S

/-- **Lemma 17.15(a) at the pointed cut category of a selected orbit, from the palette, on the projection completion
of the quotient of the orbit**: when the scaled pins are a scaled coisometry for the product of the strand in the
palette, the scaled pins at the cut are one for the product of the strand read at the cut. -/
theorem karCo_from_reading
    (hFD : ∀ X Y : OrbitCut (completedProjectionNorm N) S.dagger S.dagger_eq S.labels.obj
      S.labels.inverse S.labels.unitIso S.labels.tensorIso S.point, FiniteDimensional ℂ (X ⟶ Y))
    (c k : ℂ) (idx : Fin D → Fin D → Fin D)
    (hco : CoisometryFamily P words R (fun t => c • statePinA P words R O t) k idx) :
    KarCo P words (SRg) (SOg) c k idx := by
  haveI := hFD
  refine co_toKar P words (completedProjectionNorm N) S.dagger S.dagger_eq
    S.labels.obj S.labels.inverse S.labels.unitIso S.labels.tensorIso S.point (SRg) (SOg) c k idx ?_
  have hp : ∀ t, statePinA P words (SRg) (SOg) t = (Fc).map (statePinA P words R O t) :=
    fun t => (Category.assoc _ _ _).trans (stateCut_pinned_pin P words Kf passageUnitary N S R hR O t)
  have he : (fun t => (Fc).map (c • statePinA P words R O t)) =
      (fun t => c • statePinA P words (SRg) (SOg) t) :=
    funext fun t => (Functor.map_smul (Fc) c (statePinA P words R O t)).trans
      (congrArg (c • ·) (hp t).symm)
  refine Eq.mp (congrArg (fun x => CoisometryFamily P words (SRg) x k idx) he) ?_
  unfold stateCutReading
  exact comp_coisometry P words R (Fc)
    (paletteOrbitCut_daggerTensor Kf passageUnitary N S).map_adjoint
    (paletteOrbitCut_daggerTensor Kf passageUnitary N S).μ_unitary
    (paletteOrbitCut_daggerTensor Kf passageUnitary N S).ε_unitary
    (fun f h => GeneratedReading.faithful_of_unitDetects hR _ (orbitCut_unit_ne_zero S) f h) O c k hco

end SymPlGH.Paper.Section17
