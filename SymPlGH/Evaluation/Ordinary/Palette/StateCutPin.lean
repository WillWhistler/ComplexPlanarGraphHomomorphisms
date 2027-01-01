module

public import SymPlGH.Evaluation.Ordinary.Palette.StateCutReaders
public import SymPlGH.Evaluation.Symmetric.PinPoint

/-!
# The grade reader of the strand pinned at the cut is the image of its pin in the palette

See Lemmas 17.27 and 17.16. For a reading of the palette with
field lines on states in a palette with opened code points, read at the pointed cut category of a selected orbit,
the grade reader of the strand pinned at the opened point `t` is the image of the pin of the reader in the palette
(`stateCut_pinned_pin`, from `GeneratedReading.pinned_comp_pin`). So when that pin is a conjugated multiple of a
conjugate of an arrow whose image at the cut splits through the image of a label, the pinned reader splits through
copies of that image (`stateCut_pinned_split`, through `map_conj_split`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Ordinary.TypedRecord (LineLetter CompiledLetter)

section Algebra

variable {Q : Type*} [Category Q] [Preadditive Q] [Linear ℂ Q]

/-- A linear functor carries a conjugated multiple to the conjugated multiple of the image. -/
theorem map_conj_smul {Q₂ : Type*} [Category Q₂] [Preadditive Q₂] [Linear ℂ Q₂] (F : Q ⥤ Q₂) [F.Linear ℂ]
    {X Y Y' X' : Q} (a : X ⟶ Y) (c : ℂ) (y : Y ⟶ Y') (b : Y' ⟶ X') :
    F.map (a ≫ (c • y) ≫ b) = F.map a ≫ (c • F.map y) ≫ F.map b := by
  rw [F.map_comp, F.map_comp, F.map_smul]

/-- **A linear functor carries a conjugated multiple of a conjugate of an arrow with a split image to a split
arrow**, through the same object. -/
theorem map_conj_split {Q₂ : Type*} [Category Q₂] [Preadditive Q₂] [Linear ℂ Q₂] (F : Q ⥤ Q₂) [F.Linear ℂ]
    {X Y Y' : Q} {Z : Q₂} (a : X ⟶ Y) (c : ℂ) (u : Y ⟶ Y') (f : Y' ⟶ Y') (v : Y' ⟶ Y) (b : Y ⟶ X)
    {n : ℕ} (π : Fin n → (F.obj Y' ⟶ Z)) (ι : Fin n → (Z ⟶ F.obj Y')) (h : F.map f = ∑ j, π j ≫ ι j) :
    F.map (a ≫ (c • (u ≫ f ≫ v)) ≫ b) =
      ∑ j, (c • (F.map a ≫ F.map u ≫ π j)) ≫ (ι j ≫ F.map v ≫ F.map b) := by
  rw [F.map_comp, F.map_comp, F.map_smul, F.map_comp, F.map_comp, h]
  simp only [Linear.smul_comp, Linear.comp_smul, Preadditive.sum_comp, Preadditive.comp_sum, Finset.smul_sum,
    Category.assoc]

end Algebra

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

/-- **The grade reader of the strand pinned at an opened point at the pointed cut category is the image of its
pin in the palette.** -/
theorem stateCut_pinned_pin
    [hFD : ∀ X Y : OrbitCut (completedProjectionNorm N) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
      S.labels.unitIso S.labels.tensorIso S.point, FiniteDimensional ℂ (X ⟶ Y)]
    (t : Fin D) :
    (stateCutReading P words Kf passageUnitary N S R hR).pinned (stateCutPoints P words Kf passageUnitary N S R hR O)
        (stateReadA P words) t =
      (paletteOrbitCut Kf passageUnitary N S).map
        (pin paletteDagger (R.G (stateReadA P words) ≫
          (R.e (.letter none) (.letter (some CompiledLetter.even))).hom) (O.pt t)) :=
  GeneratedReading.pinned_comp_pin R (paletteOrbitCut Kf passageUnitary N S)
    (paletteOrbitCut_daggerTensor Kf passageUnitary N S)
    (fun f h => GeneratedReading.faithful_of_unitDetects hR _ (orbitCut_unit_ne_zero S) f h) O (stateReadA P words) t

/-- **The pinned grade reader splits at the cut through copies of the image of a label** through which the image
of the middle arrow of its pin splits, when that pin is a conjugated multiple of a conjugate of the arrow. -/
theorem stateCut_pinned_split
    [hFD : ∀ X Y : OrbitCut (completedProjectionNorm N) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
      S.labels.unitIso S.labels.tensorIso S.point, FiniteDimensional ℂ (X ⟶ Y)]
    (t : Fin D) {Y Y' : C} (a : R.w (.letter (some CompiledLetter.even)) ⟶ Y) (c : ℂ) (u : Y ⟶ Y') (f : Y' ⟶ Y')
    (v : Y' ⟶ Y) (b : Y ⟶ R.w (.letter (some CompiledLetter.even)))
    (hpin : pin paletteDagger (R.G (stateReadA P words) ≫
        (R.e (.letter none) (.letter (some CompiledLetter.even))).hom) (O.pt t) = a ≫ (c • (u ≫ f ≫ v)) ≫ b)
    (x : Ab) {n : ℕ}
    (π₀ : Fin n → ((paletteOrbitCut Kf passageUnitary N S).obj Y' ⟶ orbitLabelCut S x))
    (ι₀ : Fin n → (orbitLabelCut S x ⟶ (paletteOrbitCut Kf passageUnitary N S).obj Y'))
    (h : (paletteOrbitCut Kf passageUnitary N S).map f = ∑ j, π₀ j ≫ ι₀ j) :
    ∃ (π' : Fin n → ((stateCutReading P words Kf passageUnitary N S R hR).w
        (.letter (some CompiledLetter.even)) ⟶ orbitLabelCut S x))
      (ι' : Fin n → (orbitLabelCut S x ⟶ (stateCutReading P words Kf passageUnitary N S R hR).w
        (.letter (some CompiledLetter.even)))),
      (stateCutReading P words Kf passageUnitary N S R hR).pinned
          (stateCutPoints P words Kf passageUnitary N S R hR O) (stateReadA P words) t = ∑ i, π' i ≫ ι' i :=
  ⟨_, _, (stateCut_pinned_pin P words Kf passageUnitary N S R hR O t).trans
    ((congrArg (paletteOrbitCut Kf passageUnitary N S).map hpin).trans
      (map_conj_split (paletteOrbitCut Kf passageUnitary N S) a c u f v b π₀ ι₀ h))⟩

end SymPlGH.Evaluation.Ordinary.Palette
