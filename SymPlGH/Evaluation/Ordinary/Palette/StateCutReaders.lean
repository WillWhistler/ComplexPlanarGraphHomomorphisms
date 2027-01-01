module

public import SymPlGH.Evaluation.Ordinary.Palette.StateOrbitCut
public import SymPlGH.Evaluation.Symmetric.OrbitCutShift

/-!
# The label support of the grade reader of the strand at the pointed cut category

Lemmas 17.16, 17.19 and 17.27. The grade
reader of the strand `A` pinned at an opened point `t` of the code is read at the pointed cut category of a
selected orbit. If it factors through copies of the image of a label `x_t` of the orbit (the range of a grade
projector splits into copies of the invertible label of its grade), it has label support the roster shift by
`x_t` (`stateCut_readerSupport`): an arrow `a → A ⊗ c` survives the reader at `t` only if `c = σ_(x_t) a`.
When `t ↦ x_t` carries the group law of the tags to that of the labels, these shifts compose,
`σ_(t₁ + t₂) = σ_(t₂) ∘ σ_(t₁)` (`stateCut_readerShift_add`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Ordinary.TypedRecord (LineLetter CompiledLetter)

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

/-- **The grade reader of the strand** `A → κ ⊗ A`, as a map of the palette. -/
def stateReadA :
    (statePalette P words).homSpan (.letter (some CompiledLetter.even))
      (.tensor (.letter none) (.letter (some CompiledLetter.even))) :=
  ⟨(statePalette P words).read (statePaletteGen P words .readA), (statePalette P words).gen_mem _⟩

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

local notation "M" => completedProjectionNorm N
local notation "act" => completedUnitAction (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso
local notation "chart" => completedOrbitUnitPointChart (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "Lq" => completedOrbitCutLabels (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "OC" => OrbitCut (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point
local notation "PL" => orbitPositiveLabels (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point

variable (R : GeneratedReading paletteDagger (statePalette P words)) (hR : R.UnitDetects)
  {D : ℕ} (O : OpenedPoints paletteDagger (R.w (.letter none)) D)

/-- **The pinned grade reader of the strand at the cut splits through copies of the image of a label**:
at every tag `t` it is a finite sum `Σ_i π_i ≫ ι_i` through the image of the label `x t`. -/
def PinnedSplit
    (squares : ∀ {W X : (M).Completed} (f : W ⟶ X),
      ∃ g : W ⟶ W, f ≫ (M).dagger.adjoint f = g ≫ (M).dagger.adjoint g) (x : Fin D → Ab) : Prop :=
  letI := S.finiteLabels
  haveI : ∀ X Y : OC, FiniteDimensional ℂ (X ⟶ Y) :=
    (orbitCut_pointedLabels (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
      S.labels.tensorIso S.point squares).1
  ∀ t, ∃ (n : ℕ) (π : Fin n → ((stateCutReading P words Kf passageUnitary N S R hR).w
      (.letter (some CompiledLetter.even)) ⟶ orbitLabelCut S (x t)))
    (ι' : Fin n → (orbitLabelCut S (x t) ⟶ (stateCutReading P words Kf passageUnitary N S R hR).w
      (.letter (some CompiledLetter.even)))),
    (stateCutReading P words Kf passageUnitary N S R hR).pinned (stateCutPoints P words Kf passageUnitary N S R hR O)
      (stateReadA P words) t = ∑ i, π i ≫ ι' i

/-- **The grade reader of the strand has label support the roster shift by the label of its grade** at the
pointed cut category Theorem 17.23 and Lemma 17.27, when its pinned forms split through the labels `x_t`. -/
theorem stateCut_readerSupport
    (squares : ∀ {W X : (M).Completed} (f : W ⟶ X),
      ∃ g : W ⟶ W, f ≫ (M).dagger.adjoint f = g ≫ (M).dagger.adjoint g) (x : Fin D → Ab)
    (split : PinnedSplit P words Kf passageUnitary N S R hR O squares x) (t : Fin D) :
    letI := S.finiteLabels
    letI := (act)
    letI := orbitRosterFintype S
    letI := Classical.decEq ((Lq).ArrowRoster (chart))
    haveI : ∀ X Y : OC, FiniteDimensional ℂ (X ⟶ Y) :=
      (orbitCut_pointedLabels (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
        S.labels.tensorIso S.point squares).1
    ((PL squares).pointed).LabelSupport
      ((stateCutReading P words Kf passageUnitary N S R hR).pinned (stateCutPoints P words Kf passageUnitary N S R hR O)
        (stateReadA P words) t) (rosterShift S (x t)) :=
  Exists.elim (split t) fun _ hn => Exists.elim hn fun π hπ => Exists.elim hπ fun ι' h =>
    orbitCut_labelSupport_of_split S squares (x t) _ π ι' h

end SymPlGH.Evaluation.Ordinary.Palette
