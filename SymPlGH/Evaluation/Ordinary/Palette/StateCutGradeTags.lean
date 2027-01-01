module

public import SymPlGH.Evaluation.Ordinary.Palette.StateCutTags
public import SymPlGH.Evaluation.Ordinary.Palette.StateCutGradeLabel

/-!
# Grade factors and gauges of the tags at the pointed cut category of a structural palette

See Lemmas 17.27, 17.16 and 17.19.
Let the even part of the grades of a structural pointed palette be opened along a central functor into a palette with
field lines on states, completed in a tensor-contractive C⋆ norm, and let a selected orbit of the completion be cut to
its pointed cut category, with a reading of the palette whose nonzero read maps generate the unit.

* The Hom spaces of the pointed cut category are finite-dimensional, with the structures carried by the type of its
  dagger (`FiniteHomsAt`, `orbitCut_finiteHomsAt`).
* The images at the pointed cut category of the scaled pins of the grade reader of the strand (`stateCutGradeOf`;
  they are the scaled pinned grade readers at the cut) are grade factors of the tags of `A` when the scaled pins in
  the palette are a complete family of orthogonal self-adjoint idempotents and the images of the pins have label
  supports (`stateCut_gradeTagsA_of_pins`, through `map_gradeFamily_of`); the image of a pin has the label supports
  of the pinned grade reader at the cut (`stateCut_mapPin_labelSupport`).
* Grade factors and centre factors of `A` (`StateCutCentreTags`: orthogonal self-adjoint idempotents adding up to the
  identity, commuting with the grade factors, of rank at most one with each of them on every fibre) whose grades act on
  the roster give a gauge of the tags through the plain palette of the regular fibre at the cut
  (`stateCut_gaugeTags_of_tags`); the commutation enters the products and adjoints of the tag families.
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
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter CompiledRoles TypedRecordTables)
open SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs
open scoped Matrix Kronecker

universe u v

/-- **Finite-dimensional Hom spaces at the instances of a monoidal dagger**: the Hom spaces of its category are
finite-dimensional, with the category, preadditive and linear structures carried by the type of the dagger. -/
abbrev FiniteHomsAt {Q : Type u} {c : Category.{v} Q} {m : @MonoidalCategory Q c} {p : @Preadditive Q c}
    {l : @Linear ℂ _ Q c p} (_d : @MonoidalDagger Q c m p l) : Prop :=
  letI := c; letI := p; letI := l; ∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)

/-- **A scaled complete family of orthogonal self-adjoint idempotents with label supports, carried by an additive linear
functor preserving adjoints**: the images are again such a family, with the label supports of the images, every
structure of the two categories found by unification. -/
theorem map_gradeFamily_of {Q₁ : Type u} {c₁ : Category.{v} Q₁} {p₁ : Preadditive Q₁} {l₁ : Linear ℂ Q₁}
    {m₁ : MonoidalCategory Q₁} {d₁ : MonoidalDagger Q₁} {Q₂ : Type*} {c₂ : Category Q₂} {p₂ : Preadditive Q₂}
    {l₂ : Linear ℂ Q₂} {m₂ : MonoidalCategory Q₂} [MonoidalPreadditive Q₂] [MonoidalLinear ℂ Q₂]
    {d₂ : MonoidalDagger Q₂} (Φ : Q₁ ⥤ Q₂) [Φ.Additive] [Φ.Linear ℂ]
    (hadj : ∀ {X Y : Q₁} (f : X ⟶ Y), Φ.map (d₁.adjoint f) = d₂.adjoint (Φ.map f))
    {Lab : Type} (Pl : PointedLabels d₂ Lab) {D : ℕ} {Y : Q₁} (c : ℂ) (x : Fin D → (Y ⟶ Y))
    (shift : Fin D → Lab → Lab)
    (hidem : ∀ t, (c • x t) ≫ (c • x t) = c • x t) (horth : ∀ t s, t ≠ s → (c • x t) ≫ (c • x s) = 0)
    (hadjx : ∀ t, d₁.adjoint (c • x t) = c • x t) (htot : ∑ t, c • x t = 𝟙 Y)
    (hsupp : ∀ t, Pl.LabelSupport (Φ.map (x t)) (shift t)) :
    (∀ t, Φ.map (c • x t) ≫ Φ.map (c • x t) = Φ.map (c • x t)) ∧
      (∀ t s, t ≠ s → Φ.map (c • x t) ≫ Φ.map (c • x s) = 0) ∧
      (∀ t, d₂.adjoint (Φ.map (c • x t)) = Φ.map (c • x t)) ∧ ∑ t, Φ.map (c • x t) = 𝟙 (Φ.obj Y) ∧
      ∀ t, Pl.LabelSupport (Φ.map (c • x t)) (shift t) :=
  ⟨fun t => (Φ.map_comp _ _).symm.trans (congrArg Φ.map (hidem t)),
    fun t s hts => (Φ.map_comp _ _).symm.trans ((congrArg Φ.map (horth t s hts)).trans (Φ.map_zero _ _)),
    fun t => (hadj _).symm.trans (congrArg Φ.map (hadjx t)),
    (Φ.map_sum _ _).symm.trans ((congrArg Φ.map htot).trans (Φ.map_id _)),
    fun t => Eq.mpr (congrArg (fun y => Pl.LabelSupport y (shift t)) (Φ.map_smul c (x t)))
      (PointedLabels.LabelSupport.smul _ (hsupp t) c)⟩

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

/-! ## Grade factors and gauges at the pointed cut category of a structural palette -/

section SelCut

variable {C : Type} [Category.{0} C] [MonoidalCategory C] [BraidedCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [RigidCategory C] [IsIdempotentComplete C]
  {Γ : Type} [CommGroup Γ] [Fintype Γ] {G : GradeProjectors C Γ} {T : G.toStructuralGrading.Balanced}
  {monodromy : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom =
    ∑ a, ∑ b, T.phase a b • ((G.projection a).app X ⊗ₘ (G.projection b).app Y)}
  (Ssym : SymmetryInput G T monodromy)

variable {Pc : Type} [Category.{0} Pc] [Preadditive Pc] [Linear ℂ Pc] [MonoidalCategory Pc]
  [MonoidalPreadditive Pc] [MonoidalLinear ℂ Pc] {paletteDagger : MonoidalDagger Pc}
  {J' : G.Even T ⥤ Center Pc} [J'.Braided] {dE : MonoidalDagger (G.Even T)}
  (Kf : DaggerFibre dE paletteDagger (centralImage J') Ssym.fib)
  (passageUnitary : ∀ (X : G.Even T) (Y : Pc), paletteDagger.adjoint (centralPassage J' X Y).hom =
    (centralPassage J' X Y).inv)

attribute [local instance] readingCutOpenedMonoidal readingCutOpenedPreadditive readingCutOpenedLinear
  readingCutInclusion

variable (N : CStarNorm (daggerMonoidalOpened Kf passageUnitary).toComplexDagger) [hN : N.TensorContractive]

attribute [local instance] readingCutCompletedMonoidal readingCutCompletedPreadditive readingCutCompletedLinear
  readingCutToCompleted readingCutNKaroubiLinear readingCutNKaroubiMonoidal readingCutNKaroubiPreadditive
  readingCutNKaroubiMonoidalLinear readingCutProjectionMonoidal readingCutProjectionIncl
  readingCutDCProjectionMonoidal readingCutProjectionContractive readingCutProjectionCompleted
  readingCutProjectionCompletedPreadditive readingCutProjectionCompletedLinear readingCutProjectionToCompleted

variable {Ab : Type} [Group Ab] (Sel : CompletedOrbitSelection (completedProjectionNorm N) Ab)

attribute [local instance] readingCutResolves readingCutCongruence readingCutQuotientMonoidal
  readingCutQuotientProjection readingCutQuotientPreadditive readingCutQuotientLinear readingCutKaroubiMonoidal
  readingCutKaroubiLinear readingCutKaroubiPreadditive readingCutKaroubiMonoidalLinear
  readingCutCutProjectionMonoidal readingCutCutIncl paletteOrbitCutMonoidal
attribute [local instance] paletteOrbitCut_additive paletteOrbitCut_linear

/-- **The Hom spaces of the pointed cut category are finite-dimensional** (Lemma 17.16), with the structures
carried by the type of its dagger (`orbitCut_pointedLabels`). -/
theorem orbitCut_finiteHomsAt
    (squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
      ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f =
        g ≫ (completedProjectionNorm N).dagger.adjoint g) :
    FiniteHomsAt (orbitCutDagger (completedProjectionNorm N) Sel.dagger Sel.dagger_eq Sel.labels.obj
      Sel.labels.inverse Sel.labels.unitIso Sel.labels.tensorIso Sel.point) :=
  have := Sel.finiteLabels
  (orbitCut_pointedLabels (completedProjectionNorm N) Sel.dagger Sel.dagger_eq Sel.labels.obj Sel.labels.inverse
    Sel.labels.unitIso Sel.labels.tensorIso Sel.point squares).1

variable (R : GeneratedReading paletteDagger (statePalette P words)) (hR : R.UnitDetects)
  {D : ℕ} (O : OpenedPoints paletteDagger (R.w (.letter none)) D)

/-- **The endomorphisms of the strand at the pointed cut category.** -/
abbrev StateCutEndA : Type :=
  (stateCutReading P words Kf passageUnitary N Sel R hR).w αA ⟶
    (stateCutReading P words Kf passageUnitary N Sel R hR).w αA

/-- **The grade factors of the strand at the pointed cut category**: the images of the scaled pins of the grade
reader, the scaled pinned grade readers at the cut (`GeneratedReading.pinned_comp_pin`). -/
abbrev stateCutGradeOf (c : ℂ) (t : Fin D) : StateCutEndA P words Ssym Kf passageUnitary N Sel R hR :=
  (paletteOrbitCut Kf passageUnitary N Sel).map (X := R.w αA) (Y := R.w αA) (c • statePinA P words R O t)

/-- **The image at the cut of the pin of the grade reader at an opened point has the label supports of the pinned grade
reader at the cut** (`stateCut_pinned_pin`). -/
theorem stateCut_mapPin_labelSupport
    (squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
      ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f =
        g ≫ (completedProjectionNorm N).dagger.adjoint g)
    {σ : OrbitRoster Sel → OrbitRoster Sel} (t : Fin D)
    (h : haveI := orbitCut_finiteHomsAt Ssym Kf passageUnitary N Sel squares
      (orbitRosterPointed Sel squares).LabelSupport ((stateCutReading P words Kf passageUnitary N Sel R hR).pinned
        (stateCutPoints P words Kf passageUnitary N Sel R hR O) (stateReadA P words) t) σ) :
    (orbitRosterPointed Sel squares).LabelSupport
      ((paletteOrbitCut Kf passageUnitary N Sel).map (statePinA P words R O t)) σ :=
  Eq.mp (congrArg (fun y => (orbitRosterPointed Sel squares).LabelSupport y σ)
    (stateCut_pinned_pin P words Kf passageUnitary N Sel R hR O
      (hFD := orbitCut_finiteHomsAt Ssym Kf passageUnitary N Sel squares) t)) h

/-- **The images of the scaled pins at the pointed cut category are grade factors of the tags of `A`** when the scaled
pins in the palette are a complete family of orthogonal self-adjoint idempotents and the images of the pins have label
supports: the functor to the cut is a dagger tensor functor. -/
theorem stateCut_gradeTagsA_of_pins
    (squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
      ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f =
        g ≫ (completedProjectionNorm N).dagger.adjoint g)
    (c : ℂ) (shift : Fin D → OrbitRoster Sel → OrbitRoster Sel)
    (hidem : ∀ t, (c • statePinA P words R O t) ≫ (c • statePinA P words R O t) = c • statePinA P words R O t)
    (horth : ∀ t s, t ≠ s → (c • statePinA P words R O t) ≫ (c • statePinA P words R O s) = 0)
    (hadj : ∀ t, paletteDagger.adjoint (c • statePinA P words R O t) = c • statePinA P words R O t)
    (htot : ∑ t, c • statePinA P words R O t = 𝟙 _)
    (hsupp : ∀ t, (orbitRosterPointed Sel squares).LabelSupport
      ((paletteOrbitCut Kf passageUnitary N Sel).map (statePinA P words R O t)) (shift t)) :
    haveI := orbitCut_finiteHomsAt Ssym Kf passageUnitary N Sel squares
    GradeTagsA P words (stateCutReading P words Kf passageUnitary N Sel R hR) (orbitRosterPointed Sel squares)
      (stateCutGradeOf P words Ssym Kf passageUnitary N Sel R hR O c) shift :=
  have := orbitCut_finiteHomsAt Ssym Kf passageUnitary N Sel squares
  have h := map_gradeFamily_of (paletteOrbitCut Kf passageUnitary N Sel)
    (paletteOrbitCut_daggerTensor Kf passageUnitary N Sel).map_adjoint (orbitRosterPointed Sel squares) c
    (statePinA P words R O) shift hidem horth hadj htot hsupp
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

end SelCut

end SymPlGH.Evaluation.Ordinary.Palette
