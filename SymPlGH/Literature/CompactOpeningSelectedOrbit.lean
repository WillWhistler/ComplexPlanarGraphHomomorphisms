module

public import SymPlGH.Literature.CompactOpeningCompletedCornerLabels
public import SymPlGH.Literature.CompactOpeningPointCutAssociatorScalar

/-!
# Selected orbit of a completed pointed palette

The label resolutions, completed dagger and chosen unit character are
the data of a single orbit. General finite-orbit results then give its
pointed groupoid and preserve the scalar at each point.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CompactOpening

open CategoryTheory CategoryTheory.Idempotents MonoidalCategory ComplexDagger

universe u v w

section Selection

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {d : ComplexDagger C} (N : CStarNorm d) [T : N.TensorContractive]

/-- The monoidal structure on `N.Completed`. -/
local instance selectedCompletedMonoidal : MonoidalCategory N.Completed := N.monoidalCompleted T
/-- The tensor product on `N.Completed` is additive in each variable. -/
local instance selectedCompletedPreadditive : MonoidalPreadditive N.Completed := N.monoidal_completed_preadditive
/-- The tensor product on `N.Completed` is `ℂ`-linear in each variable. -/
local instance selectedCompletedLinear : MonoidalLinear ℂ N.Completed := N.monoidal_completed_linear

/-- A selected unit character and the actual finite label presentation of the completed palette. -/
structure CompletedOrbitSelection (A : Type w) [Group A] where
  finiteLabels : Finite A
  dagger : MonoidalDagger N.Completed
  dagger_eq : dagger.toComplexDagger = N.dagger
  labels : PointCutLabels N.Completed A
  resolves : HasFiniteLabelResolutions N labels.obj
  point : completedUnitSpectrum N

namespace CompletedOrbitSelection

variable {N} {A : Type w} [Group A] (S : CompletedOrbitSelection N A)

/-- The identity of every object of the completion of `N` splits as a finite sum through the labels
    `S.labels.obj`. -/
local instance selectedResolves : HasFiniteLabelResolutions N S.labels.obj := S.resolves

local notation "J" => completedOrbitIdeal N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "act" => completedUnitAction N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso
local notation "chart" => completedOrbitUnitPointChart N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "L" => completedOrbitCutLabels N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point

/-- The groupoid of the actual supported simple cut classes. -/
abbrev CutGroupoid :=
  letI := S.finiteLabels
  CompletedOrbitCutGroupoid N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point

/-- The selected roster is finite. -/
theorem finite_roster :
    letI := S.finiteLabels
    letI := completedOrbitCongruence N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
      S.labels.unitIso S.labels.tensorIso S.point
    letI := completedOrbitMonoidal N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
      S.labels.unitIso S.labels.tensorIso S.point
    letI := completed_orbit_monoidal_preadditive N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
      S.labels.unitIso S.labels.tensorIso S.point
    letI := completed_orbit_monoidal_linear N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
      S.labels.unitIso S.labels.tensorIso S.point
    letI := (act)
    Finite ((L).ArrowRoster (chart)) := by
  let := S.finiteLabels
  exact completedOrbitCutRoster_finite N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point

/-- Projection to the selected orbit keeps the exact scalar at each of its points. -/
theorem unitRead_scalar (z : ℂ) :
    letI := S.finiteLabels
    letI := (act)
    letI := completedOrbitCongruence N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
      S.labels.unitIso S.labels.tensorIso S.point
    ∀ x : MulAction.orbit A S.point,
      completedOrbitUnitRead N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
        S.labels.unitIso S.labels.tensorIso S.point
        ((CategoryTheory.Quotient.functor (closedOrbitRel (J))).map (N.toCompleted.map (z • 𝟙 (𝟙_ C)))) x = z := by
  let := S.finiteLabels
  exact completedOrbitUnitRead_scalar N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point z

section ChosenComparisons

local notation "O" => CategoryTheory.Quotient (closedOrbitRel (J))
local notation "Dq" => completedOrbitMonoidalDagger N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point

/-- `closedOrbitRel (J)` is a congruence on morphisms. -/
local instance selectedQuotientCongruence : Congruence (closedOrbitRel (J)) :=
  completedOrbitCongruence N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point

/-- The monoidal structure on `O`. -/
local instance selectedQuotientMonoidal : MonoidalCategory (O) :=
  completedOrbitMonoidal N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point

/-- The tensor product on `O` is additive in each variable. -/
local instance selectedQuotientPreadditive : MonoidalPreadditive (O) :=
  completed_orbit_monoidal_preadditive N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point

/-- The tensor product on `O` is `ℂ`-linear in each variable. -/
local instance selectedQuotientLinear : MonoidalLinear ℂ (O) :=
  completed_orbit_monoidal_linear N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point

/-- Every object cut in the selected orbit has a finite resolution
through the chosen representatives. -/
theorem roster_resolution (W : Karoubi (O)) :
    letI := S.finiteLabels
    letI := (act)
    FiniteResolution ((L).rosterObj (chart)) W := by
  let := S.finiteLabels
  exact completedOrbitCutRoster_resolution N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point W

/-- One simultaneous choice of unitary product isomorphisms for the
actual representatives. These are the comparisons used to read the
unitary associator on the groupoid. -/
def unitaryProducts
    (squares : ∀ {W X : N.Completed} (f : W ⟶ X),
      ∃ g : W ⟶ W, f ≫ N.dagger.adjoint f = g ≫ N.dagger.adjoint g) :
    letI := S.finiteLabels
    letI := (act)
    (L).UnitaryProducts (chart) (Dq) := by
  letI := S.finiteLabels
  letI := (act)
  intro a b c f g
  have exist := completedOrbitCutGroupoid_unitaryProduct N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point squares f g
  exact ⟨exist.choose, exist.choose_spec⟩

end ChosenComparisons

end CompletedOrbitSelection
end Selection

section Projection

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] (D : MonoidalDagger C)
  (N : CStarNorm D.toComplexDagger) [T : N.TensorContractive]
  {A : Type w} [Group A]

/-- The monoidal structure on `N.Completed`. -/
local instance orbitProjectionCompletedMonoidal : MonoidalCategory N.Completed := N.monoidalCompleted T
/-- The tensor product on `N.Completed` is additive in each variable. -/
local instance orbitProjectionCompletedPreadditive : MonoidalPreadditive N.Completed := N.monoidal_completed_preadditive
/-- The tensor product on `N.Completed` is `ℂ`-linear in each variable. -/
local instance orbitProjectionCompletedLinear : MonoidalLinear ℂ N.Completed := N.monoidal_completed_linear
/-- The monoidal structure on `Karoubi N.Completed`. -/
local instance orbitProjectionKaroubiMonoidal : MonoidalCategory (Karoubi N.Completed) := IdempotentCompletion.monoidal
/-- `Karoubi N.Completed` is a `ℂ`-linear category. -/
local instance orbitProjectionKaroubiLinear : Linear ℂ (Karoubi N.Completed) := karoubiLinear ℂ
/-- The tensor product on `Karoubi N.Completed` is additive in each variable. -/
local instance orbitProjectionKaroubiPreadditive : MonoidalPreadditive (Karoubi N.Completed) :=
  karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi N.Completed` is `ℂ`-linear in each variable. -/
local instance orbitProjectionKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi N.Completed) :=
  karoubi_monoidal_linear
/-- The property `projectionProperty N.dagger` contains the unit and is closed under the tensor
    product. -/
local instance orbitProjectionMonoidal : (projectionProperty N.dagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (CStarNorm.monoidalDaggerCompleted D N T)

local notation "M" => completedProjectionNorm N
/-- The tensor product on `M` does not increase norms. -/
local instance orbitProjectionContractive : (M).TensorContractive := completedProjectionNorm_tensorContractive D N
/-- The monoidal structure on `(M).Completed`. -/
local instance orbitProjectionCompletedTensor : MonoidalCategory (M).Completed :=
  (M).monoidalCompleted (orbitProjectionContractive D N)

/-- Select an orbit of the projection palette with the supplied finite structural labels. -/
def selectCompletedProjectionOrbit (L : PointCutLabels (M).Completed A) (finite : Finite A)
    (resolves : HasFiniteLabelResolutions (M) L.obj) (live : 𝟙 (𝟙_ C) ≠ 0) :
    CompletedOrbitSelection (M) A where
  finiteLabels := finite
  dagger := completedProjectionDagger D N
  dagger_eq := completedProjectionDagger_toComplexDagger D N
  labels := L
  resolves := resolves
  point := Classical.choice (completedProjectionSpectrum_nonempty D N live)

end Projection
end SymPlGH.CompactOpening
