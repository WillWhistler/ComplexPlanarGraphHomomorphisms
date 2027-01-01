module

public import SymPlGH.Evaluation.Symmetric.CompletedOrbitInstances
public import SymPlGH.Evaluation.Symmetric.OrbitCutPoints

/-!
# The regular weak fibre of the pointed cut category on the roster

See Lemma 17.16. The roster cuts of the finite cut
groupoid of a selected orbit are pointed labels of the pointed cut category
(`orbitPositiveLabels`, `PositiveLabels.pointed`), and its Hom spaces are finite dimensional
(`orbitCut_pointedLabels`). A reading of generated maps in the pointed cut category therefore has the
regular weak fibre `F(W)_(a,b) = Hom(a, W ⊗ b)` over the roster (`OrbitRoster`, with its cuts as pointed labels
`orbitRosterPointed`; `orbitCutRegularFibre`): a faithful dagger tensor functor to finite-dimensional Hilbert
bimodules over `ℂ^roster`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger

universe u

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {d : ComplexDagger C} {N : CStarNorm d} [T : N.TensorContractive]
  {Ab : Type} [Group Ab] (S : CompletedOrbitSelection N Ab)

/-- The monoidal structure on `N.Completed`. -/
local instance orbitFibreCompletedMonoidal : MonoidalCategory N.Completed := N.monoidalCompleted T
/-- The tensor product on `N.Completed` is additive in each variable. -/
local instance orbitFibreCompletedPreadditive : MonoidalPreadditive N.Completed := N.monoidal_completed_preadditive
/-- The tensor product on `N.Completed` is `ℂ`-linear in each variable. -/
local instance orbitFibreCompletedLinear : MonoidalLinear ℂ N.Completed := N.monoidal_completed_linear
/-- The identity of every object of the completion of `N` splits as a finite sum through the labels
    `S.labels.obj`. -/
local instance orbitFibreResolves : HasFiniteLabelResolutions N S.labels.obj := S.resolves

local notation "J" => completedOrbitIdeal N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "O" => CategoryTheory.Quotient (closedOrbitRel (J))
local notation "Dq" => completedOrbitMonoidalDagger N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "act" => completedUnitAction N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso
local notation "chart" => completedOrbitUnitPointChart N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "Lq" => completedOrbitCutLabels N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "OC" => OrbitCut N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point

/-- `closedOrbitRel (J)` is a congruence on morphisms. -/
local instance orbitFibreCongruence : Congruence (closedOrbitRel (J)) :=
  completedOrbitCongruence N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The monoidal structure on `O`. -/
local instance orbitFibreMonoidal : MonoidalCategory (O) :=
  completedOrbitMonoidal N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The tensor product on `O` is additive in each variable. -/
local instance orbitFibrePreadditive : MonoidalPreadditive (O) :=
  completed_orbit_monoidal_preadditive N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The tensor product on `O` is `ℂ`-linear in each variable. -/
local instance orbitFibreLinear : MonoidalLinear ℂ (O) :=
  completed_orbit_monoidal_linear N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The monoidal structure on `Karoubi (O)`. -/
local instance orbitFibreKaroubiMonoidal' : MonoidalCategory (Karoubi (O)) := IdempotentCompletion.monoidal
/-- `Karoubi (O)` is a `ℂ`-linear category. -/
local instance orbitFibreKaroubiLinear : Linear ℂ (Karoubi (O)) := karoubiLinear ℂ
/-- The tensor product on `Karoubi (O)` is additive in each variable. -/
local instance orbitFibreKaroubiPreadditive : MonoidalPreadditive (Karoubi (O)) := karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi (O)` is `ℂ`-linear in each variable. -/
local instance orbitFibreKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi (O)) := karoubi_monoidal_linear
/-- The property `projectionProperty (Dq).toComplexDagger` contains the unit and is closed under
    the tensor product. -/
local instance orbitFibreProjectionMonoidal : (projectionProperty (Dq).toComplexDagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (Dq)

variable {L : Type} {A : Alphabet L}

/-- The roster of the selected orbit is finite. -/
abbrev orbitRosterFintype :
    letI := S.finiteLabels
    letI := (act)
    Fintype ((Lq).ArrowRoster (chart)) :=
  letI := S.finiteLabels
  letI := (act)
  have := S.finite_roster
  Fintype.ofFinite _

/-- **The roster of the selected orbit** (Lemma 17.16): the arrows of the finite cut groupoid, as the type of
labels of the regular fibre. It does not unfold during instance search, so its instances are the two below. -/
def OrbitRoster : Type :=
  letI := S.finiteLabels
  letI := (act)
  (Lq).ArrowRoster (chart)

/-- The roster is finite. -/
instance orbitRoster_fintype : Fintype (OrbitRoster S) := orbitRosterFintype S

/-- Equality of roster arrows is decided classically. -/
instance orbitRoster_decEq : DecidableEq (OrbitRoster S) := Classical.decEq _

/-- **The roster cuts as pointed labels of the pointed cut category**, over the roster Lemma 17.16. -/
def orbitRosterPointed
    (squares : ∀ {W X : N.Completed} (f : W ⟶ X),
      ∃ g : W ⟶ W, f ≫ N.dagger.adjoint f = g ≫ N.dagger.adjoint g) :
    PointedLabels (orbitCutDagger N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
      S.labels.unitIso S.labels.tensorIso S.point) (OrbitRoster S) :=
  letI := S.finiteLabels
  letI := (act)
  letI : Fintype ((Lq).ArrowRoster (chart)) := orbitRoster_fintype S
  letI : DecidableEq ((Lq).ArrowRoster (chart)) := orbitRoster_decEq S
  (orbitPositiveLabels N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
    S.labels.tensorIso S.point squares).pointed

/-- **The regular weak fibre of a reading in the pointed cut category, over the roster** (Lemma 17.16). -/
def orbitCutRegularFibre
    (squares : ∀ {W X : N.Completed} (f : W ⟶ X),
      ∃ g : W ⟶ W, f ≫ N.dagger.adjoint f = g ≫ N.dagger.adjoint g)
    (R : GeneratedReading (orbitCutDagger N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
      S.labels.unitIso S.labels.tensorIso S.point) A) :
    Ordinary.RegularFibre A (OrbitRoster S) :=
  letI := S.finiteLabels
  haveI : ∀ X Y : OC, FiniteDimensional ℂ (X ⟶ Y) :=
    (orbitCut_pointedLabels N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
      S.labels.tensorIso S.point squares).1
  R.regularFibre (orbitRosterPointed S squares)

end SymPlGH.Evaluation.Symmetric
