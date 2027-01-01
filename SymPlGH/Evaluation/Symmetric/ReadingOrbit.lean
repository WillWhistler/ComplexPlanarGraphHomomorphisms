module

public import SymPlGH.Evaluation.Symmetric.ReadingSteps
public import SymPlGH.Evaluation.Symmetric.OrbitPointedLabels
public import SymPlGH.Literature.CompactOpeningSelectedOrbit

/-!
# A reading in the pointed cut category of a selected orbit

See Lemma 17.16. For a selected orbit `S` of a completed palette,
a reading in the completed palette whose nonzero maps generate the unit is a reading in the orbit
quotient (`GeneratedReading.toOrbit`) and in the pointed cut category, its projection completion
(`GeneratedReading.toOrbitCutOfCompleted`). The unit of the pointed cut category is nonzero
(`orbitCut_unit_ne_zero`): the unit read of the orbit quotient reads the identity as the constant
function `1` (`CompletedOrbitSelection.unitRead_scalar`). So the quotient kills no read map: a read map
generating the unit is sent to a generator of the unit of a category with a nonzero unit.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger

universe u v u' v' w

/-- **A reading for one monoidal dagger is a reading for any monoidal dagger with the same adjoint.** -/
def GeneratedReading.ofDagger {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
    [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d d' : MonoidalDagger Q} {L : Type} {A : Alphabet L}
    (R : GeneratedReading d A) (h : d.toComplexDagger = d'.toComplexDagger) : GeneratedReading d' A :=
  { R with
    e_unitary := fun X Y => by
      rw [← show d.adjoint (R.e X Y).hom = d'.adjoint (R.e X Y).hom by rw [h]]
      exact R.e_unitary X Y
    e₀_unitary := by
      rw [← show d.adjoint R.e₀.hom = d'.adjoint R.e₀.hom by rw [h]]
      exact R.e₀_unitary
    G_adjoint := fun f => by
      rw [← show d.adjoint (R.G f) = d'.adjoint (R.G f) by rw [h]]
      exact R.G_adjoint f }

/-- The reading along a dagger functor detects the unit. -/
theorem GeneratedReading.ofDagger_unitDetects {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q]
    [MonoidalCategory Q] [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d d' : MonoidalDagger Q} {L : Type}
    {A : Alphabet L} (R : GeneratedReading d A) (h : d.toComplexDagger = d'.toComplexDagger)
    (hR : R.UnitDetects) : (R.ofDagger h).UnitDetects := hR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {d : ComplexDagger C} {N : CStarNorm d} [T : N.TensorContractive]
  {Ab : Type w} [Group Ab] (S : CompletedOrbitSelection N Ab)
variable {L : Type} {A : Alphabet L}

/-- The monoidal structure on `N.Completed`. -/
local instance readingOrbitCompletedMonoidal : MonoidalCategory N.Completed := N.monoidalCompleted T
/-- The tensor product on `N.Completed` is additive in each variable. -/
local instance readingOrbitCompletedPreadditive : MonoidalPreadditive N.Completed := N.monoidal_completed_preadditive
/-- The tensor product on `N.Completed` is `ℂ`-linear in each variable. -/
local instance readingOrbitCompletedLinear : MonoidalLinear ℂ N.Completed := N.monoidal_completed_linear
/-- The identity of every object of the completion of `N` splits as a finite sum through the labels
    `S.labels.obj`. -/
local instance readingOrbitResolves : HasFiniteLabelResolutions N S.labels.obj := S.resolves

local notation "J" => completedOrbitIdeal N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "O" => CategoryTheory.Quotient (closedOrbitRel (J))
local notation "q" => CategoryTheory.Quotient.functor (closedOrbitRel (J))
local notation "Dq" => completedOrbitMonoidalDagger N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point

/-- `closedOrbitRel (J)` is a congruence on morphisms. -/
local instance readingOrbitCongruence : Congruence (closedOrbitRel (J)) :=
  completedOrbitCongruence N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The monoidal structure on `O`. -/
local instance readingOrbitMonoidal : MonoidalCategory (O) :=
  completedOrbitMonoidal N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The tensor product on `O` is additive in each variable. -/
local instance readingOrbitPreadditive : MonoidalPreadditive (O) :=
  completed_orbit_monoidal_preadditive N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The tensor product on `O` is `ℂ`-linear in each variable. -/
local instance readingOrbitLinear : MonoidalLinear ℂ (O) :=
  completed_orbit_monoidal_linear N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- `q` is a monoidal functor. -/
local instance readingOrbitProjection : (q).Monoidal :=
  completedOrbitProjectionMonoidal N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point

/-- The monoidal structure on `Karoubi (O)`. -/
local instance readingOrbitKaroubiMonoidal : MonoidalCategory (Karoubi (O)) := IdempotentCompletion.monoidal
/-- `Karoubi (O)` is a `ℂ`-linear category. -/
local instance readingOrbitKaroubiLinear : Linear ℂ (Karoubi (O)) := karoubiLinear ℂ
/-- The tensor product on `Karoubi (O)` is additive in each variable. -/
local instance readingOrbitKaroubiPreadditive : MonoidalPreadditive (Karoubi (O)) := karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi (O)` is `ℂ`-linear in each variable. -/
local instance readingOrbitKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi (O)) := karoubi_monoidal_linear
/-- The property `projectionProperty (Dq).toComplexDagger` contains the unit and is closed under
    the tensor product. -/
local instance readingOrbitProjectionMonoidal : (projectionProperty (Dq).toComplexDagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (Dq)

/-- The orbit projection commutes with adjoints. -/
theorem orbitProjection_map_adjoint {X Y : N.Completed} (f : X ⟶ Y) :
    (q).map (S.dagger.adjoint f) = (Dq).adjoint ((q).map f) := rfl

/-- The tensor comparisons of the orbit projection are unitary. -/
theorem orbitProjection_μIso_unitary (X Y : N.Completed) :
    (Dq).adjoint (Functor.Monoidal.μIso (q) X Y).hom = (Functor.Monoidal.μIso (q) X Y).inv :=
  (Dq).adjoint_id _

/-- The unit comparison of the orbit projection is unitary. -/
theorem orbitProjection_εIso_unitary :
    (Dq).adjoint (Functor.Monoidal.εIso (q)).hom = (Functor.Monoidal.εIso (q)).inv :=
  (Dq).adjoint_id _

/-- **The orbit projection is a dagger tensor functor.** -/
theorem orbitProjection_daggerTensor : DaggerTensorFunctor S.dagger (Dq) (q) :=
  ⟨orbitProjection_map_adjoint S, orbitProjection_μIso_unitary S, orbitProjection_εIso_unitary S⟩

/-- **The unit of the orbit quotient is nonzero.** -/
theorem orbitQuotient_unit_ne_zero : 𝟙 (𝟙_ (O)) ≠ 0 := by
  let := S.finiteLabels
  let := completedUnitAction N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
    S.labels.tensorIso
  intro h
  have one := S.unitRead_scalar 1 ⟨S.point, MulAction.mem_orbit_self S.point⟩
  rw [one_smul] at one
  have e : (q).map (N.toCompleted.map (𝟙 (𝟙_ C))) = 0 := by
    erw [CategoryTheory.Functor.map_id]
    exact h
  erw [e, map_zero] at one
  exact zero_ne_one one

/-- **The unit of the pointed cut category is nonzero.** -/
theorem orbitCut_unit_ne_zero :
    𝟙 (𝟙_ (OrbitCut N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso S.labels.tensorIso
      S.point)) ≠ 0 := by
  intro h
  exact orbitQuotient_unit_ne_zero S (congrArg (fun g => DaggerKaroubi.underlying _ g) h)

/-- **A reading in the completed palette, read in the orbit quotient.** -/
def GeneratedReading.toOrbit (R : GeneratedReading S.dagger A) (hR : R.UnitDetects) :
    GeneratedReading (Dq) A := by
  refine R.comp (q) ?_ ?_ ?_ ?_
  · intro X Y f
    exact orbitProjection_map_adjoint S f
  · exact orbitProjection_μIso_unitary S
  · exact orbitProjection_εIso_unitary S
  · intro X Y f h
    exact GeneratedReading.faithful_of_unitDetects hR (q) (orbitQuotient_unit_ne_zero S) f h

/-- The reading in the pointed cut category of a unit-detecting reading is unit-detecting. -/
theorem GeneratedReading.toOrbit_unitDetects (R : GeneratedReading S.dagger A) (hR : R.UnitDetects) :
    (R.toOrbit S hR).UnitDetects := fun f hf => GeneratedReading.unitInIdeal_map hR (q) f hf

/-- **A reading in the completed palette, read in the pointed cut category of the selected orbit**
(Lemma 17.16). -/
def GeneratedReading.toOrbitCutOfCompleted (R : GeneratedReading S.dagger A) (hR : R.UnitDetects) :
    GeneratedReading (orbitCutDagger N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
      S.labels.tensorIso S.point) A :=
  (R.toOrbit S hR).toProjections (R.toOrbit_unitDetects S hR) (orbitCut_unit_ne_zero S)

/-- The reading in the orbit cut detects the unit. -/
theorem GeneratedReading.toOrbitCutOfCompleted_unitDetects (R : GeneratedReading S.dagger A)
    (hR : R.UnitDetects) : (R.toOrbitCutOfCompleted S hR).UnitDetects :=
  GeneratedReading.toProjections_unitDetects (R.toOrbit S hR) (R.toOrbit_unitDetects S hR)
    (orbitCut_unit_ne_zero S)

end SymPlGH.Evaluation.Symmetric
