module

public import SymPlGH.Evaluation.Symmetric.OrbitCutFibre
public import SymPlGH.Evaluation.Symmetric.LabelDuals

/-!
# The roster labels of a selected orbit have duals on both sides

Lemma 17.16 (the labels of the pointed cut category are the arrows of the finite
cut groupoid; the unit is the sum of the cuts of the identities at the points), Lemma 17.19.

A roster label is the cut of an arrow `f : x ⟶ y` of the cut groupoid. The cut of the inverse arrow is a dual on both
sides (`orbitRosterPointed_hasDual`): the two products of the cuts are the cuts of the unit at the points `x` and `y`
(`PointCutLabels.representativeInverseIso`), and the cut of the unit at a point is a retract of the unit, by the cut
itself in both directions, whose idempotent on the unit is the point projection, reading `1` at the point
(`orbitCutUnitIncl`, `orbitCutUnitProj`, `orbitCutUnitIncl_proj`, `orbitCutRead_unitProj_incl`); it acts on the cut
of `f` from the left by its value at `x` (`rosterCut_leftUnit`), that is as the identity.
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
local instance orbitDualsCompletedMonoidal : MonoidalCategory N.Completed := N.monoidalCompleted T
/-- The tensor product on `N.Completed` is additive in each variable. -/
local instance orbitDualsCompletedPreadditive : MonoidalPreadditive N.Completed := N.monoidal_completed_preadditive
/-- The tensor product on `N.Completed` is `ℂ`-linear in each variable. -/
local instance orbitDualsCompletedLinear : MonoidalLinear ℂ N.Completed := N.monoidal_completed_linear
/-- The identity of every object of the completion of `N` splits as a finite sum through the labels
    `S.labels.obj`. -/
local instance orbitDualsResolves : HasFiniteLabelResolutions N S.labels.obj := S.resolves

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
local instance orbitDualsCongruence : Congruence (closedOrbitRel (J)) :=
  completedOrbitCongruence N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The monoidal structure on `O`. -/
local instance orbitDualsMonoidal : MonoidalCategory (O) :=
  completedOrbitMonoidal N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The tensor product on `O` is additive in each variable. -/
local instance orbitDualsPreadditive : MonoidalPreadditive (O) :=
  completed_orbit_monoidal_preadditive N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The tensor product on `O` is `ℂ`-linear in each variable. -/
local instance orbitDualsLinear : MonoidalLinear ℂ (O) :=
  completed_orbit_monoidal_linear N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The monoidal structure on `Karoubi (O)`. -/
local instance orbitDualsKaroubiMonoidal : MonoidalCategory (Karoubi (O)) := IdempotentCompletion.monoidal
/-- `Karoubi (O)` is a `ℂ`-linear category. -/
local instance orbitDualsKaroubiLinear : Linear ℂ (Karoubi (O)) := karoubiLinear ℂ
/-- The tensor product on `Karoubi (O)` is additive in each variable. -/
local instance orbitDualsKaroubiPreadditive : MonoidalPreadditive (Karoubi (O)) := karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi (O)` is `ℂ`-linear in each variable. -/
local instance orbitDualsKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi (O)) := karoubi_monoidal_linear
/-- The property `projectionProperty (Dq).toComplexDagger` contains the unit and is closed under
    the tensor product. -/
local instance orbitDualsProjectionMonoidal : (projectionProperty (Dq).toComplexDagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (Dq)

/-- **The cut of the unit at a point**, an object of the pointed cut category. -/
def orbitCutUnitAt (z : letI := S.finiteLabels
    letI := (act)
    MulAction.orbit Ab S.point) : OC :=
  letI := S.finiteLabels
  letI := (act)
  ⟨(chart).cutObject (𝟙_ O) z, (chart).cut_adjoint (Dq)
    (completedOrbitUnitPointChart_star N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
      S.labels.tensorIso S.point) _ _⟩

/-- **The inclusion of the cut of the unit at a point into the unit**: the cut itself. -/
def orbitCutUnitIncl (z : letI := S.finiteLabels
    letI := (act)
    MulAction.orbit Ab S.point) : orbitCutUnitAt S z ⟶ 𝟙_ (OC) :=
  letI := S.finiteLabels
  letI := (act)
  ObjectProperty.homMk (Karoubi.decompId_i ((chart).cutObject (𝟙_ O) z))

/-- **The projection of the unit onto its cut at a point**: the cut itself. -/
def orbitCutUnitProj (z : letI := S.finiteLabels
    letI := (act)
    MulAction.orbit Ab S.point) : 𝟙_ (OC) ⟶ orbitCutUnitAt S z :=
  letI := S.finiteLabels
  letI := (act)
  ObjectProperty.homMk (Karoubi.decompId_p ((chart).cutObject (𝟙_ O) z))

/-- **The cut of the unit at a point is a retract of the unit.** -/
theorem orbitCutUnitIncl_proj (z : letI := S.finiteLabels
    letI := (act)
    MulAction.orbit Ab S.point) :
    orbitCutUnitIncl S z ≫ orbitCutUnitProj S z = 𝟙 _ := by
  let := S.finiteLabels
  let := (act)
  apply DaggerKaroubi.underlying_injective
  change (chart).cut (𝟙_ O) z ≫ (chart).cut (𝟙_ O) z = (chart).cut (𝟙_ O) z
  exact UnitPointChart.cut_idempotent _ _ _

/-- **The idempotent of the cut of the unit at a point reads `1` at the point.** -/
theorem orbitCutRead_unitProj_incl (z : letI := S.finiteLabels
    letI := (act)
    MulAction.orbit Ab S.point) :
    orbitCutRead S (orbitCutUnitProj S z ≫ orbitCutUnitIncl S z) z = 1 := by
  let := S.finiteLabels
  let := (act)
  change (chart).read ((chart).cut (𝟙_ O) z ≫ (chart).cut (𝟙_ O) z) z = 1
  first | rw [UnitPointChart.cut_idempotent, UnitPointChart.cut, rightUnitEnd_unit, UnitPointChart.read_point] | (rw [UnitPointChart.cut_idempotent, UnitPointChart.cut]; dsimp only; rw [rightUnitEnd_unit, UnitPointChart.read_point])
  simp

local notation "P₀" => orbitPositiveLabels N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point

/-- **The idempotent of the cut of the unit at the left point of a roster cut acts on it as the identity.** -/
theorem orbitCutUnit_leftUnit
    (squares : ∀ {W X : N.Completed} (f : W ⟶ X),
      ∃ g : W ⟶ W, f ≫ N.dagger.adjoint f = g ≫ N.dagger.adjoint g)
    (r : letI := S.finiteLabels
      letI := (act)
      (Lq).ArrowRoster (chart)) :
    letI := S.finiteLabels
    letI := (act)
    (λ_ ((P₀ squares).obj r)).inv ≫
      ((orbitCutUnitProj S r.1.as.val ≫ orbitCutUnitIncl S r.1.as.val) ▷ (P₀ squares).obj r) ≫
      (λ_ ((P₀ squares).obj r)).hom = 𝟙 _ := by
  let := S.finiteLabels
  let := (act)
  have h := rosterCut_leftUnit S squares r (orbitCutUnitProj S r.1.as.val ≫ orbitCutUnitIncl S r.1.as.val)
  rw [orbitCutRead_unitProj_incl, one_smul] at h
  exact h

/-- **Every roster label of a selected orbit has a dual on both sides**: the cut of the inverse arrow. -/
theorem orbitRosterPointed_hasDual
    (squares : ∀ {W X : N.Completed} (f : W ⟶ X),
      ∃ g : W ⟶ W, f ≫ N.dagger.adjoint f = g ≫ N.dagger.adjoint g)
    (r : OrbitRoster S) : (orbitRosterPointed S squares).HasDual r := by
  let := S.finiteLabels
  let := (act)
  obtain ⟨x, y, f⟩ := r
  let φ : (orbitRosterPointed S squares).obj ⟨x, y, f⟩ ⊗
      orbitRosterObj N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso S.labels.tensorIso
        S.point ⟨y, x, Groupoid.inv f⟩ ≅ orbitCutUnitAt S x.as.val :=
    ObjectProperty.isoMk _ ((Lq).representativeInverseIso (chart) f).1
  let ψ : orbitRosterObj N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso S.labels.tensorIso
        S.point ⟨y, x, Groupoid.inv f⟩ ⊗ (orbitRosterPointed S squares).obj ⟨x, y, f⟩ ≅
      orbitCutUnitAt S y.as.val :=
    ObjectProperty.isoMk _ ((Lq).representativeInverseIso (chart) f).2
  refine ⟨_, orbitCutUnitProj S x.as.val ≫ φ.inv, φ.hom ≫ orbitCutUnitIncl S x.as.val,
    orbitCutUnitProj S y.as.val ≫ ψ.inv, ψ.hom ≫ orbitCutUnitIncl S y.as.val, ?_, ?_⟩
  · rw [Category.assoc, Iso.inv_hom_id_assoc]
    exact whiskerRight_eq_id_of_leftUnit (orbitCutUnit_leftUnit S squares ⟨x, y, f⟩)
  · rw [Category.assoc, reassoc_of% (orbitCutUnitIncl_proj S y.as.val), Iso.hom_inv_id]

end SymPlGH.Evaluation.Symmetric
