module

public import SymPlGH.Evaluation.Symmetric.CutFermionBraided
public import SymPlGH.Evaluation.Symmetric.FermionPoints
public import SymPlGH.Decision.Spaces.Pair.Corner

/-!
# The corner of the selected unit point of the pointed cut category

See Section 17 and Lemma 17.16. The unit algebra of the orbit quotient of a
selected orbit has function coordinates on the orbit; the coordinate idempotent of the selected point
(`orbitCutPoint`) is a self-adjoint idempotent of the unit (`orbitCutPoint_unitProj`) that is minimal: it cuts every
scalar to a multiple of itself (`orbitCutPoint_corner`). Its corner (`OrbitCutCorner`), the self-adjoint ranges
absorbed by it on both sides, is a monoidal dagger category whose unit is scalar-simple
(`orbitCutCorner_unit_scalarSimple`). A scalar acts in the same way on both sides of an object with a half-braiding
(`halfBraiding_scalar_comm`); in particular the point idempotent, read in the pointed cut category
(`orbitCutPointCut`), commutes with every braided fermion of the cut (`CutFermion.point_comm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Pair

universe u

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {d : ComplexDagger C} {N : CStarNorm d} [T : N.TensorContractive]
  {Ab : Type} [Group Ab] (S : CompletedOrbitSelection N Ab)

attribute [local instance] orbitFibreCompletedMonoidal orbitFibreCompletedPreadditive orbitFibreCompletedLinear
  orbitFibreResolves orbitFibreCongruence orbitFibreMonoidal orbitFibrePreadditive orbitFibreLinear
  orbitFibreKaroubiMonoidal' orbitFibreKaroubiLinear orbitFibreKaroubiPreadditive orbitFibreKaroubiMonoidalLinear
  orbitFibreProjectionMonoidal
attribute [local instance] Corner.monoidal

local notation "J" => completedOrbitIdeal N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "O" => CategoryTheory.Quotient (closedOrbitRel (J))
local notation "Dq" => completedOrbitMonoidalDagger N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point

/-- **The coordinate idempotent of the selected point** in the unit algebra of the orbit quotient. -/
def orbitCutPoint : 𝟙_ (O) ⟶ 𝟙_ (O) :=
  letI := S.finiteLabels
  letI := completedUnitAction N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
    S.labels.tensorIso
  (completedOrbitUnitPointChart N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
    S.labels.tensorIso S.point).point ⟨S.point, MulAction.mem_orbit_self S.point⟩

/-- The coordinate idempotent of the selected point is a self-adjoint idempotent of the unit. -/
theorem orbitCutPoint_unitProj : UnitProj (Dq) (orbitCutPoint S) := by
  let := S.finiteLabels
  let := completedUnitAction N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
    S.labels.tensorIso
  exact ⟨UnitPointChart.point_idempotent _ _,
    UnitPointChart.point_adjoint _ (Dq) (completedOrbitUnitPointChart_star N S.dagger S.dagger_eq S.labels.obj
      S.labels.inverse S.labels.unitIso S.labels.tensorIso S.point) _⟩

/-- The coordinate idempotent of the selected point is nonzero. -/
theorem orbitCutPoint_ne_zero : orbitCutPoint S ≠ 0 := by
  let := S.finiteLabels
  let := completedUnitAction N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
    S.labels.tensorIso
  exact UnitPointChart.point_ne_zero _ _

/-- **The point idempotent is minimal**: it cuts every scalar to a multiple of itself. -/
theorem orbitCutPoint_corner (f : 𝟙_ (O) ⟶ 𝟙_ (O)) :
    ∃ c : ℂ, orbitCutPoint S ≫ f ≫ orbitCutPoint S = c • orbitCutPoint S := by
  let := S.finiteLabels
  let := completedUnitAction N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
    S.labels.tensorIso
  exact ⟨_, UnitPointChart.point_corner _ _ f⟩

/-- **The corner of the selected unit point**: the self-adjoint ranges of the pointed cut category absorbed by the
point idempotent on both sides. -/
abbrev OrbitCutCorner : Type _ := Corner (Dq) (orbitCutPoint S)

/-- The point idempotent as a `Fact`, for the monoidal structure of its corner. -/
theorem orbitCutPoint_fact : Fact (UnitProj (Dq) (orbitCutPoint S)) := ⟨orbitCutPoint_unitProj S⟩

/-- **The unit of the corner of the selected unit point is scalar-simple** (Section 17 and Lemma 17.16). -/
theorem orbitCutCorner_unit_scalarSimple :
    haveI := orbitCutPoint_fact S
    ScalarSimple (𝟙_ (OrbitCutCorner S)) := by
  have := orbitCutPoint_fact S
  exact Corner.unit_scalarSimple (orbitCutPoint_ne_zero S) (orbitCutPoint_corner S)

section Commute

variable {Q : Type*} [Category Q] [MonoidalCategory Q]

/-- **A scalar acts in the same way on both sides of an object with a half-braiding**: naturality of the
half-braiding at the scalar, with the half-braiding at the unit the composite of the unitors. -/
theorem halfBraiding_scalar_comm {f : Q} (b : HalfBraiding f) (u : 𝟙_ Q ⟶ 𝟙_ Q) :
    (λ_ f).inv ≫ (u ▷ f) ≫ (λ_ f).hom = (ρ_ f).inv ≫ (f ◁ u) ≫ (ρ_ f).hom := by
  have h := b.naturality u
  rw [halfBraiding_unit] at h
  simp only [Category.assoc] at h
  calc (λ_ f).inv ≫ (u ▷ f) ≫ (λ_ f).hom
        = (ρ_ f).inv ≫ ((ρ_ f).hom ≫ (λ_ f).inv ≫ (u ▷ f)) ≫ (λ_ f).hom := by
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
    _ = (ρ_ f).inv ≫ ((f ◁ u) ≫ (ρ_ f).hom ≫ (λ_ f).inv) ≫ (λ_ f).hom := by rw [h]
    _ = (ρ_ f).inv ≫ (f ◁ u) ≫ (ρ_ f).hom := by
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end Commute

local notation "OC" => OrbitCut N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point

/-- The point idempotent read as a scalar of the pointed cut category. -/
def orbitCutPointCut : 𝟙_ (OC) ⟶ 𝟙_ (OC) :=
  ObjectProperty.homMk ((toKaroubi (O)).map (orbitCutPoint S))

/-- **The point idempotent commutes with a braided fermion of the pointed cut category** (Lemma 17.16: the
transparent fermion is central): it acts in the same way on both sides of the fermion. -/
theorem CutFermion.point_comm
    {squares : ∀ {W X : N.Completed} (f : W ⟶ X), ∃ g : W ⟶ W, f ≫ N.dagger.adjoint f = g ≫ N.dagger.adjoint g}
    (cf : CutFermion S squares) (hb : cf.Braided) :
    (λ_ cf.obj).inv ≫ (orbitCutPointCut S ▷ cf.obj) ≫ (λ_ cf.obj).hom =
      (ρ_ cf.obj).inv ≫ (cf.obj ◁ orbitCutPointCut S) ≫ (ρ_ cf.obj).hom :=
  halfBraiding_scalar_comm (Classical.choice hb).toHalfBraiding (orbitCutPointCut S)

end SymPlGH.Evaluation.Symmetric
