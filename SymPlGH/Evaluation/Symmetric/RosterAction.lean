module

public import SymPlGH.Evaluation.Symmetric.OrbitCutShift

/-!
# A commutative group acting on the roster of a selected orbit through labels

See Lemmas 17.27 and 17.16. A label has a unique left point over each right point
(`UnitPointChart.exists_matching_point`), so the
roster class of the label of the chosen representative of an arrow at the right point of the arrow is the arrow
(`rosterAt_representative`). Hence the roster shift by the unit label is the identity (`rosterShift_one`), and a
commutative group mapped multiplicatively into the labels acts on the roster by the shifts of the labels of its
elements (`rosterAction`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.CompactOpening.PointCutLabels

open CategoryTheory MonoidalCategory

universe u v a p

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] {A : Type a} [Group A] {P : Type p} (L : PointCutLabels C A)
  (chart : UnitPointChart (C := C) P)

/-- **The roster class of the label of the representative of an arrow, at the right point of the arrow, is the
arrow.** -/
theorem rosterAt_representative [Fintype P] (r : L.ArrowRoster chart) :
    L.rosterAt chart (L.representative chart r.2.2).label r.2.1.as.val = r := by
  obtain ⟨⟨x⟩, ⟨y⟩, f⟩ := r
  have key : ∀ (z : P) (hm : unitTransportLinear (L.inverse (L.representative chart f).label) (chart.point z) =
      chart.point y.val), z = x.val →
      (⟨(L.classFunctor chart).obj ⟨z⟩, (L.classFunctor chart).obj ⟨y.val⟩,
        (L.classFunctor chart).map (show (⟨z⟩ : Point chart L) ⟶ ⟨y.val⟩ from
          ⟨(L.representative chart f).label, hm⟩)⟩ : L.ArrowRoster chart) = ⟨⟨x⟩, ⟨y⟩, f⟩ := by
    rintro z hm rfl
    have e : (show (⟨x.val⟩ : Point chart L) ⟶ ⟨y.val⟩ from ⟨(L.representative chart f).label, hm⟩) =
        L.representative chart f := Arrow.ext rfl
    show (⟨⟨x⟩, ⟨y⟩, (L.classFunctor chart).map _⟩ : L.ArrowRoster chart) = _
    rw [e, class_representative]
  exact key _ _ ((chart.exists_matching_point (L.inverse (L.representative chart f).label) y.val).choose_spec.2
    x.val (L.representative chart f).matching).symm

end SymPlGH.CompactOpening.PointCutLabels

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger

universe u

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {d : ComplexDagger C} {N : CStarNorm d} [T : N.TensorContractive]
  {Ab : Type} [Group Ab] (S : CompletedOrbitSelection N Ab)

/-- The monoidal structure on `N.Completed`. -/
local instance rosterActionCompletedMonoidal : MonoidalCategory N.Completed := N.monoidalCompleted T
/-- The tensor product on `N.Completed` is additive in each variable. -/
local instance rosterActionCompletedPreadditive : MonoidalPreadditive N.Completed := N.monoidal_completed_preadditive
/-- The tensor product on `N.Completed` is `ℂ`-linear in each variable. -/
local instance rosterActionCompletedLinear : MonoidalLinear ℂ N.Completed := N.monoidal_completed_linear
/-- The identity of every object of the completion of `N` splits as a finite sum through the labels
    `S.labels.obj`. -/
local instance rosterActionResolves : HasFiniteLabelResolutions N S.labels.obj := S.resolves

local notation "J" => completedOrbitIdeal N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "O" => CategoryTheory.Quotient (closedOrbitRel (J))
local notation "act" => completedUnitAction N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso
local notation "chart" => completedOrbitUnitPointChart N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "Lq" => completedOrbitCutLabels N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point

/-- `closedOrbitRel (J)` is a congruence on morphisms. -/
local instance rosterActionCongruence : Congruence (closedOrbitRel (J)) :=
  completedOrbitCongruence N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The monoidal structure on `O`. -/
local instance rosterActionMonoidal : MonoidalCategory (O) :=
  completedOrbitMonoidal N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The tensor product on `O` is additive in each variable. -/
local instance rosterActionPreadditive : MonoidalPreadditive (O) :=
  completed_orbit_monoidal_preadditive N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The tensor product on `O` is `ℂ`-linear in each variable. -/
local instance rosterActionLinear : MonoidalLinear ℂ (O) :=
  completed_orbit_monoidal_linear N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point

/-- **The roster shift by the unit label is the identity.** -/
theorem rosterShift_one :
    letI := S.finiteLabels
    letI := (act)
    rosterShift S 1 = id := by
  let := S.finiteLabels
  let := (act)
  let : Fintype (MulAction.orbit Ab S.point) := (Set.finite_range (fun a : Ab => a • S.point)).fintype
  funext r
  show (Lq).rosterAt (chart) (1⁻¹ * ((Lq).representative (chart) r.2.2).label) r.2.1.as.val = r
  rw [inv_one, one_mul]
  exact (Lq).rosterAt_representative (chart) r

/-- **A commutative group acts on the roster through a multiplicative map into the labels**: an element acts by the
roster shift of its label. -/
@[instance_reducible]
def rosterAction
    (squares : ∀ {W X : N.Completed} (f : W ⟶ X), ∃ g : W ⟶ W, f ≫ N.dagger.adjoint f = g ≫ N.dagger.adjoint g)
    {Γ : Type} [CommGroup Γ] (φ : Γ → Ab) (hφ : ∀ g h, φ (g * h) = φ g * φ h) :
    MulAction Γ (OrbitRoster S) where
  smul g r :=
    letI := S.finiteLabels
    letI := (act)
    rosterShift S (φ g) r
  one_smul r := by
    let := S.finiteLabels
    let := (act)
    have h1 : φ 1 = 1 := by
      have h := hφ 1 1
      rw [mul_one] at h
      exact mul_left_cancel (h.symm.trans (mul_one _).symm)
    show rosterShift S (φ 1) r = r
    rw [h1, rosterShift_one]
    rfl
  mul_smul g h r := by
    let := S.finiteLabels
    let := (act)
    show rosterShift S (φ (g * h)) r = rosterShift S (φ g) (rosterShift S (φ h) r)
    rw [mul_comm g h, hφ, rosterShift_mul S squares]
    rfl

/-- The action of an element on the roster is the roster shift of its label. -/
theorem rosterAction_smul
    (squares : ∀ {W X : N.Completed} (f : W ⟶ X), ∃ g : W ⟶ W, f ≫ N.dagger.adjoint f = g ≫ N.dagger.adjoint g)
    {Γ : Type} [CommGroup Γ] (φ : Γ → Ab) (hφ : ∀ g h, φ (g * h) = φ g * φ h) (g : Γ) (r : OrbitRoster S) :
    letI := S.finiteLabels
    letI := (act)
    (rosterAction S squares φ hφ).smul g r = rosterShift S (φ g) r :=
  rfl

end SymPlGH.Evaluation.Symmetric
