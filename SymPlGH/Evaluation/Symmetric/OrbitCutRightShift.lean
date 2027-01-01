module

public import SymPlGH.Evaluation.Symmetric.OrbitCutShift
public import SymPlGH.Literature.CompactOpeningPointCutRight
public import SymPlGH.Evaluation.Symmetric.LabelShift

/-!
# A central label tensored on the right of the roster labels of the pointed cut category

See Section 17 and Lemma 17.16 (the unit actions and the unitary square): the labels split into the pairs
$\{b,b\otimes f\}$, equal to the pairs $\{b,f\otimes b\}$ since $f$ is
transparent. A roster label of the pointed cut category of a selected orbit is the right
cut of the image of a label `b` at a unit point `z`. When the left and right actions of the unit endomorphisms agree on
the image of a label `a`, tensoring on the right by `L(a)` moves the point through `L(a)` unchanged, so the roster
label tensored on the right by `L(a)` is the roster label of `b a` at `z` (`orbitLabelCut_rightTensor`), and the
shift of the roster labels by a central label squaring to the unit is the roster shift by it
(`orbitRoster_labelShift_eq_rosterShift`).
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

attribute [local instance] orbitShiftCompletedMonoidal
attribute [local instance] orbitShiftCompletedPreadditive
attribute [local instance] orbitShiftCompletedLinear
attribute [local instance] orbitShiftResolves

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
local notation "PL" => orbitPositiveLabels N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point

attribute [local instance] orbitShiftCongruence
attribute [local instance] orbitShiftMonoidal
attribute [local instance] orbitShiftPreadditive
attribute [local instance] orbitShiftLinear
attribute [local instance] orbitShiftKaroubiMonoidal
attribute [local instance] orbitShiftKaroubiLinear
attribute [local instance] orbitShiftKaroubiPreadditive
attribute [local instance] orbitShiftKaroubiMonoidalLinear
attribute [local instance] orbitShiftProjectionMonoidal


/-- The image of an object of the completion in the pointed cut category. -/
def orbitCompletedCut (L : N.Completed) : OC :=
  ⟨(toKaroubi (O)).obj ((CategoryTheory.Quotient.functor (closedOrbitRel (J))).obj L), (Dq).adjoint_id _⟩

/-- The left and right actions of the unit endomorphisms of the orbit quotient agree on the image of an object. -/
def OrbitUnitCentral (L : N.Completed) : Prop :=
  ∀ e : 𝟙_ (O) ⟶ 𝟙_ (O), leftUnitEnd ((CategoryTheory.Quotient.functor (closedOrbitRel (J))).obj L) e =
    rightUnitEnd ((CategoryTheory.Quotient.functor (closedOrbitRel (J))).obj L) e

/-- The image of a label in the pointed cut category is the image of its object. -/
theorem orbitLabelCut_eq_completedCut (a : Ab) : orbitLabelCut S a = orbitCompletedCut S (S.labels.obj a) := rfl

variable (squares : ∀ {W X : N.Completed} (f : W ⟶ X), ∃ g : W ⟶ W, f ≫ N.dagger.adjoint f = g ≫ N.dagger.adjoint g)

/-- **A label with agreeing unit actions tensored on the right of a roster label is the roster label of the product
at the same unit point**: `r ⊗ L(a) ≅ cut(L(b_r a), z_r)`. -/
theorem orbitLabelCut_rightTensor (a : Ab)
    (hW : ∀ e : 𝟙_ (O) ⟶ 𝟙_ (O), leftUnitEnd ((Lq).obj a) e = rightUnitEnd ((Lq).obj a) e) :
    letI := S.finiteLabels
    letI := (act)
    letI : Fintype (MulAction.orbit Ab S.point) := (Set.finite_range (fun a : Ab => a • S.point)).fintype
    ∀ r, Nonempty ((PL squares).obj r ⊗ orbitLabelCut S a ≅
      (PL squares).obj ((Lq).rosterAt (chart) (((Lq).representative (chart) r.2.2).label * a) r.2.1.as.val)) := by
  let := S.finiteLabels
  let := (act)
  let : Fintype (MulAction.orbit Ab S.point) := (Set.finite_range (fun a : Ab => a • S.point)).fintype
  intro r
  exact ⟨(projectionProperty (Dq).toComplexDagger).isoMk
    (eqToIso ((chart).cutObject_tensor_of_unitEnd _ ((Lq).obj a) r.2.1.as.val hW) ≪≫
      (chart).cutObjectMapIso ((Lq).tensorIso _ a) _ ≪≫ (Lq).rosterAtIso (chart) _ _)⟩

/-- **The shift of the roster labels by a central label squaring to the unit is the roster label of the product**:
for a square `ε : L(a) ⊗ L(a) ≅ 𝟙`, the label of `r ⊗ L(a)` is the roster class of `b_r a` at the unit point of `r`. -/
theorem orbitRoster_labelShift_eq (a : Ab)
    (hW : ∀ e : 𝟙_ (O) ⟶ 𝟙_ (O), leftUnitEnd ((Lq).obj a) e = rightUnitEnd ((Lq).obj a) e)
    (ε : orbitLabelCut S a ⊗ orbitLabelCut S a ≅ 𝟙_ (OC)) (r : OrbitRoster S) :
    letI := S.finiteLabels
    letI := (act)
    letI : Fintype (MulAction.orbit Ab S.point) := (Set.finite_range (fun a : Ab => a • S.point)).fintype
    (orbitRosterPointed S squares).labelShift ε r =
      (Lq).rosterAt (chart) (((Lq).representative (chart) r.2.2).label * a) r.2.1.as.val :=
  (orbitRosterPointed S squares).labelShift_unique ((orbitRosterPointed S squares).labelShiftIso ε r)
    (orbitLabelCut_rightTensor S squares a hW r).some.symm

/-- **The shift of the roster labels by a central label squaring to the unit is the roster shift by that label**,
when the label commutes with every label and is its own inverse. -/
theorem orbitRoster_labelShift_eq_rosterShift (a : Ab)
    (hW : ∀ e : 𝟙_ (O) ⟶ 𝟙_ (O), leftUnitEnd ((Lq).obj a) e = rightUnitEnd ((Lq).obj a) e)
    (ε : orbitLabelCut S a ⊗ orbitLabelCut S a ≅ 𝟙_ (OC)) (hcomm : ∀ b : Ab, b * a = a⁻¹ * b) :
    letI := S.finiteLabels
    letI := (act)
    letI : Fintype (MulAction.orbit Ab S.point) := (Set.finite_range (fun a : Ab => a • S.point)).fintype
    (orbitRosterPointed S squares).labelShift ε = rosterShift S a := by
  let := S.finiteLabels
  let := (act)
  let : Fintype (MulAction.orbit Ab S.point) := (Set.finite_range (fun a : Ab => a • S.point)).fintype
  exact funext fun r => (orbitRoster_labelShift_eq S squares a hW ε r).trans
    (congrArg (fun b => (Lq).rosterAt (chart) b r.2.1.as.val) (hcomm _))

end SymPlGH.Evaluation.Symmetric
