module

public import SymPlGH.Evaluation.Symmetric.OrbitCutFibre
public import SymPlGH.Evaluation.Symmetric.LabelSupportSplit

/-!
# A label of a selected orbit shifts the roster labels of the pointed cut category

See Lemmas 17.16 and 17.27. In the pointed cut category of a selected orbit, the image
`L(x)` of a label `x` of the orbit has the inverse label as a left inverse (`orbitLabelCutInverse`), and
tensoring it with the cut of a label `b` at a right point `z` gives the cut of `x b` at `z`
(`labelCutTensorIso`). Hence `L(x) ⊗ r` is a roster label for every roster label `r` (`orbitLabelCut_close`),
and `L(x) ⊗ σ_x r ≅ r` for the roster class `σ_x r` of the cut of `x⁻¹ b_r` at the right point of `r`
(`orbitLabelCut_shift`). By `PointedLabels.shiftsLabels_of_inverse`, `L(x)` shifts the labels of the regular
fibre of the pointed cut category by `σ_x` (`orbitLabelCut_shifts`): every arrow `r → L(x) ⊗ c` vanishes
unless `c = σ_x r`. The shifts compose by the group law, `σ_(x y) = σ_y ∘ σ_x` (`rosterShift_mul`).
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
local instance orbitShiftCompletedMonoidal : MonoidalCategory N.Completed := N.monoidalCompleted T
/-- The tensor product on `N.Completed` is additive in each variable. -/
local instance orbitShiftCompletedPreadditive : MonoidalPreadditive N.Completed := N.monoidal_completed_preadditive
/-- The tensor product on `N.Completed` is `ℂ`-linear in each variable. -/
local instance orbitShiftCompletedLinear : MonoidalLinear ℂ N.Completed := N.monoidal_completed_linear
/-- The identity of every object of the completion of `N` splits as a finite sum through the labels
    `S.labels.obj`. -/
local instance orbitShiftResolves : HasFiniteLabelResolutions N S.labels.obj := S.resolves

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

/-- `closedOrbitRel (J)` is a congruence on morphisms. -/
local instance orbitShiftCongruence : Congruence (closedOrbitRel (J)) :=
  completedOrbitCongruence N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The monoidal structure on `O`. -/
local instance orbitShiftMonoidal : MonoidalCategory (O) :=
  completedOrbitMonoidal N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The tensor product on `O` is additive in each variable. -/
local instance orbitShiftPreadditive : MonoidalPreadditive (O) :=
  completed_orbit_monoidal_preadditive N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The tensor product on `O` is `ℂ`-linear in each variable. -/
local instance orbitShiftLinear : MonoidalLinear ℂ (O) :=
  completed_orbit_monoidal_linear N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The monoidal structure on `Karoubi (O)`. -/
local instance orbitShiftKaroubiMonoidal : MonoidalCategory (Karoubi (O)) := IdempotentCompletion.monoidal
/-- `Karoubi (O)` is a `ℂ`-linear category. -/
local instance orbitShiftKaroubiLinear : Linear ℂ (Karoubi (O)) := karoubiLinear ℂ
/-- The tensor product on `Karoubi (O)` is additive in each variable. -/
local instance orbitShiftKaroubiPreadditive : MonoidalPreadditive (Karoubi (O)) := karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi (O)` is `ℂ`-linear in each variable. -/
local instance orbitShiftKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi (O)) := karoubi_monoidal_linear
/-- The property `projectionProperty (Dq).toComplexDagger` contains the unit and is closed under
    the tensor product. -/
local instance orbitShiftProjectionMonoidal : (projectionProperty (Dq).toComplexDagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (Dq)

/-- The image of a label of the orbit in the pointed cut category. -/
def orbitLabelCut (a : Ab) : OC :=
  ⟨(toKaroubi (O)).obj ((Lq).obj a), (Dq).adjoint_id _⟩

/-- **A label has the inverse label as a left inverse in the pointed cut category.** -/
def orbitLabelCutInverse (a : Ab) : orbitLabelCut S a⁻¹ ⊗ orbitLabelCut S a ≅ 𝟙_ (OC) :=
  (projectionProperty (Dq).toComplexDagger).isoMk
    (IdempotentCompletion.cornerIso ((Lq).tensorIso a⁻¹ a ≪≫ eqToIso (congrArg (Lq).obj (inv_mul_cancel a)) ≪≫
      (Lq).unitIso) (by
        change (𝟙 _ ⊗ₘ 𝟙 _) ≫ _ = _ ≫ 𝟙 _
        rw [id_tensorHom_id, Category.id_comp, Category.comp_id]))

/-- The label tensored with a cut is the cut of the product: `L(a) ⊗ cut(L b, z) ≅ cut(L(a b), z)`. -/
def labelCutTensorIso (a b : Ab) (z : letI := S.finiteLabels; letI := (act); MulAction.orbit Ab S.point) :
    letI := S.finiteLabels
    letI := (act)
    IdempotentCompletion.tensorObj ((toKaroubi (O)).obj ((Lq).obj a)) ((chart).cutObject ((Lq).obj b) z) ≅
      (chart).cutObject ((Lq).obj (a * b)) z :=
  letI := S.finiteLabels
  letI := (act)
  IdempotentCompletion.cornerIso (Y := (chart).cutObject ((Lq).obj a ⊗ (Lq).obj b) z) (Iso.refl _) (by
      change (𝟙 _ ⊗ₘ (chart).cut ((Lq).obj b) z) ≫ 𝟙 _ = 𝟙 _ ≫ (chart).cut ((Lq).obj a ⊗ (Lq).obj b) z
      rw [Category.comp_id, Category.id_comp, id_tensorHom]
      exact leftWhisker_rightUnitEnd _ _ _) ≪≫
    (chart).cutObjectMapIso ((Lq).tensorIso a b) z

/-- **The shift of the roster by a label**: the roster class of the cut of `L(a⁻¹ b_r)` at the right point
of `r`, for the chosen representative `b_r` of `r`. -/
def rosterShift (a : Ab) :
    letI := S.finiteLabels
    letI := (act)
    (Lq).ArrowRoster (chart) → (Lq).ArrowRoster (chart) :=
  letI := S.finiteLabels
  letI := (act)
  letI : Fintype (MulAction.orbit Ab S.point) := (Set.finite_range (fun a : Ab => a • S.point)).fintype
  fun r => (Lq).rosterAt (chart) (a⁻¹ * ((Lq).representative (chart) r.2.2).label) r.2.1.as.val

variable (squares : ∀ {W X : N.Completed} (f : W ⟶ X), ∃ g : W ⟶ W, f ≫ N.dagger.adjoint f = g ≫ N.dagger.adjoint g)

/-- **A label moves every roster label to a roster label.** -/
theorem orbitLabelCut_close (a : Ab) :
    letI := S.finiteLabels
    letI := (act)
    ∀ c, ∃ r, Nonempty (orbitLabelCut S a ⊗ (PL squares).obj c ≅ (PL squares).obj r) := by
  let := S.finiteLabels
  let := (act)
  let : Fintype (MulAction.orbit Ab S.point) := (Set.finite_range (fun a : Ab => a • S.point)).fintype
  intro c
  exact ⟨(Lq).rosterAt (chart) (a * ((Lq).representative (chart) c.2.2).label) c.2.1.as.val,
    ⟨(projectionProperty (Dq).toComplexDagger).isoMk
      (labelCutTensorIso S a _ _ ≪≫ (Lq).rosterAtIso (chart) _ _)⟩⟩

/-- **A label undoes its roster shift**: `L(a) ⊗ σ_a r ≅ r`. -/
theorem orbitLabelCut_shift (a : Ab) :
    letI := S.finiteLabels
    letI := (act)
    ∀ r, Nonempty (orbitLabelCut S a ⊗ (PL squares).obj (rosterShift S a r) ≅ (PL squares).obj r) := by
  let := S.finiteLabels
  let := (act)
  let : Fintype (MulAction.orbit Ab S.point) := (Set.finite_range (fun a : Ab => a • S.point)).fintype
  intro r
  exact ⟨(projectionProperty (Dq).toComplexDagger).isoMk
    (whiskerLeftIso ((toKaroubi (O)).obj ((Lq).obj a)) ((Lq).rosterAtIso (chart) _ _).symm ≪≫
      labelCutTensorIso S a _ _ ≪≫
      (chart).cutObjectMapIso (eqToIso (congrArg (Lq).obj
        (mul_inv_cancel_left a ((Lq).representative (chart) r.2.2).label))) _)⟩

/-- **A label of the orbit shifts the labels of the regular fibre of the pointed cut category**
(Lemmas 17.16 and 17.27): every arrow `r → L(a) ⊗ c` vanishes unless `c` is the shift `σ_a r`. -/
theorem orbitLabelCut_shifts (a : Ab) :
    letI := S.finiteLabels
    letI := (act)
    letI := orbitRosterFintype S
    letI := Classical.decEq ((Lq).ArrowRoster (chart))
    ((PL squares).pointed).ShiftsLabels (orbitLabelCut S a) (rosterShift S a) :=
  letI := S.finiteLabels
  letI := (act)
  letI := orbitRosterFintype S
  letI := Classical.decEq ((Lq).ArrowRoster (chart))
  PointedLabels.shiftsLabels_of_inverse _ (orbitLabelCutInverse S a) _
    (orbitLabelCut_close S squares a) (orbitLabelCut_shift S squares a)

/-- **An endomorphism splitting through copies of the image of a label has the label's roster shift as
label support** in the regular fibre of the pointed cut category. -/
theorem orbitCut_labelSupport_of_split (a : Ab) {W : OC} (f : W ⟶ W) {n : ℕ}
    (π : Fin n → (W ⟶ orbitLabelCut S a)) (ι : Fin n → (orbitLabelCut S a ⟶ W)) (h : f = ∑ i, π i ≫ ι i) :
    letI := S.finiteLabels
    letI := (act)
    letI := orbitRosterFintype S
    letI := Classical.decEq ((Lq).ArrowRoster (chart))
    ((PL squares).pointed).LabelSupport f (rosterShift S a) :=
  letI := S.finiteLabels
  letI := (act)
  letI := orbitRosterFintype S
  letI := Classical.decEq ((Lq).ArrowRoster (chart))
  PointedLabels.LabelSupport.of_split _ (fun _ => orbitLabelCut S a) π ι h
    (fun _ => Or.inr (orbitLabelCut_shifts S squares a))

/-- The label of a product is the tensor product of the labels in the pointed cut category. -/
def orbitLabelCutTensorIso (a b : Ab) :
    orbitLabelCut S (a * b) ≅ orbitLabelCut S a ⊗ orbitLabelCut S b :=
  (projectionProperty (Dq).toComplexDagger).isoMk
    (IdempotentCompletion.cornerIso ((Lq).tensorIso a b).symm (by
        change 𝟙 _ ≫ _ = _ ≫ (𝟙 _ ⊗ₘ 𝟙 _)
        rw [id_tensorHom_id, Category.id_comp, Category.comp_id]))

include squares in
/-- **The roster shifts compose by the group law**: `σ_(a b) = σ_b ∘ σ_a`. -/
theorem rosterShift_mul (a b : Ab) :
    letI := S.finiteLabels
    letI := (act)
    rosterShift S (a * b) = rosterShift S b ∘ rosterShift S a := by
  let := S.finiteLabels
  let := (act)
  let := orbitRosterFintype S
  let := Classical.decEq ((Lq).ArrowRoster (chart))
  refine ((PL squares).pointed).shift_unique (orbitLabelCutInverse S (a * b))
    (orbitLabelCut_shift S squares (a * b)) fun r => ?_
  obtain ⟨e⟩ := PointedLabels.shift_tensor ((PL squares).pointed)
    (orbitLabelCut_shift S squares a) (orbitLabelCut_shift S squares b) r
  exact ⟨whiskerRightIso (orbitLabelCutTensorIso S a b) _ ≪≫ e⟩

end SymPlGH.Evaluation.Symmetric
