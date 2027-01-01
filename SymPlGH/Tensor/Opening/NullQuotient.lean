module

public import SymPlGH.Tensor.Opening.NullIdeal
public import SymPlGH.Core.MonoidalCategoryQuotient
public import SymPlGH.Literature.CompactOpeningPointedCorners
public import Mathlib.CategoryTheory.Quotient.Linear
public import Mathlib.CategoryTheory.Quotient.Preadditive

/-!
# The quotient by the null ideal

Section 13, the quotient. For a set `Ω` of unit characters of a
monoidal dagger category with square bounds, identifying arrows whose
difference is null (`NullIdeal`) is a congruence stable under both
whiskerings and the adjoint. The quotient is a linear monoidal dagger
category (`nullMonoidalDagger`) in which `f ≫ f† = 0` forces `f = 0`
(`nullQuotient_nondegenerate`). When `Ω` is finite and scalars on which it
vanishes pass every context, the quotient unit algebra is `ℂ^Ω`: the read
`nullUnitRead` is a multiplicative linear equivalence, which gives
`UnitPointChart` of the quotient (`nullUnitPointChart`), with
`point_adjoint` hypothesis `nullUnitRead_adjoint`. The point cuts,
their scalar corners, unitaries and the pointed groupoid of Section 13 are then
`CompactOpening.UnitPointChart` / `PointCutLabels` results applied to
this chart, with no completion.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Tensor.Opening

open CategoryTheory MonoidalCategory SymPlGH.ComplexDagger SymPlGH.CompactOpening

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

local notation "U" => 𝟙_ C

variable {D : MonoidalDagger C} (Ω : Set (UnitCharacter D))

/-- Equality modulo null arrows. -/
def nullRel : HomRel C := fun _ _ f g => IsNull Ω (f - g)

/-- Negatives of null morphisms are null. -/
theorem null_neg {X Y : C} {u : X ⟶ Y} (hu : IsNull Ω u) : IsNull Ω (-u) := by
  simpa using null_smul Ω (-1) hu

/-- The null relation is a congruence, given square bounds. -/
theorem nullRel_congruence
    (bounds : ∀ {X Y : C} (f : X ⟶ Y), ∃ r : ℝ, D.toComplexDagger.SquareBound f r) :
    Congruence (nullRel Ω) where
  equivalence := by
    intro X Y
    refine ⟨fun f => ?_, fun h => ?_, fun h₁ h₂ => ?_⟩
    · change IsNull Ω (f - f)
      rw [sub_self]
      exact null_zero Ω
    · change IsNull Ω _
      rw [← neg_sub]
      exact null_neg Ω h
    · change IsNull Ω _
      rw [← sub_add_sub_cancel]
      exact null_add Ω h₁ h₂
  comp_left := by
    intro X Y Z f g g' h
    change IsNull Ω _
    rw [← Preadditive.comp_sub]
    exact null_precomp Ω f h
  comp_right := by
    intro X Y Z f f' g h
    change IsNull Ω _
    rw [← Preadditive.sub_comp]
    exact null_postcomp Ω bounds h g

/-- Both whiskerings preserve the null relation. -/
theorem nullRel_whiskerStable : CategoryTheory.Quotient.WhiskerStable (nullRel Ω) where
  left := by
    intro W X Y f g h
    change IsNull Ω _
    rw [show W ◁ f - W ◁ g = W ◁ (f - g) from ((tensorLeft W).map_sub (f := f) (g := g)).symm]
    exact null_whiskerLeft Ω W h
  right := by
    intro W X Y f g h
    change IsNull Ω _
    rw [show f ▷ W - g ▷ W = (f - g) ▷ W from ((tensorRight W).map_sub (f := f) (g := g)).symm]
    exact null_whiskerRight Ω h W

section Quotient

variable [Congruence (nullRel Ω)]

local notation "Q" => CategoryTheory.Quotient (nullRel Ω)
local notation "q" => CategoryTheory.Quotient.functor (nullRel Ω)

/-- Null relation is compatible with addition. -/
theorem nullRel_add {X Y : C} (f f' g g' : X ⟶ Y) (hf : nullRel Ω f f') (hg : nullRel Ω g g') :
    nullRel Ω (f + g) (f' + g') := by
  change IsNull Ω _
  rw [add_sub_add_comm]
  exact null_add Ω hf hg

/-- Null relation is compatible with scalars. -/
theorem nullRel_smul (z : ℂ) {X Y : C} (f g : X ⟶ Y) (hf : nullRel Ω f g) :
    nullRel Ω (z • f) (z • g) := by
  change IsNull Ω _
  rw [← smul_sub]
  exact null_smul Ω z hf

/-- The quotient by the null relation is preadditive. -/
instance nullPreadditive : Preadditive (Quotient (nullRel Ω)) :=
  CategoryTheory.Quotient.preadditive (nullRel Ω)
    (fun _ _ f f' g g' hf hg => nullRel_add Ω f f' g g' hf hg)

/-- The quotient functor by the null relation is additive. -/
instance nullFunctorAdditive : (CategoryTheory.Quotient.functor (nullRel Ω)).Additive :=
  CategoryTheory.Quotient.functor_additive (nullRel Ω)
    (fun _ _ f f' g g' hf hg => nullRel_add Ω f f' g g' hf hg)

/-- The quotient by the null relation is `ℂ`-linear. -/
instance nullLinear : Linear ℂ (Quotient (nullRel Ω)) :=
  CategoryTheory.Quotient.linear ℂ _ (nullRel_smul Ω)

/-- The quotient functor by the null relation is `ℂ`-linear. -/
instance nullFunctorLinear : (CategoryTheory.Quotient.functor (nullRel Ω)).Linear ℂ :=
  CategoryTheory.Quotient.linear_functor ℂ _ (nullRel_smul Ω)

/-- An arrow vanishes in the quotient exactly when it is null. -/
theorem nullQuotient_map_eq_zero_iff {X Y : C} (f : X ⟶ Y) : (q).map f = 0 ↔ IsNull Ω f := by
  rw [← (q).map_zero X Y, CategoryTheory.Quotient.functor_map_eq_iff]
  change IsNull Ω (f - 0) ↔ _
  rw [sub_zero]

def nullAdjoint {X Y : Q} (f : X ⟶ Y) : Y ⟶ X :=
  Quot.liftOn f (fun g => (q).map (D.adjoint g)) (by
    intro f g rel
    have same := (HomRel.compClosure_iff_self (nullRel Ω) f g).mp rel
    apply CategoryTheory.Quotient.sound
    change IsNull Ω (D.adjoint f - D.adjoint g)
    rw [← map_sub]
    exact null_adjoint Ω same)

theorem nullAdjoint_map {X Y : C} (f : X ⟶ Y) :
    nullAdjoint Ω ((q).map f) = (q).map (D.adjoint f) := rfl

theorem mapSurjective_nullQuotient {X Y : Q} (f : X ⟶ Y) : ∃ g : X.as ⟶ Y.as, (q).map g = f :=
  (q).map_surjective f

/-- The quotient dagger. -/
def nullComplexDagger : ComplexDagger Q where
  adjoint :=
    { toFun := nullAdjoint Ω
      map_add' := by
        intro f g
        obtain ⟨f, rfl⟩ := mapSurjective_nullQuotient Ω f
        obtain ⟨g, rfl⟩ := mapSurjective_nullQuotient Ω g
        simp only [← (q).map_add, nullAdjoint_map, map_add]
      map_smul' := by
        intro c f
        obtain ⟨f, rfl⟩ := mapSurjective_nullQuotient Ω f
        simp only [← (q).map_smul, nullAdjoint_map, map_smulₛₗ] }
  adjoint_adjoint := by
    intro X Y f
    obtain ⟨f, rfl⟩ := mapSurjective_nullQuotient Ω f
    change nullAdjoint Ω (nullAdjoint Ω ((q).map f)) = (q).map f
    rw [nullAdjoint_map, nullAdjoint_map, D.adjoint_adjoint]
  adjoint_comp := by
    intro X Y Z f g
    obtain ⟨f, rfl⟩ := mapSurjective_nullQuotient Ω f
    obtain ⟨g, rfl⟩ := mapSurjective_nullQuotient Ω g
    change nullAdjoint Ω ((q).map f ≫ (q).map g) =
      nullAdjoint Ω ((q).map g) ≫ nullAdjoint Ω ((q).map f)
    simp only [← (q).map_comp, nullAdjoint_map, D.adjoint_comp]
  adjoint_id X := by
    change nullAdjoint Ω ((q).map (𝟙 X.as)) = (q).map (𝟙 X.as)
    rw [nullAdjoint_map, D.adjoint_id]

/-- The quotient adjoint is the image of the adjoint. -/
@[simp]
theorem nullAdjoint_quotient_map {X Y : C} (f : X ⟶ Y) :
    (nullComplexDagger Ω).adjoint ((q).map f) = (q).map (D.adjoint f) := rfl

/-- `f ≫ f† = 0` forces `f = 0` in the quotient (Section 13: surviving arrows
have nonzero squares). -/
theorem nullQuotient_nondegenerate {X Y : Q} (f : X ⟶ Y)
    (h : f ≫ (nullComplexDagger Ω).adjoint f = 0) : f = 0 := by
  obtain ⟨f, rfl⟩ := mapSurjective_nullQuotient Ω f
  rw [nullAdjoint_quotient_map, ← (q).map_comp, nullQuotient_map_eq_zero_iff] at h
  rw [nullQuotient_map_eq_zero_iff]
  exact null_of_null_square Ω h

section Monoidal

variable [stable : CategoryTheory.Quotient.WhiskerStable (nullRel Ω)]

/-- The monoidal structure of the quotient. -/
@[instance_reducible]
def nullMonoidal : MonoidalCategory Q :=
  CategoryTheory.Quotient.monoidalOfWhiskerStable (nullRel Ω) stable

attribute [local instance] nullMonoidal

/-- The quotient by the null ideal is monoidal preadditive. -/
theorem null_monoidal_preadditive : MonoidalPreadditive Q :=
  CategoryTheory.Quotient.monoidal_preadditive_of_whisker_stable (nullRel Ω)

local instance : MonoidalPreadditive Q := null_monoidal_preadditive Ω

/-- The quotient by the null ideal is monoidal and complex linear. -/
theorem null_monoidal_linear : MonoidalLinear ℂ Q :=
  CategoryTheory.Quotient.monoidal_linear_of_whisker_stable (nullRel Ω) ℂ

local instance : MonoidalLinear ℂ Q := null_monoidal_linear Ω

/-- The projection is monoidal with identity comparisons. -/
@[instance_reducible]
def nullProjectionMonoidal : (q).Monoidal :=
  CategoryTheory.Quotient.functorMonoidalOfWhiskerStable (nullRel Ω)

/-- The monoidal dagger of the quotient. -/
def nullMonoidalDagger : MonoidalDagger Q where
  toComplexDagger := nullComplexDagger Ω
  adjoint_whiskerLeft := by
    intro W X Y f
    obtain ⟨f, rfl⟩ := mapSurjective_nullQuotient Ω f
    change (nullComplexDagger Ω).adjoint ((q).obj W.as ◁ (q).map f) =
      (q).obj W.as ◁ (nullComplexDagger Ω).adjoint ((q).map f)
    simp only [CategoryTheory.Quotient.quotient_whiskerLeft_map, nullAdjoint_quotient_map]
    change (q).map (D.adjoint (W.as ◁ f)) = (q).map (W.as ◁ D.adjoint f)
    rw [D.adjoint_whiskerLeft]
  adjoint_whiskerRight := by
    intro X Y f W
    obtain ⟨f, rfl⟩ := mapSurjective_nullQuotient Ω f
    change (nullComplexDagger Ω).adjoint ((q).map f ▷ (q).obj W.as) =
      (nullComplexDagger Ω).adjoint ((q).map f) ▷ (q).obj W.as
    simp only [CategoryTheory.Quotient.quotient_map_whiskerRight, nullAdjoint_quotient_map]
    change (q).map (D.adjoint (f ▷ W.as)) = (q).map (D.adjoint f ▷ W.as)
    rw [D.adjoint_whiskerRight]
  adjoint_associator X Y Z := by
    change (q).map (D.adjoint (α_ X.as Y.as Z.as).hom) = (q).map (α_ X.as Y.as Z.as).inv
    rw [D.adjoint_associator]
  adjoint_leftUnitor X := by
    change (q).map (D.adjoint (λ_ X.as).hom) = (q).map (λ_ X.as).inv
    rw [D.adjoint_leftUnitor]
  adjoint_rightUnitor X := by
    change (q).map (D.adjoint (ρ_ X.as).hom) = (q).map (ρ_ X.as).inv
    rw [D.adjoint_rightUnitor]

end Monoidal

end Quotient

/-! ### Indicators and the unit read -/

/-- Two unit characters that agree on every scalar are equal. -/
theorem UnitCharacter.ext' {χ ψ : UnitCharacter D} (h : ∀ a, χ a = ψ a) : χ = ψ := by
  cases χ; cases ψ
  congr
  funext a
  exact h a

/-- Indicators for finitely many distinct unit characters (Section 13). -/
theorem exists_unit_indicator (s : Finset (UnitCharacter D)) (χ : UnitCharacter D) :
    ∃ p : (U) ⟶ (U), χ p = 1 ∧ ∀ ψ ∈ s, ψ ≠ χ → ψ p = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨𝟙 _, χ.map_id, by simp⟩
  | insert ψ₀ s _ ih =>
    obtain ⟨p, hp, hs⟩ := ih
    by_cases h : ψ₀ = χ
    · exact ⟨p, hp, fun ψ hψ hne => by
        rcases Finset.mem_insert.1 hψ with rfl | hψ
        · exact absurd h hne
        · exact hs ψ hψ hne⟩
    · have : ∃ b, χ b ≠ ψ₀ b := by
        by_contra hb
        push Not at hb
        exact h (UnitCharacter.ext' fun a => (hb a).symm)
      obtain ⟨b, hb⟩ := this
      let e : (U) ⟶ (U) := (χ b - ψ₀ b)⁻¹ • (b - ψ₀ b • 𝟙 (U))
      have hχe : χ e = 1 := by
        simp only [e, χ.map_smul, χ.map_sub, χ.map_id, mul_one]
        exact inv_mul_cancel₀ (sub_ne_zero.2 hb)
      have hψe : ψ₀ e = 0 := by
        simp only [e, ψ₀.map_smul, ψ₀.map_sub, ψ₀.map_id, mul_one, sub_self, mul_zero]
      refine ⟨p ≫ e, by rw [χ.map_comp, hp, hχe, one_mul], fun ψ hψ hne => ?_⟩
      rcases Finset.mem_insert.1 hψ with rfl | hψ
      · rw [ψ.map_comp, hψe, mul_zero]
      · rw [ψ.map_comp, hs ψ hψ hne, zero_mul]

variable [Fintype Ω]

/-- Evaluation of scalars on `Ω`. -/
def unitEval : ((U) ⟶ (U)) →ₗ[ℂ] (Ω → ℂ) where
  toFun u χ := χ.1 u
  map_add' a b := funext fun χ => χ.1.map_add a b
  map_smul' c a := funext fun χ => χ.1.map_smul c a

/-- Unit evaluation is surjective. -/
theorem unitEval_surjective : Function.Surjective (unitEval Ω) := by
  classical
  intro f
  choose p hp1 hp0 using fun χ : Ω =>
    exists_unit_indicator ((Finset.univ : Finset Ω).image Subtype.val) χ.1
  refine ⟨∑ χ : Ω, f χ • p χ, funext fun ψ => ?_⟩
  change ψ.1 (∑ χ : Ω, f χ • p χ) = f ψ
  rw [ψ.1.map_sum]
  simp only [ψ.1.map_smul]
  rw [Finset.sum_eq_single ψ]
  · rw [hp1, mul_one]
  · intro χ _ hne
    rw [hp0 χ ψ.1 (Finset.mem_image.2 ⟨ψ, Finset.mem_univ _, rfl⟩)
      (fun h => hne (Subtype.ext h).symm), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ ψ) h

/-- The kernel of unit evaluation is the null submodule. -/
theorem unitEval_ker (pass : ScalarsPass Ω) :
    LinearMap.ker (unitEval Ω) = nullSubmodule Ω (U) (U) := by
  ext u
  change unitEval Ω u = 0 ↔ IsNull Ω u
  rw [null_unit_iff Ω pass]
  constructor
  · intro h χ hχ
    exact congrFun h ⟨χ, hχ⟩
  · intro h
    funext χ
    exact h χ.1 χ.2

section UnitRead

variable [Congruence (nullRel Ω)]

local notation "q" => CategoryTheory.Quotient.functor (nullRel Ω)

theorem quotientUnitMap_ker :
    LinearMap.ker ((q).mapLinearMap ℂ (X := (U)) (Y := (U))) = nullSubmodule Ω (U) (U) := by
  ext f
  change (q).map f = 0 ↔ IsNull Ω f
  exact nullQuotient_map_eq_zero_iff Ω f

/-- The quotient unit algebra read on `Ω`: a linear equivalence onto `Ω → ℂ`. -/
def nullUnitRead (pass : ScalarsPass Ω) : ((q).obj (U) ⟶ (q).obj (U)) ≃ₗ[ℂ] (Ω → ℂ) :=
  (((q).mapLinearMap ℂ).quotKerEquivOfSurjective (fun g => (q).map_surjective g)).symm.trans <|
    (Submodule.quotEquivOfEq _ _ ((quotientUnitMap_ker Ω).trans (unitEval_ker Ω pass).symm)).trans
      ((unitEval Ω).quotKerEquivOfSurjective (unitEval_surjective Ω))

/-- The unit read of an image is the character value. -/
@[simp]
theorem nullUnitRead_map (pass : ScalarsPass Ω) (u : (U) ⟶ (U)) (χ : Ω) :
    nullUnitRead Ω pass ((q).map u) χ = χ.1 u := by
  have : ((q).mapLinearMap ℂ).quotKerEquivOfSurjective (fun g => (q).map_surjective g)
      (Submodule.Quotient.mk u) = (q).map u := rfl
  simp only [nullUnitRead, LinearEquiv.trans_apply, ← this, LinearEquiv.symm_apply_apply,
    Submodule.quotEquivOfEq_mk]
  rfl

variable [CategoryTheory.Quotient.WhiskerStable (nullRel Ω)]

attribute [local instance] nullMonoidal

end UnitRead

end SymPlGH.Tensor.Opening
