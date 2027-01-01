module

public import SymPlGH.Literature.CompactOpeningOrbitIdeal
public import Mathlib.CategoryTheory.Quotient.Linear
public import Mathlib.CategoryTheory.Quotient.Preadditive

/-!
# Quotient by the closed finite-orbit ideal

The closed hom-space ideals identify two arrows when their difference
belongs to the ideal. The quotient projection is complex-linear, and
both whiskering operations preserve its arrow relation under the stated
continuity and generator hypotheses.
-/

@[expose] public section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [∀ X Y : C, TopologicalSpace (X ⟶ Y)] [∀ X Y : C, ContinuousAdd (X ⟶ Y)]
  [∀ X Y : C, ContinuousConstSMul ℂ (X ⟶ Y)]
variable (J : Submodule ℂ (𝟙_ C ⟶ 𝟙_ C))

/-- Equality of arrows after imposing the closed unit ideal. -/
def closedOrbitRel : HomRel C := fun {X Y} f g => f - g ∈ closedUnitIdealHom J X Y

/-- The closed orbit relation is compatible with addition. -/
theorem closedOrbitRel_add {X Y : C} (f f' g g' : X ⟶ Y)
    (hf : closedOrbitRel J f f') (hg : closedOrbitRel J g g') :
    closedOrbitRel J (f + g) (f' + g') := by
  change f + g - (f' + g') ∈ closedUnitIdealHom J X Y
  rw [add_sub_add_comm]
  exact Submodule.add_mem _ hf hg

/-- The closed orbit relation is compatible with scaling. -/
theorem closedOrbitRel_smul (z : ℂ) {X Y : C} (f g : X ⟶ Y) (hf : closedOrbitRel J f g) :
    closedOrbitRel J (z • f) (z • g) := by
  change z • f - z • g ∈ closedUnitIdealHom J X Y
  rw [← smul_sub]
  exact Submodule.smul_mem _ _ hf

/-- The closed orbit relation is a congruence. -/
theorem closedOrbitRel_congruence
    (precomp : ∀ {X Y Z : C} (f : X ⟶ Y), Continuous (fun g : Y ⟶ Z => f ≫ g))
    (postcomp : ∀ {X Y Z : C} (g : Y ⟶ Z), Continuous (fun f : X ⟶ Y => f ≫ g)) :
    Congruence (closedOrbitRel J) where
  equivalence := by
    intro X Y
    refine ⟨?_, ?_, ?_⟩
    · intro f
      change f - f ∈ closedUnitIdealHom J X Y
      rw [sub_self]
      exact Submodule.zero_mem _
    · intro f g h
      change g - f ∈ closedUnitIdealHom J X Y
      rw [← neg_sub]
      exact Submodule.neg_mem _ h
    · intro f g h hfg hgh
      change f - h ∈ closedUnitIdealHom J X Y
      rw [← sub_add_sub_cancel f g h]
      exact Submodule.add_mem _ hfg hgh
  comp_left := by
    intro X Y Z f g g' h
    change f ≫ g - f ≫ g' ∈ closedUnitIdealHom J X Z
    rw [← Preadditive.comp_sub]
    exact closedUnitIdealHom_precomp J h f (precomp f)
  comp_right := by
    intro X Y Z f f' g h
    change f ≫ g - f' ≫ g ∈ closedUnitIdealHom J X Z
    rw [← Preadditive.sub_comp]
    exact closedUnitIdealHom_postcomp J h g (postcomp g)

variable [Congruence (closedOrbitRel J)]

instance : Preadditive (Quotient (closedOrbitRel J)) :=
  CategoryTheory.Quotient.preadditive (closedOrbitRel J)
    (fun _ _ f f' g g' hf hg => closedOrbitRel_add J f f' g g' hf hg)

instance : (CategoryTheory.Quotient.functor (closedOrbitRel J)).Additive :=
  CategoryTheory.Quotient.functor_additive (closedOrbitRel J)
    (fun _ _ f f' g g' hf hg => closedOrbitRel_add J f f' g g' hf hg)

instance : Linear ℂ (Quotient (closedOrbitRel J)) :=
  CategoryTheory.Quotient.linear ℂ _ (closedOrbitRel_smul J)

instance : (CategoryTheory.Quotient.functor (closedOrbitRel J)).Linear ℂ :=
  CategoryTheory.Quotient.linear_functor ℂ _ (closedOrbitRel_smul J)

theorem quotientHomMap_ker (X Y : C) :
    ((CategoryTheory.Quotient.functor (closedOrbitRel J)).mapLinearMap ℂ (X := X) (Y := Y)).ker =
      closedUnitIdealHom J X Y := by
  ext f
  let q := CategoryTheory.Quotient.functor (closedOrbitRel J)
  change q.map f = 0 ↔ f ∈ closedUnitIdealHom J X Y
  rw [← q.map_zero X Y, CategoryTheory.Quotient.functor_map_eq_iff]
  change f - 0 ∈ closedUnitIdealHom J X Y ↔ f ∈ closedUnitIdealHom J X Y
  rw [sub_zero]

/-- The Hom space of the categorical quotient is the vector-space quotient
by the closed ideal, with the same class for each source morphism. -/
noncomputable def closedOrbitHomQuotient (X Y : C) :
    ((X ⟶ Y) ⧸ closedUnitIdealHom J X Y) ≃ₗ[ℂ]
      (CategoryTheory.Quotient.functor (closedOrbitRel J)).obj X ⟶
        (CategoryTheory.Quotient.functor (closedOrbitRel J)).obj Y :=
  let q := CategoryTheory.Quotient.functor (closedOrbitRel J)
  (Submodule.quotEquivOfEq _ _ (quotientHomMap_ker J X Y).symm).trans
    ((q.mapLinearMap ℂ).quotKerEquivOfSurjective (fun g => q.map_surjective g))

/-- The hom quotient sends the class of `f` to the image of `f` in the quotient category. -/
@[simp]
theorem closedOrbitHomQuotient_mk {X Y : C} (f : X ⟶ Y) :
    closedOrbitHomQuotient J X Y (Submodule.Quotient.mk f) =
      (CategoryTheory.Quotient.functor (closedOrbitRel J)).map f := rfl

/-- The closed orbit relation is preserved by left whiskering. -/
theorem closedOrbitRel_leftWhisker (W : C) {X Y : C} (f g : X ⟶ Y)
    (continuous_whisker : Continuous (fun h : X ⟶ Y => W ◁ h)) (h : closedOrbitRel J f g) :
    closedOrbitRel J (W ◁ f) (W ◁ g) := by
  change (tensorLeft W).map f - (tensorLeft W).map g ∈ closedUnitIdealHom J (W ⊗ X) (W ⊗ Y)
  rw [← (tensorLeft W).map_sub]
  exact closedUnitIdealHom_leftWhisker J W h continuous_whisker

/-- The closed orbit relation is preserved by right whiskering, given a resolution. -/
theorem closedOrbitRel_rightWhisker (W : C) {ι : Type*} [Fintype ι]
    (L : ι → C) (p : ∀ i, W ⟶ L i) (e : ∀ i, L i ⟶ W)
    (total : ∑ i, p i ≫ e i = 𝟙 W) (hL : ∀ i, PassesUnitIdeal J (L i))
    {X Y : C} (f g : X ⟶ Y) (continuous_whisker : Continuous (fun h : X ⟶ Y => h ▷ W))
    (h : closedOrbitRel J f g) : closedOrbitRel J (f ▷ W) (g ▷ W) := by
  change (tensorRight W).map f - (tensorRight W).map g ∈ closedUnitIdealHom J (X ⊗ W) (Y ⊗ W)
  rw [← (tensorRight W).map_sub]
  exact closedUnitIdealHom_rightWhisker_of_resolution J W L p e total hL h continuous_whisker

section OrbitUnit

open scoped Classical

variable {A Spectrum : Type*} [Group A] [Finite A] [TopologicalSpace Spectrum] [T1Space Spectrum]
  [NormalSpace Spectrum] [MulAction A Spectrum]
variable (chart : (𝟙_ C ⟶ 𝟙_ C) ≃ₗ[ℂ] C(Spectrum, ℂ)) (y : Spectrum)
variable [Congruence (closedOrbitRel (orbitScalarIdeal (A := A) chart y))]
variable (multiplicative : ∀ u v, chart (u ≫ v) = chart u * chart v) (continuous_chart : Continuous chart)

local notation "q" => CategoryTheory.Quotient.functor (closedOrbitRel (orbitScalarIdeal (A := A) chart y))

/-- The quotient category's unit endomorphisms read as functions on the orbit. -/
noncomputable def closedOrbitUnitRead : ((q).obj (𝟙_ C) ⟶ (q).obj (𝟙_ C)) ≃ₗ[ℂ] (MulAction.orbit A y → ℂ) :=
  (closedOrbitHomQuotient (orbitScalarIdeal (A := A) chart y) _ _).symm.trans <|
    (Submodule.quotEquivOfEq _ _ (closedUnitIdealHom_unit _
      (orbitScalarIdeal_absorbs chart y multiplicative) (isClosed_orbitScalarIdeal chart y continuous_chart))).trans <|
    orbitEndomorphismQuotient (A := A) chart y

/-- The unit read on the orbit quotient of the class of `f` is the chart of `f` on the orbit. -/
@[simp]
theorem closedOrbitUnitRead_map (f : 𝟙_ C ⟶ 𝟙_ C) (x : MulAction.orbit A y) :
    closedOrbitUnitRead chart y multiplicative continuous_chart ((q).map f) x = chart f x := by
  simp only [closedOrbitUnitRead, LinearEquiv.trans_apply, ← closedOrbitHomQuotient_mk _ f,
    LinearEquiv.symm_apply_apply, Submodule.quotEquivOfEq_mk, orbitEndomorphismQuotient_mk]

/-- The orbit unit readout is multiplicative. -/
theorem closedOrbitUnitRead_comp (f g : (q).obj (𝟙_ C) ⟶ (q).obj (𝟙_ C)) :
    closedOrbitUnitRead chart y multiplicative continuous_chart (f ≫ g) =
      closedOrbitUnitRead chart y multiplicative continuous_chart f *
        closedOrbitUnitRead chart y multiplicative continuous_chart g := by
  obtain ⟨f, rfl⟩ := (q).map_surjective f
  obtain ⟨g, rfl⟩ := (q).map_surjective g
  funext x
  rw [← Functor.map_comp]
  simp only [closedOrbitUnitRead_map, multiplicative, Pi.mul_apply, _root_.mul_apply]

/-- Closed scalar values read exactly on every point of the selected orbit. -/
theorem closedOrbitUnitRead_scalar (unit : chart (𝟙 (𝟙_ C)) = 1) (z : ℂ) (x : MulAction.orbit A y) :
    closedOrbitUnitRead chart y multiplicative continuous_chart ((q).map (z • 𝟙 (𝟙_ C))) x = z := by
  simp only [closedOrbitUnitRead_map, map_smul, unit, _root_.smul_apply,
    _root_.one_apply, smul_eq_mul, mul_one]

/-- The unit idempotent of one orbit point, represented inside the quotient category. -/
noncomputable def closedOrbitPoint (x : MulAction.orbit A y) : (q).obj (𝟙_ C) ⟶ (q).obj (𝟙_ C) :=
  (closedOrbitUnitRead chart y multiplicative continuous_chart).symm (fun z => if z = x then 1 else 0)

/-- The unit read of the orbit point `x` is one at `x` and zero at the other orbit points. -/
@[simp]
theorem closedOrbitUnitRead_point (x z : MulAction.orbit A y) :
    closedOrbitUnitRead chart y multiplicative continuous_chart
      (closedOrbitPoint chart y multiplicative continuous_chart x) z = if z = x then 1 else 0 := by
  simp [closedOrbitPoint]

end OrbitUnit

end SymPlGH.CompactOpening
