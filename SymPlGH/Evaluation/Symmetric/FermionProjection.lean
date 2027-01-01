module

public import SymPlGH.Literature.CompactOpeningCompletedCornerLabels
public import SymPlGH.Evaluation.Symmetric.FermionCompletion
public import SymPlGH.Evaluation.Symmetric.FermionTransport

/-!
# A summand of the opening in the completed projection palette

See Section 17: continuity extends the squares to completion, and they descend modulo the tensor
ideal. For a summand of `Z` the summand inherits the half-braiding by compression (Section 17).
Let `p` be an idempotent of an object `Z` of a monoidal C⋆ opening and `⟨Z, p⟩` its summand, carried into the
completed projection palette by `completedProjectionFunctor`. Arrows of the completed projection palette between such
images come from corners of the completed Hom spaces (the equivalence with the completed Karoubi envelope is full,
and completing the projection corners adds no arrows). Hence
* if `p` kills every completed arrow `𝟙 → Z`, no nonzero arrow reaches the image of `⟨Z, p⟩` from the image of the
  unit (`completedProjectionFunctor_pointFree`);
* if the two actions of the endomorphisms of the unit agree on `Z`, they agree on the image of `⟨Z, p⟩`
  (`completedProjectionFunctor_unitEnd`): they agree after completion, on the identity corner of `Z`, on its retract
  `⟨Z, p⟩`, and along the full monoidal functor to the completed projection palette.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.CompactOpening

open CategoryTheory CategoryTheory.Idempotents MonoidalCategory ComplexDagger UniformSpace

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  (D : MonoidalDagger C) (N : CStarNorm D.toComplexDagger) [T : N.TensorContractive]

/-- The monoidal structure on `N.Completed`. -/
local instance fermionProjCompletedMonoidal : MonoidalCategory N.Completed := N.monoidalCompleted T
/-- The tensor product on `N.Completed` is additive in each variable. -/
local instance fermionProjCompletedPreadditive : MonoidalPreadditive N.Completed := N.monoidal_completed_preadditive
/-- The tensor product on `N.Completed` is `ℂ`-linear in each variable. -/
local instance fermionProjCompletedLinear : MonoidalLinear ℂ N.Completed := N.monoidal_completed_linear
/-- `Karoubi N.Completed` is a `ℂ`-linear category. -/
local instance fermionProjKaroubiLinear : Linear ℂ (Karoubi N.Completed) := karoubiLinear ℂ
/-- The monoidal structure on `Karoubi N.Completed`. -/
local instance fermionProjKaroubiMonoidal : MonoidalCategory (Karoubi N.Completed) := IdempotentCompletion.monoidal
/-- The tensor product on `Karoubi N.Completed` is additive in each variable. -/
local instance fermionProjKaroubiPreadditive : MonoidalPreadditive (Karoubi N.Completed) :=
  karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi N.Completed` is `ℂ`-linear in each variable. -/
local instance fermionProjKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi N.Completed) := karoubi_monoidal_linear
/-- `Karoubi C` is a `ℂ`-linear category. -/
local instance fermionProjSourceLinear : Linear ℂ (Karoubi C) := karoubiLinear ℂ
/-- The monoidal structure on `Karoubi C`. -/
local instance fermionProjSourceMonoidal : MonoidalCategory (Karoubi C) := IdempotentCompletion.monoidal

local notation "DC" => CStarNorm.monoidalDaggerCompleted D N T

/-- The property `projectionProperty N.dagger` contains the unit and is closed under the tensor
    product. -/
local instance fermionProjProjectionMonoidal : (projectionProperty N.dagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (DC)

local notation "M" => completedProjectionNorm N

/-- The tensor product on `M` does not increase norms. -/
local instance fermionProjProjectionTensor : (M).TensorContractive := completedProjectionNorm_tensorContractive D N

/-- The monoidal structure on `(M).Completed`. -/
local instance fermionProjProjectionCompletedMonoidal : MonoidalCategory (M).Completed :=
  (M).monoidalCompleted (fermionProjProjectionTensor D N)
/-- The tensor product on `(M).Completed` is additive in each variable. -/
local instance fermionProjProjectionCompletedPreadditive : MonoidalPreadditive (M).Completed :=
  (M).monoidal_completed_preadditive
/-- The tensor product on `(M).Completed` is `ℂ`-linear in each variable. -/
local instance fermionProjProjectionCompletedLinear : MonoidalLinear ℂ (M).Completed :=
  (M).monoidal_completed_linear

local notation "E" => N.completedProjectionEquivalence
local notation "F" => completedProjectionFunctor D N

/-- **No nonzero arrow reaches the image of a summand whose idempotent kills every completed arrow from the unit.** -/
theorem completedProjectionFunctor_pointFree {Z : C} (p : Z ⟶ Z) (hp : p ≫ p = p)
    (h : ∀ u : Completion (N.AlgebraicHom (𝟙_ C) Z), N.completedComp u (N.embed p) = 0)
    (g : (F).obj (𝟙_ (Karoubi C)) ⟶ (F).obj ⟨Z, p, hp⟩) : g = 0 := by
  let : (E).inverse.Additive := CStarNorm.completedProjectionEquivalence_inverseAdditive N
  obtain ⟨g₁, rfl⟩ := DaggerKaroubi.completedNorm_map_surjective N _ _ g
  obtain ⟨g₂, rfl⟩ := (E).inverse.map_surjective g₁
  have z : g₂ = 0 := by
    rw [Karoubi.hom_eq_zero_iff]
    have comm := g₂.comm
    change 𝟙 _ ≫ g₂.f ≫ N.toCompleted.map p = g₂.f at comm
    rw [Category.id_comp] at comm
    have hz := h g₂.f
    change g₂.f ≫ N.toCompleted.map p = 0 at hz
    rw [← comm, hz]
  change (M).toCompleted.map ((E).inverse.map g₂) = 0
  rw [z, Functor.map_zero, Functor.map_zero]

/-- **The two actions of the endomorphisms of the unit agree on the image of a summand when they agree on its object.**
-/
theorem completedProjectionFunctor_unitEnd {Z : C} (p : Z ⟶ Z) (hp : p ≫ p = p)
    (h : ∀ e : 𝟙_ C ⟶ 𝟙_ C, leftUnitEnd Z e = rightUnitEnd Z e) (e : 𝟙_ (M).Completed ⟶ 𝟙_ (M).Completed) :
    leftUnitEnd ((F).obj ⟨Z, p, hp⟩) e = rightUnitEnd ((F).obj ⟨Z, p, hp⟩) e := by
  let : (E).inverse.Additive := CStarNorm.completedProjectionEquivalence_inverseAdditive N
  let : (E).inverse.Monoidal := CStarNorm.completedProjectionEquivalenceInverseMonoidal D N
  let : (M).toCompleted.Monoidal := (M).monoidalToCompleted (fermionProjProjectionTensor D N)
  let : (toKaroubi N.Completed).Monoidal := IdempotentCompletion.includeMonoidal
  have hN := N.completed_unitEnd_eq T h
  have hK₀ : ∀ e : 𝟙_ (Karoubi N.Completed) ⟶ 𝟙_ (Karoubi N.Completed),
      leftUnitEnd ((toKaroubi N.Completed).obj (show N.Completed from Z)) e =
        rightUnitEnd ((toKaroubi N.Completed).obj (show N.Completed from Z)) e := by
    intro e
    refine unitEnd_eq_map (toKaroubi N.Completed) (fun e => ⟨e.f, ?_⟩) hN e
    apply Karoubi.hom_ext
    rfl
  have hK : ∀ e : 𝟙_ (Karoubi N.Completed) ⟶ 𝟙_ (Karoubi N.Completed),
      leftUnitEnd ((IdempotentCompletion.liftFunctor N.toCompleted).obj ⟨Z, p, hp⟩) e =
        rightUnitEnd ((IdempotentCompletion.liftFunctor N.toCompleted).obj ⟨Z, p, hp⟩) e := by
    intro e
    refine unitEnd_eq_of_retract (Y := (toKaroubi N.Completed).obj (show N.Completed from Z))
      (Karoubi.Hom.mk (N.toCompleted.map p) ?_) (Karoubi.Hom.mk (N.toCompleted.map p) ?_) ?_ e (hK₀ e)
    · change N.toCompleted.map p ≫ N.toCompleted.map p ≫ 𝟙 _ = N.toCompleted.map p
      rw [Category.comp_id, ← Functor.map_comp, hp]
    · change 𝟙 _ ≫ N.toCompleted.map p ≫ N.toCompleted.map p = N.toCompleted.map p
      rw [Category.id_comp, ← Functor.map_comp, hp]
    · apply Karoubi.hom_ext
      change N.toCompleted.map p ≫ N.toCompleted.map p = N.toCompleted.map p
      rw [← Functor.map_comp, hp]
  refine unitEnd_eq_map ((E).inverse ⋙ (M).toCompleted) (fun e => ?_) hK e
  obtain ⟨e₁, he₁⟩ := DaggerKaroubi.completedNorm_map_surjective N _ _ e
  obtain ⟨e₂, he₂⟩ := (E).inverse.map_surjective e₁
  exact ⟨e₂, (congrArg (M).toCompleted.map he₂).trans he₁⟩

end SymPlGH.CompactOpening
