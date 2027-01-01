module

public import SymPlGH.Evaluation.Symmetric.ReadingSteps
public import SymPlGH.Core.IdempotentCompletionFunctorMonoidal

/-!
# A dagger tensor functor on projection objects

Lemma 17.16 (the comparison of the second opening with the cut is a dagger tensor
functor). A functor preserving the adjoints carries projections to projections, so the functor it induces on
idempotent completions restricts to the projection objects (`projectionLift`). It is strong monoidal with the
restricted comparison maps (`projectionLiftMonoidal`), and a dagger tensor functor when the original one is
(`projectionLift_daggerTensor`): its comparison maps are the compressions of unitaries by projections.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Evaluation.Symmetric
open Functor.LaxMonoidal (ε μ)
open Functor.OplaxMonoidal (η δ)

/-- **An isometric isomorphism is unitary**: its adjoint is its inverse. -/
theorem adjoint_eq_inv_of_isometry {Q : Type*} [Category Q] [Preadditive Q] [Linear ℂ Q] (d : ComplexDagger Q)
    {X Y : Q} (e : X ≅ Y) (h : e.hom ≫ d.adjoint e.hom = 𝟙 X) : d.adjoint e.hom = e.inv := by
  calc d.adjoint e.hom = (e.inv ≫ e.hom) ≫ d.adjoint e.hom := by rw [e.inv_hom_id, Category.id_comp]
    _ = e.inv := by rw [Category.assoc, h, Category.comp_id]

variable {Q₁ : Type*} [Category Q₁] [Preadditive Q₁] [Linear ℂ Q₁] [MonoidalCategory Q₁]
  [MonoidalPreadditive Q₁] [MonoidalLinear ℂ Q₁]
  {Q₂ : Type*} [Category Q₂] [Preadditive Q₂] [Linear ℂ Q₂] [MonoidalCategory Q₂]
  [MonoidalPreadditive Q₂] [MonoidalLinear ℂ Q₂]
  (d₁ : MonoidalDagger Q₁) (d₂ : MonoidalDagger Q₂) (Φ : Q₁ ⥤ Q₂) [Φ.Monoidal]

/-- The monoidal structure on `Karoubi Q₁`. -/
local instance projectionLiftKaroubiMonoidal₁ : MonoidalCategory (Karoubi Q₁) := IdempotentCompletion.monoidal
/-- The monoidal structure on `Karoubi Q₂`. -/
local instance projectionLiftKaroubiMonoidal₂ : MonoidalCategory (Karoubi Q₂) := IdempotentCompletion.monoidal
/-- `Karoubi Q₁` is a `ℂ`-linear category. -/
local instance projectionLiftKaroubiLinear₁ : Linear ℂ (Karoubi Q₁) := karoubiLinear ℂ
/-- `Karoubi Q₂` is a `ℂ`-linear category. -/
local instance projectionLiftKaroubiLinear₂ : Linear ℂ (Karoubi Q₂) := karoubiLinear ℂ
/-- `IdempotentCompletion.liftFunctor Φ` is a monoidal functor. -/
local instance projectionLiftFunctorMonoidal : (IdempotentCompletion.liftFunctor Φ).Monoidal :=
  IdempotentCompletion.liftFunctorMonoidal Φ

variable (hΦ : DaggerTensorFunctor d₁ d₂ Φ)

/-- **The functor induced on projection objects** by a functor preserving the adjoints: the functor of idempotent
completions, on projections. -/
def projectionLift : DaggerKaroubi d₁.toComplexDagger ⥤ DaggerKaroubi d₂.toComplexDagger :=
  (projectionProperty d₂.toComplexDagger).lift
    ((projectionProperty d₁.toComplexDagger).ι ⋙ IdempotentCompletion.liftFunctor Φ) (fun X => by
      change d₂.adjoint (Φ.map X.obj.p) = Φ.map X.obj.p
      rw [← hΦ.map_adjoint, show d₁.adjoint X.obj.p = X.obj.p from X.property])

/-- The induced functor on projection objects is additive when the functor is. -/
theorem projectionLift_additive [Φ.Additive] : (projectionLift d₁ d₂ Φ hΦ).Additive where
  map_add {_ _ f g} := DaggerKaroubi.underlying_injective _ (Φ.map_add (f := f.hom.f) (g := g.hom.f))

/-- The induced functor on projection objects is linear when the functor is. -/
theorem projectionLift_linear [Φ.Linear ℂ] : (projectionLift d₁ d₂ Φ hΦ).Linear ℂ where
  map_smul {_ _} f c := DaggerKaroubi.underlying_injective _ (Φ.map_smul c f.hom.f)

/-- **The induced functor on projection objects is strong monoidal**, with the restricted comparison maps. -/
@[instance_reducible]
def projectionLiftMonoidal : (projectionLift d₁ d₂ Φ hΦ).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (projectionProperty d₂.toComplexDagger).isoMk
        (Functor.Monoidal.εIso ((projectionProperty d₁.toComplexDagger).ι ⋙ IdempotentCompletion.liftFunctor Φ))
      μIso := fun X Y => (projectionProperty d₂.toComplexDagger).isoMk
        (Functor.Monoidal.μIso ((projectionProperty d₁.toComplexDagger).ι ⋙ IdempotentCompletion.liftFunctor Φ) X Y)
      μIso_hom_natural_left := fun f Z => ObjectProperty.hom_ext _
        (Functor.LaxMonoidal.μ_natural_left
          ((projectionProperty d₁.toComplexDagger).ι ⋙ IdempotentCompletion.liftFunctor Φ) f Z)
      μIso_hom_natural_right := fun Z f => ObjectProperty.hom_ext _
        (Functor.LaxMonoidal.μ_natural_right
          ((projectionProperty d₁.toComplexDagger).ι ⋙ IdempotentCompletion.liftFunctor Φ) Z f)
      associativity := fun X Y Z => ObjectProperty.hom_ext _
        (Functor.LaxMonoidal.associativity
          ((projectionProperty d₁.toComplexDagger).ι ⋙ IdempotentCompletion.liftFunctor Φ) X Y Z)
      left_unitality := fun X => ObjectProperty.hom_ext _
        (Functor.LaxMonoidal.left_unitality
          ((projectionProperty d₁.toComplexDagger).ι ⋙ IdempotentCompletion.liftFunctor Φ) X)
      right_unitality := fun X => ObjectProperty.hom_ext _
        (Functor.LaxMonoidal.right_unitality
          ((projectionProperty d₁.toComplexDagger).ι ⋙ IdempotentCompletion.liftFunctor Φ) X) }

attribute [local instance] projectionLiftMonoidal

/-- The tensor comparison of the induced functor is the compressed tensor comparison of the functor. -/
theorem projectionLift_μ_f (X Y : DaggerKaroubi d₁.toComplexDagger) :
    DaggerKaroubi.underlying _ (Functor.Monoidal.μIso (projectionLift d₁ d₂ Φ hΦ) X Y).hom =
      ((Φ.map X.obj.p ⊗ₘ Φ.map Y.obj.p) ≫ μ Φ X.obj.X Y.obj.X) ≫ Φ.map (X.obj.p ⊗ₘ Y.obj.p) := by
  change (μ ((projectionProperty d₁.toComplexDagger).ι ⋙ IdempotentCompletion.liftFunctor Φ) X Y).f = _
  rw [Functor.LaxMonoidal.comp_μ, Karoubi.comp_f, IdempotentCompletion.liftFunctor_map_f]
  rfl

/-- The unit comparison of the induced functor is the unit comparison of the functor. -/
theorem projectionLift_ε_f :
    DaggerKaroubi.underlying _ (Functor.Monoidal.εIso (projectionLift d₁ d₂ Φ hΦ)).hom = ε Φ ≫ Φ.map (𝟙 _) := by
  change (ε ((projectionProperty d₁.toComplexDagger).ι ⋙ IdempotentCompletion.liftFunctor Φ)).f = _
  rw [Functor.LaxMonoidal.comp_ε, Karoubi.comp_f, IdempotentCompletion.liftFunctor_map_f]
  change (𝟙 _ ≫ ε Φ) ≫ _ = _
  rw [Category.id_comp]
  rfl

/-- **The induced functor on projection objects is a dagger tensor functor.** -/
theorem projectionLift_daggerTensor :
    DaggerTensorFunctor (DaggerKaroubi.monoidalDagger d₁) (DaggerKaroubi.monoidalDagger d₂)
      (projectionLift d₁ d₂ Φ hΦ) where
  map_adjoint f := DaggerKaroubi.underlying_injective _ (hΦ.map_adjoint f.hom.f)
  μ_unitary X Y := by
    apply adjoint_eq_inv_of_isometry
    apply DaggerKaroubi.underlying_injective
    have hμ : d₂.adjoint (μ Φ X.obj.X Y.obj.X) = δ Φ X.obj.X Y.obj.X := by
      have h := hΦ.μ_unitary X.obj.X Y.obj.X
      rwa [Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv] at h
    have hp : d₁.adjoint X.obj.p = X.obj.p := X.property
    have hq : d₁.adjoint Y.obj.p = Y.obj.p := Y.property
    have hpq : d₂.adjoint (Φ.map (X.obj.p ⊗ₘ Y.obj.p)) = Φ.map (X.obj.p ⊗ₘ Y.obj.p) := by
      rw [← hΦ.map_adjoint, DaggerKaroubi.adjoint_tensor, hp, hq]
    have hΦpq : d₂.adjoint (Φ.map X.obj.p ⊗ₘ Φ.map Y.obj.p) = Φ.map X.obj.p ⊗ₘ Φ.map Y.obj.p := by
      rw [DaggerKaroubi.adjoint_tensor, ← hΦ.map_adjoint, ← hΦ.map_adjoint, hp, hq]
    have hidem : Φ.map (X.obj.p ⊗ₘ Y.obj.p) ≫ Φ.map (X.obj.p ⊗ₘ Y.obj.p) = Φ.map (X.obj.p ⊗ₘ Y.obj.p) := by
      rw [← Φ.map_comp, tensorHom_comp_tensorHom, X.obj.idem, Y.obj.idem]
    have hidem' : (Φ.map X.obj.p ⊗ₘ Φ.map Y.obj.p) ≫ (Φ.map X.obj.p ⊗ₘ Φ.map Y.obj.p) =
        Φ.map X.obj.p ⊗ₘ Φ.map Y.obj.p := by
      rw [tensorHom_comp_tensorHom, ← Φ.map_comp, ← Φ.map_comp, X.obj.idem, Y.obj.idem]
    have hnat : Φ.map (X.obj.p ⊗ₘ Y.obj.p) ≫ δ Φ X.obj.X Y.obj.X =
        δ Φ X.obj.X Y.obj.X ≫ (Φ.map X.obj.p ⊗ₘ Φ.map Y.obj.p) :=
      (Functor.OplaxMonoidal.δ_natural Φ X.obj.p Y.obj.p).symm
    have key : (((Φ.map X.obj.p ⊗ₘ Φ.map Y.obj.p) ≫ μ Φ X.obj.X Y.obj.X) ≫ Φ.map (X.obj.p ⊗ₘ Y.obj.p)) ≫
        d₂.adjoint (((Φ.map X.obj.p ⊗ₘ Φ.map Y.obj.p) ≫ μ Φ X.obj.X Y.obj.X) ≫ Φ.map (X.obj.p ⊗ₘ Y.obj.p)) =
          Φ.map X.obj.p ⊗ₘ Φ.map Y.obj.p := by
      rw [d₂.adjoint_comp, d₂.adjoint_comp, hpq, hμ, hΦpq]
      simp only [Category.assoc]
      rw [reassoc_of% hidem, reassoc_of% hnat, Functor.Monoidal.μ_δ_assoc, hidem', hidem']
    change DaggerKaroubi.underlying _ (Functor.Monoidal.μIso (projectionLift d₁ d₂ Φ hΦ) X Y).hom ≫
        d₂.adjoint (DaggerKaroubi.underlying _ (Functor.Monoidal.μIso (projectionLift d₁ d₂ Φ hΦ) X Y).hom) =
      Φ.map X.obj.p ⊗ₘ Φ.map Y.obj.p
    rw [projectionLift_μ_f]
    exact key
  ε_unitary := by
    apply adjoint_eq_inv_of_isometry
    apply DaggerKaroubi.underlying_injective
    have hε : d₂.adjoint (ε Φ) = η Φ := by
      have h := hΦ.ε_unitary
      rwa [Functor.Monoidal.εIso_hom, Functor.Monoidal.εIso_inv] at h
    have key : (ε Φ ≫ Φ.map (𝟙 (𝟙_ Q₁))) ≫ d₂.adjoint (ε Φ ≫ Φ.map (𝟙 (𝟙_ Q₁))) = 𝟙 (𝟙_ Q₂) := by
      rw [Φ.map_id, Category.comp_id, hε, Functor.Monoidal.ε_η]
    change DaggerKaroubi.underlying _ (Functor.Monoidal.εIso (projectionLift d₁ d₂ Φ hΦ)).hom ≫
        d₂.adjoint (DaggerKaroubi.underlying _ (Functor.Monoidal.εIso (projectionLift d₁ d₂ Φ hΦ)).hom) = 𝟙 _
    rw [projectionLift_ε_f]
    exact key

/-- The inverse tensor comparison of the induced functor is the compressed inverse tensor comparison of the functor. -/
theorem projectionLift_δ_f (X Y : DaggerKaroubi d₁.toComplexDagger) :
    DaggerKaroubi.underlying _ (Functor.Monoidal.μIso (projectionLift d₁ d₂ Φ hΦ) X Y).inv =
      Φ.map (X.obj.p ⊗ₘ Y.obj.p) ≫ δ Φ X.obj.X Y.obj.X ≫ (Φ.map X.obj.p ⊗ₘ Φ.map Y.obj.p) := by
  have hμ : d₂.adjoint (μ Φ X.obj.X Y.obj.X) = δ Φ X.obj.X Y.obj.X := by
    have h := hΦ.μ_unitary X.obj.X Y.obj.X
    rwa [Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv] at h
  have hp : d₁.adjoint X.obj.p = X.obj.p := X.property
  have hq : d₁.adjoint Y.obj.p = Y.obj.p := Y.property
  have key : d₂.adjoint (((Φ.map X.obj.p ⊗ₘ Φ.map Y.obj.p) ≫ μ Φ X.obj.X Y.obj.X) ≫ Φ.map (X.obj.p ⊗ₘ Y.obj.p)) =
      Φ.map (X.obj.p ⊗ₘ Y.obj.p) ≫ δ Φ X.obj.X Y.obj.X ≫ (Φ.map X.obj.p ⊗ₘ Φ.map Y.obj.p) := by
    rw [d₂.adjoint_comp, d₂.adjoint_comp, ← hΦ.map_adjoint, DaggerKaroubi.adjoint_tensor,
      DaggerKaroubi.adjoint_tensor, ← hΦ.map_adjoint, ← hΦ.map_adjoint, hp, hq, hμ]
  rw [← (projectionLift_daggerTensor d₁ d₂ Φ hΦ).μ_unitary X Y]
  change d₂.adjoint (DaggerKaroubi.underlying _ (Functor.Monoidal.μIso (projectionLift d₁ d₂ Φ hΦ) X Y).hom) = _
  rw [projectionLift_μ_f]
  exact key

end SymPlGH.Evaluation.Ordinary.Palette
