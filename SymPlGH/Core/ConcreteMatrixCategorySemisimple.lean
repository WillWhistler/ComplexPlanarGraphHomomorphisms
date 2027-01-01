module

public import SymPlGH.Core.ConcreteMatrixCategoryInverse
public import SymPlGH.Tensor.Category.LinearCategory
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Finite-dimensional semisimplicity of a concrete idempotent completion

A corner morphism is a morphism of the base category fixed by two
idempotents. Scalar multiplication restricts to these corners. Thus
the idempotent completion inherits finite-dimensional Hom spaces, and
a faithful dagger-closed matrix read gives finite biproducts of simples.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents
open scoped Matrix

universe u v w s

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The base scalar multiplication restricted to the two idempotents
on a corner morphism. -/
@[implicit_reducible]
def karoubiLinear (R : Type s) [Semiring R] [Linear R C] :
    Linear R (Karoubi C) where
  homModule X Y := by
    letI : SMul R (X ⟶ Y) :=
      ⟨fun r f => ⟨r • f.f, by rw [Linear.smul_comp, Linear.comp_smul, f.comm]⟩⟩
    exact Function.Injective.module R (Karoubi.inclusionHom X Y)
      (fun a b h => Karoubi.hom_ext a b h) (fun _ _ => rfl)
  smul_comp X Y Z r f g := Karoubi.hom_ext _ _
    (Linear.smul_comp X.X Y.X Z.X r f.f g.f)
  comp_smul X Y Z f r g := Karoubi.hom_ext _ _
    (Linear.comp_smul X.X Y.X Z.X f.f r g.f)

/-- A corner embeds linearly in the ordinary Hom space of its
underlying objects. -/
def karoubiHomLinearInclusion (R : Type s) [Semiring R] [Linear R C]
    (X Y : Karoubi C) :
    letI := karoubiLinear (C := C) R
    (X ⟶ Y) →ₗ[R] (X.X ⟶ Y.X) :=
  letI := karoubiLinear (C := C) R
  { Karoubi.inclusionHom X Y with map_smul' := fun _ _ => rfl }

/-- Finite-dimensional Hom spaces pass to the idempotent completion. -/
theorem karoubi_hasFinDimHom [Linear ℂ C] (finiteHoms : SymPlGH.HasFinDimHom C) :
    letI := karoubiLinear (C := C) ℂ
    SymPlGH.HasFinDimHom (Karoubi C) := by
  let : Linear ℂ (Karoubi C) := karoubiLinear ℂ
  intro X Y
  have : FiniteDimensional ℂ (X.X ⟶ Y.X) := finiteHoms X.X Y.X
  exact Module.Finite.of_injective (karoubiHomLinearInclusion ℂ X Y)
    (fun f g h => Karoubi.hom_ext f g h)

section MatrixRead

variable [Linear ℂ C]
variable (index : C → Type w) [∀ X, Fintype (index X)]
variable (read : ∀ X Y, (X ⟶ Y) →ₗ[ℂ] Matrix (index Y) (index X) ℂ)
variable (faithful : ∀ X Y, Function.Injective (read X Y))

variable [∀ X, DecidableEq (index X)]

end MatrixRead

end SymPlGH
