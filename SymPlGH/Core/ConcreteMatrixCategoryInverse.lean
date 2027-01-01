module

public import SymPlGH.Core.AbelianOfGeneralizedInverses
public import SymPlGH.Core.DaggerMatrixHomInverse
public import Mathlib.CategoryTheory.Linear.Basic

/-!
# Generalized inverses from a faithful matrix read

A faithful linear read into finite matrices reflects the two inverse
equations. Dagger closure of the image supplies a morphism with the
exact polynomial inverse as its matrix, so the Karoubi envelope is
abelian if the original category has finite biproducts.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open CategoryTheory CategoryTheory.Limits
open scoped Matrix

variable {C : Type*} [Category C] [Preadditive C] [Linear ℂ C]
variable (index : C → Type*) [∀ X, Fintype (index X)] [∀ X, DecidableEq (index X)]
variable (read : ∀ X Y, (X ⟶ Y) →ₗ[ℂ] Matrix (index Y) (index X) ℂ)
variable (faithful : ∀ X Y, Function.Injective (read X Y))
variable (identityRead : ∀ X, read X X (𝟙 X) = 1)
variable (compositionRead : ∀ {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z),
  read X Z (f ≫ g) = read Y Z g * read X Y f)
variable (adjointInRange : ∀ {X Y} (f : X ⟶ Y), (read X Y f)ᴴ ∈ (read Y X).range)

include faithful identityRead compositionRead adjointInRange in
/-- The reverse morphism has the literal polynomial inverse as its
matrix. Both inverse equations then hold in the original category. -/
theorem exists_polynomialGeneralizedInverse_of_matrixRead {X Y : C} (f : X ⟶ Y) :
    ∃ (p : Polynomial ℂ) (g : Y ⟶ X),
      read Y X g = Polynomial.aeval ((read X Y f)ᴴ * read X Y f) p * (read X Y f)ᴴ ∧
      f ≫ g ≫ f = f ∧ g ≫ f ≫ g = g := by
  let homSpace (U V : C) := (read U V).range
  have identities (U : C) : 1 ∈ homSpace U U := ⟨𝟙 U, identityRead U⟩
  have composition {U V W : C} {a : Matrix (index V) (index U) ℂ}
      {b : Matrix (index W) (index V) ℂ}
      (ha : a ∈ homSpace U V) (hb : b ∈ homSpace V W) : b * a ∈ homSpace U W := by
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, rfl⟩ := hb
    exact ⟨x ≫ y, compositionRead x y⟩
  have adjoint {U V : C} {a : Matrix (index V) (index U) ℂ}
      (ha : a ∈ homSpace U V) : aᴴ ∈ homSpace V U := by
    obtain ⟨x, rfl⟩ := ha
    exact adjointInRange x
  obtain ⟨p, member, first, second, _⟩ := daggerClosedMatrixHom_exists_polynomialInverse
    index homSpace identities composition adjoint (read X Y f) ⟨f, rfl⟩
  obtain ⟨g, readInverse⟩ := member
  refine ⟨p, g, readInverse, ?_, ?_⟩
  · apply faithful X Y
    rw [compositionRead, compositionRead, readInverse]
    exact first
  · apply faithful Y X
    rw [compositionRead, compositionRead, readInverse]
    exact second

/-- A faithful dagger-closed concrete linear matrix category with
finite biproducts has an abelian idempotent completion. -/
@[instance_reducible]
def karoubiAbelianOfMatrixRead [HasFiniteBiproducts C] :
    Abelian (Idempotents.Karoubi C) := by
  apply karoubiAbelianOfGeneralizedInverses C
  intro X Y f
  obtain ⟨_, g, _, first, _⟩ :=
    exists_polynomialGeneralizedInverse_of_matrixRead index read faithful identityRead
      compositionRead adjointInRange f
  exact ⟨g, first⟩

end SymPlGH
