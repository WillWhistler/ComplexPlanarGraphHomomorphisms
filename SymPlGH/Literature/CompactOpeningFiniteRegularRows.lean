module

public import SymPlGH.Core.DaggerMatrixHomInverse
public import SymPlGH.Literature.CompactOpeningRegularRepresentation
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Generalized inverses from finite regular rows

The regular action on a finite row is already a linear dagger
representation. Faithfulness at the row's source reflects the first
Moore–Penrose equation, as required for semisimplicity after splitting
idempotents.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.ComplexDagger.RowState

open CategoryTheory
open scoped InnerProductSpace Matrix

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
variable {d : ComplexDagger C} {P X Y Z : C} (h : RowState d P)

@[simp]
theorem CompactOpeningFiniteRegularRows.right_id (X : C) : h.right (𝟙 X) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  obtain ⟨f, rfl⟩ := (h.vector X).surjective x
  simp only [right_vector, Category.comp_id, LinearMap.id_apply]
open CompactOpeningFiniteRegularRows

private theorem right_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    h.right (f ≫ g) = h.right g ∘ₗ h.right f := by
  apply LinearMap.ext
  intro x
  obtain ⟨a, rfl⟩ := (h.vector X).surjective x
  simp only [right_vector, LinearMap.comp_apply, Category.assoc]

private def rightLinear (X Y : C) : (X ⟶ Y) →ₗ[ℂ] (h.Vectors X →ₗ[ℂ] h.Vectors Y) where
  toFun := h.right
  map_add' f g := by
    apply LinearMap.ext
    intro x
    obtain ⟨a, rfl⟩ := (h.vector X).surjective x
    simp only [right_vector, LinearMap.add_apply, Preadditive.comp_add, map_add]
  map_smul' z f := by
    apply LinearMap.ext
    intro x
    obtain ⟨a, rfl⟩ := (h.vector X).surjective x
    simp only [RingHom.id_apply, right_vector, LinearMap.smul_apply, Linear.comp_smul, map_smul]

private theorem right_adjoint [FiniteDimensional ℂ (h.Vectors X)] [FiniteDimensional ℂ (h.Vectors Y)]
    (f : X ⟶ Y) : h.right (d.adjoint f) = LinearMap.adjoint (h.right f) := by
  apply LinearMap.eq_adjoint_iff _ _ |>.mpr
  intro x y
  obtain ⟨a, rfl⟩ := (h.vector Y).surjective x
  obtain ⟨b, rfl⟩ := (h.vector X).surjective y
  simp only [right_vector, inner_vector, d.adjoint_comp, d.adjoint_adjoint, Category.assoc]

private theorem right_injective_at_source (hX : RowState d X) :
    Function.Injective (fun f : X ⟶ Y => hX.right f) := by
  intro f g eq
  have atId := congrArg (fun A : hX.Vectors X →ₗ[ℂ] hX.Vectors Y => A (hX.vector X (𝟙 X))) eq
  simpa only [right_vector, Category.id_comp, (hX.vector Y).injective.eq_iff] using atId

/-- Finite-dimensional Hom spaces and a faithful positive state on
the row at the source give an actual reverse arrow with `f ≫ g ≫ f = f`. -/
theorem exists_generalizedInverse (hX : RowState d X)
    (finite : ∀ Y, FiniteDimensional ℂ (X ⟶ Y)) (f : X ⟶ Y) :
    ∃ g : Y ⟶ X, f ≫ g ≫ f = f := by
  classical
  let (Z : C) : FiniteDimensional ℂ (hX.Vectors Z) :=
    letI := finite Z
    Module.Finite.of_surjective (hX.vector Z).toLinearMap (hX.vector Z).surjective
  let index (Z : C) := Fin (Module.finrank ℂ (hX.Vectors Z))
  let basis (Z : C) : OrthonormalBasis (index Z) ℂ (hX.Vectors Z) := stdOrthonormalBasis ℂ _
  let read (A B : C) :=
    (LinearMap.toMatrix (basis A).toBasis (basis B).toBasis).toLinearMap.comp (hX.rightLinear A B)
  have readId (A : C) : read A A (𝟙 A) = 1 := by
    change LinearMap.toMatrix _ _ (hX.right (𝟙 A)) = 1
    rw [right_id, LinearMap.toMatrix_id]
  have readComp {A B D : C} (a : A ⟶ B) (b : B ⟶ D) :
      read A D (a ≫ b) = read B D b * read A B a := by
    change LinearMap.toMatrix (basis A).toBasis (basis D).toBasis (hX.right (a ≫ b)) = _
    rw [right_comp, LinearMap.toMatrix_comp _ (basis B).toBasis _]
    rfl
  have readAdjoint {A B : C} (a : A ⟶ B) : read B A (d.adjoint a) = (read A B a)ᴴ := by
    change LinearMap.toMatrix _ _ (hX.right (d.adjoint a)) = _
    rw [right_adjoint, LinearMap.toMatrix_adjoint (basis A) (basis B)]
    rfl
  let space (A B : C) := (read A B).range
  have identityIn (A : C) : (1 : Matrix (index A) (index A) ℂ) ∈ space A A := ⟨𝟙 A, readId A⟩
  have composeIn {A B D : C} {a : Matrix (index B) (index A) ℂ} {b : Matrix (index D) (index B) ℂ}
      (ha : a ∈ space A B) (hb : b ∈ space B D) : b * a ∈ space A D := by
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    exact ⟨a ≫ b, readComp a b⟩
  have adjointIn {A B : C} {a : Matrix (index B) (index A) ℂ} (ha : a ∈ space A B) : aᴴ ∈ space B A := by
    obtain ⟨a, rfl⟩ := ha
    exact ⟨d.adjoint a, readAdjoint a⟩
  obtain ⟨p, ⟨g, hg⟩, first, _⟩ := daggerClosedMatrixHom_exists_polynomialInverse
    index space identityIn composeIn adjointIn (read X Y f) ⟨f, rfl⟩
  refine ⟨g, hX.right_injective_at_source ((LinearMap.toMatrix (basis X).toBasis (basis Y).toBasis).injective ?_)⟩
  change read X Y (f ≫ g ≫ f) = read X Y f
  rw [readComp, readComp, hg]
  exact first

end SymPlGH.ComplexDagger.RowState
