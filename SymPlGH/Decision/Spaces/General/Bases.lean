module

public import SymPlGH.Decision.Spaces.General.Ranges
public import SymPlGH.Decision.Spaces.Bases

/-!
# Orthonormal coordinates on the ranges of an alphabet

Lemma 43.1 and Section 13 (unitary coordinates), for a `RangeAlphabet`. Each
range carries an orthonormal basis for the standard inner product (`fibreBasis`). In these bases
the fibre reads the dagger as the conjugate transpose (`fibre_preserves`), the tensor comparisons
are unitary (`fibre_unitaryTensor`) and the unit pairing is the standard one (`fibre_unitRead`).
For `A.F = ordinary n G t` these are the statements of `Decision.Spaces.Bases`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.General

open CategoryTheory MonoidalCategory Idempotents ComplexDagger NeutralReconstruction
open scoped Matrix Kronecker TensorProduct InnerProductSpace
open Word

variable {L : Type} {A : RangeAlphabet L}

local notation "S" => A.F
local notation "C" => Ranges A
local notation "𝔽" => fibre A
local notation "I[" X "]" => Index A.F.dim (Obj.word (Karoubi.X (ObjectProperty.FullSubcategory.obj X)))

/-- The coordinate vector of a fibre element. -/
abbrev vec {X : C} (x : (𝔽).obj X) : I[X] → ℂ := x.val

/-- The coordinate vector of the image of `x` under `f` is the matrix of `f` applied to the
    coordinate vector of `x`. -/
theorem vec_map {X Y : C} (f : X ⟶ Y) (x : (𝔽).obj X) :
    vec ((𝔽).map f x) = Obj.read f.hom.f *ᵥ vec x := rfl

/-- Fibre elements with the same coordinate vector are equal. -/
theorem vec_ext {X : C} {x y : (𝔽).obj X} (h : vec x = vec y) : x = y := Subtype.ext h

/-- The dimension of the fibre of a range. -/
def fibreDim (X : C) : ℕ := (exists_orthonormalBasis (physicalCornerRange (Obj.coordinateFibre S) X.obj)).choose

/-- An orthonormal basis of the fibre of a range. -/
def fibreBasis (X : C) : Module.Basis (Fin (fibreDim X)) ℂ ((𝔽).obj X) :=
  (exists_orthonormalBasis (physicalCornerRange (Obj.coordinateFibre S) X.obj)).choose_spec.choose

/-- The fibre basis is orthonormal. -/
theorem fibreBasis_orthonormal (X : C) : IsOrthonormal (fun i => vec (fibreBasis X i)) :=
  (exists_orthonormalBasis (physicalCornerRange (Obj.coordinateFibre S) X.obj)).choose_spec.choose_spec

/-- The coordinates of `u` in the fibre basis are its inner products with the basis vectors. -/
theorem fibreBasis_repr (X : C) (u : (𝔽).obj X) (k : Fin (fibreDim X)) :
    (fibreBasis X).repr u k = star (vec (fibreBasis X k)) ⬝ᵥ vec u :=
  repr_eq_dotProduct (fibreBasis X) (fibreBasis_orthonormal X) u k

/-- Parseval's identity for the fibre basis. -/
theorem fibre_parseval (X : C) (u v : (𝔽).obj X) :
    star (vec u) ⬝ᵥ vec v = ∑ k, star ((fibreBasis X).repr u k) * (fibreBasis X).repr v k :=
  dotProduct_eq_sum (fibreBasis X) (fibreBasis_orthonormal X) u v

/-- The physical reading of `f` in the fibre bases has entries the inner products of basis vectors
    with their images. -/
theorem physicalMapRead_apply {X Y : C} (f : X ⟶ Y) (i : Fin (fibreDim Y)) (j : Fin (fibreDim X)) :
    physicalMapRead 𝔽 (fibreBasis X) (fibreBasis Y) f i j =
      star (vec (fibreBasis Y i)) ⬝ᵥ (Obj.read f.hom.f *ᵥ vec (fibreBasis X j)) := by
  rw [physicalMapRead, LinearMap.toMatrix_apply, fibreBasis_repr]
  rfl

/-- **The fibre reads the dagger as the conjugate transpose.** -/
theorem fibre_preserves {X Y : C} (f : X ⟶ Y) :
    physicalMapRead 𝔽 (fibreBasis Y) (fibreBasis X) ((rangeDagger A).adjoint f) =
      (physicalMapRead 𝔽 (fibreBasis X) (fibreBasis Y) f)ᴴ := by
  ext i j
  rw [Matrix.conjTranspose_apply, physicalMapRead_apply, physicalMapRead_apply]
  change star (vec (fibreBasis X i)) ⬝ᵥ ((Obj.read f.hom.f)ᴴ *ᵥ vec (fibreBasis Y j)) =
    star (star (vec (fibreBasis Y j)) ⬝ᵥ (Obj.read f.hom.f *ᵥ vec (fibreBasis X i)))
  simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply, star_sum,
    star_mul, star_star, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- The coordinate vector of the tensor of two fibre elements is the product of their coordinate
    vectors. -/
theorem vec_μ (X Y : C) (x : (𝔽).obj X) (y : (𝔽).obj Y) (a : I[X]) (b : I[Y]) :
    vec (Functor.LaxMonoidal.μ 𝔽 X Y (x ⊗ₜ[ℂ] y)) (a, b) = vec x a * vec y b := by
  have hμ : Functor.LaxMonoidal.μ 𝔽 X Y =
      Functor.LaxMonoidal.μ (physicalCornerRealization (Obj.coordinateFibre S)) X.obj Y.obj := by
    simp only [Functor.LaxMonoidal.comp_μ, ObjectProperty.ι_μ, CategoryTheory.Functor.map_id,
      Category.comp_id]
    rfl
  rw [hμ]
  exact Obj.coordinateFibre_μ_apply X.obj.X Y.obj.X x.val y.val (a, b)

/-- The inner product of two product vectors is the product of the inner products. -/
alias dotProduct_kron := SymPlGH.Decision.Spaces.dotProduct_kron

/-- **Unitary tensor comparisons.** -/
theorem fibre_unitaryTensor (X Y : C) :
    (tensoratorMatrix 𝔽 fibreBasis X Y)ᴴ * tensoratorMatrix 𝔽 fibreBasis X Y = 1 := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  have read (p : Fin (fibreDim X) × Fin (fibreDim Y)) (k) :
      tensoratorMatrix 𝔽 fibreBasis X Y k p =
        (fibreBasis (X ⊗ Y)).repr (Functor.LaxMonoidal.μ 𝔽 X Y
          (fibreBasis X p.1 ⊗ₜ[ℂ] fibreBasis Y p.2)) k := by
    rw [tensoratorMatrix, LinearMap.toMatrix_apply, Module.Basis.tensorProduct_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, read]
  rw [← fibre_parseval]
  have hv (p q) : vec (Functor.LaxMonoidal.μ 𝔽 X Y (fibreBasis X p ⊗ₜ[ℂ] fibreBasis Y q)) =
      fun r : I[X] × I[Y] => vec (fibreBasis X p) r.1 * vec (fibreBasis Y q) r.2 :=
    funext fun r => vec_μ X Y _ _ r.1 r.2
  rw [hv, hv]
  refine (dotProduct_kron (vec (fibreBasis X i)) (vec (fibreBasis X i')) (vec (fibreBasis Y j))
    (vec (fibreBasis Y j'))).trans ?_
  rw [fibreBasis_orthonormal, fibreBasis_orthonormal, Matrix.one_apply]
  by_cases h₁ : i = i' <;> by_cases h₂ : j = j' <;> simp [h₁, h₂]

/-- The coordinate vector of the unit structure map at `r` is `r`. -/
theorem vec_ε (r : ℂ) (u : Unit) : vec (Functor.LaxMonoidal.ε 𝔽 r) u = r := by
  have hε : Functor.LaxMonoidal.ε 𝔽 =
      Functor.LaxMonoidal.ε (physicalCornerRealization (Obj.coordinateFibre S)) := by
    simp only [Functor.LaxMonoidal.comp_ε, ObjectProperty.ι_ε, CategoryTheory.Functor.map_id,
      Category.comp_id]
  rw [hε]
  cases u
  exact congrFun (physicalCornerUnitIso_apply_val (Obj.coordinateFibre S) r) ()

/-- The counit of the fibre functor reads a vector of the unit at its only coordinate. -/
theorem η_fibre (v : (𝔽).obj (𝟙_ C)) : (Functor.OplaxMonoidal.η 𝔽 v : ℂ) = vec v () := by
  have hv : v = Functor.LaxMonoidal.ε 𝔽 (vec v ()) := by
    apply vec_ext
    funext u
    cases u
    rw [vec_ε]
  conv_lhs => rw [hv]
  change ((Functor.LaxMonoidal.ε 𝔽 ≫ Functor.OplaxMonoidal.η 𝔽) (vec v ()) : ℂ) = _
  rw [Functor.Monoidal.ε_η]
  rfl

/-- **The unit pairing is the standard one.** -/
theorem fibre_unitRead (v : (𝔽).obj (𝟙_ C)) :
    (Functor.OplaxMonoidal.η 𝔽 v : ℂ) =
      star ((fibreBasis (𝟙_ C)).equivFun (Functor.LaxMonoidal.ε 𝔽 (1 : ℂ))) ⬝ᵥ
        (fibreBasis (𝟙_ C)).equivFun v := by
  rw [η_fibre]
  simp only [dotProduct, Pi.star_apply, Module.Basis.equivFun_apply]
  rw [← fibre_parseval, show vec (Functor.LaxMonoidal.ε 𝔽 (1 : ℂ)) = fun _ => 1 from
    funext (vec_ε 1)]
  simp only [dotProduct, Pi.star_apply, star_one, one_mul]
  exact (Fintype.sum_unique _).symm

end SymPlGH.Decision.Spaces.General
