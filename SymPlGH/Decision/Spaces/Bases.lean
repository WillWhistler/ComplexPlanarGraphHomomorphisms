module

public import SymPlGH.Decision.Spaces.Completion
public import SymPlGH.Literature.NeutralReconstructionGroup
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Orthonormal coordinates on the ranges

Lemma 43.1 and Section 13 (unitary coordinates). Each
range carries an orthonormal basis for the standard inner product
(`fibreBasis`). In these bases the fibre reads the dagger as the conjugate
transpose (`fibre_preserves`), the tensor comparisons are unitary
(`fibre_unitaryTensor`) and the unit pairing is the standard one
(`fibre_unitRead`): the hypotheses of the reconstruction.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces

open CategoryTheory MonoidalCategory Idempotents ComplexDagger NeutralReconstruction
open scoped Matrix Kronecker TensorProduct InnerProductSpace
open Word

section Orthonormal

variable {ι : Type*} [Fintype ι]

/-- Orthonormality of a family of coordinate vectors for the standard inner product. -/
def IsOrthonormal {d : Type*} [DecidableEq d] (v : d → ι → ℂ) : Prop :=
  ∀ i j, star (v i) ⬝ᵥ v j = if i = j then 1 else 0

/-- Every subspace of coordinate vectors has an orthonormal basis. -/
theorem exists_orthonormalBasis (V : Submodule ℂ (ι → ℂ)) :
    ∃ (d : ℕ) (b : Module.Basis (Fin d) ℂ V), IsOrthonormal (fun i => (b i : ι → ℂ)) := by
  classical
  let e : EuclideanSpace ℂ ι ≃ₗ[ℂ] (ι → ℂ) := WithLp.linearEquiv 2 ℂ (ι → ℂ)
  let V' : Submodule ℂ (EuclideanSpace ℂ ι) := V.comap (e : EuclideanSpace ℂ ι →ₗ[ℂ] (ι → ℂ))
  have hV : V'.map (e : EuclideanSpace ℂ ι →ₗ[ℂ] (ι → ℂ)) = V :=
    Submodule.map_comap_eq_of_surjective e.surjective V
  let φ : V' ≃ₗ[ℂ] V := e.ofSubmodules V' V hV
  let ob := stdOrthonormalBasis ℂ V'
  refine ⟨_, ob.toBasis.map φ, fun i j => ?_⟩
  have hv (k) : ((ob.toBasis.map φ) k : ι → ℂ) = WithLp.ofLp ((ob k : V') : EuclideanSpace ℂ ι) := by
    simp only [Module.Basis.map_apply, OrthonormalBasis.coe_toBasis]
    rfl
  show star (((ob.toBasis.map φ) i : ι → ℂ)) ⬝ᵥ ((ob.toBasis.map φ) j : ι → ℂ) = _
  rw [hv, hv, dotProduct_comm]
  have inner := orthonormal_iff_ite.mp ob.orthonormal i j
  rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct] at inner
  exact inner

variable {d : Type*} [Fintype d] [DecidableEq d] {V : Submodule ℂ (ι → ℂ)}
  (b : Module.Basis d ℂ V) (hb : IsOrthonormal (fun i => (b i : ι → ℂ)))

include hb in
/-- Coordinates in an orthonormal basis are inner products. -/
theorem repr_eq_dotProduct (u : V) (k : d) :
    b.repr u k = star (b k : ι → ℂ) ⬝ᵥ (u : ι → ℂ) := by
  conv_rhs => rw [← b.sum_repr u]
  simp only [Submodule.coe_sum, Submodule.coe_smul, dotProduct_sum, dotProduct_smul, hb k,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

include hb in
/-- **Parseval** in an orthonormal basis of a subspace. -/
theorem dotProduct_eq_sum (u v : V) :
    star (u : ι → ℂ) ⬝ᵥ (v : ι → ℂ) = ∑ k, star (b.repr u k) * b.repr v k := by
  have hb' : ∀ i j, star (b i : ι → ℂ) ⬝ᵥ (b j : ι → ℂ) = if i = j then 1 else 0 := hb
  conv_lhs => rw [← b.sum_repr u, ← b.sum_repr v]
  simp only [Submodule.coe_sum, Submodule.coe_smul, star_sum, star_smul, sum_dotProduct,
    dotProduct_sum, smul_dotProduct, dotProduct_smul, hb', smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [mul_comm]

end Orthonormal

variable {n : ℕ} {G : Word Bool → Word Bool → Type}
  {t : ∀ {X Y : Word Bool}, G X Y → Mat (fun _ => n) X Y}

local notation "S" => ordinary n G t
local notation "C" => Comp n G t
local notation "F" => fibre n G t
local notation "I[" X "]" => Index (fun _ : Bool => n) (Obj.word (Karoubi.X (ObjectProperty.FullSubcategory.obj X)))

/-- The coordinate vector of a fibre element. -/
abbrev vec {X : C} (x : (F).obj X) : I[X] → ℂ := x.val

/-- The coordinate vector of the image of `x` under `f` is the matrix of `f` applied to the
    coordinate vector of `x`. -/
theorem vec_map {X Y : C} (f : X ⟶ Y) (x : (F).obj X) :
    vec ((F).map f x) = Obj.read f.hom.f *ᵥ vec x := rfl

/-- Fibre elements with the same coordinate vector are equal. -/
theorem vec_ext {X : C} {x y : (F).obj X} (h : vec x = vec y) : x = y := Subtype.ext h

/-- The dimension of the fibre of a range. -/
def fibreDim (X : C) : ℕ := (exists_orthonormalBasis (physicalCornerRange (Obj.coordinateFibre S) X.obj)).choose

/-- An orthonormal basis of the fibre of a range. -/
def fibreBasis (X : C) : Module.Basis (Fin (fibreDim X)) ℂ ((F).obj X) :=
  (exists_orthonormalBasis (physicalCornerRange (Obj.coordinateFibre S) X.obj)).choose_spec.choose

/-- The fibre basis is orthonormal. -/
theorem fibreBasis_orthonormal (X : C) : IsOrthonormal (fun i => vec (fibreBasis X i)) :=
  (exists_orthonormalBasis (physicalCornerRange (Obj.coordinateFibre S) X.obj)).choose_spec.choose_spec

/-- The coordinates of `u` in the fibre basis are its inner products with the basis vectors. -/
theorem fibreBasis_repr (X : C) (u : (F).obj X) (k : Fin (fibreDim X)) :
    (fibreBasis X).repr u k = star (vec (fibreBasis X k)) ⬝ᵥ vec u :=
  repr_eq_dotProduct (fibreBasis X) (fibreBasis_orthonormal X) u k

/-- Parseval's identity for the fibre basis. -/
theorem fibre_parseval (X : C) (u v : (F).obj X) :
    star (vec u) ⬝ᵥ vec v = ∑ k, star ((fibreBasis X).repr u k) * (fibreBasis X).repr v k :=
  dotProduct_eq_sum (fibreBasis X) (fibreBasis_orthonormal X) u v

/-- The physical reading of `f` in the fibre bases has entries the inner products of basis vectors
    with their images. -/
theorem physicalMapRead_apply {X Y : C} (f : X ⟶ Y) (i : Fin (fibreDim Y)) (j : Fin (fibreDim X)) :
    physicalMapRead F (fibreBasis X) (fibreBasis Y) f i j =
      star (vec (fibreBasis Y i)) ⬝ᵥ (Obj.read f.hom.f *ᵥ vec (fibreBasis X j)) := by
  rw [physicalMapRead, LinearMap.toMatrix_apply, fibreBasis_repr]
  rfl

/-- **The fibre reads the dagger as the conjugate transpose.** -/
theorem fibre_preserves {X Y : C} (f : X ⟶ Y) :
    physicalMapRead F (fibreBasis Y) (fibreBasis X) ((compDagger (n := n) (G := G) (t := t)).adjoint f) =
      (physicalMapRead F (fibreBasis X) (fibreBasis Y) f)ᴴ := by
  ext i j
  rw [Matrix.conjTranspose_apply, physicalMapRead_apply, physicalMapRead_apply]
  change star (vec (fibreBasis X i)) ⬝ᵥ ((Obj.read f.hom.f)ᴴ *ᵥ vec (fibreBasis Y j)) =
    star (star (vec (fibreBasis Y j)) ⬝ᵥ (Obj.read f.hom.f *ᵥ vec (fibreBasis X i)))
  simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply, star_sum,
    star_mul, star_star, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  erw [Matrix.conjTranspose_apply]
  ring

/-- The coordinate vector of the tensor of two fibre elements is the product of their coordinate
    vectors. -/
theorem vec_μ (X Y : C) (x : (F).obj X) (y : (F).obj Y) (a : I[X]) (b : I[Y]) :
    vec (Functor.LaxMonoidal.μ F X Y (x ⊗ₜ[ℂ] y)) (a, b) = vec x a * vec y b := by
  have hμ : Functor.LaxMonoidal.μ F X Y =
      Functor.LaxMonoidal.μ (physicalCornerRealization (Obj.coordinateFibre S)) X.obj Y.obj := by
    simp only [Functor.LaxMonoidal.comp_μ, ObjectProperty.ι_μ, CategoryTheory.Functor.map_id,
      Category.comp_id]
    rfl
  rw [hμ]
  exact Obj.coordinateFibre_μ_apply X.obj.X Y.obj.X x.val y.val (a, b)

/-- The inner product of two product vectors is the product of the inner products. -/
theorem dotProduct_kron {α β : Type*} [Fintype α] [Fintype β] (u u' : α → ℂ) (v v' : β → ℂ) :
    star (fun p : α × β => u p.1 * v p.2) ⬝ᵥ (fun p : α × β => u' p.1 * v' p.2) =
      (star u ⬝ᵥ u') * (star v ⬝ᵥ v') := by
  simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, star_mul, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **Unitary tensor comparisons.** -/
theorem fibre_unitaryTensor (X Y : C) :
    (tensoratorMatrix F fibreBasis X Y)ᴴ * tensoratorMatrix F fibreBasis X Y = 1 := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  have read (p : Fin (fibreDim X) × Fin (fibreDim Y)) (k) :
      tensoratorMatrix F fibreBasis X Y k p =
        (fibreBasis (X ⊗ Y)).repr (Functor.LaxMonoidal.μ F X Y
          (fibreBasis X p.1 ⊗ₜ[ℂ] fibreBasis Y p.2)) k := by
    rw [tensoratorMatrix, LinearMap.toMatrix_apply, Module.Basis.tensorProduct_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, read]
  rw [← fibre_parseval]
  have hv (p q) : vec (Functor.LaxMonoidal.μ F X Y (fibreBasis X p ⊗ₜ[ℂ] fibreBasis Y q)) =
      fun r : I[X] × I[Y] => vec (fibreBasis X p) r.1 * vec (fibreBasis Y q) r.2 :=
    funext fun r => vec_μ X Y _ _ r.1 r.2
  rw [hv, hv]
  refine (dotProduct_kron (vec (fibreBasis X i)) (vec (fibreBasis X i')) (vec (fibreBasis Y j))
    (vec (fibreBasis Y j'))).trans ?_
  rw [fibreBasis_orthonormal, fibreBasis_orthonormal, Matrix.one_apply]
  by_cases h₁ : i = i' <;> by_cases h₂ : j = j' <;> simp [h₁, h₂]

/-- The coordinate vector of the unit structure map at `r` is `r`. -/
theorem vec_ε (r : ℂ) (u : Unit) : vec (Functor.LaxMonoidal.ε F r) u = r := by
  have hε : Functor.LaxMonoidal.ε F =
      Functor.LaxMonoidal.ε (physicalCornerRealization (Obj.coordinateFibre S)) := by
    simp only [Functor.LaxMonoidal.comp_ε, ObjectProperty.ι_ε, CategoryTheory.Functor.map_id,
      Category.comp_id]
  rw [hε]
  cases u
  exact congrFun (physicalCornerUnitIso_apply_val (Obj.coordinateFibre S) r) ()

/-- The counit of the fibre functor reads a vector of the unit at its only coordinate. -/
theorem η_fibre (v : (F).obj (𝟙_ C)) : (Functor.OplaxMonoidal.η F v : ℂ) = vec v () := by
  have hv : v = Functor.LaxMonoidal.ε F (vec v ()) := by
    apply vec_ext
    funext u
    cases u
    rw [vec_ε]
  conv_lhs => rw [hv]
  change ((Functor.LaxMonoidal.ε F ≫ Functor.OplaxMonoidal.η F) (vec v ()) : ℂ) = _
  rw [Functor.Monoidal.ε_η]
  rfl

/-- **The unit pairing is the standard one.** -/
theorem fibre_unitRead (v : (F).obj (𝟙_ C)) :
    (Functor.OplaxMonoidal.η F v : ℂ) =
      star ((fibreBasis (𝟙_ C)).equivFun (Functor.LaxMonoidal.ε F (1 : ℂ))) ⬝ᵥ
        (fibreBasis (𝟙_ C)).equivFun v := by
  rw [η_fibre]
  simp only [dotProduct, Pi.star_apply, Module.Basis.equivFun_apply]
  rw [← fibre_parseval, show vec (Functor.LaxMonoidal.ε F (1 : ℂ)) = fun _ => 1 from
    funext (vec_ε 1)]
  simp only [dotProduct, Pi.star_apply, star_one, one_mul]
  exact (Fintype.sum_unique _).symm

end SymPlGH.Decision.Spaces
