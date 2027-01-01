module

public import SymPlGH.Decision.Spaces.Symmetric
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.LinearAlgebra.TensorProduct.Matrix

/-!
# The coordinate fibre of the generated maps

Lemma 43.1: a word is read on its coordinate vectors and a
generated map by its matrix (`coordinateFibre`). The tensor comparison sends
`x ⊗ y` to the Kronecker vector, so the reading is a monoidal functor, braided
for the coordinate swaps, faithful and linear.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces

open CategoryTheory MonoidalCategory
open scoped Matrix Kronecker TensorProduct
open OrderedCoordinateMatrix Word

variable {L : Type} {F : Alphabet L}

local notation "J[" X "]" => Index F.dim (Obj.word X)

namespace Obj

variable (F) in
/-- Read a word on its coordinate vectors. -/
abbrev coordinateFibre : Obj F ⥤ ModuleCat.{0} ℂ where
  obj X := ModuleCat.of ℂ (J[X] → ℂ)
  map f := ModuleCat.ofHom (Matrix.toLin' (read f))
  map_id X := by rw [read_id, Matrix.toLin'_one, ModuleCat.ofHom_id]
  map_comp f g := by rw [read_comp, Matrix.toLin'_mul, ModuleCat.ofHom_comp]

local notation "H" => coordinateFibre F

instance : (H).Faithful where
  map_injective := by
    intro X Y f g same
    exact read_injective (Matrix.toLin'.injective (congrArg ModuleCat.Hom.hom same))

instance : (H).Additive where
  map_add := by
    intro X Y f g
    apply ModuleCat.hom_ext
    change Matrix.toLin' (read (f + g)) = Matrix.toLin' (read f) + Matrix.toLin' (read g)
    rw [read_add, map_add]

instance : (H).Linear ℂ where
  map_smul := by
    intro X Y f r
    apply ModuleCat.hom_ext
    change Matrix.toLin' (read (r • f)) = r • Matrix.toLin' (read f)
    rw [read_smul, map_smul]

/-- The tensor comparison of coordinate vectors. -/
def coordinateTensorator (X Y : Obj F) :
    ((H).obj X ⊗[ℂ] (H).obj Y) ≃ₗ[ℂ] (H).obj (X ⊗ Y) :=
  ((Pi.basisFun ℂ J[X]).tensorProduct (Pi.basisFun ℂ J[Y])).equiv
    (Pi.basisFun ℂ (J[X] × J[Y])) (Equiv.refl _)

/-- The coordinate tensorator sends `x ⊗ y` to the product vector. -/
theorem coordinateTensorator_apply (X Y : Obj F) (x : J[X] → ℂ) (y : J[Y] → ℂ)
    (k : J[X] × J[Y]) : coordinateTensorator X Y (x ⊗ₜ[ℂ] y) k = x k.1 * y k.2 := by
  let B := (Pi.basisFun ℂ J[X]).tensorProduct (Pi.basisFun ℂ J[Y])
  change (Pi.basisFun ℂ (J[X] × J[Y])).repr (B.equiv (Pi.basisFun ℂ (J[X] × J[Y]))
    (Equiv.refl _) (x ⊗ₜ[ℂ] y)) k = _
  simp only [Module.Basis.equiv, LinearEquiv.trans_apply]
  change B.repr (x ⊗ₜ[ℂ] y) k = _
  rcases k with ⟨a, b⟩
  rw [Module.Basis.tensorProduct_repr_tmul_apply, Pi.basisFun_repr, Pi.basisFun_repr, smul_eq_mul]
  exact mul_comm _ _

/-- The permutation matrix of `e` acts on vectors by reindexing along `e⁻¹`. -/
theorem toLin'_ofEquiv_apply {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (v : α → ℂ) (k : β) : Matrix.toLin' (ofEquiv e) v k = v (e.symm k) := by
  rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single (e.symm k)]
  · simp [ofEquiv_apply]
  · intro a _ h
    have h' : ¬ k = e a := fun eq => h (by rw [eq, Equiv.symm_apply_apply])
    simp [ofEquiv_apply, h']
  · simp

theorem coordinateTensorator_natural {X Y U V : Obj F} (f : X ⟶ U) (g : Y ⟶ V) :
    ((H).map f ⊗ₘ (H).map g) ≫ (coordinateTensorator U V).toModuleIso.hom =
      (coordinateTensorator X Y).toModuleIso.hom ≫ (H).map (f ⊗ₘ g) := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x y
  change coordinateTensorator U V ((read f *ᵥ x) ⊗ₜ[ℂ] (read g *ᵥ y)) =
    (read f ⊗ₖ read g) *ᵥ coordinateTensorator X Y (x ⊗ₜ[ℂ] y)
  funext ⟨u, v⟩
  rw [coordinateTensorator_apply]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  erw [coordinateTensorator_apply]
  ring

/-- The unit comparison. -/
def coordinateUnit : ℂ ≃ₗ[ℂ] ((H).obj (𝟙_ (Obj F))) where
  toFun r := fun _ => r
  invFun x := x ()
  left_inv _ := rfl
  right_inv x := by funext u; cases u; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **The coordinate fibre is monoidal** (Lemma 43.1). -/
def coordinateCoreMonoidal : (H).CoreMonoidal where
  εIso := coordinateUnit.toModuleIso
  μIso X Y := (coordinateTensorator X Y).toModuleIso
  μIso_hom_natural_left := by
    intro X Y f Z
    have h := coordinateTensorator_natural f (𝟙 Z)
    rw [CategoryTheory.Functor.map_id, MonoidalCategory.tensorHom_id] at h
    exact h
  μIso_hom_natural_right := by
    intro X Y Z f
    have h := coordinateTensorator_natural (𝟙 Z) f
    rw [CategoryTheory.Functor.map_id, MonoidalCategory.id_tensorHom] at h
    exact h
  associativity := by
    intro X Y Z
    apply ModuleCat.hom_ext
    apply TensorProduct.ext_threefold
    intro x y z
    change Matrix.toLin' (ofEquiv (Equiv.prodAssoc J[X] J[Y] J[Z]))
        (coordinateTensorator (X ⊗ Y) Z (coordinateTensorator X Y (x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)) =
      coordinateTensorator X (Y ⊗ Z) (x ⊗ₜ[ℂ] coordinateTensorator Y Z (y ⊗ₜ[ℂ] z))
    funext ⟨a, b, c⟩
    erw [toLin'_ofEquiv_apply]
    erw [coordinateTensorator_apply, coordinateTensorator_apply, coordinateTensorator_apply,
      coordinateTensorator_apply]
    exact mul_assoc _ _ _
  left_unitality := by
    intro X
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro r x
    change r • x = Matrix.toLin' (ofEquiv (Equiv.uniqueProd J[X] Unit))
      (coordinateTensorator (𝟙_ (Obj F)) X (coordinateUnit r ⊗ₜ[ℂ] x))
    funext a
    erw [toLin'_ofEquiv_apply, coordinateTensorator_apply]
    rfl
  right_unitality := by
    intro X
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x r
    change r • x = Matrix.toLin' (ofEquiv (Equiv.prodUnique J[X] Unit))
      (coordinateTensorator X (𝟙_ (Obj F)) (x ⊗ₜ[ℂ] coordinateUnit r))
    funext a
    erw [toLin'_ofEquiv_apply, coordinateTensorator_apply]
    change r * x a = x a * r
    exact mul_comm _ _

instance : (H).Monoidal := coordinateCoreMonoidal.toMonoidal

/-- The tensor structure map of the coordinate fibre sends `x ⊗ y` to the product vector. -/
theorem coordinateFibre_μ_apply (X Y : Obj F) (x : J[X] → ℂ) (y : J[Y] → ℂ) (k : J[X] × J[Y]) :
    (Functor.LaxMonoidal.μ H X Y) (x ⊗ₜ[ℂ] y) k = x k.1 * y k.2 :=
  coordinateTensorator_apply X Y x y k

/-- **The coordinate fibre is braided** for the coordinate swaps. -/
@[instance_reducible]
def coordinateBraided (flips : F.HasLetterFlips) :
    letI := symmetric flips
    (H).Braided := by
  letI := symmetric flips
  refine { braided := fun X Y => ?_ }
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x y
  change Matrix.toLin' (ofEquiv (Equiv.prodComm J[X] J[Y])) (coordinateTensorator X Y (x ⊗ₜ[ℂ] y)) =
    coordinateTensorator Y X (y ⊗ₜ[ℂ] x)
  funext ⟨b, a⟩
  erw [toLin'_ofEquiv_apply, coordinateTensorator_apply, coordinateTensorator_apply]
  exact mul_comm _ _

end Obj

end SymPlGH.Decision.Spaces
