module

public import SymPlGH.Evaluation.Symmetric.Fibre
public import SymPlGH.Decision.Spaces.Fibre

/-!
# The braided fibre of a super fibre with trivial parities

Theorem 13.32: a faithful unitary tensor functor to ordinary finite
Hilbert spaces makes this symmetry the flip. When every parity of a unitary super fibre is
trivial, the super flip is the flip, and the coordinate spaces with the reading of arrows form a
braided, faithful, additive, linear functor into `ModuleCat` (`UnitarySuperFibre.toFunctor`). The
tensorator is the Kronecker comparison of coordinate vectors followed by the tensor structure `J`
(`kronEquiv`, `jequiv`); its laws are the laws of `J`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Symmetric SymPlGH.CompactOpening OrderedCoordinateMatrix
open scoped Matrix Kronecker TensorProduct

universe u v

section Kron

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- The Kronecker comparison of coordinate vectors. -/
def kronEquiv (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] :
    ((α → ℂ) ⊗[ℂ] (β → ℂ)) ≃ₗ[ℂ] (α × β → ℂ) :=
  ((Pi.basisFun ℂ α).tensorProduct (Pi.basisFun ℂ β)).equiv (Pi.basisFun ℂ (α × β)) (Equiv.refl _)

/-- The Kronecker equivalence sends a tensor product of vectors to the product of their entries. -/
theorem kronEquiv_apply (x : α → ℂ) (y : β → ℂ) (k : α × β) :
    kronEquiv α β (x ⊗ₜ[ℂ] y) k = x k.1 * y k.2 := by
  let B := (Pi.basisFun ℂ α).tensorProduct (Pi.basisFun ℂ β)
  change (Pi.basisFun ℂ (α × β)).repr (B.equiv (Pi.basisFun ℂ (α × β))
    (Equiv.refl _) (x ⊗ₜ[ℂ] y)) k = _
  simp only [Module.Basis.equiv, LinearEquiv.trans_apply]
  change B.repr (x ⊗ₜ[ℂ] y) k = _
  rcases k with ⟨a, b⟩
  rw [Module.Basis.tensorProduct_repr_tmul_apply, Pi.basisFun_repr, Pi.basisFun_repr, smul_eq_mul]
  exact mul_comm _ _

/-- The Kronecker equivalence intertwines tensors of matrix actions with the Kronecker product. -/
theorem kronEquiv_mulVec {α' β' : Type} [Fintype α'] [Fintype β'] [DecidableEq α']
    [DecidableEq β'] (A : Matrix α' α ℂ) (B : Matrix β' β ℂ) (x : α → ℂ) (y : β → ℂ) :
    kronEquiv α' β' ((A *ᵥ x) ⊗ₜ[ℂ] (B *ᵥ y)) = (A ⊗ₖ B) *ᵥ kronEquiv α β (x ⊗ₜ[ℂ] y) := by
  funext ⟨u, w⟩
  rw [kronEquiv_apply]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Finset.sum_mul_sum, kronEquiv_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Applying the permutation matrix of an equivalence to a vector reindexes it by the inverse
    equivalence. -/
theorem ofEquiv_mulVec_apply {γ : Type} [DecidableEq γ] (e : α ≃ γ) (v : α → ℂ) (k : γ) :
    (ofEquiv e *ᵥ v) k = v (e.symm k) := by
  have h := Decision.Spaces.Obj.toLin'_ofEquiv_apply e v k
  rwa [Matrix.toLin'_apply] at h

end Kron

end SymPlGH.Tensor.Symmetry

namespace SymPlGH.Evaluation.Symmetric.UnitarySuperFibre

open CategoryTheory MonoidalCategory
open SymPlGH.Tensor.Symmetry SymPlGH.CompactOpening OrderedCoordinateMatrix
open scoped Matrix Kronecker TensorProduct

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {d : MonoidalDagger C} (ω : UnitarySuperFibre C d)

/-- The coordinate vectors of an object and the reading of arrows. -/
def toFunctor : C ⥤ ModuleCat.{0} ℂ where
  obj X := ModuleCat.of ℂ (Fin (ω.n X) → ℂ)
  map f := ModuleCat.ofHom (Matrix.toLin' (ω.map f))
  map_id X := by rw [ω.map_id, Matrix.toLin'_one, ModuleCat.ofHom_id]
  map_comp f g := by rw [ω.map_comp, Matrix.toLin'_mul, ModuleCat.ofHom_comp]

local notation "H" => ω.toFunctor

instance : (H).Faithful where
  map_injective := by
    intro X Y f g same
    exact ω.injective (Matrix.toLin'.injective (congrArg ModuleCat.Hom.hom same))

instance : (H).Additive where
  map_add := by
    intro X Y f g
    apply ModuleCat.hom_ext
    change Matrix.toLin' (ω.map (f + g)) = Matrix.toLin' (ω.map f) + Matrix.toLin' (ω.map g)
    rw [map_add, map_add]

instance : (H).Linear ℂ where
  map_smul := by
    intro X Y f r
    apply ModuleCat.hom_ext
    change Matrix.toLin' (ω.map (r • f)) = r • Matrix.toLin' (ω.map f)
    rw [map_smul, map_smul]

/-- The tensor structure as a linear equivalence. -/
def jequiv (X Y : C) : (Fin (ω.n X) × Fin (ω.n Y) → ℂ) ≃ₗ[ℂ] (Fin (ω.n (X ⊗ Y)) → ℂ) :=
  LinearEquiv.ofLinearMap (Matrix.toLin' (ω.J X Y)) (Matrix.toLin' (ω.J X Y)ᴴ)
    (by rw [← Matrix.toLin'_mul, (ω.j_unitary X Y).2, Matrix.toLin'_one])
    (by rw [← Matrix.toLin'_mul, (ω.j_unitary X Y).1, Matrix.toLin'_one])

/-- The tensorator: Kronecker comparison, then `J`. -/
def tensorator (X Y : C) : ((H).obj X ⊗[ℂ] (H).obj Y) ≃ₗ[ℂ] (H).obj (X ⊗ Y) :=
  (kronEquiv (Fin (ω.n X)) (Fin (ω.n Y))).trans (ω.jequiv X Y)

/-- The single coordinate of the unit. -/
def unitIdx : Fin (ω.n (𝟙_ C)) := (finCongr ω.unit_dim).symm 0

/-- The fibre of the unit object has a single index. -/
theorem eq_unitIdx (i : Fin (ω.n (𝟙_ C))) : i = ω.unitIdx := by
  apply (finCongr ω.unit_dim).injective
  simp [unitIdx, Fin.fin_one_eq_zero ((finCongr ω.unit_dim) i)]

/-- The unit comparison. -/
def unitEquiv : ℂ ≃ₗ[ℂ] (H).obj (𝟙_ C) where
  toFun r := fun _ => r
  invFun x := x ω.unitIdx
  left_inv _ := rfl
  right_inv x := by
    funext i
    change x ω.unitIdx = x i
    rw [← ω.eq_unitIdx i]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem tensorator_natural {X Y U W : C} (f : X ⟶ U) (g : Y ⟶ W) :
    ((H).map f ⊗ₘ (H).map g) ≫ (ω.tensorator U W).toModuleIso.hom =
      (ω.tensorator X Y).toModuleIso.hom ≫ (H).map (f ⊗ₘ g) := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro (x : Fin (ω.n X) → ℂ) (y : Fin (ω.n Y) → ℂ)
  change ω.J U W *ᵥ kronEquiv _ _ ((ω.map f *ᵥ x) ⊗ₜ[ℂ] (ω.map g *ᵥ y)) =
    ω.map (f ⊗ₘ g) *ᵥ (ω.J X Y *ᵥ kronEquiv _ _ (x ⊗ₜ[ℂ] y))
  rw [kronEquiv_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ω.j_natural]

/-- **The coordinate functor is monoidal.** -/
def coreMonoidal : (H).CoreMonoidal where
  εIso := ω.unitEquiv.toModuleIso
  μIso X Y := (ω.tensorator X Y).toModuleIso
  μIso_hom_natural_left := by
    intro X Y f Z
    have h := ω.tensorator_natural f (𝟙 Z)
    simp only [CategoryTheory.Functor.map_id, MonoidalCategory.tensorHom_id] at h
    exact h
  μIso_hom_natural_right := by
    intro X Y Z f
    have h := ω.tensorator_natural (𝟙 Z) f
    simp only [CategoryTheory.Functor.map_id, MonoidalCategory.id_tensorHom] at h
    exact h
  associativity := by
    intro X Y Z
    apply ModuleCat.hom_ext
    apply TensorProduct.ext_threefold
    intro (x : Fin (ω.n X) → ℂ) (y : Fin (ω.n Y) → ℂ) (z : Fin (ω.n Z) → ℂ)
    change ω.map (α_ X Y Z).hom *ᵥ (ω.J (X ⊗ Y) Z *ᵥ
        kronEquiv _ _ ((ω.J X Y *ᵥ kronEquiv _ _ (x ⊗ₜ[ℂ] y)) ⊗ₜ[ℂ] z)) =
      ω.J X (Y ⊗ Z) *ᵥ kronEquiv _ _ (x ⊗ₜ[ℂ] (ω.J Y Z *ᵥ kronEquiv _ _ (y ⊗ₜ[ℂ] z)))
    have e1 := kronEquiv_mulVec (ω.J X Y) (1 : Matrix (Fin (ω.n Z)) (Fin (ω.n Z)) ℂ)
      (kronEquiv _ _ (x ⊗ₜ[ℂ] y)) z
    have e2 := kronEquiv_mulVec (1 : Matrix (Fin (ω.n X)) (Fin (ω.n X)) ℂ) (ω.J Y Z) x
      (kronEquiv _ _ (y ⊗ₜ[ℂ] z))
    simp only [Matrix.one_mulVec] at e1 e2
    rw [e1, e2]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ω.J_assoc,
      ← Matrix.mulVec_mulVec]
    congr 1
    funext ⟨a, b, c⟩
    erw [ofEquiv_mulVec_apply]
    simp only [kronEquiv_apply, Equiv.prodAssoc_symm_apply]
    exact mul_assoc _ _ _
  left_unitality := by
    intro X
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro (r : ℂ) (x : Fin (ω.n X) → ℂ)
    change r • x = ω.map (λ_ X).hom *ᵥ (ω.J (𝟙_ C) X *ᵥ kronEquiv _ _ ((fun _ => r : Fin (ω.n (𝟙_ C)) → ℂ) ⊗ₜ[ℂ] x))
    rw [Matrix.mulVec_mulVec, ω.J_unitLeft]
    funext a
    erw [ofEquiv_mulVec_apply]
    rw [kronEquiv_apply]
    rfl
  right_unitality := by
    intro X
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro (x : Fin (ω.n X) → ℂ) (r : ℂ)
    change r • x = ω.map (ρ_ X).hom *ᵥ (ω.J X (𝟙_ C) *ᵥ kronEquiv _ _ (x ⊗ₜ[ℂ] (fun _ => r : Fin (ω.n (𝟙_ C)) → ℂ)))
    rw [Matrix.mulVec_mulVec, ω.j_unitRight]
    funext a
    erw [ofEquiv_mulVec_apply]
    rw [kronEquiv_apply]
    change r * x a = x a * r
    exact mul_comm _ _

/-- The functor `H` is monoidal. -/
instance monoidal : (H).Monoidal := ω.coreMonoidal.toMonoidal

/-- The super flip of two identity matrices is the permutation matrix exchanging the factors. -/
theorem superFlipFin_one (m n : ℕ) :
    superFlipFin (1 : Matrix (Fin m) (Fin m) ℂ) (1 : Matrix (Fin n) (Fin n) ℂ) =
      ofEquiv (Equiv.prodComm (Fin m) (Fin n)) := by
  rw [superFlipFin, Matrix.one_kronecker_one, add_sub_cancel_right, ← two_smul ℂ (1 : Matrix _ _ ℂ),
    smul_smul]
  norm_num

/-- **With trivial parities the coordinate functor is braided.** -/
@[instance_reducible]
def braidedOf (hγ : ∀ X : C, ω.γ X = 1) : (H).Braided where
  braided X Y := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro (x : Fin (ω.n X) → ℂ) (y : Fin (ω.n Y) → ℂ)
    change ω.map (β_ X Y).hom *ᵥ (ω.J X Y *ᵥ kronEquiv _ _ (x ⊗ₜ[ℂ] y)) =
      ω.J Y X *ᵥ kronEquiv _ _ (y ⊗ₜ[ℂ] x)
    rw [Matrix.mulVec_mulVec, ω.braiding, hγ, hγ, superFlipFin_one, ← Matrix.mulVec_mulVec]
    congr 1
    funext ⟨b, a⟩
    erw [ofEquiv_mulVec_apply]
    simp only [kronEquiv_apply, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk]
    exact mul_comm _ _

end SymPlGH.Evaluation.Symmetric.UnitarySuperFibre
