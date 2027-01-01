module

public import SymPlGH.Literature.CompactOpeningStructuralPointed
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Set.Finite.List
public import SymPlGH.Tensor.Category.TensorPow
public import SymPlGH.Core.ListTensor
public import Mathlib.CategoryTheory.Retract
public import Mathlib.Data.Fintype.BigOperators

/-!
# Neutral word resolutions from a split generator

Split the tensor generator into homogeneous objects and distribute
the splittings over each tensor power. A neutral retract uses only
the neutral words because morphisms between distinct grades vanish.
-/

@[expose] public section

namespace SymPlGH.CompactOpening

open CategoryTheory Limits MonoidalCategory MonoidalPreadditive

universe u v w uN

namespace FiniteResolution

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Resolve a tensor product using the two finite splittings. -/
theorem tensor [MonoidalCategory C] [MonoidalPreadditive C]
    {I J : Type*} {L : I → C} {M : J → C} {X Y : C}
    (hX : FiniteResolution L X) (hY : FiniteResolution M Y) :
    FiniteResolution (fun a : I × J => L a.1 ⊗ M a.2) (X ⊗ Y) := by
  classical
  obtain ⟨n, l, p, e, total⟩ := hX
  obtain ⟨m, l', p', e', total'⟩ := hY
  refine ofFintype (fun a : Fin n × Fin m => (l a.1, l' a.2))
    (fun a => p a.1 ⊗ₘ p' a.2) (fun a => e a.1 ⊗ₘ e' a.2) ?_
  simp only [tensorHom_comp_tensorHom, Fintype.sum_prod_type, ← tensor_sum,
    total', ← sum_tensor, total, id_tensorHom_id]

variable [MonoidalCategory C] [MonoidalPreadditive C]
  {A : Type v} {B : A → C} {V : C}

end FiniteResolution

namespace StructuralGrading

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C] [LeftRigidCategory C]
variable {Γ : Type w} [AddCommGroup Γ] {A : Type v}
variable (G : StructuralGrading C (Multiplicative Γ)) (grade : A → Γ) (B : A → C)

variable {N : Type uN} [Category.{v} N] [MonoidalCategory N] [BraidedCategory N]
  [Preadditive N] [HasFiniteBiproducts N] [BraidedCategory C] [HasFiniteBiproducts C]
  [Finite A] [Fintype Γ]

end StructuralGrading

end SymPlGH.CompactOpening
