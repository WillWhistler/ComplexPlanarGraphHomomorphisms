module

public import SymPlGH.Evaluation.Odd.Chains.WireCancel

/-!
# The laws of the endomorphism algebra of a wire from its snakes (Lemma 15.16)

See Lemma 15.16 (`d := a^(-1/2) ev_M`, the product `1_M d 1_(Mᵛ)` of
`E_p = M Mᵛ` with unit `a^(1/2) coev_M`).

For `E = M Mᵛ` with the product contracting `Mᵛ M` by `d` and the unit `u`:
* `EndAlgebra.SnakeDual`: the snake identity of `d` and `u` on `Mᵛ`;
* `EndAlgebra.laws_of_snakes`: the two snakes and `d d^* = 1` (`EvNorm`) give the laws of a special
  dagger Frobenius algebra: associativity and the Frobenius law hold for every contraction, the
  unit laws are the two snakes and specialness is `d d^* = 1`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

namespace EndAlgebra

variable (A : EndAlgebra d)

/-- The snake identity of `d` and the unit `u` of `E` on the dual wire `Mᵛ`. -/
def SnakeDual : Prop :=
  (ρ_ A.Md).inv ≫ (A.Md ◁ A.unit) ≫ (α_ A.Md A.M A.Md).inv ≫ (A.ev ▷ A.Md) ≫ (λ_ A.Md).hom =
    𝟙 A.Md

/-- The multiplication of the endomorphism algebra `M ⊗ Mᵛ` is associative. -/
theorem mul_assoc' : (A.mul ▷ (A.M ⊗ A.Md)) ≫ A.mul =
    (α_ (A.M ⊗ A.Md) (A.M ⊗ A.Md) (A.M ⊗ A.Md)).hom ≫ ((A.M ⊗ A.Md) ◁ A.mul) ≫ A.mul := by
  have ex : (A.ev ▷ (A.Md ⊗ A.M)) ≫ (𝟙_ C ◁ A.ev) = ((A.Md ⊗ A.M) ◁ A.ev) ≫ (A.ev ▷ 𝟙_ C) :=
    (MonoidalCategory.whisker_exchange A.ev A.ev).symm
  have l : (A.mul ▷ (A.M ⊗ A.Md)) ≫ A.mul =
      𝟙 (((A.M ⊗ A.Md) ⊗ (A.M ⊗ A.Md)) ⊗ (A.M ⊗ A.Md)) ⊗≫
        (A.M ◁ (((A.ev ▷ (A.Md ⊗ A.M)) ≫ (𝟙_ C ◁ A.ev)) ▷ A.Md)) ⊗≫ 𝟙 (A.M ⊗ A.Md) := by
    unfold mul; monoidal
  have r : (α_ (A.M ⊗ A.Md) (A.M ⊗ A.Md) (A.M ⊗ A.Md)).hom ≫ ((A.M ⊗ A.Md) ◁ A.mul) ≫ A.mul =
      𝟙 (((A.M ⊗ A.Md) ⊗ (A.M ⊗ A.Md)) ⊗ (A.M ⊗ A.Md)) ⊗≫
        (A.M ◁ ((((A.Md ⊗ A.M) ◁ A.ev) ≫ (A.ev ▷ 𝟙_ C)) ▷ A.Md)) ⊗≫ 𝟙 (A.M ⊗ A.Md) := by
    unfold mul; monoidal
  rw [l, r, ex]

/-- The endomorphism algebra `M ⊗ Mᵛ` satisfies the Frobenius law. -/
theorem frobenius' : ((A.M ⊗ A.Md) ◁ d.adjoint A.mul) ≫
    (α_ (A.M ⊗ A.Md) (A.M ⊗ A.Md) (A.M ⊗ A.Md)).inv ≫ (A.mul ▷ (A.M ⊗ A.Md)) =
      A.mul ≫ d.adjoint A.mul := by
  have ex : ((A.Md ⊗ A.M) ◁ d.adjoint A.ev) ≫ (A.ev ▷ (A.Md ⊗ A.M)) =
      (A.ev ▷ 𝟙_ C) ≫ (𝟙_ C ◁ d.adjoint A.ev) :=
    MonoidalCategory.whisker_exchange A.ev (d.adjoint A.ev)
  have l : ((A.M ⊗ A.Md) ◁ d.adjoint A.mul) ≫
      (α_ (A.M ⊗ A.Md) (A.M ⊗ A.Md) (A.M ⊗ A.Md)).inv ≫ (A.mul ▷ (A.M ⊗ A.Md)) =
      𝟙 ((A.M ⊗ A.Md) ⊗ (A.M ⊗ A.Md)) ⊗≫
        (A.M ◁ ((((A.Md ⊗ A.M) ◁ d.adjoint A.ev) ≫ (A.ev ▷ (A.Md ⊗ A.M))) ▷ A.Md)) ⊗≫
        𝟙 ((A.M ⊗ A.Md) ⊗ (A.M ⊗ A.Md)) := by
    unfold mul
    simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
      adjoint_associator_inv, d.adjoint_leftUnitor]
    monoidal
  have r : A.mul ≫ d.adjoint A.mul =
      𝟙 ((A.M ⊗ A.Md) ⊗ (A.M ⊗ A.Md)) ⊗≫
        (A.M ◁ (((A.ev ▷ 𝟙_ C) ≫ (𝟙_ C ◁ d.adjoint A.ev)) ▷ A.Md)) ⊗≫
        𝟙 ((A.M ⊗ A.Md) ⊗ (A.M ⊗ A.Md)) := by
    unfold mul
    simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
      adjoint_associator_inv, d.adjoint_leftUnitor]
    monoidal
  rw [l, r, ex]

/-- **The laws of `E = M Mᵛ` from the two snakes and `d d^* = 1`** (Lemma 15.16). -/
theorem laws_of_snakes (hs : A.Snake) (hsd : A.SnakeDual) (he : A.EvNorm) : A.Laws where
  mul_assoc := A.mul_assoc'
  unit_mul := by
    have e : (λ_ (A.M ⊗ A.Md)).inv ≫ (A.unit ▷ (A.M ⊗ A.Md)) ≫ A.mul =
        ((λ_ A.M).inv ≫ (A.unit ▷ A.M) ≫ (α_ A.M A.Md A.M).hom ≫ (A.M ◁ A.ev) ≫
            (ρ_ A.M).hom) ▷ A.Md := by
      unfold mul; monoidal
    rw [e, hs, MonoidalCategory.id_whiskerRight]
  mul_unit := by
    have e : (ρ_ (A.M ⊗ A.Md)).inv ≫ ((A.M ⊗ A.Md) ◁ A.unit) ≫ A.mul =
        A.M ◁ ((ρ_ A.Md).inv ≫ (A.Md ◁ A.unit) ≫ (α_ A.Md A.M A.Md).inv ≫ (A.ev ▷ A.Md) ≫
          (λ_ A.Md).hom) := by
      unfold mul; monoidal
    rw [e, hsd, MonoidalCategory.whiskerLeft_id]
  special := by
    have e : d.adjoint A.mul ≫ A.mul =
        A.M ◁ ((λ_ A.Md).inv ≫ ((d.adjoint A.ev ≫ A.ev) ▷ A.Md) ≫ (λ_ A.Md).hom) := by
      unfold mul
      simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight,
        d.adjoint_associator, adjoint_associator_inv, d.adjoint_leftUnitor]
      monoidal
    rw [e, show d.adjoint A.ev ≫ A.ev = 𝟙 (𝟙_ C) from he]
    simp
  frobenius := A.frobenius'

end EndAlgebra

end SymPlGH.Evaluation.Odd.Chains
