module

public import SymPlGH.Evaluation.Odd.Chains.WireCancel

/-!
# The balancing projection of `Mᵛ ⊗_E Y` is a self-adjoint idempotent (Lemma 15.16)

See Lemma 15.16 and its proof (the balanced product `P := Mᵛ ⊗_(E_p) (D M)`, where `d^* d` is the
projection that balances `Mᵛ M` over `E_p`).

For a dagger module `Y` over `E = M Mᵛ` with `d d^* = 1`:

* `balancing_whiskerLeft`: `1_M ⊗ bal = α⁻¹ (b^* b) α`, the balancing projection of `E ⊗_E Y` read
  through `M ⊗ Mᵛ`;
* `balancing_idem`, `balancing_adjoint`: the balancing projection of `Mᵛ ⊗_E Y` is idempotent and
  self-adjoint, so it has a splitting in every category with ranges of self-adjoint idempotents
  (the fields `P, ι, iso, range` of the probe).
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

variable {A : EndAlgebra d} {h : A.Laws} (Y : DaggerModule (A.toFrobenius h))

/-- Whiskering the balancing projection by `M` is the range projection of the action, conjugated by
    associators. -/
theorem balancing_whiskerLeft :
    A.M ◁ balancing Y = (α_ A.M A.Md Y.obj).inv ≫ (Y.act ≫ d.adjoint Y.act) ≫
      (α_ A.M A.Md Y.obj).hom := by
  rw [Y.act_projection, regBalancing_eq]
  simp

/-- **The balancing projection of `Mᵛ ⊗_E Y` is idempotent.** -/
theorem balancing_idem (he : A.EvNorm) : balancing Y ≫ balancing Y = balancing Y := by
  apply A.whiskerLeft_injective he
  rw [MonoidalCategory.whiskerLeft_comp, balancing_whiskerLeft]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc (d.adjoint Y.act) Y.act, Y.act_coisometry, Category.id_comp]

/-- **The balancing projection of `Mᵛ ⊗_E Y` is self-adjoint.** -/
theorem balancing_adjoint (he : A.EvNorm) : d.adjoint (balancing Y) = balancing Y := by
  apply A.whiskerLeft_injective he
  rw [← d.adjoint_whiskerLeft, balancing_whiskerLeft]
  simp only [d.adjoint_comp, d.adjoint_adjoint, adjoint_associator_inv, d.adjoint_associator,
    Category.assoc]

end EndAlgebra

end SymPlGH.Evaluation.Odd.Chains
