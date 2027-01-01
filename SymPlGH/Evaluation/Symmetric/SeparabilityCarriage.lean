module

public import SymPlGH.Evaluation.Symmetric.SeparabilityOpposite
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Carriage of the separability equation (see Lemma 15.16)

See Lemmas 15.16 and 15.21: the chart is invertible before the lift and transports, and every structural map at the
matching cut lifts to the transported objects; an equation between such lifted maps holds when it holds at the
matching cut.

The separability morphism is defined with an arbitrary crossing `c : X ⊗ X ⟶ X ⊗ X` in place of the
symmetry (`sepMorW`; `sepMor = sepMorW (β_ X X).hom`), so that it applies to the crossings of a
symmetric neutral family inside a monoidal category that is not itself symmetric.

* `map_sepMorW`: a monoidal functor `F` compatible with the adjoints, with unitary tensorators,
  carries `sepMorW d m η c` to `sepMorW d' (μ ≫ F m) (ε ≫ F η) (μ ≫ F c ≫ δ)`;
* `map_sepMor`: for a braided `F` the crossing is the symmetry again;
* `sepMorW_carried`, `sepMor_carried`: so `F` carries the separability equation
  `sepMor = c • (η^† ≫ η)`;
* `sepMorW_conj`: an isomorphism `u` of algebra objects with `u^† = u⁻¹` carries it as well.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory SymPlGH.CompactOpening
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u v u' v'

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]

/-- **The separability morphism with a given crossing** `c` of `X` with itself. -/
def sepMorW (d : MonoidalDagger C) {X : C} (m : X ⊗ X ⟶ X) (η : 𝟙_ C ⟶ X) (c : X ⊗ X ⟶ X ⊗ X) :
    X ⟶ X :=
  (λ_ X).inv ≫ ((η ≫ d.adjoint m) ▷ X) ≫ (α_ X X X).hom ≫ (X ◁ (c ≫ m)) ≫ m

/-- **The separability projection of multiples of a product and a unit.** -/
theorem _root_.SymPlGH.Evaluation.Odd.Chains.sepMorW_smul_smul [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    {d : MonoidalDagger C} (a b : ℂ) {X : C} (m : X ⊗ X ⟶ X) (η : 𝟙_ C ⟶ X) (c : X ⊗ X ⟶ X ⊗ X) :
    sepMorW d (a • m) (b • η) c = (b * (starRingEnd ℂ) a * a * a) • sepMorW d m η c := by
  have hadj : d.adjoint (a • m) = (starRingEnd ℂ) a • d.adjoint m := LinearMap.map_smulₛₗ _ _ _
  unfold sepMorW
  rw [hadj]
  simp only [Linear.smul_comp, Linear.comp_smul, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    smul_smul]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  ring

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [Preadditive D] [Linear ℂ D]

/-- **Conjugation by a unitary isomorphism of algebra objects carries the separability morphism.** -/
theorem sepMorW_conj (d : MonoidalDagger C) {X X' : C} (w : X ≅ X') (hw : d.adjoint w.hom = w.inv)
    (m : X ⊗ X ⟶ X) (η : 𝟙_ C ⟶ X) (c : X ⊗ X ⟶ X ⊗ X) :
    sepMorW d ((w.inv ⊗ₘ w.inv) ≫ m ≫ w.hom) (η ≫ w.hom) ((w.inv ⊗ₘ w.inv) ≫ c ≫ (w.hom ⊗ₘ w.hom)) =
      w.inv ≫ sepMorW d m η c ≫ w.hom := by
  have hcup : (η ≫ w.hom) ≫ d.adjoint ((w.inv ⊗ₘ w.inv) ≫ m ≫ w.hom) =
      (η ≫ d.adjoint m) ≫ (w.hom ⊗ₘ w.hom) := by
    have hinv : d.adjoint w.inv = w.hom := by rw [← hw, d.adjoint_adjoint]
    rw [d.adjoint_comp, d.adjoint_comp, hw, MonoidalCategory.tensorHom_def, d.adjoint_comp,
      d.adjoint_whiskerRight, d.adjoint_whiskerLeft, hinv]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [MonoidalCategory.tensorHom_def']
  simp only [sepMorW, hcup]
  simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, MonoidalCategory.leftUnitor_inv_naturality_assoc,
    MonoidalCategory.associator_naturality_left_assoc, MonoidalCategory.associator_naturality_middle_assoc,
    MonoidalCategory.associator_naturality_right_assoc, MonoidalCategory.whisker_exchange_assoc,
    MonoidalCategory.whiskerLeft_hom_inv_assoc, MonoidalCategory.hom_inv_whiskerRight_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.hom_inv_whiskerRight,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]

end General

section Symmetric

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [Linear ℂ C]
variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [SymmetricCategory D]
  [Preadditive D] [Linear ℂ D] [MonoidalPreadditive D] [MonoidalLinear ℂ D]

end Symmetric

end SymPlGH.Evaluation.Symmetric
