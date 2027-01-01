module

public import SymPlGH.Decision.Spaces.Words.Closure

/-!
# The Gram identity for the pair criterion

See Lemma 43.6. Let `P` be resolved by orthogonal
grade projections `p_a`, `a` in a finite abelian group `Γ` of size `s`, and let
`m : P P → P` satisfy `m^* (p_c p_e) m = p_{c+e} / s` (the coisometry law of
`√s m_{c,e}` onto its summand). With `Π = ∑_a p_a p_{-a}` the projection onto
the pairs of total grade zero, `J = √s (Π 1_P)(1_P m^*)` is an isometry
(`pair_gram`): `J^* J = 1`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Words

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C)
variable {Γ : Type} [AddCommGroup Γ] [Fintype Γ] {X : C}

/-- The projection `Π = ∑_a p_a p_{-a}` onto pairs of total grade zero. -/
def gradeZeroPairs (p : Γ → (X ⟶ X)) : X ⊗ X ⟶ X ⊗ X := ∑ a, (p a ⊗ₘ p (-a))

/-- The map `J = (Π 1)(1 m^*)` of the pair criterion, without the factor `√s`. -/
def pairMap (p : Γ → (X ⟶ X)) (m : X ⊗ X ⟶ X) : X ⊗ X ⟶ (X ⊗ X) ⊗ X :=
  X ◁ d.adjoint m ≫ (α_ _ _ _).inv ≫ gradeZeroPairs p ▷ X

/-- **The Gram identity of the pair criterion**: `J J^* = s⁻¹`, so `√s J` is an isometry. -/
theorem pair_gram (p : Γ → (X ⟶ X)) (m : X ⊗ X ⟶ X)
    (idem : ∀ a, p a ≫ p a = p a) (selfAdj : ∀ a, d.adjoint (p a) = p a)
    (orth : ∀ a b, a ≠ b → p a ≫ p b = 0) (total : ∑ a, p a = 𝟙 X)
    (coiso : ∀ c e, d.adjoint m ≫ (p c ⊗ₘ p e) ≫ m = ((Fintype.card Γ : ℂ)⁻¹) • p (c + e)) :
    pairMap d p m ≫ d.adjoint (pairMap d p m) = ((Fintype.card Γ : ℂ)⁻¹) • 𝟙 (X ⊗ X) := by
  classical
  have hPi : gradeZeroPairs p ≫ gradeZeroPairs p = gradeZeroPairs p := by
    simp only [gradeZeroPairs, Preadditive.sum_comp, Preadditive.comp_sum, tensorHom_comp_tensorHom]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · rw [idem, idem]
    · intro b _ hb
      rw [orth b a hb, MonoidalPreadditive.zero_tensor]
    · simp
  have hPia : d.adjoint (gradeZeroPairs p) = gradeZeroPairs p := by
    simp only [gradeZeroPairs, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [tensorHom_def, d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_whiskerLeft, selfAdj,
      selfAdj, ← tensorHom_def', tensorHom_def]
  have inner : ∀ a, d.adjoint m ≫ p (-a) ▷ X ≫ m = ((Fintype.card Γ : ℂ)⁻¹) • 𝟙 X := by
    intro a
    have : p (-a) ▷ X = ∑ b, (p (-a) ⊗ₘ p b) := by
      rw [← tensor_sum, total, tensorHom_id]
    rw [this, Preadditive.sum_comp, Preadditive.comp_sum]
    simp only [coiso, ← Finset.smul_sum]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
    rw [← total]
    exact Fintype.sum_equiv (Equiv.addLeft (-a)) _ _ (fun b => rfl)
  have term : ∀ a, X ◁ d.adjoint m ≫ (α_ _ _ _).inv ≫ (p a ⊗ₘ p (-a)) ▷ X ≫ (α_ _ _ _).hom ≫
      X ◁ m = ((Fintype.card Γ : ℂ)⁻¹) • (p a ▷ X) := by
    intro a
    calc _ = X ◁ (d.adjoint m ≫ p (-a) ▷ X) ≫ (p a ▷ (X ⊗ X) ≫ X ◁ m) := by
          rw [tensorHom_def']
          simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
            Category.assoc]
          monoidal
      _ = X ◁ (d.adjoint m ≫ p (-a) ▷ X ≫ m) ≫ p a ▷ X := by
          rw [← whisker_exchange]
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      _ = p a ▷ X ≫ X ◁ (d.adjoint m ≫ p (-a) ▷ X ≫ m) := by
          rw [whisker_exchange]
      _ = _ := by
          rw [inner, MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id, Linear.comp_smul,
            Category.comp_id]
  simp only [pairMap, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, hPia,
    adjoint_associator_inv', d.adjoint_adjoint, Category.assoc]
  rw [← MonoidalCategory.comp_whiskerRight_assoc, hPi]
  simp only [gradeZeroPairs, sum_whiskerRight, Preadditive.sum_comp,
    Preadditive.comp_sum]
  simp only [term]
  rw [← Finset.smul_sum, ← sum_whiskerRight, total,
    MonoidalCategory.id_whiskerRight]

end SymPlGH.Decision.Spaces.Words
