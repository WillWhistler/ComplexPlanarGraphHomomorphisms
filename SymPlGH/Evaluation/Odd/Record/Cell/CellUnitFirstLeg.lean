module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellJZCutPosFree
public import Mathlib.Tactic.FieldSimp

/-!
# CellUnitFirstLeg

The unit on the first leg (Lemma 15.17, the reading of the diagonal at the common reference): a column of position
maps whose reading is a product of a unit column and a second column acts as the identity on the first leg
(`mid_column_unitFirst`), and a cut map that fixes the unit beside a fixed inclusion passes it unchanged
(`unitFirst_cut`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace SymPlGH.Evaluation.Odd.Record
open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

/-- The middle column with the unit in the first factor. -/
theorem mid_column_unitFirst {W H P A B Y Z : Type} [Fintype W] [Fintype H] [Fintype P]
    [DecidableEq P] [Fintype A] [Fintype B] [DecidableEq Y]
    (i : Matrix W H ℂ) (e : W ≃ P × (A × B)) (o : P)
    (R : A → Matrix Y Y ℂ) (L : B → Matrix Z Z ℂ) (Q : W → Matrix (Y × Z) (Y × Z) ℂ)
    (s c : ℂ) (hc : c ≠ 0)
    (hQ : ∀ w, Q w = if (e w).1 = o then (s • R (e w).2.1) ⊗ₖ L (e w).2.2 else 0)
    (d : H → ℂ) (u : A → ℂ) (v : B → ℂ)
    (hd : ∀ a b, ∑ y, i (e.symm (o,a,b)) y * d y = u a * v b)
    (hu : ∑ a, (c⁻¹ * u a) • R a = 1) :
    ∑ y, d y • ∑ w, i w y • Q w =
      (1 : Matrix Y Y ℂ) ⊗ₖ ((c * s) • ∑ b, v b • L b) := by
  have h : ∑ y, d y • ∑ w, i w y • Q w = ∑ w, (∑ y, i w y * d y) • Q w := by
    simp only [Finset.smul_sum, Finset.sum_smul, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
  rw [h, ← Equiv.sum_comp e.symm]
  simp only [hQ, Equiv.apply_symm_apply, Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single o (fun t ht => Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
    simp [ht])]
  simp only [ite_true, hd]
  conv_rhs => lhs; rw [← hu]
  ext x y
  simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by field_simp

open CategoryTheory MonoidalCategory
/-- The cut with the unit in the first factor. -/
theorem unitFirst_cut {C : Type*} [Category C] [MonoidalCategory C] {H P Q : C} (e : H ⟶ H) (ι : H ⟶ P)
    (η : 𝟙_ C ⟶ Q) (J : Q ⊗ P ⟶ Q ⊗ P) (Pi : P ⟶ P)
    (hJ : ((λ_ P).inv ≫ (η ⊗ₘ 𝟙 P)) ≫ J = Pi ≫ (λ_ P).inv ≫ (η ⊗ₘ 𝟙 P)) (hfix : e ≫ ι ≫ Pi = e ≫ ι) :
    e ≫ (λ_ H).inv ≫ (η ⊗ₘ ι) ≫ J = (λ_ H).inv ≫ (η ⊗ₘ (e ≫ ι)) := by
  have hn {U : C} (g : U ⟶ P) : (λ_ U).inv ≫ (η ⊗ₘ g) = g ≫ (λ_ P).inv ≫ (η ⊗ₘ 𝟙 P) := by
    simp only [MonoidalCategory.tensorHom_def', whiskerLeft_id, Category.id_comp, leftUnitor_inv_naturality_assoc]
  rw [← Category.assoc (λ_ H).inv, hn ι, hn (e ≫ ι), Category.assoc ι, hJ]
  simpa only [Category.assoc] using congrArg (· ≫ ((λ_ P).inv ≫ (η ⊗ₘ 𝟙 P))) hfix
end SymPlGH.Evaluation.Odd.Record
