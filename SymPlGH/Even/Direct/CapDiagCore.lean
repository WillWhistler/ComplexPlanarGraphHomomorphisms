module

public import SymPlGH.Even.Direct.CupDiagCore

@[expose] public section

attribute [local simp] Function.swap

/-!
# The diagonal law of a cap over the opened readers

See Section 14 (the cap is the adjoint of the cup).

On the opening of a cap word `bᵛ b`, read through the genuine cap `∑_u e_u ⊗ e_(e u)`, the transported readers at
two different positions `(i, j)` give zero (`capPair_sel_eq_zero`). The two factors of the selection commute, so the
second (passed) reader is applied first; then `cap · (A ⊗ B)` is `Aᵀ B̂`, and the terms vanish by the conjugate
transpose of the cup law of the letter `bᵛ` (for different points) and by the orthogonality of the coordinate
idempotents of one point at two slots (for one point).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker Matrix

variable {G X Y Y' : Type} [Fintype G] [DecidableEq G] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Y'] [DecidableEq Y']

/-- The genuine cap of two coordinate spaces identified by `e`: `∑_u e_u ⊗ e_(e u)`. -/
def capOf (e : Y ≃ Y') : Matrix Unit (Y × (Y' × Unit)) ℂ :=
  Matrix.of fun _ p => if e p.1 = p.2.1 then 1 else 0

/-- **The cap on `A ⊗ B` is `Aᵀ B̂`**: a sum over `y` of such terms vanishes when every `B̂_yᵀ A_y` does. -/
theorem capOf_sum_kron_eq_zero (e : Y ≃ Y') (A : X → Matrix Y Y ℂ) (B : X → Matrix Y' Y' ℂ)
    (h : ∀ y, ((B y).submatrix e e)ᵀ * A y = 0) :
    capOf e * (∑ y, A y ⊗ₖ (B y ⊗ₖ (1 : Matrix Unit Unit ℂ))) = 0 := by
  ext ⟨⟩ ⟨u', v', ⟨⟩⟩
  rw [Matrix.mul_sum, Matrix.sum_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun y _ => ?_
  have hl := congrFun (congrFun (h y) (e.symm v')) u'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, Equiv.apply_symm_apply,
    Matrix.zero_apply] at hl
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_unique, Matrix.kroneckerMap_apply,
    Matrix.one_apply, capOf, Matrix.of_apply, ite_mul, one_mul, zero_mul, mul_one, ite_true]
  refine Eq.trans ?_ hl
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single (e u) (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp [mul_comm]

/-- **The selection at two different slots kills the cap** (Section 14): with the two factors of the
selection commuting, the slot embedding passing the first leg by `cD`, the conjugate transpose of the cup law of
the first leg, and the coordinate idempotents of one point at two slots orthogonal. -/
theorem capPair_sel_eq_zero {X' : Type} [Fintype X'] [DecidableEq X'] (m : Matrix G (G × G) ℂ)
    (γi : Matrix G X ℂ) (γj : Matrix G X' ℂ) (ρ : X → Matrix Y Y ℂ) (ρ' : X' → Matrix Y' Y' ℂ)
    (P : RefPassage G Y ℂ) (cD : Matrix (Y × X') (X' × Y) ℂ)
    (hcm : ∀ t y₅ y b s₄, ∑ u, P.cinv (t, y₅) (y, u) * m u (b, s₄) =
      ∑ s, ∑ s₂, ∑ y', m t (s, s₂) * P.cinv (s, y') (y, b) * P.cinv (s₂, y₅) (y', s₄))
    (invD : cD * cDᴴ = 1)
    (passes : P.c * (γj ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ γj) * cD)
    (herm : ∀ a b, (passageBlock cD a b)ᴴ = passageBlock cD a b) (e : Y ≃ Y') (κ : X → X')
    (law : ∀ x y y', κ x ≠ y' → ((ρ' y).submatrix e e)ᵀ * (passageBlock cD y y' * ρ x) = 0)
    (orth : ∀ x, rightMulM m (fun t => γj t (κ x)) * rightMulM m (fun t => γi t x) = 0)
    (comm : firstOn (openedSum m γi ρ) (Y' × Unit) * passOn P (firstOn (openedSum m γj ρ') Unit) =
      passOn P (firstOn (openedSum m γj ρ') Unit) * firstOn (openedSum m γi ρ) (Y' × Unit)) :
    ((1 : Matrix G G ℂ) ⊗ₖ capOf e) *
      (firstOn (openedSum m γi ρ) (Y' × Unit) * passOn P (firstOn (openedSum m γj ρ') Unit)) = 0 := by
  rw [comm, passOn_openedSum m γj ρ' P hcm invD passes, firstOn_openedSum, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_eq_zero fun x' _ => ?_
  rw [Matrix.mul_sum, Matrix.mul_sum]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  by_cases hx : κ x = x'
  · subst hx
    rw [orth x, Matrix.zero_kronecker]
  · have inner : (∑ y, (passageBlock cD y x')ᴴ ⊗ₖ (ρ' y ⊗ₖ (1 : Matrix Unit Unit ℂ))) *
        (ρ x ⊗ₖ (1 : Matrix (Y' × Unit) (Y' × Unit) ℂ)) =
        ∑ y, (passageBlock cD y x' * ρ x) ⊗ₖ (ρ' y ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
      rw [Matrix.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, herm]
    rw [inner, capOf_sum_kron_eq_zero e _ _ fun y => law x y x' hx, Matrix.kronecker_zero]

end SymPlGH.Record.Direct
