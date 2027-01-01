module

public import SymPlGH.Even.Direct.TransportSquares

@[expose] public section

attribute [local simp] Function.swap

/-!
# The diagonal law of a cup over the opened readers

Lemma 14.34 (a genuine cup intertwines `Θ_i` with its mate, Lemma 13.23),
Lemmas 13.19 and 13.23.

On the opening `K ⊗ Y ⊗ Y'` of a cup word `b bᵛ` the transported readers at the positions `(i, j)` are
`Θ^b_i · c_b⁻¹ (I ⊗ Θ^(bᵛ)_j) c_b`, with `Θ_i = ∑ₓ R(γ_i(eₓ)) ⊗ ρₓ`. When the slot embedding passes the
first letter by the code passage `c_D` (blocks `Q`), the transported second reader is
`∑_(x') R(γ_j(e_(x'))) ⊗ ∑_y Q_(y x') ⊗ ρ'_y` (`passOn_openedSum`), and on the genuine cup
`∑ e_(e v) ⊗ e_v` the factor `ρ_x Q_(y x') ⊗ ρ'_y` acts as `ρ_x Q_(y x') (ρ'_y)ᵀ`. So:

* the terms with `x ≠ x'` vanish by the cup law of the two readers (`CupLawRaw`, transported along
  the identification `e` of the coordinates of the two legs);
* the terms with `x = x'` carry `R(γ_i(eₓ)) R(γ_j(eₓ))`, which vanishes for `i ≠ j` (one point at two
  slots, `slotIdem_mul`).

Hence the selection at `(i, j)` kills the cup unless `i = j` (`selPair_cup_eq_zero`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker Matrix

variable {G X Y Y' : Type} [Fintype G] [DecidableEq G] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Y'] [DecidableEq Y']

/-- The genuine cup of two coordinate spaces identified by `e`: `∑_v e_(e v) ⊗ e_v`. -/
def cupOf (e : Y' ≃ Y) : Matrix (Y × (Y' × Unit)) Unit ℂ :=
  Matrix.of fun p _ => if e p.2.1 = p.1 then 1 else 0

/-- **`A ⊗ B` on the genuine cup is `A Bᵀ`**: the term of a sum over `y` vanishes entrywise when each
`A_y (B_y)ᵀ`, transported along `e`, vanishes. -/
theorem sum_kron_cupOf_eq_zero (e : Y' ≃ Y) (A : X → Matrix Y Y ℂ) (B : X → Matrix Y' Y' ℂ)
    (h : ∀ y, A y * ((B y).submatrix e.symm e.symm)ᵀ = 0) :
    (∑ y, A y ⊗ₖ (B y ⊗ₖ (1 : Matrix Unit Unit ℂ))) * cupOf e = 0 := by
  ext ⟨u, v, ⟨⟩⟩ ⟨⟩
  rw [Matrix.sum_mul, Matrix.sum_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun y _ => ?_
  have hl := congrFun (congrFun (h y) u) (e v)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.zero_apply] at hl
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_unique, Matrix.kroneckerMap_apply,
    Matrix.one_apply, cupOf, Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_true]
  refine Eq.trans ?_ hl
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_eq_single (e.symm w) (fun b _ hb => by
    have : e b ≠ w := fun h' => hb (by rw [← h', Equiv.symm_apply_apply])
    simp [this]) (by simp)]
  simp

/-- **The selection at two different slots kills the cup** (Lemmas 13.23 and 14.34): with the slot
embedding passing the first leg by the code passage `cD`, the cup law of the readers `ρ`, `ρ'` of the
two legs, and the coordinate idempotents of one point at the slots `i`, `j` orthogonal. -/
theorem selPair_cup_eq_zero {X' : Type} [Fintype X'] [DecidableEq X'] (m : Matrix G (G × G) ℂ)
    (γi : Matrix G X ℂ) (γj : Matrix G X' ℂ) (ρ : X → Matrix Y Y ℂ)
    (ρ' : X' → Matrix Y' Y' ℂ) (P : RefPassage G Y ℂ) (cD : Matrix (Y × X') (X' × Y) ℂ)
    (hcm : ∀ t y₅ y b s₄, ∑ u, P.cinv (t, y₅) (y, u) * m u (b, s₄) =
      ∑ s, ∑ s₂, ∑ y', m t (s, s₂) * P.cinv (s, y') (y, b) * P.cinv (s₂, y₅) (y', s₄))
    (invD : cD * cDᴴ = 1)
    (passes : P.c * (γj ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ γj) * cD)
    (herm : ∀ a b, (passageBlock cD a b)ᴴ = passageBlock cD a b) (e : Y' ≃ Y) (κ : X → X')
    (law : ∀ x y y', κ x ≠ y' → ρ x * passageBlock cD y y' * ((ρ' y).submatrix e.symm e.symm)ᵀ = 0)
    (orth : ∀ x, rightMulM m (fun t => γi t x) * rightMulM m (fun t => γj t (κ x)) = 0) :
    firstOn (openedSum m γi ρ) (Y' × Unit) * passOn P (firstOn (openedSum m γj ρ') Unit) *
      ((1 : Matrix G G ℂ) ⊗ₖ cupOf e) = 0 := by
  rw [firstOn_openedSum, passOn_openedSum m γj ρ' P hcm invD passes, Matrix.sum_mul, Matrix.sum_mul]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_eq_zero fun x' _ => ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  by_cases hx : κ x = x'
  · subst hx
    rw [orth x, Matrix.zero_kronecker]
  · have inner : (ρ x ⊗ₖ (1 : Matrix (Y' × Unit) (Y' × Unit) ℂ)) *
        (∑ y, (passageBlock cD y x')ᴴ ⊗ₖ (ρ' y ⊗ₖ (1 : Matrix Unit Unit ℂ))) =
        ∑ y, (ρ x * passageBlock cD y x') ⊗ₖ (ρ' y ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
      rw [Matrix.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, herm]
    rw [inner, sum_kron_cupOf_eq_zero e _ _ fun y => law x y x' hx, Matrix.kronecker_zero]

end SymPlGH.Record.Direct
