module

public import SymPlGH.Paper.Choices.Defs

@[expose] public section

attribute [local simp] Function.swap

/-!
# A purification of a symmetric table is symmetric

The quotient `A(x, y) / A(y, x)` of a symmetric zero-free table is one, a
root of unity, so the same quotient for a table with the same relations is
the same root of unity, that is one (`transposeTable_eq_of_purification`).
-/

noncomputable section

namespace SymPlGH.Paper.Choices

open SymPlGH.Structure
open scoped BigOperators

variable {l r : ℕ}

/-- The exponent vector of a single entry. -/
def singleExponent (x : Fin l) (y : Fin r) : Fin l → Fin r → ℤ :=
  fun a b => if a = x ∧ b = y then 1 else 0

theorem entryProduct_single (A : Fin l → Fin r → ℂ) (x : Fin l) (y : Fin r) :
    entryProduct A (singleExponent x y) = A x y := by
  unfold entryProduct singleExponent
  rw [Finset.prod_eq_single x]
  · rw [Finset.prod_eq_single y]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  · intro a _ ha
    exact Finset.prod_eq_one fun b _ => by simp [ha]
  · simp

/-- A purification of a symmetric zero-free table is symmetric. -/
theorem transposeTable_eq_of_purification {q : ℕ} {A B : Fin q → Fin q → ℂ}
    (hA : ∀ x y, A x y ≠ 0) (symm : ∀ x y, A x y = A y x) (h : IsPurification A B) :
    transposeTable B = B := by
  funext y x
  change B x y = B y x
  have v := h.2.2 (singleExponent x y - singleExponent y x)
  rw [entryProduct_sub hA, entryProduct_sub h.1, entryProduct_single, entryProduct_single,
    entryProduct_single, entryProduct_single, symm x y, div_self (hA y x)] at v
  have e := v.2 IsOfFinOrder.one
  exact (div_eq_one_iff_eq (h.1 y x)).mp e.symm

end SymPlGH.Paper.Choices
