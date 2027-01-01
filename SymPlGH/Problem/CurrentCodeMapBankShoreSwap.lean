module

public import SymPlGH.Problem.CurrentCodeMapBank
public import SymPlGH.Problem.Marked.MarkedShoreSwap

@[expose] public section

attribute [local simp] Function.swap

/-!
# Exchanging the shores of a code-map bank

A member of the code-map bank of a residue palette `R` at charts `A`, `B` on colour tuples is a
member of the bank of `R.transpose` at the negated words, the swapped port currents and the charts
read through the exchange of shore tags (`ResiduePalette.currentCodeMapBank_swapShores`), by the
exchanged operator `MarkedRectangularOperator.swapShores` and its table `table_swapShores`. Since
`R.transpose.transpose` is `R`, every member of a bank of `R.transpose` (a right-shore statement of
the transposed palette) is a member of the bank of `R` at the left shore
(`ResiduePalette.currentCodeMapBank_of_transpose`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open scoped Classical

variable {l r : ℕ} {P : Presentation l r}

namespace ResiduePalette

variable {R : ResiduePalette P} {a b : ℕ} {u : Fin a → Bool} {v : Fin b → Bool}
  {I J : Type} [Fintype I] [Fintype J]

/-- **A bank member of `R` is a bank member of `R.transpose`** at the negated words, the swapped
currents and the charts read through the exchange of shore tags. -/
theorem currentCodeMapBank_swapShores {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
    {A : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ} {B : Matrix (Fin b → Fin l ⊕ Fin r) J ℂ}
    {M : Matrix J I ℂ} (mem : M ∈ R.currentCodeMapBank u v p q A B) :
    M ∈ R.transpose.currentCodeMapBank (Bool.not ∘ u) (Bool.not ∘ v) (Prod.swap ∘ p)
      (Prod.swap ∘ q) (A.submatrix (fun x => Sum.swap ∘ x) id)
      (B.submatrix (fun y => Sum.swap ∘ y) id) := by
  obtain ⟨G, s, hs, h⟩ := mem
  refine ⟨G.swapShores, s, hs, ?_⟩
  ext y x
  have e := congrFun (congrFun h (Sum.swap ∘ y)) (Sum.swap ∘ x)
  have back : ∀ z : Fin a → Fin r ⊕ Fin l, Sum.swap ∘ (Sum.swap ∘ z) = z := fun z => by
    funext j; simp
  have backY : ∀ z : Fin b → Fin r ⊕ Fin l, Sum.swap ∘ (Sum.swap ∘ z) = z := fun z => by
    funext j; simp
  have t := G.table_swapShores (Sum.swap ∘ y) (Sum.swap ∘ x)
  rw [backY, back] at t
  simp only [Matrix.map_apply] at e ⊢
  rw [t]
  refine e.trans ?_
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id]
  rfl

/-- **A bank member of `R.transpose` is a bank member of `R`** at the negated words (a right-shore
statement of the transposed palette becomes a left-shore statement of `R`), the swapped currents and
the charts read through the exchange of shore tags. -/
theorem currentCodeMapBank_of_transpose {p : Fin a → R.transpose.PortCurrent}
    {q : Fin b → R.transpose.PortCurrent} {A : Matrix (Fin a → Fin r ⊕ Fin l) I ℂ}
    {B : Matrix (Fin b → Fin r ⊕ Fin l) J ℂ} {M : Matrix J I ℂ}
    (mem : M ∈ R.transpose.currentCodeMapBank u v p q A B) :
    M ∈ R.currentCodeMapBank (Bool.not ∘ u) (Bool.not ∘ v) (Prod.swap ∘ p) (Prod.swap ∘ q)
      (A.submatrix (fun x => Sum.swap ∘ x) id) (B.submatrix (fun y => Sum.swap ∘ y) id) :=
  currentCodeMapBank_swapShores mem

end ResiduePalette

end SymPlGH.TwoSorted
