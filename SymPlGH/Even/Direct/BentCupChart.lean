module

public import SymPlGH.Problem.Marked.MarkedSupportedCup
public import SymPlGH.Problem.Marked.MarkedProbeChoiRead
public import SymPlGH.Problem.Marked.MarkedSuccessiveProbeRead

/-!
# The bent chart of a cup as an ordered product

See Lemma 15.16 (the cup of a chart and of its genuine mate) and Section 14 (the genuine
cups of a letter): the bent chart of a cup on the chart `H` of a word is the ordered product of `H` and its reversed
dual (`bentCupInclusion_eq_orderedProductChart`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH SymPlGH.CopyPartition
open scoped Matrix Kronecker

variable {l r : ℕ}

/-- **The bent chart of a cup is the ordered product of the chart and its reversed dual.** -/
theorem bentCupInclusion_eq_orderedProductChart {n : ℕ} {X : Type} (H : Matrix (Fin n → Fin l ⊕ Fin r) X ℂ) :
    bentCupInclusion H = orderedProductChart H (reverseDualProbeChart H) := by
  ext pins ⟨i, j⟩
  obtain ⟨⟨x, y⟩, rfl⟩ := (Fin.appendEquiv n n).surjective pins
  have hy : y = (y ∘ Fin.rev) ∘ Fin.rev := by funext k; simp
  have lhs : bentCupInclusion H (Fin.appendEquiv n n (x, y)) (i, j) = H x i * star (H (y ∘ Fin.rev) j) := by
    change bentCupInclusion H (Fin.append x y) (i, j) = _
    conv_lhs => rw [hy]
    exact bentCupInclusion_apply H x (y ∘ Fin.rev) i j
  rw [lhs]
  simp only [orderedProductChart, Matrix.submatrix_apply, Equiv.symm_apply_apply, id, Matrix.kroneckerMap_apply]
  rfl

end SymPlGH.TwoSorted.MarkedRectangularOperator
