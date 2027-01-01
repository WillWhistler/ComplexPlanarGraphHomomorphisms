module

public import SymPlGH.Problem.TwoSorted.TwoSortedSwap
public import SymPlGH.Problem.CrossGeneratorPhase
public import SymPlGH.Problem.SupportedGeneratorPhase
/-!
# Public evaluation and Laurent charts under shore exchange

Exchanging shores reindexes colours in the public symmetric block.
The generated entry subgroup is unchanged, so the same generator
chart gives the same exponent and phase at the exchanged entry.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Problem
open scoped BigOperators Classical

variable {l r : ℕ}

/-- From colour numbering of the transposed block to the original
numbering, with the two shores exchanged. -/
def transposeBlockColours (l r : ℕ) : Fin (r + l) ≃ Fin (l + r) :=
  finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin r) (Fin l)).trans finSumFinEquiv)

/-- The symmetric block table of the transposed presentation at `(i, j)` is the symmetric block
    table of `P` at the transposed block colours. -/
theorem transposeBlockColours_entry (P : Presentation l r) (i j : Fin (r + l)) :
    P.transpose.symmetricBlockPresentation.interaction.table i j =
      P.symmetricBlockPresentation.interaction.table
        (transposeBlockColours l r i) (transposeBlockColours l r j) := by
  change symmetricBlock P.transpose.block i j =
    symmetricBlock P.block (transposeBlockColours l r i) (transposeBlockColours l r j)
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  cases i <;> cases j <;> simp [transposeBlockColours, symmetricBlock, Presentation.transpose]
  all_goals rfl

/-- Reindexing the colours preserves the public value on every
plane multigraph, including loops, isolated vertices and parallel edges. -/
theorem value_symmetricBlock_transpose (P : Presentation l r) :
    (value P.transpose.symmetricBlockPresentation : PlaneGraphInput → P.field.K) =
      value P.symmetricBlockPresentation := by
  funext input
  unfold value
  dsimp only
  apply Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) (transposeBlockColours l r))
  intro σ
  apply Finset.prod_congr rfl
  intro e _
  apply transposeBlockColours_entry

variable {J : Type} [Fintype J]

end SymPlGH.TwoSorted
