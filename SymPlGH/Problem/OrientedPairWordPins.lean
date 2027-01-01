module

public import SymPlGH.Problem.Cyclic.CyclicOrientedWordReaders

/-!
# Exact addresses in an interleaved right reader word

Each original occurrence uses the adjacent label and continuation
positions. The typed word is completely numbered by two independent
right-colour assignments.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedCyclicPresentation

open SymPlGH.TwoSorted.FieldReaderCycle

variable {n q : ℕ}

/-- The pair index of an original site occurrence and one of its
two ordered slots. -/
def orientedSlotIndex : Fin n × Fin 2 ≃ Fin (2*n) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2))

/-- The oriented slot `(i, j)` has index `2i + j`. -/
theorem orientedSlotIndex_val (i : Fin n) (j : Fin 2) :
    (orientedSlotIndex (i,j)).val = 2 * i.val + j.val := by
  simp only [orientedSlotIndex,Equiv.trans_apply,finCongr_apply,Fin.val_cast,finProdFinEquiv_apply_val]
  exact Nat.add_comm _ _

end SymPlGH.TwoSorted.FramedCyclicPresentation
