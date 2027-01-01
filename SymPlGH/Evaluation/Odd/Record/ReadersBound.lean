module

public import SymPlGH.Evaluation.Odd.Record.Row.RowLeafLabels

/-!
# The readers of a letter are below the number of the values

Lemma 12.9 (at a node of kind F at the transports: the fibres of the slots of the end letter are read among the
values of the fold).

When the slots of all letters are among `rV` values, the readers of each letter are at most `rV`
(`readers_le_of_card_le`): the slots of one letter are among the slots of all letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

section Bound

variable {n : ℕ} {readers : Fin n → ℕ} {rV : ℕ}

/-- **The readers of a letter are at most the number of the values** when the slots of all letters are among them. -/
theorem readers_le_of_card_le (hs : Fintype.card (Σ a : Fin n, Fin (readers a)) ≤ rV) (a : Fin n) :
    readers a ≤ rV := by
  have h : readers a ≤ Fintype.card (Σ a : Fin n, Fin (readers a)) := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact Finset.single_le_sum (f := readers) (fun i _ => Nat.zero_le _) (Finset.mem_univ a)
  omega

end Bound

end SymPlGH.Evaluation.Odd.Record
