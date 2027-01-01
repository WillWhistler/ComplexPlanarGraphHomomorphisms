module

public import SymPlGH.Even.Direct.Replay.ReplayLiveMarks

/-!
# The starts that type a node

Lemma 14.34 (of several starts of a strand one is chosen and its slot
transported; every further start equals the transported slot), at the typed datum
(Lemma 14.37).

A strand is typed from one start. The starts of a node that type it (`typingMarks`) are its starts at its own variables
(below `n`, the variables of the node before its read layers) and the reads of the labels `fresh` accepts: a read of a
strand started at a node is a further start, and the decorations carry the strand through it. The typing starts are
starts of the node (`typingMarks_sublist`, `mem_typingMarks`); with its own starts first and its reads after them, they
are its own starts, then its reads of the accepted labels (`typingMarks_append`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

/-- **The starts that type a node**: its starts at its own variables (below `n`) and the reads of the labels that
`fresh` accepts. -/
def typingMarks (fresh : ℕ × ℕ → Bool) (n : ℕ) (mk : StartMarks) : StartMarks :=
  (mk.1.filter fun m => decide (m.2 < n) || fresh m.1, mk.2)

/-- The typing marks are a sublist of the marks. -/
theorem typingMarks_sublist (fresh : ℕ × ℕ → Bool) (n : ℕ) (mk : StartMarks) :
    (typingMarks fresh n mk).1.Sublist mk.1 :=
  List.filter_sublist

/-- A mark is a typing mark when it is a mark below `n` or fresh. -/
theorem mem_typingMarks {fresh : ℕ × ℕ → Bool} {n : ℕ} {mk : StartMarks} {m : (ℕ × ℕ) × ℕ} :
    m ∈ (typingMarks fresh n mk).1 ↔ m ∈ mk.1 ∧ (m.2 < n ∨ fresh m.1 = true) := by
  simp [typingMarks, List.mem_filter]

/-- **The typing starts of a node with its starts at its own variables first, then its reads**: those starts, then the
reads of the accepted labels. -/
theorem typingMarks_append (fresh : ℕ × ℕ → Bool) (n : ℕ) (own reads : List ((ℕ × ℕ) × ℕ))
    (ho : ∀ m ∈ own, m.2 < n) (hr : ∀ m ∈ reads, n ≤ m.2) (t : List ((ℕ × ℕ) × ℕ × ℕ)) :
    typingMarks fresh n (own ++ reads, t) = (own ++ reads.filter fun m => fresh m.1, t) := by
  simp only [typingMarks, List.filter_append, Prod.mk.injEq, and_true]
  congr 1
  · exact List.filter_eq_self.mpr fun m hm => by simp [ho m hm]
  · exact List.filter_congr fun m hm => by simp [show ¬ m.2 < n by have := hr m hm; omega]

end SymPlGH.Record.Direct
