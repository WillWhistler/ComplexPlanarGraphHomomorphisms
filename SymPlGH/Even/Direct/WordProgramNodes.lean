module

public import SymPlGH.Even.Direct.Program
public import SymPlGH.Even.Direct.Seed.SeedWords

/-!
# The word of a node of a word program

Section 14 (a word program is a directed acyclic graph of word
constructors, node `i` referring to nodes before `i`). The word at an address inside the program is
the node read on the words of the earlier addresses, a reference to a later address reading the empty
word (`WordProgram.word_node`); off the program the word is empty (`WordProgram.word_of_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace WordProgram

/-- Off the program the word is empty. -/
theorem word_of_le (ws : WordProgram) {i : ℕ} (hi : ws.length ≤ i) : ws.word i = [] := by
  unfold WordProgram.word WordProgram.reads
  rw [List.getD_eq_default]
  rw [WordProgram.length_readsFrom]
  simpa using hi

/-- The word of a node pushed at the end of a program. -/
alias word_snoc' := SymPlGH.Record.Direct.word_snoc

/-- The word of an empty node pushed at the end of a program is empty. -/
theorem word_snoc_empty (ws : WordProgram) : WordProgram.word (ws ++ [WordNode.empty]) ws.length = [] := by
  rw [word_snoc']
  rfl

/-- **The word of a node** is the node read on the words of the earlier addresses. -/
theorem word_node (ws : WordProgram) {i : ℕ} (hi : i < ws.length) :
    ws.word i = (ws.getD i .empty).read (fun j => if j < i then ws.word j else []) := by
  have hsplit : ws = (ws.take i ++ [ws.getD i .empty]) ++ ws.drop (i + 1) := by
    rw [List.getD_eq_getElem _ _ hi, List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hi,
      List.take_append_drop]
  have ht : (ws.take i).length = i := by simp; omega
  have hprefix : ws.word i = WordProgram.word (ws.take i ++ [ws.getD i .empty]) (ws.take i).length := by
    conv_lhs => rw [hsplit]
    rw [word_append _ _ (by simp; omega), ht]
  rw [hprefix, word_snoc']
  congr 1
  funext j
  by_cases hj : j < i
  · rw [ite_eq_left_iff.mpr (fun h => absurd hj h)]
    conv_rhs => rw [← List.take_append_drop i ws]
    rw [word_append _ _ (by rw [ht]; exact hj)]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hj), word_of_le _ (by rw [ht]; omega)]

end WordProgram

end SymPlGH.Record.Direct
