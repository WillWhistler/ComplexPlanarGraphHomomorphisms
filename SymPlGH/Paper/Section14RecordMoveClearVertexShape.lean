module

public import SymPlGH.Paper.Section14RecordMoveClearVertexCounts
public import SymPlGH.Paper.Section14RecordMoveWBBareMain

/-!
# The shape of the cleared tree of a vertex (proof of Lemma 14.11)

The clearing of a tree without empty equality tensors gives chains that each carry a leaf, a corner leaf or a readout
leaf (`RTree.bare_leaves_pos`). The cleared tree of the vertex is the equality tensor over its chains after the
grafts (`RTree.collapse`); read as the move at a doubled leaf reads it (`hubSplit`), its further legs after the first
carry a leaf, or there are none (`hubSplit_collapse_rest`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

mutual
/-- **Every chain of the clearing of a tree without empty equality tensors carries a leaf** and is not an equality
tensor. -/
theorem RTree.bare_leaves_pos : ∀ (t : RTree) (acc : Option ℕ) (s : BState), t.emptyEqs = 0 →
    ∀ c ∈ (t.bare acc s).1, 0 < c.leaves ∧ c.NotEquality
  | .equality .nil, _, _, h => by simp [RTree.emptyEqs] at h
  | .equality (.cons t rest), acc, s, h => by
    rw [RTree.bare_equality_cons]
    exact RForest.bare_leaves_pos (.cons t rest) acc s (by simpa [RTree.emptyEqs] using h)
  | .crossing _ p inv c, acc, s, h => by
    rw [RTree.bare_crossing]
    exact RTree.bare_leaves_pos c _ _ (by simpa [RTree.emptyEqs] using h)
  | .readout _ _ _ _, none, s, _ => by simp [RTree.bare, RTree.leaves, RTree.NotEquality]
  | .readout _ _ _ _, some P, s, _ => by simp [RTree.bare, RTree.leaves, RTree.NotEquality]
  | .corner _, none, s, _ => by simp [RTree.bare, RTree.leaves, RTree.NotEquality]
  | .corner _, some P, s, _ => by simp [RTree.bare, RTree.leaves, RTree.NotEquality]

theorem RForest.bare_leaves_pos : ∀ (cs : RForest) (acc : Option ℕ) (s : BState), cs.emptyEqs = 0 →
    ∀ c ∈ (cs.bare acc s).1, 0 < c.leaves ∧ c.NotEquality
  | .nil, _, _, _ => by simp [RForest.bare]
  | .cons t rest, acc, s, h => by
    rw [RForest.bare_cons]
    intro c hc
    simp only [RForest.emptyEqs] at h
    rcases List.mem_append.mp hc with hc | hc
    · exact RTree.bare_leaves_pos t acc s (by omega) c hc
    · exact RForest.bare_leaves_pos rest acc _ (by omega) c hc
end

/-- **The further legs of the cleared tree of a vertex after its first carry a leaf, or there are none**, when every
chain carries a leaf and is not an equality tensor. -/
theorem hubSplit_collapse_rest {L : List RTree} (hL : ∀ c ∈ L, 0 < c.leaves ∧ c.NotEquality)
    {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest} (h : hubSplit (RTree.collapse L) = some (U, cz, th)) :
    0 < th.leaves ∨ th = .nil := by
  match L, hL, h with
  | [], _, h => simp [RTree.collapse, hubSplit] at h
  | [t], hL, h =>
    right
    have ht := (hL t List.mem_cons_self).2
    simp only [RTree.collapse] at h
    cases t with
    | equality _ => exact ht.elim
    | crossing _ _ _ c =>
      cases c <;> simp [hubSplit] at h
      exact h.2.2.symm
    | readout _ _ _ _ => simp [hubSplit] at h
    | corner _ =>
      simp [hubSplit] at h
      exact h.2.2.symm
  | t :: u :: ts, hL, h =>
    left
    have hu := (hL u (List.mem_cons_of_mem _ List.mem_cons_self)).1
    simp only [RTree.collapse, RForest.ofTrees] at h
    unfold hubSplit at h
    split at h
    · next k p inv cz' th' heq =>
      simp only [RTree.equality.injEq, RForest.cons.injEq] at heq
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2.2, ← heq.2]
      simp only [RForest.leaves]
      omega
    · next cz' th' heq =>
      simp only [RTree.equality.injEq, RForest.cons.injEq] at heq
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2.2, ← heq.2]
      simp only [RForest.leaves]
      omega
    all_goals first
      | (rename_i heq; simp at heq; done)
      | (simp at h; done)

end SymPlGH.Paper.Section14Record
