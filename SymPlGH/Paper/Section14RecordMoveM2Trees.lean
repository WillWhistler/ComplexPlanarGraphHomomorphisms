module

public import SymPlGH.Paper.Section14RecordMoveM2Op

/-!
# The merged tree of the contraction in normal form (Lemma 14.8)

A tree already in normal form is left as it is by the normal form, with no step and no node written
(`RTree.norm_of_normal`). So the normal form of the merged tree `m2Raw` of the contraction acts only at its top: on
the crossing by `Y` over the tree of `x`, and on an equality tensor at the root of the tree of `x'`
(`m2Raw_norm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct

theorem RForest.ofTrees_trees' : ∀ cs : RForest, RForest.ofTrees cs.trees = cs
  | .nil => rfl
  | .cons t rest => by simp [RForest.trees, RForest.ofTrees, RForest.ofTrees_trees' rest]

mutual
/-- **The normal form of a tree in normal form is the tree itself**, with no step. -/
theorem RTree.norm_of_normal : ∀ (t : RTree) (s : WordProgram × ℕ), t.Normal → t.norm s = (t, s, [])
  | .equality cs, s, ⟨hlen, hne, hn⟩ => by
    simp only [RTree.norm, RForest.norm_of_normal cs s hn hne]
    obtain ⟨u, v, ts, h⟩ : ∃ u v ts, cs.trees = u :: v :: ts := by
      have hl : 2 ≤ cs.trees.length := by
        have := RForest.length_trees cs
        omega
      match hc : cs.trees, hl with
      | u :: v :: ts, _ => exact ⟨u, v, ts, rfl⟩
    rw [h]
    simp only [RTree.collapse, Prod.mk.injEq, and_true]
    rw [← h, RForest.ofTrees_trees']
  | .crossing key p inv c, s, ⟨hc, hn⟩ => by
    simp only [RTree.norm, RTree.norm_of_normal c s hn]
    match c, hc, hn with
    | .equality .nil, _, hn' => exact absurd hn'.1 (by simp [RForest.length])
    | .equality (.cons _ _), _, _ => simp [RTree.crossOn]
    | .corner _, _, _ => simp [RTree.crossOn]
  | .readout _ _ _ _, _, _ => rfl
  | .corner _, _, _ => rfl

/-- The normal form of the further legs of an equality tensor in normal form: the legs themselves, with no step. -/
theorem RForest.norm_of_normal : ∀ (cs : RForest) (s : WordProgram × ℕ), cs.Normal → cs.NoEquality →
    cs.norm s = (cs.trees, s, [])
  | .nil, _, _, _ => rfl
  | .cons t rest, s, hn, hne => by
    simp only [RForest.norm, RTree.norm_of_normal t s hn.1, RForest.norm_of_normal rest s hn.2 hne.2,
      RForest.trees, List.append_nil]
    have ht := hne.1
    cases t <;> simp_all [RTree.spliceOne, RTree.NotEquality]
end

end SymPlGH.Paper.Section14Record
