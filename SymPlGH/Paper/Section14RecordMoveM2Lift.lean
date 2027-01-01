module

public import SymPlGH.Paper.Section14RecordTreeClean
public import SymPlGH.Paper.Section14OpenUnmarkedLiftValue

/-!
# The lifted trees, stripped and cleaned (Lemma 14.23)

A move of Section 14 runs on the unmarked state through the two marks put at a corner (`OState.liftAt`) and stripped
again (`OState.strip`). On a root tree the lift puts the two mark leaves beside the leaf of a corner, or at the root;
the strip makes them empty equality tensors. Cleaned (`CTree.clean`) the tree is the old one cleaned
(`liftTree_stripMarks_clean`). Substituting at a leaf a tree that cleans like the leaf does not change the cleaned
tree (`CTree.clean_substAt_congr`), and substituting at a leaf away from the leaf of a re-rooting commutes with the
re-rooting (`CTree.substAt_rerootIn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

mutual
/-- **Substituting trees that clean alike at a leaf gives trees that clean alike.** -/
theorem CTree.clean_substAt_congr (k : ℕ) {S S' : CTree} (hS : S.clean = S'.clean) :
    ∀ t : CTree, (t.substAt k S).clean = (t.substAt k S').clean
  | .copy cs => by
    simp only [CTree.substAt, CTree.clean_copy, CForest.clean_substAt_congr k hS cs]
  | .strip W a b c => by
    simp only [CTree.substAt, CTree.clean, CTree.clean_substAt_congr k hS c]
  | .decoder _ _ => rfl
  | .leaf j => by
    simp only [CTree.substAt]
    split_ifs
    · exact hS
    · rfl

theorem CForest.clean_substAt_congr (k : ℕ) {S S' : CTree} (hS : S.clean = S'.clean) :
    ∀ cs : CForest, (cs.substAt k S).clean = (cs.substAt k S').clean
  | .nil => rfl
  | .cons t rest => by
    simp only [CForest.substAt, CForest.clean, CTree.clean_substAt_congr k hS t,
      CForest.clean_substAt_congr k hS rest]
end

mutual
/-- A leaf substituted by itself. -/
theorem CTree.substAt_leaf_self (k : ℕ) : ∀ t : CTree, t.substAt k (.leaf k) = t
  | .copy cs => by simp only [CTree.substAt, CForest.substAt_leaf_self k cs]
  | .strip W a b c => by simp only [CTree.substAt, CTree.substAt_leaf_self k c]
  | .decoder _ _ => rfl
  | .leaf j => by
    simp only [CTree.substAt]
    split_ifs with h
    · rw [h]
    · rfl

theorem CForest.substAt_leaf_self (k : ℕ) : ∀ cs : CForest, cs.substAt k (.leaf k) = cs
  | .nil => rfl
  | .cons t rest => by simp only [CForest.substAt, CTree.substAt_leaf_self k t, CForest.substAt_leaf_self k rest]
end

/-- The leaf of a corner with two empty equality tensors beside it cleans to the leaf. -/
theorem clean_stub_leaf (k : ℕ) :
    (CTree.copy (.cons (.leaf k) (.cons (.copy .nil) (.cons (.copy .nil) .nil)))).clean = .leaf k := rfl

/-- **An empty equality tensor beside a tree at the root cleans away.** -/
theorem clean_stub_root (T : CTree) :
    (CTree.copy (.cons (.copy .nil) (.cons (.copy .nil) (.cons T .nil)))).clean = T.clean := by
  show (CForest.clean (.cons T .nil)).collapse = T.clean
  simp only [CForest.clean]
  split_ifs with h
  · rw [CTree.eq_of_isEmptyCopy h]; rfl
  · rfl

theorem markOne_ne_markTwo' : markOne ≠ markTwo := by decide

/-- **A lifted root tree, its marks made trivial, cleans to the old tree cleaned**, when the old tree has no mark
leaf and the leaf beside which the marks are put is not a mark. -/
theorem liftTree_stripMarks_clean {D : Type} [Fintype D] [DecidableEq D] (st : OState D) (v : VRec D) (c : D)
    (h₁ : markOne ∉ v.tree.leaves) (h₂ : markTwo ∉ v.tree.leaves)
    (hk₁ : st.cname (st.S.left c) ≠ markOne) (hk₂ : st.cname (st.S.left c) ≠ markTwo) :
    (st.liftTree v c).stripMarks.clean = v.tree.clean := by
  unfold OState.liftTree CTree.stripMarks
  split_ifs
  · simp only [CTree.substAt, ite_true, show markTwo ≠ markOne from markOne_ne_markTwo'.symm, ite_false,
      CTree.substAt_of_not_mem _ _ v.tree h₁, CTree.substAt_of_not_mem _ _ v.tree h₂]
    simp only [CForest.substAt, CTree.substAt, ite_true, show markTwo ≠ markOne from markOne_ne_markTwo'.symm,
      show markOne ≠ markTwo from markOne_ne_markTwo', ite_false, CTree.substAt_of_not_mem _ _ v.tree h₁,
      CTree.substAt_of_not_mem _ _ v.tree h₂]
    exact clean_stub_root v.tree
  · rw [CTree.substAt_substAt _ _ _ _ hk₁.symm v.tree h₁, CTree.substAt_substAt _ _ _ _ hk₂.symm v.tree h₂]
    rw [CTree.clean_substAt_congr _ (S' := .leaf (st.cname (st.S.left c))) ?_ v.tree, CTree.substAt_leaf_self]
    simp only [CTree.substAt, CForest.substAt, hk₁, hk₂, ite_false, ite_true,
      show markTwo ≠ markOne from markOne_ne_markTwo'.symm, show markOne ≠ markTwo from markOne_ne_markTwo']
    rfl

end SymPlGH.Decision.Even.Open
