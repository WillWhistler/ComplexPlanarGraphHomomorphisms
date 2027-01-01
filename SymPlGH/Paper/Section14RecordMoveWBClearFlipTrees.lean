module

public import SymPlGH.Paper.Section14RecordMoveWBClearFlip
public import SymPlGH.Paper.Section14RecordP1Counts

/-!
# The trees with a crossing read by the passage (proof of Theorem 14.10, `Clearing`)

Reading the crossing with the key `κ` on another node keeps the keys, the corner and readout leaves and the nodes of
a tree, and renames the items of the crossing (`RTree.ritems_flipKey`). When every crossing with the key `κ` is by the
inverse passage on the node `p`, and the node `p'` reads the dual of the string of `p`, the tree stands for the same
tree of the diagram (`RTree.toCTree_flipKey`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable (κ p' : ℕ)

mutual
theorem RTree.keys_flipKey : ∀ t : RTree, (t.flipKey κ p').keys = t.keys
  | .equality cs => by simp only [RTree.flipKey, RTree.keys, RForest.keys_flipKey cs]
  | .crossing k p inv c => by
    unfold RTree.flipKey; split <;> simp only [RTree.keys, RTree.keys_flipKey c]
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl
theorem RForest.keys_flipKey : ∀ cs : RForest, (cs.flipKey κ p').keys = cs.keys
  | .nil => rfl
  | .cons t rest => by simp only [RForest.flipKey, RForest.keys, RTree.keys_flipKey t, RForest.keys_flipKey rest]
end

mutual
theorem RTree.crossingKeys_flipKey : ∀ t : RTree, (t.flipKey κ p').crossingKeys = t.crossingKeys
  | .equality cs => by simp only [RTree.flipKey, RTree.crossingKeys, RForest.crossingKeys_flipKey cs]
  | .crossing k p inv c => by
    unfold RTree.flipKey; split <;> simp only [RTree.crossingKeys, RTree.crossingKeys_flipKey c]
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl
theorem RForest.crossingKeys_flipKey : ∀ cs : RForest, (cs.flipKey κ p').crossingKeys = cs.crossingKeys
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.flipKey, RForest.crossingKeys, RTree.crossingKeys_flipKey t, RForest.crossingKeys_flipKey rest]
end

mutual
theorem RTree.readoutKeys_flipKey : ∀ t : RTree, (t.flipKey κ p').readoutKeys = t.readoutKeys
  | .equality cs => by simp only [RTree.flipKey, RTree.readoutKeys, RForest.readoutKeys_flipKey cs]
  | .crossing k p inv c => by
    unfold RTree.flipKey; split <;> simp only [RTree.readoutKeys, RTree.readoutKeys_flipKey c]
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl
theorem RForest.readoutKeys_flipKey : ∀ cs : RForest, (cs.flipKey κ p').readoutKeys = cs.readoutKeys
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.flipKey, RForest.readoutKeys, RTree.readoutKeys_flipKey t, RForest.readoutKeys_flipKey rest]
end

mutual
theorem RTree.cornerNames_flipKey : ∀ t : RTree, (t.flipKey κ p').cornerNames = t.cornerNames
  | .equality cs => by simp only [RTree.flipKey, RTree.cornerNames, RForest.cornerNames_flipKey cs]
  | .crossing k p inv c => by
    unfold RTree.flipKey; split <;> simp only [RTree.cornerNames, RTree.cornerNames_flipKey c]
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl
theorem RForest.cornerNames_flipKey : ∀ cs : RForest, (cs.flipKey κ p').cornerNames = cs.cornerNames
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.flipKey, RForest.cornerNames, RTree.cornerNames_flipKey t, RForest.cornerNames_flipKey rest]
end

mutual
theorem RTree.leaves_flipKey : ∀ t : RTree, (t.flipKey κ p').leaves = t.leaves
  | .equality cs => by simp only [RTree.flipKey, RTree.leaves, RForest.leaves_flipKey cs]
  | .crossing k p inv c => by
    unfold RTree.flipKey; split <;> simp only [RTree.leaves, RTree.leaves_flipKey c]
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl
theorem RForest.leaves_flipKey : ∀ cs : RForest, (cs.flipKey κ p').leaves = cs.leaves
  | .nil => rfl
  | .cons t rest => by simp only [RForest.flipKey, RForest.leaves, RTree.leaves_flipKey t, RForest.leaves_flipKey rest]
end

mutual
theorem RTree.corners_flipKey : ∀ t : RTree, (t.flipKey κ p').corners = t.corners
  | .equality cs => by simp only [RTree.flipKey, RTree.corners, RForest.corners_flipKey cs]
  | .crossing k p inv c => by
    unfold RTree.flipKey; split <;> simp only [RTree.corners, RTree.corners_flipKey c]
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl
theorem RForest.corners_flipKey : ∀ cs : RForest, (cs.flipKey κ p').corners = cs.corners
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.flipKey, RForest.corners, RTree.corners_flipKey t, RForest.corners_flipKey rest]
end

mutual
theorem RTree.nodes_flipKey : ∀ t : RTree, (t.flipKey κ p').nodes = t.nodes
  | .equality cs => by simp only [RTree.flipKey, RTree.nodes, RForest.nodes_flipKey cs]
  | .crossing k p inv c => by
    unfold RTree.flipKey; split <;> simp only [RTree.nodes, RTree.nodes_flipKey c]
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl
theorem RForest.nodes_flipKey : ∀ cs : RForest, (cs.flipKey κ p').nodes = cs.nodes
  | .nil => rfl
  | .cons t rest => by simp only [RForest.flipKey, RForest.nodes, RTree.nodes_flipKey t, RForest.nodes_flipKey rest]
end

mutual
theorem RTree.readoutLeaves_flipKey : ∀ t : RTree, (t.flipKey κ p').readoutLeaves = t.readoutLeaves
  | .equality cs => by simp only [RTree.flipKey, RTree.readoutLeaves, RForest.readoutLeaves_flipKey cs]
  | .crossing k p inv c => by
    unfold RTree.flipKey; split <;> simp only [RTree.readoutLeaves, RTree.readoutLeaves_flipKey c]
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl
theorem RForest.readoutLeaves_flipKey : ∀ cs : RForest, (cs.flipKey κ p').readoutLeaves = cs.readoutLeaves
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.flipKey, RForest.readoutLeaves, RTree.readoutLeaves_flipKey t,
      RForest.readoutLeaves_flipKey rest]
end

mutual
theorem RTree.ritems_flipKey : ∀ t : RTree, (t.flipKey κ p').ritems = t.ritems.map (renameItem κ p')
  | .equality cs => by simp only [RTree.flipKey, RTree.ritems, RForest.ritems_flipKey cs]
  | .crossing k p inv c => by
    unfold RTree.flipKey
    split
    · rename_i hk
      simp [RTree.ritems, RTree.ritems_flipKey c, renameItem, hk]
    · rename_i hk
      simp [RTree.ritems, RTree.ritems_flipKey c, renameItem, hk]
  | .readout key k p d => by simp [RTree.flipKey, RTree.ritems, renameItem]
  | .corner _ => rfl
theorem RForest.ritems_flipKey : ∀ cs : RForest, (cs.flipKey κ p').ritems = cs.ritems.map (renameItem κ p')
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.flipKey, RForest.ritems, RTree.ritems_flipKey t, RForest.ritems_flipKey rest, List.map_append]
end

mutual
theorem RTree.nodesBelow_flipKey {b : ℕ} (hp : p' < b) : ∀ t : RTree, t.NodesBelow b → (t.flipKey κ p').NodesBelow b
  | .equality cs, h => RForest.nodesBelow_flipKey hp cs h
  | .crossing k p inv c, h => by
    unfold RTree.flipKey
    split
    · exact ⟨hp, RTree.nodesBelow_flipKey hp c h.2⟩
    · exact ⟨h.1, RTree.nodesBelow_flipKey hp c h.2⟩
  | .readout _ _ _ _, h => h
  | .corner _, h => h
theorem RForest.nodesBelow_flipKey {b : ℕ} (hp : p' < b) :
    ∀ cs : RForest, cs.NodesBelow b → (cs.flipKey κ p').NodesBelow b
  | .nil, h => h
  | .cons t rest, h => ⟨RTree.nodesBelow_flipKey hp t h.1, RForest.nodesBelow_flipKey hp rest h.2⟩
end

mutual
theorem RTree.readoutsFit_flipKey {ws : WordProgram} : ∀ t : RTree, t.ReadoutsFit ws → (t.flipKey κ p').ReadoutsFit ws
  | .equality cs, h => RForest.readoutsFit_flipKey cs h
  | .crossing k p inv c, h => by
    unfold RTree.flipKey
    split
    · exact RTree.readoutsFit_flipKey c h
    · exact RTree.readoutsFit_flipKey c h
  | .readout _ _ _ _, h => h
  | .corner _, h => h
theorem RForest.readoutsFit_flipKey {ws : WordProgram} :
    ∀ cs : RForest, RTree.ReadoutsFit.RForest.ReadoutsFit ws cs → RTree.ReadoutsFit.RForest.ReadoutsFit ws (cs.flipKey κ p')
  | .nil, h => h
  | .cons t rest, h => ⟨RTree.readoutsFit_flipKey t h.1, RForest.readoutsFit_flipKey rest h.2⟩
end

mutual
theorem RTree.invOf_flipKey (k : ℕ) : ∀ t : RTree,
    (t.flipKey κ p').invOf k = if k = κ then (t.invOf k).map fun _ => false else t.invOf k
  | .equality cs => by simp only [RTree.flipKey, RTree.invOf, RForest.invOf_flipKey k cs]
  | .crossing k' p inv c => by
    unfold RTree.flipKey
    by_cases h₁ : k' = κ
    · rw [ite_eq_left h₁]
      by_cases h₂ : k' = k
      · subst h₁; subst h₂; simp [RTree.invOf]
      · simp only [RTree.invOf, if_neg h₂, RTree.invOf_flipKey k c]
    · rw [ite_eq_right h₁]
      by_cases h₂ : k' = k
      · subst h₂; simp [RTree.invOf, h₁]
      · simp only [RTree.invOf, if_neg h₂, RTree.invOf_flipKey k c]
  | .readout _ _ _ _ => by simp [RTree.flipKey, RTree.invOf]
  | .corner _ => by simp [RTree.flipKey, RTree.invOf]
theorem RForest.invOf_flipKey (k : ℕ) : ∀ cs : RForest,
    (cs.flipKey κ p').invOf k = if k = κ then (cs.invOf k).map fun _ => false else cs.invOf k
  | .nil => by simp [RForest.flipKey, RForest.invOf]
  | .cons t rest => by
    simp only [RForest.flipKey, RForest.invOf, RTree.invOf_flipKey k t, RForest.invOf_flipKey k rest]
    split
    · cases t.invOf k <;> rfl
    · rfl
end

mutual
/-- Every crossing with the key `κ` is by the inverse passage on the node `p`. -/
def RTree.KeyAt (κ p : ℕ) : RTree → Prop
  | .equality cs => RForest.KeyAt κ p cs
  | .crossing k q b c => (k = κ → q = p ∧ b = true) ∧ RTree.KeyAt κ p c
  | .readout _ _ _ _ => True
  | .corner _ => True

/-- Every crossing with the key `κ` of a forest is by the inverse passage on the node `p`. -/
def RForest.KeyAt (κ p : ℕ) : RForest → Prop
  | .nil => True
  | .cons t rest => RTree.KeyAt κ p t ∧ RForest.KeyAt κ p rest
end

mutual
/-- **The tree with the crossing read by the passage stands for the same tree of the diagram.** -/
theorem RTree.toCTree_flipKey {ws : WordProgram} {nm : Naming} {p : ℕ}
    (hw : ws.word p' = WordNode.dualWord (ws.word p)) :
    ∀ t : RTree, t.KeyAt κ p → (t.flipKey κ p').toCTree ws nm = t.toCTree ws nm
  | .equality cs, h => by
    simp only [RTree.flipKey, RTree.toCTree, RForest.toCForest_flipKey hw cs h]
  | .crossing k q b c, h => by
    unfold RTree.flipKey
    split
    · rename_i hk
      obtain ⟨rfl, rfl⟩ := h.1 hk
      have e : crossWord ws p' false = crossWord ws q true := by simp [crossWord, hw]
      simp only [RTree.toCTree, e, RTree.toCTree_flipKey hw c h.2]
    · simp only [RTree.toCTree, RTree.toCTree_flipKey hw c h.2]
  | .readout _ _ _ _, _ => rfl
  | .corner _, _ => rfl
theorem RForest.toCForest_flipKey {ws : WordProgram} {nm : Naming} {p : ℕ}
    (hw : ws.word p' = WordNode.dualWord (ws.word p)) :
    ∀ cs : RForest, cs.KeyAt κ p → (cs.flipKey κ p').toCForest ws nm = cs.toCForest ws nm
  | .nil, _ => rfl
  | .cons t rest, h => by
    simp only [RForest.flipKey, RForest.toCForest, RTree.toCTree_flipKey hw t h.1,
      RForest.toCForest_flipKey hw rest h.2]
end

end SymPlGH.Paper.Section14Record
