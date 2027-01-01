module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitRec
public import SymPlGH.Paper.Section14RecordMoveWBBareSpec
public import SymPlGH.Paper.Section14RecordNormSpec

/-!
# The unshaded bigon on records: the trees of the visit (Theorem 14.10, `The diagram`)

The two operations of the visit on a tree: the crossing with a key removed (`RTree.dropKey`) and the crossings put on
the legs of the visited corners (`RTree.visitLeaves`). Both keep the leaves, the corner leaves with their names and the
readout leaves; the first removes exactly the crossings with its key, the second adds one crossing for each corner
leaf with a key, with the inverse passage, and keeps the items and orientations of the other crossings.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-! ## The crossing with a key removed -/

section Drop

variable (κ : ℕ)

mutual
theorem RTree.dropKey_leaves : ∀ t : RTree, (RTree.dropKey κ t).leaves = t.leaves
  | .equality cs => by simp only [RTree.dropKey, RTree.leaves]; exact RForest.dropKey_leaves cs
  | .crossing key p inv c => by
    simp only [RTree.dropKey]; split
    · rw [RTree.dropKey_leaves c]; rfl
    · simp only [RTree.leaves]; exact RTree.dropKey_leaves c
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl
theorem RForest.dropKey_leaves : ∀ cs : RForest, (RForest.dropKey κ cs).leaves = cs.leaves
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.dropKey, RForest.leaves]; rw [RTree.dropKey_leaves t, RForest.dropKey_leaves rest]
end

mutual
theorem RTree.dropKey_corners : ∀ t : RTree, (RTree.dropKey κ t).corners = t.corners
  | .equality cs => by simp only [RTree.dropKey, RTree.corners]; exact RForest.dropKey_corners cs
  | .crossing key p inv c => by
    simp only [RTree.dropKey]; split
    · rw [RTree.dropKey_corners c]; rfl
    · simp only [RTree.corners]; exact RTree.dropKey_corners c
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl
theorem RForest.dropKey_corners : ∀ cs : RForest, (RForest.dropKey κ cs).corners = cs.corners
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.dropKey, RForest.corners]; rw [RTree.dropKey_corners t, RForest.dropKey_corners rest]
end

mutual
theorem RTree.dropKey_readoutKeys : ∀ t : RTree, (RTree.dropKey κ t).readoutKeys = t.readoutKeys
  | .equality cs => by simp only [RTree.dropKey, RTree.readoutKeys]; exact RForest.dropKey_readoutKeys cs
  | .crossing key p inv c => by
    simp only [RTree.dropKey]; split
    · rw [RTree.dropKey_readoutKeys c]; rfl
    · simp only [RTree.readoutKeys]; exact RTree.dropKey_readoutKeys c
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl
theorem RForest.dropKey_readoutKeys : ∀ cs : RForest, (RForest.dropKey κ cs).readoutKeys = cs.readoutKeys
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.dropKey, RForest.readoutKeys]
    rw [RTree.dropKey_readoutKeys t, RForest.dropKey_readoutKeys rest]
end

mutual
theorem RTree.dropKey_readoutLeaves : ∀ t : RTree, (RTree.dropKey κ t).readoutLeaves = t.readoutLeaves
  | .equality cs => by simp only [RTree.dropKey, RTree.readoutLeaves]; exact RForest.dropKey_readoutLeaves cs
  | .crossing key p inv c => by
    simp only [RTree.dropKey]; split
    · rw [RTree.dropKey_readoutLeaves c]; rfl
    · simp only [RTree.readoutLeaves]; exact RTree.dropKey_readoutLeaves c
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl
theorem RForest.dropKey_readoutLeaves : ∀ cs : RForest, (RForest.dropKey κ cs).readoutLeaves = cs.readoutLeaves
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.dropKey, RForest.readoutLeaves]
    rw [RTree.dropKey_readoutLeaves t, RForest.dropKey_readoutLeaves rest]
end

mutual
theorem RTree.dropKey_cornerNames : ∀ t : RTree, (RTree.dropKey κ t).cornerNames = t.cornerNames
  | .equality cs => by simp only [RTree.dropKey, RTree.cornerNames]; exact RForest.dropKey_cornerNames cs
  | .crossing key p inv c => by
    simp only [RTree.dropKey]; split
    · rw [RTree.dropKey_cornerNames c]; rfl
    · simp only [RTree.cornerNames]; exact RTree.dropKey_cornerNames c
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl
theorem RForest.dropKey_cornerNames : ∀ cs : RForest, (RForest.dropKey κ cs).cornerNames = cs.cornerNames
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.dropKey, RForest.cornerNames]
    rw [RTree.dropKey_cornerNames t, RForest.dropKey_cornerNames rest]
end

mutual
theorem RTree.dropKey_nodesBelow {b : ℕ} : ∀ t : RTree, t.NodesBelow b → (RTree.dropKey κ t).NodesBelow b
  | .equality cs, h => RForest.dropKey_nodesBelow cs h
  | .crossing key p inv c, h => by
    simp only [RTree.dropKey]; split
    · exact RTree.dropKey_nodesBelow c h.2
    · exact ⟨h.1, RTree.dropKey_nodesBelow c h.2⟩
  | .readout _ _ _ _, h => h
  | .corner _, h => h
theorem RForest.dropKey_nodesBelow {b : ℕ} : ∀ cs : RForest, cs.NodesBelow b → (RForest.dropKey κ cs).NodesBelow b
  | .nil, h => h
  | .cons t rest, h => ⟨RTree.dropKey_nodesBelow t h.1, RForest.dropKey_nodesBelow rest h.2⟩
end

mutual
theorem RTree.dropKey_fit {ws : WordProgram} : ∀ t : RTree, t.ReadoutsFit ws → (RTree.dropKey κ t).ReadoutsFit ws
  | .equality cs, h => RForest.dropKey_fit cs h
  | .crossing key p inv c, h => by
    simp only [RTree.dropKey]; split
    · exact RTree.dropKey_fit c h
    · exact RTree.dropKey_fit c h
  | .readout _ _ _ _, h => h
  | .corner _, h => h
theorem RForest.dropKey_fit {ws : WordProgram} : ∀ cs : RForest, RTree.ReadoutsFit ws (.equality cs) →
    RTree.ReadoutsFit ws (.equality (RForest.dropKey κ cs))
  | .nil, h => h
  | .cons t rest, h => ⟨RTree.dropKey_fit t h.1, RForest.dropKey_fit rest h.2⟩
end

mutual
/-- The keys after the removal are a sublist of the keys. -/
theorem RTree.dropKey_keys_sublist : ∀ t : RTree, (RTree.dropKey κ t).keys.Sublist t.keys
  | .equality cs => RForest.dropKey_keys_sublist cs
  | .crossing key p inv c => by
    simp only [RTree.dropKey]; split
    · exact (RTree.dropKey_keys_sublist c).trans (List.sublist_cons_self _ _)
    · exact (RTree.dropKey_keys_sublist c).cons_cons key
  | .readout _ _ _ _ => List.Sublist.refl _
  | .corner _ => List.Sublist.refl _
theorem RForest.dropKey_keys_sublist : ∀ cs : RForest, (RForest.dropKey κ cs).keys.Sublist cs.keys
  | .nil => List.Sublist.refl _
  | .cons t rest => (RTree.dropKey_keys_sublist t).append (RForest.dropKey_keys_sublist rest)
end

mutual
/-- The crossings after the removal are those with another key. -/
theorem RTree.dropKey_crossingKeys : ∀ t : RTree,
    (RTree.dropKey κ t).crossingKeys = t.crossingKeys.filter (fun k => k != κ)
  | .equality cs => RForest.dropKey_crossingKeys cs
  | .crossing key p inv c => by
    simp only [RTree.dropKey]; split
    · next h => simp [RTree.crossingKeys, h, RTree.dropKey_crossingKeys c]
    · next h => simp [RTree.crossingKeys, h, RTree.dropKey_crossingKeys c]
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl
theorem RForest.dropKey_crossingKeys : ∀ cs : RForest,
    (RForest.dropKey κ cs).crossingKeys = cs.crossingKeys.filter (fun k => k != κ)
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.dropKey, RForest.crossingKeys, List.filter_append]
    rw [RTree.dropKey_crossingKeys t, RForest.dropKey_crossingKeys rest]
end

theorem RTree.dropKey_crossings_le (t : RTree) : (RTree.dropKey κ t).crossings ≤ t.crossings := by
  simp only [RTree.crossings, RTree.dropKey_crossingKeys]
  exact List.length_filter_le _ _

mutual
/-- An item of a tree with another key is an item after the removal. -/
theorem RTree.mem_ritems_dropKey : ∀ (t : RTree) (it : RItem), it ∈ t.ritems → it.key ≠ κ →
    it ∈ (RTree.dropKey κ t).ritems
  | .equality cs, it, h, hk => RForest.mem_ritems_dropKey cs it h hk
  | .crossing key p inv c, it, h, hk => by
    simp only [RTree.ritems, List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at h
    simp only [RTree.dropKey]; split
    · next e =>
      rcases h with rfl | h | rfl
      · exact absurd e hk
      · exact RTree.mem_ritems_dropKey c it h hk
      · exact absurd e hk
    · simp only [RTree.ritems, List.mem_cons, List.mem_append, List.mem_nil_iff, or_false]
      rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (RTree.mem_ritems_dropKey c it h hk))
      · exact Or.inr (Or.inr h)
  | .readout _ _ _ _, it, h, _ => h
  | .corner _, it, h, _ => h
theorem RForest.mem_ritems_dropKey : ∀ (cs : RForest) (it : RItem), it ∈ cs.ritems → it.key ≠ κ →
    it ∈ (RForest.dropKey κ cs).ritems
  | .nil, _, h, _ => h
  | .cons t rest, it, h, hk => by
    simp only [RForest.ritems, RForest.dropKey, List.mem_append] at h ⊢
    rcases h with h | h
    · exact Or.inl (RTree.mem_ritems_dropKey t it h hk)
    · exact Or.inr (RForest.mem_ritems_dropKey rest it h hk)
end

mutual
/-- The orientation of a crossing with another key is kept by the removal. -/
theorem RTree.invOf_dropKey : ∀ (t : RTree) (k : ℕ), k ≠ κ → RTree.invOf k (RTree.dropKey κ t) = RTree.invOf k t
  | .equality cs, k, hk => RForest.invOf_dropKey cs k hk
  | .crossing key p inv c, k, hk => by
    simp only [RTree.dropKey]; split
    · next e =>
      rw [RTree.invOf_dropKey c k hk]
      simp [RTree.invOf, e, Ne.symm hk]
    · simp only [RTree.invOf]; split
      · rfl
      · exact RTree.invOf_dropKey c k hk
  | .readout _ _ _ _, _, _ => rfl
  | .corner _, _, _ => rfl
theorem RForest.invOf_dropKey : ∀ (cs : RForest) (k : ℕ), k ≠ κ →
    RForest.invOf k (RForest.dropKey κ cs) = RForest.invOf k cs
  | .nil, _, _ => rfl
  | .cons t rest, k, hk => by
    simp only [RForest.dropKey, RForest.invOf]
    rw [RTree.invOf_dropKey t k hk, RForest.invOf_dropKey rest k hk]
end

end Drop

/-! ## Crossings on the legs of the visited corners -/

section Visit

variable (g : ℕ → Option ℕ) (P : ℕ)

mutual
theorem RTree.visitLeaves_leaves : ∀ t : RTree, (RTree.visitLeaves g P t).leaves = t.leaves
  | .equality cs => by simp only [RTree.visitLeaves, RTree.leaves]; exact RForest.visitLeaves_leaves cs
  | .crossing key p inv c => by simp only [RTree.visitLeaves, RTree.leaves]; exact RTree.visitLeaves_leaves c
  | .readout _ _ _ _ => rfl
  | .corner c => by simp only [RTree.visitLeaves]; split <;> rfl
theorem RForest.visitLeaves_leaves : ∀ cs : RForest, (RForest.visitLeaves g P cs).leaves = cs.leaves
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.visitLeaves, RForest.leaves]
    rw [RTree.visitLeaves_leaves t, RForest.visitLeaves_leaves rest]
end

mutual
theorem RTree.visitLeaves_corners : ∀ t : RTree, (RTree.visitLeaves g P t).corners = t.corners
  | .equality cs => by simp only [RTree.visitLeaves, RTree.corners]; exact RForest.visitLeaves_corners cs
  | .crossing key p inv c => by simp only [RTree.visitLeaves, RTree.corners]; exact RTree.visitLeaves_corners c
  | .readout _ _ _ _ => rfl
  | .corner c => by simp only [RTree.visitLeaves]; split <;> rfl
theorem RForest.visitLeaves_corners : ∀ cs : RForest, (RForest.visitLeaves g P cs).corners = cs.corners
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.visitLeaves, RForest.corners]
    rw [RTree.visitLeaves_corners t, RForest.visitLeaves_corners rest]
end

mutual
theorem RTree.visitLeaves_readoutKeys : ∀ t : RTree, (RTree.visitLeaves g P t).readoutKeys = t.readoutKeys
  | .equality cs => by
    simp only [RTree.visitLeaves, RTree.readoutKeys]; exact RForest.visitLeaves_readoutKeys cs
  | .crossing key p inv c => by
    simp only [RTree.visitLeaves, RTree.readoutKeys]; exact RTree.visitLeaves_readoutKeys c
  | .readout _ _ _ _ => rfl
  | .corner c => by simp only [RTree.visitLeaves]; split <;> rfl
theorem RForest.visitLeaves_readoutKeys : ∀ cs : RForest,
    (RForest.visitLeaves g P cs).readoutKeys = cs.readoutKeys
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.visitLeaves, RForest.readoutKeys]
    rw [RTree.visitLeaves_readoutKeys t, RForest.visitLeaves_readoutKeys rest]
end

mutual
theorem RTree.visitLeaves_readoutLeaves : ∀ t : RTree,
    (RTree.visitLeaves g P t).readoutLeaves = t.readoutLeaves
  | .equality cs => by
    simp only [RTree.visitLeaves, RTree.readoutLeaves]; exact RForest.visitLeaves_readoutLeaves cs
  | .crossing key p inv c => by
    simp only [RTree.visitLeaves, RTree.readoutLeaves]; exact RTree.visitLeaves_readoutLeaves c
  | .readout _ _ _ _ => rfl
  | .corner c => by simp only [RTree.visitLeaves]; split <;> rfl
theorem RForest.visitLeaves_readoutLeaves : ∀ cs : RForest,
    (RForest.visitLeaves g P cs).readoutLeaves = cs.readoutLeaves
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.visitLeaves, RForest.readoutLeaves]
    rw [RTree.visitLeaves_readoutLeaves t, RForest.visitLeaves_readoutLeaves rest]
end

mutual
theorem RTree.visitLeaves_cornerNames : ∀ t : RTree, (RTree.visitLeaves g P t).cornerNames = t.cornerNames
  | .equality cs => by
    simp only [RTree.visitLeaves, RTree.cornerNames]; exact RForest.visitLeaves_cornerNames cs
  | .crossing key p inv c => by
    simp only [RTree.visitLeaves, RTree.cornerNames]; exact RTree.visitLeaves_cornerNames c
  | .readout _ _ _ _ => rfl
  | .corner c => by simp only [RTree.visitLeaves]; split <;> rfl
theorem RForest.visitLeaves_cornerNames : ∀ cs : RForest,
    (RForest.visitLeaves g P cs).cornerNames = cs.cornerNames
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.visitLeaves, RForest.cornerNames]
    rw [RTree.visitLeaves_cornerNames t, RForest.visitLeaves_cornerNames rest]
end

mutual
theorem RTree.visitLeaves_nodesBelow {b : ℕ} (hP : P < b) : ∀ t : RTree, t.NodesBelow b →
    (RTree.visitLeaves g P t).NodesBelow b
  | .equality cs, h => RForest.visitLeaves_nodesBelow hP cs h
  | .crossing key p inv c, h => ⟨h.1, RTree.visitLeaves_nodesBelow hP c h.2⟩
  | .readout _ _ _ _, h => h
  | .corner c, _ => by
    simp only [RTree.visitLeaves]; split
    · exact ⟨hP, trivial⟩
    · trivial
theorem RForest.visitLeaves_nodesBelow {b : ℕ} (hP : P < b) : ∀ cs : RForest, cs.NodesBelow b →
    (RForest.visitLeaves g P cs).NodesBelow b
  | .nil, h => h
  | .cons t rest, h => ⟨RTree.visitLeaves_nodesBelow hP t h.1, RForest.visitLeaves_nodesBelow hP rest h.2⟩
end

mutual
theorem RTree.visitLeaves_fit {ws : WordProgram} : ∀ t : RTree, t.ReadoutsFit ws →
    (RTree.visitLeaves g P t).ReadoutsFit ws
  | .equality cs, h => RForest.visitLeaves_fit cs h
  | .crossing key p inv c, h => RTree.visitLeaves_fit c h
  | .readout _ _ _ _, h => h
  | .corner c, _ => by
    simp only [RTree.visitLeaves]; split
    · trivial
    · trivial
theorem RForest.visitLeaves_fit {ws : WordProgram} : ∀ cs : RForest, RTree.ReadoutsFit ws (.equality cs) →
    RTree.ReadoutsFit ws (.equality (RForest.visitLeaves g P cs))
  | .nil, h => h
  | .cons t rest, h => ⟨RTree.visitLeaves_fit t h.1, RForest.visitLeaves_fit rest h.2⟩
end

mutual
/-- The keys after the visit: the old keys and one for each corner leaf with a key. -/
theorem RTree.visitLeaves_keys_perm : ∀ t : RTree,
    (RTree.visitLeaves g P t).keys.Perm (t.keys ++ t.cornerNames.filterMap g)
  | .equality cs => RForest.visitLeaves_keys_perm cs
  | .crossing key p inv c => by
    simp only [RTree.visitLeaves, RTree.keys, RTree.cornerNames, List.cons_append]
    exact (RTree.visitLeaves_keys_perm c).cons key
  | .readout _ _ _ _ => by simp [RTree.visitLeaves, RTree.keys, RTree.cornerNames]
  | .corner c => by
    simp only [RTree.visitLeaves, RTree.cornerNames]
    cases h : g c with
    | none => simp [RTree.keys, h]
    | some k => simp [RTree.keys, h]
theorem RForest.visitLeaves_keys_perm : ∀ cs : RForest,
    (RForest.visitLeaves g P cs).keys.Perm (cs.keys ++ cs.cornerNames.filterMap g)
  | .nil => by simp [RForest.visitLeaves, RForest.keys, RForest.cornerNames]
  | .cons t rest => by
    simp only [RForest.visitLeaves, RForest.keys, RForest.cornerNames, List.filterMap_append]
    refine ((RTree.visitLeaves_keys_perm t).append (RForest.visitLeaves_keys_perm rest)).trans ?_
    simp only [List.append_assoc]
    refine List.Perm.append_left _ ?_
    simp only [← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
end

mutual
/-- The crossings after the visit: the old ones and one for each corner leaf with a key. -/
theorem RTree.visitLeaves_crossingKeys_perm : ∀ t : RTree,
    (RTree.visitLeaves g P t).crossingKeys.Perm (t.crossingKeys ++ t.cornerNames.filterMap g)
  | .equality cs => RForest.visitLeaves_crossingKeys_perm cs
  | .crossing key p inv c => by
    simp only [RTree.visitLeaves, RTree.crossingKeys, RTree.cornerNames, List.cons_append]
    exact (RTree.visitLeaves_crossingKeys_perm c).cons key
  | .readout _ _ _ _ => by simp [RTree.visitLeaves, RTree.crossingKeys, RTree.cornerNames]
  | .corner c => by
    simp only [RTree.visitLeaves, RTree.cornerNames]
    cases h : g c with
    | none => simp [RTree.crossingKeys, h]
    | some k => simp [RTree.crossingKeys, h]
theorem RForest.visitLeaves_crossingKeys_perm : ∀ cs : RForest,
    (RForest.visitLeaves g P cs).crossingKeys.Perm (cs.crossingKeys ++ cs.cornerNames.filterMap g)
  | .nil => by simp [RForest.visitLeaves, RForest.crossingKeys, RForest.cornerNames]
  | .cons t rest => by
    simp only [RForest.visitLeaves, RForest.crossingKeys, RForest.cornerNames, List.filterMap_append]
    refine ((RTree.visitLeaves_crossingKeys_perm t).append (RForest.visitLeaves_crossingKeys_perm rest)).trans ?_
    simp only [List.append_assoc]
    refine List.Perm.append_left _ ?_
    simp only [← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
end

theorem RTree.visitLeaves_crossings (t : RTree) :
    (RTree.visitLeaves g P t).crossings = t.crossings + (t.cornerNames.filterMap g).length := by
  simp only [RTree.crossings]
  rw [(RTree.visitLeaves_crossingKeys_perm g P t).length_eq, List.length_append]

mutual
/-- The items of a tree are items after the visit. -/
theorem RTree.mem_ritems_visitLeaves : ∀ (t : RTree) (it : RItem), it ∈ t.ritems →
    it ∈ (RTree.visitLeaves g P t).ritems
  | .equality cs, it, h => RForest.mem_ritems_visitLeaves cs it h
  | .crossing key p inv c, it, h => by
    simp only [RTree.ritems, RTree.visitLeaves, List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at h ⊢
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (RTree.mem_ritems_visitLeaves c it h))
    · exact Or.inr (Or.inr h)
  | .readout _ _ _ _, it, h => h
  | .corner _, it, h => by simp [RTree.ritems] at h
theorem RForest.mem_ritems_visitLeaves : ∀ (cs : RForest) (it : RItem), it ∈ cs.ritems →
    it ∈ (RForest.visitLeaves g P cs).ritems
  | .nil, _, h => h
  | .cons t rest, it, h => by
    simp only [RForest.ritems, RForest.visitLeaves, List.mem_append] at h ⊢
    rcases h with h | h
    · exact Or.inl (RTree.mem_ritems_visitLeaves t it h)
    · exact Or.inr (RForest.mem_ritems_visitLeaves rest it h)
end

mutual
/-- **The two sides of the crossing on the leg of a corner leaf with a key** are items after the visit. -/
theorem RTree.sides_mem_visitLeaves : ∀ (t : RTree) (c k : ℕ), c ∈ t.cornerNames → g c = some k →
    (⟨k, some false, P⟩ : RItem) ∈ (RTree.visitLeaves g P t).ritems ∧
      (⟨k, some true, P⟩ : RItem) ∈ (RTree.visitLeaves g P t).ritems
  | .equality cs, c, k, h, hg => RForest.sides_mem_visitLeaves cs c k h hg
  | .crossing key p inv t', c, k, h, hg => by
    obtain ⟨h₁, h₂⟩ := RTree.sides_mem_visitLeaves t' c k h hg
    simp only [RTree.visitLeaves, RTree.ritems, List.mem_cons, List.mem_append]
    exact ⟨Or.inr (Or.inl h₁), Or.inr (Or.inl h₂)⟩
  | .readout _ _ _ _, c, k, h, _ => by simp [RTree.cornerNames] at h
  | .corner c', c, k, h, hg => by
    simp only [RTree.cornerNames, List.mem_singleton] at h
    subst h
    simp [RTree.visitLeaves, hg, RTree.ritems]
theorem RForest.sides_mem_visitLeaves : ∀ (cs : RForest) (c k : ℕ), c ∈ cs.cornerNames → g c = some k →
    (⟨k, some false, P⟩ : RItem) ∈ (RForest.visitLeaves g P cs).ritems ∧
      (⟨k, some true, P⟩ : RItem) ∈ (RForest.visitLeaves g P cs).ritems
  | .nil, c, k, h, _ => by simp [RForest.cornerNames] at h
  | .cons t rest, c, k, h, hg => by
    simp only [RForest.cornerNames, List.mem_append] at h
    simp only [RForest.visitLeaves, RForest.ritems, List.mem_append]
    rcases h with h | h
    · obtain ⟨h₁, h₂⟩ := RTree.sides_mem_visitLeaves t c k h hg
      exact ⟨Or.inl h₁, Or.inl h₂⟩
    · obtain ⟨h₁, h₂⟩ := RForest.sides_mem_visitLeaves rest c k h hg
      exact ⟨Or.inr h₁, Or.inr h₂⟩
end

mutual
/-- A key of no crossing has no orientation. -/
theorem RTree.invOf_of_not_mem : ∀ (t : RTree) (k : ℕ), k ∉ t.crossingKeys → RTree.invOf k t = none
  | .equality cs, k, h => RForest.invOf_of_not_mem cs k h
  | .crossing key p inv c, k, h => by
    simp only [RTree.crossingKeys, List.mem_cons, not_or] at h
    simp only [RTree.invOf, Ne.symm h.1, ↓reduceIte]
    exact RTree.invOf_of_not_mem c k h.2
  | .readout _ _ _ _, _, _ => rfl
  | .corner _, _, _ => rfl
theorem RForest.invOf_of_not_mem : ∀ (cs : RForest) (k : ℕ), k ∉ cs.crossingKeys → RForest.invOf k cs = none
  | .nil, _, _ => rfl
  | .cons t rest, k, h => by
    simp only [RForest.crossingKeys, List.mem_append, not_or] at h
    simp only [RForest.invOf]
    rw [RTree.invOf_of_not_mem t k h.1, RForest.invOf_of_not_mem rest k h.2]
    rfl
end

mutual
/-- **The orientation of a crossing is kept by the visit**, for a key that no corner leaf gets. -/
theorem RTree.invOf_visitLeaves : ∀ (t : RTree) (k : ℕ), k ∉ t.cornerNames.filterMap g →
    RTree.invOf k (RTree.visitLeaves g P t) = RTree.invOf k t
  | .equality cs, k, h => RForest.invOf_visitLeaves cs k h
  | .crossing key p inv c, k, h => by
    simp only [RTree.visitLeaves, RTree.invOf]; split
    · rfl
    · exact RTree.invOf_visitLeaves c k h
  | .readout _ _ _ _, _, _ => rfl
  | .corner c, k, h => by
    simp only [RTree.visitLeaves]
    cases hg : g c with
    | none => rfl
    | some κ =>
      have : κ ≠ k := fun e => h (by simp [RTree.cornerNames, hg, e])
      simp [RTree.invOf, this]
theorem RForest.invOf_visitLeaves : ∀ (cs : RForest) (k : ℕ), k ∉ cs.cornerNames.filterMap g →
    RForest.invOf k (RForest.visitLeaves g P cs) = RForest.invOf k cs
  | .nil, _, _ => rfl
  | .cons t rest, k, h => by
    simp only [RForest.cornerNames, List.filterMap_append, List.mem_append, not_or] at h
    simp only [RForest.visitLeaves, RForest.invOf]
    rw [RTree.invOf_visitLeaves t k h.1, RForest.invOf_visitLeaves rest k h.2]
end

mutual
/-- **The crossing on the leg of a corner leaf takes the inverse passage**, for a key of no old crossing. -/
theorem RTree.invOf_visitLeaves_new : ∀ (t : RTree) (k : ℕ), k ∈ t.cornerNames.filterMap g →
    k ∉ t.crossingKeys → RTree.invOf k (RTree.visitLeaves g P t) = some true
  | .equality cs, k, h, h' => RForest.invOf_visitLeaves_new cs k h h'
  | .crossing key p inv c, k, h, h' => by
    simp only [RTree.crossingKeys, List.mem_cons, not_or] at h'
    simp only [RTree.visitLeaves, RTree.invOf, Ne.symm h'.1, ↓reduceIte]
    exact RTree.invOf_visitLeaves_new c k h h'.2
  | .readout _ _ _ _, k, h, _ => by simp [RTree.cornerNames] at h
  | .corner c, k, h, _ => by
    simp only [RTree.cornerNames, List.filterMap_cons, List.filterMap_nil] at h
    simp only [RTree.visitLeaves]
    cases hg : g c with
    | none => rw [hg] at h; simp at h
    | some κ =>
      rw [hg] at h
      simp only [List.mem_singleton] at h
      subst h
      simp [RTree.invOf]
theorem RForest.invOf_visitLeaves_new : ∀ (cs : RForest) (k : ℕ), k ∈ cs.cornerNames.filterMap g →
    k ∉ cs.crossingKeys → RForest.invOf k (RForest.visitLeaves g P cs) = some true
  | .nil, k, h, _ => by simp [RForest.cornerNames] at h
  | .cons t rest, k, h, h' => by
    simp only [RForest.crossingKeys, List.mem_append, not_or] at h'
    simp only [RForest.cornerNames, List.filterMap_append, List.mem_append] at h
    simp only [RForest.visitLeaves, RForest.invOf]
    by_cases ht : k ∈ t.cornerNames.filterMap g
    · rw [RTree.invOf_visitLeaves_new t k ht h'.1]; rfl
    · rw [RTree.invOf_visitLeaves g P t k ht, RTree.invOf_of_not_mem t k h'.1]
      exact RForest.invOf_visitLeaves_new rest k (h.resolve_left ht) h'.2
end

end Visit

end SymPlGH.Paper.Section14Record
