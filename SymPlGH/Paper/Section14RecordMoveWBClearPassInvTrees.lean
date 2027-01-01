module

public import SymPlGH.Paper.Section14RecordMoveWBClearPassInvProgram
public import SymPlGH.Paper.Section14RecordMoveWLPRunInvLists

/-!
# The trees after the pass of a deleted corner (proof of Theorem 14.10, `Clearing`, on records)

The pass changes the vertex trees in one place: the crossing directly above the corner leaf of `k` reads its new
node (`RTree.setNode`), or the corner leaf gets a new crossing above it (`RTree.substCorner`); and it moves the
trees of the stretch of `L k` to the end of the stretch of `R k` (`moveStretch`).

* `RTree.setNode`, `RTree.substCorner`: the keys, the corner leaves, the leaves, the readout leaves and the items in
  contour order (`passRel` on the sides of the crossing), the nodes of the program and the fitting readout leaves.
* `moveStretch`: the trees of the stretches after the move are those before, in another order
  (`moveStretch_perm`), and the stretch of each dart is looked up as written (`lookup_moveStretch`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- **An item after the pass**: a side of the crossing with the key `κ` reads the node `p'`. -/
def passRel (κ p' : ℕ) (it : RItem) : RItem := if it.key = κ ∧ it.side.isSome then ⟨it.key, it.side, p'⟩ else it

theorem passRel_key (κ p' : ℕ) (it : RItem) : (passRel κ p' it).key = it.key := by
  unfold passRel; split <;> rfl

theorem passRel_side (κ p' : ℕ) (it : RItem) : (passRel κ p' it).side = it.side := by
  unfold passRel; split <;> rfl

theorem passRel_of_key_ne {κ p' : ℕ} {it : RItem} (h : it.key ≠ κ) : passRel κ p' it = it := by
  unfold passRel; rw [if_neg (fun h' => h h'.1)]

/-! ## A node of a crossing replaced -/

mutual
theorem RTree.setNode_keys (κ p' : ℕ) : ∀ t : RTree, (t.setNode κ p').keys = t.keys
  | .equality cs => by simp only [RTree.setNode, RTree.keys]; exact RForest.setNode_keys κ p' cs
  | .crossing key p inv c => by simp only [RTree.setNode, RTree.keys]; rw [RTree.setNode_keys κ p' c]
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl
theorem RForest.setNode_keys (κ p' : ℕ) : ∀ cs : RForest, (cs.setNode κ p').keys = cs.keys
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.setNode, RForest.keys]; rw [RTree.setNode_keys κ p' t, RForest.setNode_keys κ p' rest]
end

mutual
theorem RTree.setNode_crossingKeys (κ p' : ℕ) : ∀ t : RTree, (t.setNode κ p').crossingKeys = t.crossingKeys
  | .equality cs => by simp only [RTree.setNode, RTree.crossingKeys]; exact RForest.setNode_crossingKeys κ p' cs
  | .crossing key p inv c => by
    simp only [RTree.setNode, RTree.crossingKeys]; rw [RTree.setNode_crossingKeys κ p' c]
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl
theorem RForest.setNode_crossingKeys (κ p' : ℕ) : ∀ cs : RForest, (cs.setNode κ p').crossingKeys = cs.crossingKeys
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.setNode, RForest.crossingKeys]
    rw [RTree.setNode_crossingKeys κ p' t, RForest.setNode_crossingKeys κ p' rest]
end

mutual
theorem RTree.setNode_readoutKeys (κ p' : ℕ) : ∀ t : RTree, (t.setNode κ p').readoutKeys = t.readoutKeys
  | .equality cs => by simp only [RTree.setNode, RTree.readoutKeys]; exact RForest.setNode_readoutKeys κ p' cs
  | .crossing key p inv c => by
    simp only [RTree.setNode, RTree.readoutKeys]; rw [RTree.setNode_readoutKeys κ p' c]
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl
theorem RForest.setNode_readoutKeys (κ p' : ℕ) : ∀ cs : RForest, (cs.setNode κ p').readoutKeys = cs.readoutKeys
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.setNode, RForest.readoutKeys]
    rw [RTree.setNode_readoutKeys κ p' t, RForest.setNode_readoutKeys κ p' rest]
end

mutual
theorem RTree.setNode_cornerNames (κ p' : ℕ) : ∀ t : RTree, (t.setNode κ p').cornerNames = t.cornerNames
  | .equality cs => by simp only [RTree.setNode, RTree.cornerNames]; exact RForest.setNode_cornerNames κ p' cs
  | .crossing key p inv c => by
    simp only [RTree.setNode, RTree.cornerNames]; rw [RTree.setNode_cornerNames κ p' c]
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl
theorem RForest.setNode_cornerNames (κ p' : ℕ) : ∀ cs : RForest, (cs.setNode κ p').cornerNames = cs.cornerNames
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.setNode, RForest.cornerNames]
    rw [RTree.setNode_cornerNames κ p' t, RForest.setNode_cornerNames κ p' rest]
end

mutual
theorem RTree.setNode_leaves (κ p' : ℕ) : ∀ t : RTree, (t.setNode κ p').leaves = t.leaves
  | .equality cs => by simp only [RTree.setNode, RTree.leaves]; exact RForest.setNode_leaves κ p' cs
  | .crossing key p inv c => by simp only [RTree.setNode, RTree.leaves]; rw [RTree.setNode_leaves κ p' c]
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl
theorem RForest.setNode_leaves (κ p' : ℕ) : ∀ cs : RForest, (cs.setNode κ p').leaves = cs.leaves
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.setNode, RForest.leaves]; rw [RTree.setNode_leaves κ p' t, RForest.setNode_leaves κ p' rest]
end

mutual
theorem RTree.setNode_corners (κ p' : ℕ) : ∀ t : RTree, (t.setNode κ p').corners = t.corners
  | .equality cs => by simp only [RTree.setNode, RTree.corners]; exact RForest.setNode_corners κ p' cs
  | .crossing key p inv c => by simp only [RTree.setNode, RTree.corners]; rw [RTree.setNode_corners κ p' c]
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl
theorem RForest.setNode_corners (κ p' : ℕ) : ∀ cs : RForest, (cs.setNode κ p').corners = cs.corners
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.setNode, RForest.corners]; rw [RTree.setNode_corners κ p' t, RForest.setNode_corners κ p' rest]
end

mutual
theorem RTree.setNode_ritems (κ p' : ℕ) : ∀ t : RTree, (t.setNode κ p').ritems = t.ritems.map (passRel κ p')
  | .equality cs => by simp only [RTree.setNode, RTree.ritems]; exact RForest.setNode_ritems κ p' cs
  | .crossing key p inv c => by
    simp only [RTree.setNode, RTree.ritems, RTree.setNode_ritems κ p' c, List.map_cons, List.map_append,
      List.map_cons, List.map_nil, passRel, Option.isSome_some, and_true]
    by_cases hk : key = κ <;> simp [hk]
  | .readout _ _ _ _ => by simp [RTree.setNode, RTree.ritems, passRel]
  | .corner _ => rfl
theorem RForest.setNode_ritems (κ p' : ℕ) : ∀ cs : RForest, (cs.setNode κ p').ritems = cs.ritems.map (passRel κ p')
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.setNode, RForest.ritems, List.map_append]
    rw [RTree.setNode_ritems κ p' t, RForest.setNode_ritems κ p' rest]
end

mutual
theorem RTree.setNode_nodesBelow (κ : ℕ) {p' b : ℕ} (hp : p' < b) : ∀ t : RTree, t.NodesBelow b →
    (t.setNode κ p').NodesBelow b
  | .equality cs, h => RForest.setNode_nodesBelow κ hp cs h
  | .crossing key p inv c, h => by
    refine ⟨?_, RTree.setNode_nodesBelow κ hp c h.2⟩
    split
    · exact hp
    · exact h.1
  | .readout _ _ _ _, h => h
  | .corner _, h => h
theorem RForest.setNode_nodesBelow (κ : ℕ) {p' b : ℕ} (hp : p' < b) : ∀ cs : RForest, cs.NodesBelow b →
    (cs.setNode κ p').NodesBelow b
  | .nil, h => h
  | .cons t rest, h => ⟨RTree.setNode_nodesBelow κ hp t h.1, RForest.setNode_nodesBelow κ hp rest h.2⟩
end

mutual
theorem RTree.setNode_fit (κ p' : ℕ) {ws : WordProgram} : ∀ t : RTree, t.ReadoutsFit ws →
    (t.setNode κ p').ReadoutsFit ws
  | .equality cs, h => RForest.setNode_fit κ p' cs h
  | .crossing key p inv c, h => RTree.setNode_fit κ p' c h
  | .readout _ _ _ _, h => h
  | .corner _, h => h
theorem RForest.setNode_fit (κ p' : ℕ) {ws : WordProgram} : ∀ cs : RForest, RTree.ReadoutsFit ws (.equality cs) →
    RTree.ReadoutsFit ws (.equality (cs.setNode κ p'))
  | .nil, h => h
  | .cons t rest, h => ⟨RTree.setNode_fit κ p' t h.1, RForest.setNode_fit κ p' rest h.2⟩
end

/-! ## A crossing put above a corner leaf -/

section Subst

variable (cn κ p' : ℕ)

/-- The new crossing above the corner leaf `cn`. -/
abbrev passX : RTree := .crossing κ p' true (.corner cn)

mutual
theorem RTree.substCorner_cornerNames : ∀ t : RTree,
    (RTree.substCorner cn (passX cn κ p') t).cornerNames = t.cornerNames
  | .equality cs => by
    simp only [RTree.substCorner, RTree.cornerNames]; exact RForest.substCorner_cornerNames cs
  | .crossing key p inv c => by
    simp only [RTree.substCorner, RTree.cornerNames]; exact RTree.substCorner_cornerNames c
  | .readout _ _ _ _ => rfl
  | .corner c => by
    simp only [RTree.substCorner]
    split
    · subst c; rfl
    · rfl
theorem RForest.substCorner_cornerNames : ∀ cs : RForest,
    (RForest.substCorner cn (passX cn κ p') cs).cornerNames = cs.cornerNames
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.substCorner, RForest.cornerNames]
    rw [RTree.substCorner_cornerNames t, RForest.substCorner_cornerNames rest]
end

mutual
theorem RTree.substCorner_leaves : ∀ t : RTree, (RTree.substCorner cn (passX cn κ p') t).leaves = t.leaves
  | .equality cs => by simp only [RTree.substCorner, RTree.leaves]; exact RForest.substCorner_leaves cs
  | .crossing key p inv c => by simp only [RTree.substCorner, RTree.leaves]; exact RTree.substCorner_leaves c
  | .readout _ _ _ _ => rfl
  | .corner c => by simp only [RTree.substCorner]; split <;> rfl
theorem RForest.substCorner_leaves : ∀ cs : RForest, (RForest.substCorner cn (passX cn κ p') cs).leaves = cs.leaves
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.substCorner, RForest.leaves]
    rw [RTree.substCorner_leaves t, RForest.substCorner_leaves rest]
end

mutual
theorem RTree.substCorner_corners : ∀ t : RTree, (RTree.substCorner cn (passX cn κ p') t).corners = t.corners
  | .equality cs => by simp only [RTree.substCorner, RTree.corners]; exact RForest.substCorner_corners cs
  | .crossing key p inv c => by simp only [RTree.substCorner, RTree.corners]; exact RTree.substCorner_corners c
  | .readout _ _ _ _ => rfl
  | .corner c => by simp only [RTree.substCorner]; split <;> rfl
theorem RForest.substCorner_corners : ∀ cs : RForest, (RForest.substCorner cn (passX cn κ p') cs).corners = cs.corners
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.substCorner, RForest.corners]
    rw [RTree.substCorner_corners t, RForest.substCorner_corners rest]
end

mutual
theorem RTree.substCorner_readoutKeys : ∀ t : RTree,
    (RTree.substCorner cn (passX cn κ p') t).readoutKeys = t.readoutKeys
  | .equality cs => by
    simp only [RTree.substCorner, RTree.readoutKeys]; exact RForest.substCorner_readoutKeys cs
  | .crossing key p inv c => by
    simp only [RTree.substCorner, RTree.readoutKeys]; exact RTree.substCorner_readoutKeys c
  | .readout _ _ _ _ => rfl
  | .corner c => by simp only [RTree.substCorner]; split <;> rfl
theorem RForest.substCorner_readoutKeys : ∀ cs : RForest,
    (RForest.substCorner cn (passX cn κ p') cs).readoutKeys = cs.readoutKeys
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.substCorner, RForest.readoutKeys]
    rw [RTree.substCorner_readoutKeys t, RForest.substCorner_readoutKeys rest]
end

mutual
theorem RTree.substCorner_crossingKeys : ∀ t : RTree, (RTree.substCorner cn (passX cn κ p') t).crossingKeys.Perm
    (t.crossingKeys ++ List.replicate (t.cornerNames.count cn) κ)
  | .equality cs => by
    simp only [RTree.substCorner, RTree.crossingKeys, RTree.cornerNames]; exact RForest.substCorner_crossingKeys cs
  | .crossing key p inv c => by
    simp only [RTree.substCorner, RTree.crossingKeys, RTree.cornerNames, List.cons_append]
    exact (RTree.substCorner_crossingKeys c).cons key
  | .readout _ _ _ _ => by simp [RTree.substCorner, RTree.crossingKeys, RTree.cornerNames]
  | .corner c => by
    simp only [RTree.substCorner]
    split
    · subst c; simp [RTree.crossingKeys, RTree.cornerNames]
    · next h => simp [RTree.crossingKeys, RTree.cornerNames, List.count_singleton, h]
theorem RForest.substCorner_crossingKeys : ∀ cs : RForest, (RForest.substCorner cn (passX cn κ p') cs).crossingKeys.Perm
    (cs.crossingKeys ++ List.replicate (cs.cornerNames.count cn) κ)
  | .nil => by simp [RForest.substCorner, RForest.crossingKeys, RForest.cornerNames]
  | .cons t rest => by
    simp only [RForest.substCorner, RForest.crossingKeys, RForest.cornerNames, List.count_append,
      List.replicate_add]
    refine ((RTree.substCorner_crossingKeys t).append (RForest.substCorner_crossingKeys rest)).trans ?_
    simp only [List.append_assoc]
    refine List.Perm.append_left _ ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
end

mutual
theorem RTree.substCorner_keys : ∀ t : RTree, (RTree.substCorner cn (passX cn κ p') t).keys.Perm
    (t.keys ++ List.replicate (t.cornerNames.count cn) κ)
  | .equality cs => by
    simp only [RTree.substCorner, RTree.keys, RTree.cornerNames]; exact RForest.substCorner_keys cs
  | .crossing key p inv c => by
    simp only [RTree.substCorner, RTree.keys, RTree.cornerNames, List.cons_append]
    exact (RTree.substCorner_keys c).cons key
  | .readout _ _ _ _ => by simp [RTree.substCorner, RTree.keys, RTree.cornerNames]
  | .corner c => by
    simp only [RTree.substCorner]
    split
    · subst c; simp [RTree.keys, RTree.cornerNames]
    · next h => simp [RTree.keys, RTree.cornerNames, List.count_singleton, h]
theorem RForest.substCorner_keys : ∀ cs : RForest, (RForest.substCorner cn (passX cn κ p') cs).keys.Perm
    (cs.keys ++ List.replicate (cs.cornerNames.count cn) κ)
  | .nil => by simp [RForest.substCorner, RForest.keys, RForest.cornerNames]
  | .cons t rest => by
    simp only [RForest.substCorner, RForest.keys, RForest.cornerNames, List.count_append, List.replicate_add]
    refine ((RTree.substCorner_keys t).append (RForest.substCorner_keys rest)).trans ?_
    simp only [List.append_assoc]
    refine List.Perm.append_left _ ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
end

mutual
theorem RTree.substCorner_ritems : ∀ t : RTree, (RTree.substCorner cn (passX cn κ p') t).ritems.Perm
    (t.ritems ++ (List.replicate (t.cornerNames.count cn) [⟨κ, some false, p'⟩, ⟨κ, some true, p'⟩]).flatten)
  | .equality cs => by
    simp only [RTree.substCorner, RTree.ritems, RTree.cornerNames]; exact RForest.substCorner_ritems cs
  | .crossing key p inv c => by
    simp only [RTree.substCorner, RTree.ritems, RTree.cornerNames, List.cons_append]
    refine ((RTree.substCorner_ritems c).append_right _).cons _ |>.trans ?_
    simp only [List.append_assoc]
    exact (List.Perm.append_left _ List.perm_append_comm).cons _
  | .readout _ _ _ _ => by simp [RTree.substCorner, RTree.ritems, RTree.cornerNames]
  | .corner c => by
    simp only [RTree.substCorner]
    split
    · subst c; simp [RTree.ritems, RTree.cornerNames]
    · next h => simp [RTree.ritems, RTree.cornerNames, List.count_singleton, h]
theorem RForest.substCorner_ritems : ∀ cs : RForest, (RForest.substCorner cn (passX cn κ p') cs).ritems.Perm
    (cs.ritems ++ (List.replicate (cs.cornerNames.count cn) [⟨κ, some false, p'⟩, ⟨κ, some true, p'⟩]).flatten)
  | .nil => by simp [RForest.substCorner, RForest.ritems, RForest.cornerNames]
  | .cons t rest => by
    simp only [RForest.substCorner, RForest.ritems, RForest.cornerNames, List.count_append, List.replicate_add,
      List.flatten_append]
    refine ((RTree.substCorner_ritems t).append (RForest.substCorner_ritems rest)).trans ?_
    simp only [List.append_assoc]
    refine List.Perm.append_left _ ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
end

mutual
theorem RTree.substCorner_nodesBelow {b : ℕ} (hp : p' < b) : ∀ t : RTree, t.NodesBelow b →
    (RTree.substCorner cn (passX cn κ p') t).NodesBelow b
  | .equality cs, h => RForest.substCorner_nodesBelow hp cs h
  | .crossing key p inv c, h => ⟨h.1, RTree.substCorner_nodesBelow hp c h.2⟩
  | .readout _ _ _ _, h => h
  | .corner c, h => by
    simp only [RTree.substCorner]
    split
    · exact ⟨hp, trivial⟩
    · exact h
theorem RForest.substCorner_nodesBelow {b : ℕ} (hp : p' < b) : ∀ cs : RForest, cs.NodesBelow b →
    (RForest.substCorner cn (passX cn κ p') cs).NodesBelow b
  | .nil, h => h
  | .cons t rest, h => ⟨RTree.substCorner_nodesBelow hp t h.1, RForest.substCorner_nodesBelow hp rest h.2⟩
end

mutual
theorem RTree.substCorner_fit {ws : WordProgram} : ∀ t : RTree, t.ReadoutsFit ws →
    (RTree.substCorner cn (passX cn κ p') t).ReadoutsFit ws
  | .equality cs, h => RForest.substCorner_fit cs h
  | .crossing key p inv c, h => RTree.substCorner_fit c h
  | .readout _ _ _ _, h => h
  | .corner c, h => by
    simp only [RTree.substCorner]
    split
    · trivial
    · exact h
theorem RForest.substCorner_fit {ws : WordProgram} : ∀ cs : RForest, RTree.ReadoutsFit ws (.equality cs) →
    RTree.ReadoutsFit ws (.equality (RForest.substCorner cn (passX cn κ p') cs))
  | .nil, h => h
  | .cons t rest, h => ⟨RTree.substCorner_fit t h.1, RForest.substCorner_fit rest h.2⟩
end

end Subst

/-! ## The stretches moved -/

theorem flatMap_append_fun' {α β : Type} (f g : α → List β) :
    ∀ l : List α, (l.flatMap fun i => f i ++ g i).Perm (l.flatMap f ++ l.flatMap g)
  | [] => by simp
  | i :: l => by
    simp only [List.flatMap_cons, List.append_assoc]
    refine List.Perm.append_left _ ?_
    refine (List.Perm.append_left _ (flatMap_append_fun' f g l)).trans ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm

theorem lookup_map_range {β : Type} (F : ℕ → β) : ∀ (l : List ℕ) (j : ℕ),
    (l.map fun i => (i, F i)).lookup j = if j ∈ l then some (F j) else none
  | [], j => by simp
  | i :: l, j => by
    simp only [List.map_cons, List.lookup_cons, List.mem_cons]
    by_cases h : j = i
    · subst h; simp
    · have : (j == i) = false := by simpa using h
      rw [this, lookup_map_range F l j]
      simp [h]

theorem lookup_map_keys {β : Type} (g : ℕ → β → β) : ∀ (ss : List (ℕ × β)) (j : ℕ),
    (ss.map fun s => (s.1, g s.1 s.2)).lookup j = (ss.lookup j).map (g j)
  | [], j => rfl
  | (a, b) :: ss, j => by
    simp only [List.map_cons]
    by_cases h : j = a
    · subst h; rw [lookup_cons_self, lookup_cons_self]; rfl
    · rw [lookup_cons_ne _ h, lookup_cons_ne _ h, lookup_map_keys g ss j]

theorem lookup_isNone_of_not_mem {β : Type} {ss : List (ℕ × β)} {j : ℕ} (h : j ∉ ss.map Prod.fst) :
    ss.lookup j = none := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    obtain ⟨a, b⟩ := s
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [lookup_cons_ne _ h.1]
    exact ih h.2

theorem lookup_isSome_of_mem' {β : Type} {ss : List (ℕ × β)} {j : ℕ} (h : j ∈ ss.map Prod.fst) :
    (ss.lookup j).isSome := by
  induction ss with
  | nil => simp at h
  | cons s ss ih =>
    obtain ⟨a, b⟩ := s
    simp only [List.map_cons, List.mem_cons] at h
    by_cases hj : j = a
    · subst hj; rw [lookup_cons_self]; rfl
    · rw [lookup_cons_ne _ hj]
      exact ih (h.resolve_left hj)

/-- **The stretch of a dart after the move.** -/
theorem lookup_moveStretch (ss : List (ℕ × List (Bool × RTree))) {src dst : ℕ} (hne : src ≠ dst) (j : ℕ) :
    ((moveStretch ss src dst).lookup j).getD [] = if j = src then [] else ((ss.lookup j).getD []) ++
      if j = dst then (ss.lookup src).getD [] else [] := by
  unfold moveStretch
  rw [List.lookup_append]
  rw [lookup_map_keys (fun i l => if i = src then [] else l ++ if i = dst then (ss.lookup src).getD [] else []) ss j]
  by_cases hj : j ∈ ss.map Prod.fst
  · obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (lookup_isSome_of_mem' hj)
    simp [hl]
  · rw [lookup_isNone_of_not_mem hj]
    simp only [Option.map_none, Option.none_or, Option.getD_none, List.nil_append]
    by_cases hd : dst ∈ ss.map Prod.fst
    · simp only [hd, ite_true]
      have hjd : j ≠ dst := fun e => hj (e ▸ hd)
      simp [hjd]
    · simp only [hd, ite_false]
      by_cases hjd : j = dst
      · subst hjd; simp [Ne.symm hne]
      · rw [lookup_cons_ne _ hjd]
        have hjn : (ss.lookup j).getD [] = [] := by rw [lookup_isNone_of_not_mem hj]; rfl
        simp only [List.lookup_nil, Option.getD_none, hjd, ite_false, hjn]
        split <;> rfl

theorem flatMap_key_indicator {β : Type} (x : ℕ) (X : List β) :
    ∀ ss : List (ℕ × List β), (ss.map Prod.fst).Nodup →
      (ss.flatMap fun s => if s.1 = x then X else []) = if x ∈ ss.map Prod.fst then X else []
  | [], _ => by simp
  | s :: ss, h => by
    simp only [List.map_cons, List.nodup_cons] at h
    rw [List.flatMap_cons, flatMap_key_indicator x X ss h.2]
    by_cases hs : s.1 = x
    · subst hs; simp [h.1]
    · have : x ≠ s.1 := Ne.symm hs
      simp only [hs, ite_false, List.nil_append, List.map_cons, List.mem_cons, this, false_or]

theorem lookup_getD_of_not_mem {β : Type} {ss : List (ℕ × List β)} {j : ℕ} (h : j ∉ ss.map Prod.fst) :
    (ss.lookup j).getD [] = [] := by rw [lookup_isNone_of_not_mem h]; rfl

theorem flatMap_src_split {β : Type} (src : ℕ) : ∀ ss : List (ℕ × List β), (ss.map Prod.fst).Nodup →
    (ss.flatMap fun s => s.2).Perm ((ss.flatMap fun s => if s.1 = src then [] else s.2) ++ (ss.lookup src).getD [])
  | [], _ => by simp
  | (a, b) :: ss, h => by
    simp only [List.map_cons, List.nodup_cons] at h
    have ih := flatMap_src_split src ss h.2
    simp only [List.flatMap_cons]
    by_cases hs : a = src
    · subst hs
      have e : (ss.flatMap fun t => if t.1 = a then [] else t.2) = ss.flatMap fun t => t.2 := by
        refine List.flatMap_congr fun t ht => ?_
        have : t.1 ≠ a := fun e => h.1 (e ▸ List.mem_map_of_mem ht)
        simp [this]
      rw [lookup_cons_self]
      simp only [ite_true, Option.getD_some, List.nil_append, e]
      exact List.perm_append_comm
    · rw [lookup_cons_ne _ (Ne.symm hs)]
      simp only [hs, ite_false, List.append_assoc]
      exact ih.append_left _

/-- **The trees of the stretches after the move are those before**, in another order. -/
theorem moveStretch_perm (ss : List (ℕ × List (Bool × RTree))) (src dst : ℕ) (hnd : (ss.map Prod.fst).Nodup)
    (hne : src ≠ dst) :
    ((moveStretch ss src dst).flatMap fun s => s.2).Perm (ss.flatMap fun s => s.2) := by
  set X := (ss.lookup src).getD []
  unfold moveStretch
  rw [List.flatMap_append, List.flatMap_map]
  have e₁ : (ss.flatMap fun s => if s.1 = src then [] else s.2 ++ if s.1 = dst then X else []) =
      ss.flatMap fun s => (if s.1 = src then [] else s.2) ++ (if s.1 = dst then X else []) := by
    refine List.flatMap_congr fun s _ => ?_
    by_cases hs : s.1 = src
    · have : s.1 ≠ dst := hs ▸ hne
      simp [hs, this, hne]
    · simp [hs]
  rw [e₁]
  refine ((flatMap_append_fun' _ _ ss).append_right _).trans ?_
  rw [flatMap_key_indicator dst X ss hnd, List.append_assoc]
  have e₂ : ((if dst ∈ ss.map Prod.fst then X else []) ++
      ((if dst ∈ ss.map Prod.fst then [] else [(dst, X)]).flatMap fun s => s.2)) = X := by
    split <;> simp
  rw [e₂]
  exact (flatMap_src_split src ss hnd).symm

end SymPlGH.Paper.Section14Record
