module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeStageTrees

/-!
# The unshaded bigon on records: the strings of the items kept by the merge (Theorem 14.10)

The orientation of the crossing of a key in the trees is read off the list of the keys and orientations of the
crossings of the trees (`RTree.crossInvs`). Dropping chains of corners keeps a sublist of this list, so a key whose
crossing is still in the trees keeps its orientation when the keys of the trees are distinct
(`itemInvs_eq_of_sublist`), and an item keeps its string (`itemWord_eq_of_sublist`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

mutual
/-- The keys and orientations of the crossings of a tree, in order. -/
def RTree.crossInvs : RTree → List (ℕ × Bool)
  | .equality cs => cs.crossInvs
  | .crossing key _ inv c => (key, inv) :: c.crossInvs
  | .readout _ _ _ _ => []
  | .corner _ => []

/-- The keys and orientations of the crossings of a forest, in order. -/
def RForest.crossInvs : RForest → List (ℕ × Bool)
  | .nil => []
  | .cons t rest => t.crossInvs ++ rest.crossInvs
end

theorem lookup_append_orElse (κ : ℕ) : ∀ (A B : List (ℕ × Bool)),
    (A ++ B).lookup κ = (A.lookup κ).orElse fun _ => B.lookup κ
  | [], B => by simp [List.lookup, Option.orElse]
  | (a, b) :: A, B => by
    simp only [List.cons_append, List.lookup]
    split
    · rfl
    · exact lookup_append_orElse κ A B

mutual
theorem RTree.invOf_eq_lookup (κ : ℕ) : ∀ t : RTree, RTree.invOf κ t = t.crossInvs.lookup κ
  | .equality cs => by simp only [RTree.invOf, RTree.crossInvs]; exact RForest.invOf_eq_lookup κ cs
  | .crossing k _ inv c => by
    simp only [RTree.invOf, RTree.crossInvs, List.lookup]
    by_cases h : k = κ
    · subst h; simp
    · have h' : (κ == k) = false := by simpa [beq_iff_eq] using Ne.symm h
      rw [if_neg h, h', RTree.invOf_eq_lookup κ c]
  | .readout _ _ _ _ => by simp [RTree.invOf, RTree.crossInvs]
  | .corner _ => by simp [RTree.invOf, RTree.crossInvs]

theorem RForest.invOf_eq_lookup (κ : ℕ) : ∀ cs : RForest, RForest.invOf κ cs = cs.crossInvs.lookup κ
  | .nil => by simp [RForest.invOf, RForest.crossInvs]
  | .cons t rest => by
    simp only [RForest.invOf, RForest.crossInvs, lookup_append_orElse, RTree.invOf_eq_lookup κ t,
      RForest.invOf_eq_lookup κ rest]
end

mutual
theorem RTree.crossInvs_fst : ∀ t : RTree, t.crossInvs.map Prod.fst = t.crossingKeys
  | .equality cs => by simp only [RTree.crossInvs, RTree.crossingKeys]; exact RForest.crossInvs_fst cs
  | .crossing k _ inv c => by simp [RTree.crossInvs, RTree.crossingKeys, RTree.crossInvs_fst c]
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl

theorem RForest.crossInvs_fst : ∀ cs : RForest, cs.crossInvs.map Prod.fst = cs.crossingKeys
  | .nil => rfl
  | .cons t rest => by
    simp [RForest.crossInvs, RForest.crossingKeys, RTree.crossInvs_fst t, RForest.crossInvs_fst rest]
end

mutual
theorem RTree.crossingKeys_sublist_keys : ∀ t : RTree, List.Sublist t.crossingKeys t.keys
  | .equality cs => by simp only [RTree.crossingKeys, RTree.keys]; exact RForest.crossingKeys_sublist_keys cs
  | .crossing k _ inv c => by
    simp only [RTree.crossingKeys, RTree.keys]; exact (RTree.crossingKeys_sublist_keys c).cons₂ k
  | .readout k _ _ _ => by simp [RTree.crossingKeys, RTree.keys]
  | .corner _ => by simp [RTree.crossingKeys, RTree.keys]

theorem RForest.crossingKeys_sublist_keys : ∀ cs : RForest, List.Sublist cs.crossingKeys cs.keys
  | .nil => List.Sublist.refl _
  | .cons t rest => by
    simp only [RForest.crossingKeys, RForest.keys]
    exact (RTree.crossingKeys_sublist_keys t).append (RForest.crossingKeys_sublist_keys rest)
end

/-- The orientation of a key read over a list of trees is its first orientation in their crossings. -/
theorem reduceOption_invOf (κ : ℕ) : ∀ l : List RTree,
    ((l.map (RTree.invOf κ)).reduceOption.headD false) = ((l.flatMap RTree.crossInvs).lookup κ).getD false
  | [] => rfl
  | t :: l => by
    rw [List.map_cons, List.flatMap_cons, lookup_append_orElse, ← RTree.invOf_eq_lookup]
    cases h : RTree.invOf κ t with
    | none => simp only [List.reduceOption_cons_of_none, Option.orElse]; exact reduceOption_invOf κ l
    | some b => simp [List.reduceOption_cons_of_some, Option.orElse]

theorem mem_fst_of_lookup {κ : ℕ} {b : Bool} : ∀ {A : List (ℕ × Bool)}, A.lookup κ = some b → κ ∈ A.map Prod.fst
  | [], h => by simp at h
  | (x1, x2) :: A, h => by
    simp only [List.lookup] at h
    split at h
    · next hh => simp only [beq_iff_eq] at hh; simp [hh]
    · exact List.mem_cons_of_mem _ (mem_fst_of_lookup h)

theorem lookup_of_sublist {κ : ℕ} {b : Bool} : ∀ {A B : List (ℕ × Bool)}, List.Sublist A B → (B.map Prod.fst).Nodup →
    A.lookup κ = some b → B.lookup κ = some b
  | _, _, .slnil, _, h => h
  | A, (y :: B), .cons _ hs, hnd, h => by
    have hnd' : (B.map Prod.fst).Nodup := (List.nodup_cons.mp (by simpa using hnd)).2
    have ih := lookup_of_sublist hs hnd' h
    have hyκ : y.1 ≠ κ := by
      intro e
      have hm : κ ∈ B.map Prod.fst := (hs.map Prod.fst).subset (mem_fst_of_lookup h)
      exact (List.nodup_cons.mp (by simpa using hnd)).1 (e ▸ hm)
    obtain ⟨y1, y2⟩ := y
    simp only [List.lookup]
    have : (κ == y1) = false := by simpa [beq_iff_eq] using Ne.symm hyκ
    rw [this]; exact ih
  | _, _, .cons₂ x hs, hnd, h => by
    obtain ⟨x1, x2⟩ := x
    simp only [List.lookup] at h ⊢
    cases hb : (κ == x1)
    · simp only [hb] at h ⊢
      exact lookup_of_sublist hs (List.nodup_cons.mp (by simpa using hnd)).2 h
    · simp only [hb] at h ⊢; exact h

theorem lookup_isSome_of_mem_mg {κ : ℕ} : ∀ {A : List (ℕ × Bool)}, κ ∈ A.map Prod.fst → ∃ b, A.lookup κ = some b
  | [], h => by simp at h
  | (x1, x2) :: A, h => by
    simp only [List.lookup]
    cases hb : (κ == x1)
    · simp only [hb]
      have : κ ∈ A.map Prod.fst := by
        simp only [List.map_cons, List.mem_cons] at h
        rcases h with h | h
        · simp [h] at hb
        · exact h
      exact lookup_isSome_of_mem_mg this
    · exact ⟨x2, by simp⟩

theorem RForest.collapseR_crossInvs (cs : RForest) : (cs.collapseR).crossInvs = cs.crossInvs := by
  match cs with
  | .nil => rfl
  | .cons t .nil => simp [RForest.collapseR, RForest.crossInvs]
  | .cons t (.cons u rest) => rfl

theorem RTree.dropEq_crossInvs (k : ℕ) (t : RTree) : List.Sublist (t.dropEq k).crossInvs t.crossInvs := by
  match t with
  | .equality (.cons a rest) =>
    simp only [RTree.dropEq]
    split
    · rw [RForest.collapseR_crossInvs]
      simp only [RTree.crossInvs, RForest.crossInvs]
      exact List.sublist_append_right _ _
    · exact List.Sublist.refl _
  | .equality .nil => simp only [RTree.dropEq]; split <;> exact List.Sublist.refl _
  | .crossing _ _ _ _ =>
    simp only [RTree.dropEq]; split <;> first | exact List.nil_sublist _ | exact List.Sublist.refl _
  | .readout _ _ _ _ =>
    simp only [RTree.dropEq]; split <;> first | exact List.nil_sublist _ | exact List.Sublist.refl _
  | .corner _ =>
    simp only [RTree.dropEq]; split <;> first | exact List.nil_sublist _ | exact List.Sublist.refl _

theorem RTree.dropAt_crossInvs (root : Bool) (k : ℕ) (t : RTree) :
    List.Sublist (t.dropAt root k).crossInvs t.crossInvs := by
  unfold RTree.dropAt
  split
  · split
    · next κ p i c => exact (RTree.dropEq_crossInvs k c).cons₂ (κ, i)
    · exact RTree.dropEq_crossInvs k _
  · exact RTree.dropEq_crossInvs k t

/-- The keys of the crossings of the trees of a record with distinct keys are distinct. -/
theorem crossInvs_nodup {s : Record} (h : (s.rtrees.flatMap RTree.keys).Nodup) :
    ((s.trees.flatMap RTree.crossInvs).map Prod.fst).Nodup := by
  have e : (s.trees.flatMap RTree.crossInvs).map Prod.fst = s.trees.flatMap RTree.crossingKeys := by
    rw [List.map_flatMap]; exact List.flatMap_congr fun t _ => RTree.crossInvs_fst t
  rw [e]
  exact h.sublist (flatMap_sublist_pointwise _ fun t _ => RTree.crossingKeys_sublist_keys t)

/-- **An item keeps its string** when the program is extended, the crossings of the trees are a sublist of the old
ones with distinct keys, its node is an old node, and the crossing of its key is still in the trees. -/
theorem itemWord_eq_of_sublist {s s' : Record} {more : WordProgram} (hp : s'.program = s.program ++ more)
    (hsub : List.Sublist (s'.trees.flatMap RTree.crossInvs) (s.trees.flatMap RTree.crossInvs))
    (hnd : ((s.trees.flatMap RTree.crossInvs).map Prod.fst).Nodup) {it : RItem}
    (hn : it.node < s.program.length) (hk : it.side.isSome → it.key ∈ s'.crossingKeys) :
    s'.itemWord it = s.itemWord it := by
  have hinv : it.side.isSome → ((s'.rtrees.map (RTree.invOf it.key)).reduceOption.headD false) =
      ((s.rtrees.map (RTree.invOf it.key)).reduceOption.headD false) := by
    intro hs
    show ((s'.trees.map (RTree.invOf it.key)).reduceOption.headD false) =
      ((s.trees.map (RTree.invOf it.key)).reduceOption.headD false)
    rw [reduceOption_invOf, reduceOption_invOf]
    have hm : it.key ∈ (s'.trees.flatMap RTree.crossInvs).map Prod.fst := by
      have e : (s'.trees.flatMap RTree.crossInvs).map Prod.fst = s'.trees.flatMap RTree.crossingKeys := by
        rw [List.map_flatMap]; exact List.flatMap_congr fun t _ => RTree.crossInvs_fst t
      rw [e]; exact hk hs
    obtain ⟨b, hb⟩ := lookup_isSome_of_mem_mg hm
    rw [hb, lookup_of_sublist hsub hnd hb]
  unfold Record.itemWord
  rcases h : it.side with _ | ⟨_ | _⟩
  · simp only [hp]; exact WordProgram.word_append _ _ hn
  · have := hinv (by rw [h]; rfl)
    simp only [hp, this, crossWord_append_prog _ _ hn]
  · have := hinv (by rw [h]; rfl)
    simp only [hp, this, crossWord_append_prog _ _ hn]

end SymPlGH.Paper.Section14Record
