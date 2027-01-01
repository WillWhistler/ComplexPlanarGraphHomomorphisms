module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafContentWords

/-!
# The block of the closed tree of the leaf, entry by entry (proof of Lemma 14.23, `Boxes`)

The items of a tree, read with the orientation of their crossings in the tree, read the strings of the entries of its
contour (`RTree.zitems_wordOf`); so the items of a tree of a record read, item by item, the strings of the entries of
its contour (`Record.zitems_itemWord`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

mutual
theorem RTree.invOf_eq_none_sl {key : ℕ} : ∀ t : RTree, key ∉ t.keys → t.invOf key = none
  | .equality cs, h => RForest.invOf_eq_none_sl cs (by simpa [RTree.keys] using h)
  | .crossing k _ _ c, h => by
    simp only [RTree.keys, List.mem_cons, not_or] at h
    simp only [RTree.invOf, if_neg (Ne.symm h.1)]
    exact RTree.invOf_eq_none_sl c h.2
  | .readout _ _ _ _, _ => rfl
  | .corner _, _ => rfl

theorem RForest.invOf_eq_none_sl {key : ℕ} : ∀ cs : RForest, key ∉ cs.keys → cs.invOf key = none
  | .nil, _ => rfl
  | .cons t rest, h => by
    simp only [RForest.keys, List.mem_append, not_or] at h
    simp only [RForest.invOf, RTree.invOf_eq_none_sl t h.1, Option.orElse_eq_or, Option.none_or]
    exact RForest.invOf_eq_none_sl rest h.2
end

theorem dualWord_crossWord_sl (ws : WordProgram) (p : ℕ) (inv : Bool) :
    WordNode.dualWord (crossWord ws p inv) = crossWord ws p (!inv) := by
  have := dualWord_crossWord_not ws p (!inv)
  rw [Bool.not_not] at this
  exact this

mutual
/-- **The items of a tree, read with the orientations of its crossings, read the strings of the entries of its
contour.** -/
theorem RTree.zitems_wordOf (ws : WordProgram) : ∀ t : RTree, t.keys.Nodup → ∀ z ∈ t.zitems,
    wordOf ws ((t.invOf z.1.key).getD false) z.1 = crossWord ws z.2.1 z.2.2
  | .equality cs, hnd, z, hz => RForest.zitems_wordOf ws cs (by simpa [RTree.keys] using hnd) z hz
  | .crossing key p inv c, hnd, z, hz => by
    simp only [RTree.keys, List.nodup_cons] at hnd
    simp only [RTree.zitems, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | hz | rfl
    · simp [RTree.invOf, wordOf, dualWord_crossWord_sl]
    · have hk : z.1.key ∈ c.keys := RTree.zitems_keys c z hz
      have hne : key ≠ z.1.key := fun e => hnd.1 (e ▸ hk)
      simp only [RTree.invOf, if_neg hne]
      exact RTree.zitems_wordOf ws c hnd.2 z hz
    · simp [RTree.invOf, wordOf]
  | .readout key _ p _, _, z, hz => by
    simp only [RTree.zitems, List.mem_singleton] at hz
    subst hz
    simp [wordOf, crossWord]
  | .corner _, _, z, hz => by simp [RTree.zitems] at hz

theorem RForest.zitems_wordOf (ws : WordProgram) : ∀ cs : RForest, cs.keys.Nodup → ∀ z ∈ cs.zitems,
    wordOf ws (((RTree.equality cs).invOf z.1.key).getD false) z.1 = crossWord ws z.2.1 z.2.2
  | .nil, _, z, hz => by simp [RForest.zitems] at hz
  | .cons t rest, hnd, z, hz => by
    simp only [RForest.keys, List.nodup_append] at hnd
    simp only [RForest.zitems, List.mem_append] at hz
    rcases hz with hz | hz
    · have ht := RTree.zitems_wordOf ws t hnd.1 z hz
      have hk : z.1.key ∈ t.keys := RTree.zitems_keys t z hz
      have hr : rest.invOf z.1.key = none :=
        RForest.invOf_eq_none_sl rest fun h => hnd.2.2 _ hk _ h rfl
      show wordOf ws ((RForest.invOf z.1.key (.cons t rest)).getD false) z.1 = _
      simp only [RForest.invOf]
      cases hv : t.invOf z.1.key with
      | none => rw [hv] at ht; simpa [hr] using ht
      | some v => rw [hv] at ht; simpa using ht
    · have hk : z.1.key ∈ rest.keys := RForest.zitems_keys rest z hz
      have ht : t.invOf z.1.key = none := RTree.invOf_eq_none_sl t fun h => hnd.2.2 _ h _ hk rfl
      have := RForest.zitems_wordOf ws rest hnd.2.1 z hz
      show wordOf ws ((RForest.invOf z.1.key (.cons t rest)).getD false) z.1 = _
      simp only [RForest.invOf, ht, Option.orElse_eq_or, Option.none_or]
      exact this
end

/-- **The items of a tree of a record read, item by item, the strings of the entries of its contour.** -/
theorem Record.zitems_itemWord {r : Record} (hnd : (r.rtrees.flatMap RTree.keys).Nodup) {t : RTree}
    (ht : t ∈ r.rtrees) : ∀ z ∈ t.zitems, r.itemWord z.1 = crossWord r.program z.2.1 z.2.2 := by
  intro z hz
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
  have hk : z.1.key ∈ r.rtrees[i].keys := RTree.zitems_keys _ z hz
  rw [Record.itemWord_eq, reduceOption_headD_of_unique false _ i (by simpa using hi)]
  · simpa using RTree.zitems_wordOf r.program _ (List.nodup_flatMap.mp hnd |>.1 _ ht) z hz
  · intro j hj hne
    simp only [List.getElem_map]
    exact RTree.invOf_eq_none_sl _ (flatMap_nodup_disjoint hnd hi (by simpa using hj) (Ne.symm hne) hk)

end SymPlGH.Paper.Section14Record
