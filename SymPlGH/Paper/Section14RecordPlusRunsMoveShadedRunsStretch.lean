module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsPieceCovers
public import SymPlGH.Paper.Section14RecordMoveShadedLeafBoxCups
public import SymPlGH.Paper.Section14RecordMoveWBClearPassInvItemWords
public import SymPlGH.Paper.Section14RecordMoveShadedReadingWords

/-!
# The items of a tree with the entries of its contour (Lemma 14.40)

An item of a tree and the entry of its contour at the same place (`RTree.zitems`) have the same node, and the passage
of the entry is the one the item reads with the orientation of its crossing (`RTree.zitems_inv`). In a record whose
trees have distinct keys, the side of an item of one of its trees reads the dual of the string of its node exactly
when its entry of the contour reads its node backwards (`Record.sideDual_zitems`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

mutual
/-- **The passage of an entry of the contour against the orientation of the crossing of its item.** -/
theorem RTree.zitems_inv : ∀ t : RTree, t.keys.Nodup → ∀ z ∈ t.zitems, z.1.node = z.2.1 ∧
    (z.1.side = some false → t.invOf z.1.key = some (!z.2.2)) ∧
    (z.1.side = some true → t.invOf z.1.key = some z.2.2) ∧ (z.1.side = none → z.2.2 = false)
  | .equality cs, hnd, z, hz => by
    have h := RForest.zitems_inv cs (by simpa [RTree.keys] using hnd) z hz
    simpa [RTree.invOf] using h
  | .crossing key p inv c, hnd, z, hz => by
    simp only [RTree.keys, List.nodup_cons] at hnd
    simp only [RTree.zitems, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | hz | rfl
    · simp [RTree.invOf]
    · have hk : z.1.key ∈ c.keys := RTree.zitems_keys c z hz
      have hne : key ≠ z.1.key := fun e => hnd.1 (e ▸ hk)
      simp only [RTree.invOf, if_neg hne]
      exact RTree.zitems_inv c hnd.2 z hz
    · simp [RTree.invOf]
  | .readout key _ p _, _, z, hz => by
    simp only [RTree.zitems, List.mem_singleton] at hz
    subst hz; simp
  | .corner _, _, z, hz => by simp [RTree.zitems] at hz

theorem RForest.zitems_inv : ∀ cs : RForest, cs.keys.Nodup → ∀ z ∈ cs.zitems, z.1.node = z.2.1 ∧
    (z.1.side = some false → cs.invOf z.1.key = some (!z.2.2)) ∧
    (z.1.side = some true → cs.invOf z.1.key = some z.2.2) ∧ (z.1.side = none → z.2.2 = false)
  | .nil, _, z, hz => by simp [RForest.zitems] at hz
  | .cons t rest, hnd, z, hz => by
    simp only [RForest.keys] at hnd
    have hd := List.nodup_append.mp hnd
    rcases List.mem_append.mp hz with hz | hz
    · obtain ⟨h1, h2, h3, h4⟩ := RTree.zitems_inv t hd.1 z hz
      refine ⟨h1, fun hs => ?_, fun hs => ?_, h4⟩
      · simp [RForest.invOf, h2 hs]
      · simp [RForest.invOf, h3 hs]
    · obtain ⟨h1, h2, h3, h4⟩ := RForest.zitems_inv rest hd.2.1 z hz
      have hk : z.1.key ∉ t.keys := fun hm => hd.2.2 _ hm _ (RForest.zitems_keys rest z hz) rfl
      have hn := RTree.invOf_none_of_not_keys t hk
      refine ⟨h1, fun hs => ?_, fun hs => ?_, h4⟩
      · simp [RForest.invOf, hn, h2 hs]
      · simp [RForest.invOf, hn, h3 hs]
end

/-- **The side of an item of a tree of a record reads the dual of its string exactly when its entry of the contour
reads its node backwards.** -/
theorem Record.sideDual_zitems {r : Record} (hnd : (r.rtrees.flatMap RTree.keys).Nodup) {t : RTree} (ht : t ∈ r.rtrees)
    {z : RItem × (ℕ × Bool)} (hz : z ∈ t.zitems) :
    Record.sideDual r z.1.key z.1.sideCode = z.2.2 := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
  have hndt : (r.rtrees[i]).keys.Nodup := (List.nodup_flatMap.mp hnd).1 _ ht
  have hcons : ∀ key b, (r.rtrees[i]).invOf key = some b → r.passOf key = b := by
    intro key b hkb
    have hk : key ∈ (r.rtrees[i]).keys := RTree.crossingKeys_sub_keys _ _ (RTree.invOf_some_mem key _ hkb)
    unfold Record.passOf
    rw [reduceOption_headD_of_unique false _ i (by simpa using hi)]
    · simp [hkb]
    · intro j hj hne
      simp only [List.getElem_map]
      exact RTree.invOf_none _ (flatMap_nodup_disjoint hnd hi (by simpa using hj) (Ne.symm hne) hk)
  have hlk : ∀ key b, (r.rtrees[i]).invOf key = some b → (Record.crossingInvs r).lookup key = some b := by
    intro key b hkb
    have hp := hcons key b hkb
    rw [Record.passOf_eq_lookup] at hp
    have hmem : (key, b) ∈ Record.crossingInvs r := by
      unfold Record.crossingInvs
      refine List.mem_flatMap.mpr ⟨r.rtrees[i], ht, ?_⟩
      have := RTree.invOf_eq_lookupKI key (r.rtrees[i])
      rw [hkb] at this
      exact mem_of_lookup' this.symm
    cases hl : (Record.crossingInvs r).lookup key with
    | none => exact absurd hl (lookup_ne_none_of_mem hmem)
    | some b' => rw [hl] at hp; simp only [Option.getD_some] at hp; rw [hp]
  obtain ⟨-, h2, h3, h4⟩ := RTree.zitems_inv _ hndt z hz
  unfold Record.sideDual RItem.sideCode
  rcases hs : z.1.side with _ | _ | _
  · simp [readSide, h4 hs]
  · rw [hlk _ _ (h2 hs)]; simp [nearSide]
  · rw [hlk _ _ (h3 hs)]; simp [farSide]

end SymPlGH.Paper.Section14Record
