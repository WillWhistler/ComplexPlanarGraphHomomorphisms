module

public import SymPlGH.Paper.Section14RecordMoveWBClearPassInvContents
public import SymPlGH.Paper.Section14RecordMoveWBClearDenotesTrees

/-!
# The strings of the items after the pass of a deleted corner (proof of Theorem 14.10, `Clearing`, on records)

An item of a reading reads the string of its node, or (a side of a crossing) the string of the crossing or its dual,
by the passage of the crossing with its key among the trees (`Record.itemWord`, `RTree.invOf`). With distinct keys the
passage is read off the one tree with that crossing (`headD_invOf`). The pass keeps the passages
(`RTree.setNode_invOf`, `RTree.substCorner_invOf_ne`) and gives a new crossing the inverse passage
(`RTree.substCorner_invOf_self`). So after the pass the old items read their old strings (`passRec_itemWord_old`),
the moved items the strings of the pieces (`passRec_itemWord_moved`), and the sides of the crossing of the pass the
old sides extended by the string `Y` of the pieces (`passRec_itemWord_near`, `passRec_itemWord_far`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## Passages of crossings -/

mutual
theorem RTree.invOf_some_mem (key : ℕ) : ∀ (t : RTree) {b : Bool}, t.invOf key = some b → key ∈ t.crossingKeys
  | .equality cs, _, h => RForest.invOf_some_mem key cs h
  | .crossing k _ i c, b, h => by
    simp only [RTree.invOf] at h
    split at h
    · next e => simp [RTree.crossingKeys, e]
    · simp [RTree.crossingKeys, RTree.invOf_some_mem key c h]
  | .readout _ _ _ _, _, h => by simp [RTree.invOf] at h
  | .corner _, _, h => by simp [RTree.invOf] at h
theorem RForest.invOf_some_mem (key : ℕ) : ∀ (cs : RForest) {b : Bool}, cs.invOf key = some b →
    key ∈ cs.crossingKeys
  | .nil, _, h => by simp [RForest.invOf] at h
  | .cons t rest, b, h => by
    simp only [RForest.invOf] at h
    cases ht : t.invOf key with
    | none =>
      rw [ht] at h
      simp only [Option.orElse_none] at h
      simp [RForest.crossingKeys, RForest.invOf_some_mem key rest h]
    | some c => simp [RForest.crossingKeys, RTree.invOf_some_mem key t ht]
end

mutual
theorem RTree.invOf_of_mem (key : ℕ) : ∀ t : RTree, key ∈ t.crossingKeys → ∃ b, t.invOf key = some b
  | .equality cs, h => RForest.invOf_of_mem key cs h
  | .crossing k _ i c, h => by
    simp only [RTree.invOf]
    split
    · exact ⟨i, rfl⟩
    · next e =>
      simp only [RTree.crossingKeys, List.mem_cons] at h
      exact RTree.invOf_of_mem key c (h.resolve_left (Ne.symm e))
  | .readout _ _ _ _, h => by simp [RTree.crossingKeys] at h
  | .corner _, h => by simp [RTree.crossingKeys] at h
theorem RForest.invOf_of_mem (key : ℕ) : ∀ cs : RForest, key ∈ cs.crossingKeys → ∃ b, cs.invOf key = some b
  | .nil, h => by simp [RForest.crossingKeys] at h
  | .cons t rest, h => by
    simp only [RForest.invOf]
    cases ht : t.invOf key with
    | none =>
      simp only [Option.orElse_none]
      simp only [RForest.crossingKeys, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨b, hb⟩ := RTree.invOf_of_mem key t h; rw [ht] at hb; cases hb
      · exact RForest.invOf_of_mem key rest h
    | some c => exact ⟨c, rfl⟩
end

/-- **With distinct keys, the passage of a crossing is that of the one tree with its key.** -/
theorem headD_invOf {key : ℕ} {b : Bool} : ∀ {ts : List RTree} {t : RTree}, t ∈ ts → t.invOf key = some b →
    (ts.flatMap RTree.keys).Nodup → (ts.map (RTree.invOf key)).reduceOption.headD false = b
  | [], _, ht, _, _ => by simp at ht
  | u :: us, t, ht, hb, hnd => by
    rw [List.flatMap_cons, List.nodup_append] at hnd
    cases hu : u.invOf key with
    | none =>
      simp only [List.map_cons, hu, List.reduceOption_cons_of_none]
      rcases List.mem_cons.mp ht with rfl | ht
      · rw [hu] at hb; cases hb
      · exact headD_invOf ht hb hnd.2.1
    | some c =>
      simp only [List.map_cons, hu, List.reduceOption_cons_of_some, List.headD_cons]
      rcases List.mem_cons.mp ht with rfl | ht
      · rw [hu] at hb; cases hb; rfl
      · exfalso
        have h1 := RTree.crossingKeys_sub_keys u key (RTree.invOf_some_mem key u hu)
        have h2 := RTree.crossingKeys_sub_keys t key (RTree.invOf_some_mem key t hb)
        exact hnd.2.2 key h1 key (List.mem_flatMap.mpr ⟨t, ht, h2⟩) rfl

mutual
theorem RTree.setNode_invOf (κ p' key : ℕ) : ∀ t : RTree, (t.setNode κ p').invOf key = t.invOf key
  | .equality cs => RForest.setNode_invOf κ p' key cs
  | .crossing k p i c => by
    simp only [RTree.setNode, RTree.invOf]
    rw [RTree.setNode_invOf κ p' key c]
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl
theorem RForest.setNode_invOf (κ p' key : ℕ) : ∀ cs : RForest, (cs.setNode κ p').invOf key = cs.invOf key
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.setNode, RForest.invOf]
    rw [RTree.setNode_invOf κ p' key t, RForest.setNode_invOf κ p' key rest]
end

section Subst

variable (cn κ p' : ℕ)

mutual
theorem RTree.substCorner_invOf_ne {key : ℕ} (hk : key ≠ κ) : ∀ t : RTree,
    (RTree.substCorner cn (passX cn κ p') t).invOf key = t.invOf key
  | .equality cs => RForest.substCorner_invOf_ne hk cs
  | .crossing k p i c => by
    simp only [RTree.substCorner, RTree.invOf]
    rw [RTree.substCorner_invOf_ne hk c]
  | .readout _ _ _ _ => rfl
  | .corner c => by
    simp only [RTree.substCorner]
    split
    · simp [RTree.invOf, Ne.symm hk]
    · rfl
theorem RForest.substCorner_invOf_ne {key : ℕ} (hk : key ≠ κ) : ∀ cs : RForest,
    (RForest.substCorner cn (passX cn κ p') cs).invOf key = cs.invOf key
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.substCorner, RForest.invOf]
    rw [RTree.substCorner_invOf_ne hk t, RForest.substCorner_invOf_ne hk rest]
end

mutual
theorem RTree.invOf_none_of_not_keys {key : ℕ} : ∀ t : RTree, key ∉ t.keys → t.invOf key = none
  | .equality cs, h => RForest.invOf_none_of_not_keys cs h
  | .crossing k p i c, h => by
    simp only [RTree.keys, List.mem_cons, not_or] at h
    simp only [RTree.invOf, if_neg (Ne.symm h.1)]
    exact RTree.invOf_none_of_not_keys c h.2
  | .readout _ _ _ _, _ => rfl
  | .corner _, _ => rfl
theorem RForest.invOf_none_of_not_keys {key : ℕ} : ∀ cs : RForest, key ∉ cs.keys → cs.invOf key = none
  | .nil, _ => rfl
  | .cons t rest, h => by
    simp only [RForest.keys, List.mem_append, not_or] at h
    simp only [RForest.invOf, RTree.invOf_none_of_not_keys t h.1, Option.orElse_none]
    exact RForest.invOf_none_of_not_keys rest h.2
end

mutual
theorem RTree.substCorner_invOf_self : ∀ t : RTree, κ ∉ t.keys → cn ∈ t.cornerNames →
    (RTree.substCorner cn (passX cn κ p') t).invOf κ = some true
  | .equality cs, h, hc => RForest.substCorner_invOf_self cs h hc
  | .crossing k p i c, h, hc => by
    simp only [RTree.keys, List.mem_cons, not_or] at h
    simp only [RTree.substCorner, RTree.invOf, if_neg (Ne.symm h.1)]
    exact RTree.substCorner_invOf_self c h.2 hc
  | .readout _ _ _ _, _, hc => by simp [RTree.cornerNames] at hc
  | .corner c, _, hc => by
    simp only [RTree.cornerNames, List.mem_singleton] at hc
    subst hc
    simp [RTree.substCorner, RTree.invOf]
theorem RForest.substCorner_invOf_self : ∀ cs : RForest, κ ∉ cs.keys → cn ∈ cs.cornerNames →
    (RForest.substCorner cn (passX cn κ p') cs).invOf κ = some true
  | .nil, _, hc => by simp [RForest.cornerNames] at hc
  | .cons t rest, h, hc => by
    simp only [RForest.keys, List.mem_append, not_or] at h
    simp only [RForest.substCorner, RForest.invOf]
    by_cases ht : cn ∈ t.cornerNames
    · rw [RTree.substCorner_invOf_self t h.1 ht]; rfl
    · rw [RTree.substCorner_of_not_mem cn (passX cn κ p') t ht, RTree.invOf_none_of_not_keys t h.1,
        Option.orElse_none]
      simp only [RForest.cornerNames, List.mem_append, ht, false_or] at hc
      exact RForest.substCorner_invOf_self rest h.2 hc
end

end Subst

mutual
/-- **The crossing directly above a corner leaf has its passage**, with distinct keys. -/
theorem RTree.cornerCrossing_invOf (cn : ℕ) : ∀ (t : RTree) {κ p : ℕ} {inv : Bool}, t.keys.Nodup →
    t.cornerCrossing cn = some (κ, p, inv) → t.invOf κ = some inv
  | .equality cs, _, _, _, hn, h => RForest.cornerCrossing_invOf cn cs hn h
  | .crossing key q i c, κ, p, inv, hn, h => by
    simp only [RTree.cornerCrossing] at h
    simp only [RTree.keys, List.nodup_cons] at hn
    split at h
    · cases h; simp [RTree.invOf]
    · have hc := RTree.cornerCrossing_invOf cn c hn.2 h
      have hk : key ≠ κ := by
        intro e; subst e
        exact hn.1 (RTree.crossingKeys_sub_keys c key (RTree.invOf_some_mem key c hc))
      simp only [RTree.invOf, if_neg hk]; exact hc
  | .readout _ _ _ _, _, _, _, _, h => by simp [RTree.cornerCrossing] at h
  | .corner _, _, _, _, _, h => by simp [RTree.cornerCrossing] at h
theorem RForest.cornerCrossing_invOf (cn : ℕ) : ∀ (cs : RForest) {κ p : ℕ} {inv : Bool}, cs.keys.Nodup →
    cs.cornerCrossing cn = some (κ, p, inv) → cs.invOf κ = some inv
  | .nil, _, _, _, _, h => by simp [RForest.cornerCrossing] at h
  | .cons t rest, κ, p, inv, hn, h => by
    simp only [RForest.cornerCrossing] at h
    simp only [RForest.keys, List.nodup_append] at hn
    simp only [RForest.invOf]
    cases ht : t.cornerCrossing cn with
    | none =>
      rw [ht, Option.none_or] at h
      have hr := RForest.cornerCrossing_invOf cn rest hn.2.1 h
      have hκ : κ ∉ t.keys := fun hk =>
        hn.2.2 κ hk κ (RForest.crossingKeys_sub_keys rest κ (RForest.invOf_some_mem κ rest hr)) rfl
      rw [RTree.invOf_none_of_not_keys t hκ, Option.orElse_none]; exact hr
    | some x =>
      rw [ht, Option.some_or] at h
      cases h
      rw [RTree.cornerCrossing_invOf cn t hn.1 ht]; rfl
end

/-! ## Words of items -/

/-- The string an item reads, by given passages. -/
def itemWordWith (ws : WordProgram) (inv : ℕ → Bool) (it : RItem) : Word :=
  match it.side with
  | some false => WordNode.dualWord (crossWord ws it.node (inv it.key))
  | some true => crossWord ws it.node (inv it.key)
  | none => ws.word it.node

/-- The passage of the crossing with a key, among the trees of a record. -/
def Record.invAt (r : Record) (key : ℕ) : Bool := (r.rtrees.map (RTree.invOf key)).reduceOption.headD false

theorem itemWord_eq (r : Record) (it : RItem) : r.itemWord it = itemWordWith r.program r.invAt it := by
  unfold Record.itemWord itemWordWith Record.invAt
  rcases it with ⟨key, _ | _ | _, node⟩ <;> rfl

mutual
/-- **The items of a tree read the strings of its pieces**, by the passages of its crossings. -/
theorem RTree.ritems_words (ws : WordProgram) (inv : ℕ → Bool) : ∀ t : RTree, t.keys.Nodup →
    (∀ key b, t.invOf key = some b → inv key = b) →
    t.ritems.map (itemWordWith ws inv) = t.pieces.map (pieceWord ws)
  | .equality cs, hn, hi => RForest.ritems_words ws inv cs hn hi
  | .crossing key p i c, hn, hi => by
    simp only [RTree.keys, List.nodup_cons] at hn
    have hk : inv key = i := hi key i (by simp [RTree.invOf])
    have hc : ∀ key' b, c.invOf key' = some b → inv key' = b := by
      intro key' b h
      have hne : key ≠ key' := by
        intro e; subst e
        exact hn.1 (RTree.crossingKeys_sub_keys c key (RTree.invOf_some_mem key c h))
      exact hi key' b (by simp [RTree.invOf, hne, h])
    simp only [RTree.ritems, RTree.pieces, List.map_cons, List.map_append, List.map_nil,
      RTree.ritems_words ws inv c hn.2 hc]
    simp [itemWordWith, pieceWord, hk, crossWord_not]
  | .readout _ _ p _, _, _ => by simp [RTree.ritems, RTree.pieces, itemWordWith, pieceWord, crossWord]
  | .corner _, _, _ => rfl
theorem RForest.ritems_words (ws : WordProgram) (inv : ℕ → Bool) : ∀ cs : RForest, cs.keys.Nodup →
    (∀ key b, cs.invOf key = some b → inv key = b) →
    cs.ritems.map (itemWordWith ws inv) = cs.pieces.map (pieceWord ws)
  | .nil, _, _ => rfl
  | .cons t rest, hn, hi => by
    simp only [RForest.keys, List.nodup_append] at hn
    have ht : ∀ key b, t.invOf key = some b → inv key = b := fun key b h =>
      hi key b (by simp [RForest.invOf, h])
    have hr : ∀ key b, rest.invOf key = some b → inv key = b := by
      intro key b h
      have hκ : key ∉ t.keys := fun hk =>
        hn.2.2 key hk key (RForest.crossingKeys_sub_keys rest key (RForest.invOf_some_mem key rest h)) rfl
      exact hi key b (by simp [RForest.invOf, RTree.invOf_none_of_not_keys t hκ, h])
    simp only [RForest.ritems, RForest.pieces, List.map_append]
    rw [RTree.ritems_words ws inv t hn.1 ht, RForest.ritems_words ws inv rest hn.2.1 hr]
end

end SymPlGH.Paper.Section14Record
