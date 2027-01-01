module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvInit

/-!
# The unshaded bigon on records: the facts of each face for its content step (Theorem 14.10, `The diagram`)

From the place of the visit (`VisitSpot`) and the invariants of the record, every face has the facts its content step
rests on (`faceFacts`): the reading spot; the items of the shift lie on the program and read their strings; the second
side of a cup is never the first side of a cup; an item of the new reading with the key and side of a side of a cup
is that side, which reads `PQ` or `PQ^∨`; and the two sides of `κQ` read what the first and the last visit read.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {letters : List ℕ}

/-- The item of the program an item reads spells the string it reads. -/
theorem Record.itemOf_word (r : Record) (it : RItem) : (r.itemOf it).word r.program = r.itemWord it := by
  unfold Record.itemOf Record.itemWord crossWord
  dsimp only
  split <;> (try split) <;> simp_all [Item.word, dualWord_dualWord]

namespace WBVisitKeys

variable {r : Record} {V : WBVisitKeys}

theorem mem_tagCups : ∀ {l : List (ℕ × Visit)} {c : ℕ × (RItem × RItem)}, c ∈ V.tagCups r l →
    ∃ a ∈ l, ∃ b ∈ l, c.2 = (V.leaveOf r a.2, V.enterOf r b.2)
  | [], _, h => by simp [tagCups] at h
  | [_], _, h => by simp [tagCups] at h
  | a :: b :: l, c, h => by
    simp only [tagCups, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨a, List.mem_cons_self, b, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
    · obtain ⟨a', ha', b', hb', e⟩ := mem_tagCups h
      exact ⟨a', List.mem_cons_of_mem _ ha', b', List.mem_cons_of_mem _ hb', e⟩

theorem mem_faceCups {f : List ℕ × List (List RItem) × ℕ} {c : RItem × RItem} (h : c ∈ V.faceCups r f) :
    ∃ a ∈ V.visitTagged r, ∃ b ∈ V.visitTagged r, c = (V.leaveOf r a.2, V.enterOf r b.2) := by
  unfold faceCups at h
  obtain ⟨c', hc', rfl⟩ := List.mem_map.mp h
  exact mem_tagCups (List.mem_filter.mp hc').1

theorem leaveOf_node (z : Visit) : (V.leaveOf r z).node = V.PQ := by cases z <;> rfl
theorem enterOf_node (z : Visit) : (V.enterOf r z).node = V.PQ := by cases z <;> rfl

theorem allNew_node (hlen : ∀ f ∈ r.faces, f.2.1.length = f.1.length) {it : RItem} (h : it ∈ V.allNew r) :
    it.node = V.PQ := by
  rcases List.mem_append.mp ((V.allNew_perm r hlen).subset h) with h | h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨w, -, hw⟩ := List.mem_flatMap.mp h
      obtain ⟨-, j, -, -, hn⟩ := V.mem_fringeSides r hw
      exact hn
    · obtain ⟨u, -, hw⟩ := List.mem_flatMap.mp h
      obtain ⟨-, rfl⟩ := V.mem_sectorX r hw; rfl
  · obtain ⟨u, -, hw⟩ := List.mem_flatMap.mp h
    obtain ⟨-, rfl⟩ := V.mem_sectorY r hw; rfl

theorem eq_of_ks {it it' : RItem} (h : it.ks = it'.ks) (hn : it.node = it'.node) : it = it' := by
  obtain ⟨k, s, n⟩ := it
  obtain ⟨k', s', n'⟩ := it'
  simp only [RItem.ks, Prod.mk.injEq] at h
  simp only at hn
  obtain ⟨rfl, rfl⟩ := h
  rw [hn]

theorem reading_mem_visitBase_items {fi : ℕ} (hfi : fi < r.faces.length) {it : RItem}
    (h : it ∈ Record.faceReading (V.faceAfter r (faceAt r fi))) : it ∈ (V.visitBase r).allItems := by
  refine List.mem_flatMap.mpr ⟨V.faceAfter r (faceAt r fi), ?_, ?_⟩
  · simp only [visitBase_faces]
    refine List.mem_map.mpr ⟨faceAt r fi, ?_, rfl⟩
    unfold faceAt; rw [List.getD_eq_getElem _ _ hfi]; exact List.getElem_mem _
  · unfold Record.faceReading at h
    obtain ⟨l, hl, hx⟩ := List.mem_flatten.mp h
    exact List.mem_flatten.mpr ⟨l, List.mem_reverse.mp hl, hx⟩

section Facts

variable (hs : VisitSpot r V) (hS : StageInv K letters r)
include hs hS

theorem kept_key_lt {it : RItem} (h : it ∈ V.allKept r) : it.key < V.b := by
  rcases allKept_mem hS.facesNodup.2.2 h with ⟨e, he⟩ | ⟨h₁, -⟩
  · refine hs.b_fresh _ ?_
    unfold Record.stretchItems at he
    obtain ⟨u, hu, hit⟩ := List.mem_flatMap.mp he
    cases hl : r.stretches.lookup e with
    | none => rw [hl] at hu; simp at hu
    | some l =>
      rw [hl] at hu
      have hm := stretch_mem_of_lookup _ e l hl
      have hk : it.key ∈ u.2.keys := by
        cases hsd : it.side with
        | some b => exact RTree.crossingKey_mem_keys _ _ (RTree.crossingKey_of_ritems _ _ hit (by simp [hsd]))
        | none => exact RTree.readoutKey_mem_keys _ _ (RTree.readoutKey_of_ritems _ _ hit hsd)
      exact List.mem_flatMap.mpr ⟨u.2, by
        simp only [Record.rtrees, List.mem_append, List.mem_flatMap, List.mem_map]
        exact Or.inr ⟨(e, l), hm, u, hu, rfl⟩, hk⟩
  · exact hs.b_fresh _ (Record.key_mem_of_keyed hS.keyed h₁)

/-- **An item of a reading after the visit with a key at or above `b` is a new item, on `PQ`.** -/
theorem new_of_key_ge {it : RItem} (hit : it ∈ (V.visitBase r).allItems) (hk : V.b ≤ it.key) : it.node = V.PQ := by
  rcases List.mem_append.mp ((V.visitBase_allItems_perm r).subset hit) with h | h
  · have := kept_key_lt hs hS h; omega
  · exact allNew_node hS.facesNodup.2.2 h

theorem leaveOf_key_ge {a : ℕ × Visit} (ha : a ∈ V.visitTagged r) : V.b ≤ (V.leaveOf r a.2).key := by
  obtain ⟨-, (⟨x, hx, -⟩ | ⟨j, hj, -⟩)⟩ := visitTagged_spec hs hS.keysNodup hS.stretchesKeyed ha
  · rw [hx]; simp [leaveOf, leaveItem, cornerKey]
  · rw [hj]; simp only [leaveOf, fringeKey]; omega

theorem enterOf_key_ge {a : ℕ × Visit} (ha : a ∈ V.visitTagged r) : V.b ≤ (V.enterOf r a.2).key := by
  obtain ⟨-, (⟨x, hx, -⟩ | ⟨j, hj, -⟩)⟩ := visitTagged_spec hs hS.keysNodup hS.stretchesKeyed ha
  · rw [hx]; simp [enterOf, enterItem, cornerKey]
  · rw [hj]; simp only [enterOf, fringeKey]; omega

/-- The sides of the visits: the entering side of one visit is never the leaving side of a visit. -/
theorem enter_ne_leave {a b : ℕ × Visit} (ha : a ∈ V.visitTagged r) (hb : b ∈ V.visitTagged r) :
    (V.enterOf r a.2).ks ≠ (V.leaveOf r b.2).ks := by
  obtain ⟨-, ha'⟩ := visitTagged_spec hs hS.keysNodup hS.stretchesKeyed ha
  obtain ⟨-, hb'⟩ := visitTagged_spec hs hS.keysNodup hS.stretchesKeyed hb
  rcases ha' with ⟨x, hx, hxc, -⟩ | ⟨j, hj, -⟩
  · rcases hb' with ⟨y, hy, hyc, -⟩ | ⟨j', hj', -⟩
    · rw [hx, hy]
      simp only [enterOf, leaveOf, enterItem, leaveItem, RItem.ks, cornerKey, Prod.mk.injEq, Option.some.injEq]
      intro e
      simp only [Prod.mk.injEq, Option.some.injEq] at e
      have : x = y := by omega
      subst this
      cases isRoot r x <;> simp at e
    · rw [hx, hj']
      simp only [enterOf, leaveOf, enterItem, RItem.ks, Prod.mk.injEq]
      intro e
      simp only [Prod.mk.injEq] at e
      exact absurd e.1 (Nat.ne_of_lt (V.cornerKey_lt_fringeKey r hxc _ _))
  · rcases hb' with ⟨y, hy, hyc, -⟩ | ⟨j', hj', -⟩
    · rw [hj, hy]
      simp only [enterOf, leaveOf, leaveItem, RItem.ks, Prod.mk.injEq]
      intro e
      simp only [Prod.mk.injEq] at e
      exact absurd e.1.symm (Nat.ne_of_lt (V.cornerKey_lt_fringeKey r hyc _ _))
    · rw [hj, hj']
      simp [enterOf, leaveOf, RItem.ks]

theorem visitList_mem {z : Visit} (hz : z ∈ V.visitList r) : ∃ a ∈ V.visitTagged r, a.2 = z := by
  unfold visitList at hz
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
  exact ⟨a, ha, rfl⟩

theorem reading_mem_allItems {fi : ℕ} (hfi : fi < r.faces.length) {it : RItem}
    (h : it ∈ Record.faceReading (faceAt r fi)) : it ∈ r.allItems := by
  refine List.mem_flatMap.mpr ⟨faceAt r fi, ?_, ?_⟩
  · unfold faceAt; rw [List.getD_eq_getElem _ _ hfi]; exact List.getElem_mem _
  · unfold Record.faceReading at h
    obtain ⟨l, hl, hx⟩ := List.mem_flatten.mp h
    exact List.mem_flatten.mpr ⟨l, List.mem_reverse.mp hl, hx⟩

/-- **The facts of every face for its content step.** -/
theorem faceFacts {fi : ℕ} (hfi : fi < r.faces.length) : V.FaceFacts r (V.visitBase r).itemWord fi := by
  have hk := hS.keysNodup
  have hsk := hS.stretchesKeyed
  have hnode : ∀ it ∈ r.allItems, it.node < r.program.length := by
    intro it hit
    obtain ⟨t, ht, hit'⟩ := List.mem_flatMap.mp (hS.itemsOfTrees it hit)
    exact RTree.ritem_node_lt t (hS.treesBelow t ht) it hit'
  -- an item of the new reading with the key and side of a side of a visit is that side
  have same : ∀ (y : RItem), y ∈ Record.faceReading (V.faceAfter r (faceAt r fi)) → ∀ (z : RItem),
      V.b ≤ z.key → z.node = V.PQ → y.ks = z.ks → y = z := by
    intro y hy z hz hzn e
    have hyk : y.key = z.key := congrArg Prod.fst e
    refine eq_of_ks e ?_
    rw [new_of_key_ge hs hS (reading_mem_visitBase_items hfi hy) (by omega), hzn]
  refine ⟨hs.reading fi hfi, fun x hx => ?_, fun c hc c' hc' => ?_, fun c hc a ha e => ?_, fun c hc a ha e => ?_,
    fun x hx hu => ?_⟩
  · have hxo := reading_mem_allItems hs hS hfi (List.mem_of_mem_take hx)
    refine ⟨by unfold Record.itemOf; dsimp only; split <;> exact hnode x hxo, ?_⟩
    rw [Record.itemOf_word, itemWord_old hs hk (hs.b_fresh _ (Record.key_mem_of_keyed hS.keyed hxo))]
  · obtain ⟨a, ha, b, hb, rfl⟩ := mem_faceCups hc
    obtain ⟨a', ha', b', hb', rfl⟩ := mem_faceCups hc'
    exact enter_ne_leave hs hS hb ha'
  · obtain ⟨a', ha', b', hb', rfl⟩ := mem_faceCups hc
    rw [same a ha _ (leaveOf_key_ge hs hS ha') (leaveOf_node _) e]
    exact itemWord_leaveOf hs hk hsk ha'
  · obtain ⟨a', ha', b', hb', rfl⟩ := mem_faceCups hc
    rw [same a ha _ (enterOf_key_ge hs hS hb') (enterOf_node _) e]
    exact itemWord_enterOf hs hk hsk hb'
  · have hkQ : ∀ sd : Option Bool, (⟨V.kQ, sd, V.PQ⟩ : RItem) ∈ Record.faceReading (faceAt r fi) → V.kQ < V.b :=
      fun sd h => hs.b_fresh _ (Record.key_mem_of_keyed hS.keyed (reading_mem_allItems hs hS hfi h))
    unfold unrename at hu ⊢
    split
    · next h₁ =>
      rw [if_pos h₁] at hu
      have hb := hkQ _ hu
      cases hz : (V.visitList r).head? with
      | none => rw [hz] at h₁; cases h₁
      | some z =>
        rw [hz] at h₁
        simp only [Option.map_some, Option.some.injEq] at h₁
        obtain ⟨a', ha', rfl⟩ := visitList_mem hs hS (List.mem_of_head? hz)
        rw [same x hx _ (enterOf_key_ge hs hS ha') (enterOf_node _) h₁.symm, itemWord_enterOf hs hk hsk ha',
          Record.itemWord_of_inv _ _ (headD_kQ hs hk hb)]
        simp [crossWord]
    · next h₁ =>
      rw [if_neg h₁] at hu
      split
      · next h₂ =>
        rw [if_pos h₂] at hu
        have hb := hkQ _ hu
        cases hz : (V.visitList r).getLast? with
        | none => rw [hz] at h₂; cases h₂
        | some z =>
          rw [hz] at h₂
          simp only [Option.map_some, Option.some.injEq] at h₂
          obtain ⟨a', ha', rfl⟩ := visitList_mem hs hS (List.mem_of_getLast? hz)
          rw [same x hx _ (leaveOf_key_ge hs hS ha') (leaveOf_node _) h₂.symm, itemWord_leaveOf hs hk hsk ha',
            Record.itemWord_of_inv _ _ (headD_kQ hs hk hb)]
          simp [crossWord]
      · rfl

end Facts

end WBVisitKeys

end SymPlGH.Paper.Section14Record
