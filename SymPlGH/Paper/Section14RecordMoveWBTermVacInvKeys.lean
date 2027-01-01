module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvShape

/-!
# The unshaded bigon on records: the items of a crossing in the readings (Theorem 14.10, `The content`)

With the items keyed and the keys of the trees distinct, a crossing key is not a readout key, and the items of the
readings with the key of a crossing are its near side, at one place, and its far side, at one place
(`vac_key_cases`). So at the bigon the near side of the crossing above the leaf is the only item with its key in the
reading of the disk, and the far side the only one in the reading of the face beyond (`vac_keys_near`,
`vac_keys_far`, `vac_keys_other`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

mutual
theorem RTree.keys_perm_split : ∀ t : RTree, t.keys.Perm (t.crossingKeys ++ t.readoutKeys)
  | .equality cs => RForest.keys_perm_split cs
  | .crossing key _ _ c => by
      simp only [RTree.keys, RTree.crossingKeys, RTree.readoutKeys, List.cons_append]
      exact (RTree.keys_perm_split c).cons key
  | .readout key _ _ _ => by simp [RTree.keys, RTree.crossingKeys, RTree.readoutKeys]
  | .corner _ => by simp [RTree.keys, RTree.crossingKeys, RTree.readoutKeys]

theorem RForest.keys_perm_split : ∀ cs : RForest, cs.keys.Perm (cs.crossingKeys ++ cs.readoutKeys)
  | .nil => by simp [RForest.keys, RForest.crossingKeys, RForest.readoutKeys]
  | .cons t rest => by
      simp only [RForest.keys, RForest.crossingKeys, RForest.readoutKeys]
      refine ((RTree.keys_perm_split t).append (RForest.keys_perm_split rest)).trans ?_
      simp only [List.append_assoc]
      refine List.Perm.append_left _ ?_
      simp only [← List.append_assoc]
      exact List.Perm.append_right _ List.perm_append_comm
end

theorem flatMap_keys_perm_split : ∀ ts : List RTree,
    (ts.flatMap RTree.keys).Perm (ts.flatMap RTree.crossingKeys ++ ts.flatMap RTree.readoutKeys)
  | [] => by simp
  | t :: ts => by
      simp only [List.flatMap_cons]
      refine ((RTree.keys_perm_split t).append (flatMap_keys_perm_split ts)).trans ?_
      simp only [List.append_assoc]
      refine List.Perm.append_left _ ?_
      simp only [← List.append_assoc]
      exact List.Perm.append_right _ List.perm_append_comm

theorem Record.vac_rtrees_eq_trees (r : Record) : r.rtrees = r.trees := rfl

/-- **A crossing key is not a readout key**, the keys of the trees being distinct. -/
theorem Record.crossing_not_readout {r : Record} (hk : (r.rtrees.flatMap RTree.keys).Nodup) {κ : ℕ}
    (hc : κ ∈ r.crossingKeys) : κ ∉ r.readoutKeys := by
  have h := (flatMap_keys_perm_split r.rtrees).nodup_iff.mp hk
  exact fun hr => (List.nodup_append.mp h).2.2 κ hc κ hr rfl

/-! ## The items with a given key and side -/

section Pairs

variable {r : Record}

theorem faceReading_mem_iff (f : List ℕ × List (List RItem) × ℕ) (it : RItem) :
    it ∈ Record.faceReading f ↔ it ∈ f.2.1.flatten := by
  unfold Record.faceReading
  simp [List.mem_flatten]

theorem entries_reverse_perm : ∀ E : List (List RItem), E.reverse.flatten.Perm E.flatten
  | [] => by simp
  | l :: E => by
      simp only [List.reverse_cons, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
      exact ((entries_reverse_perm E).append_right l).trans List.perm_append_comm

theorem faceReading_perm (f : List ℕ × List (List RItem) × ℕ) : (Record.faceReading f).Perm f.2.1.flatten :=
  entries_reverse_perm f.2.1

/-- The key and the side of an item. -/
def RItem.vacPair (it : RItem) : ℕ × Option Bool := (it.key, it.side)

theorem allItems_pairs_eq (r : Record) :
    r.allItems.map RItem.vacPair = r.faces.flatMap fun f => f.2.1.flatten.map RItem.vacPair := by
  simp [Record.allItems, List.map_flatMap]

/-- In one face no two items have the same key and side. -/
theorem vac_pairs_face (hk : r.ItemsKeyed) {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) :
    ((Record.faceReading f).map RItem.vacPair).Nodup := by
  have h : (r.allItems.map RItem.vacPair).Nodup := hk.1
  rw [allItems_pairs_eq] at h
  exact ((faceReading_perm f).map _).nodup_iff.mpr ((List.nodup_flatMap.mp h).1 f hf)

/-- Items of two faces with the same key and side are in the same face. -/
theorem vac_pair_face_eq (hk : r.ItemsKeyed) {k l : ℕ} (hkl : k < r.faces.length) (hll : l < r.faces.length)
    {x y : RItem} (hx : x ∈ Record.faceReading r.faces[k]) (hy : y ∈ Record.faceReading r.faces[l])
    (he : x.vacPair = y.vacPair) : k = l := by
  have h : (r.allItems.map RItem.vacPair).Nodup := hk.1
  rw [allItems_pairs_eq] at h
  have hp := List.pairwise_iff_getElem.mp (List.nodup_flatMap.mp h).2
  have hx' : x.vacPair ∈ r.faces[k].2.1.flatten.map RItem.vacPair :=
    List.mem_map_of_mem ((faceReading_mem_iff _ _).mp hx)
  have hy' : x.vacPair ∈ r.faces[l].2.1.flatten.map RItem.vacPair := by
    rw [he]; exact List.mem_map_of_mem ((faceReading_mem_iff _ _).mp hy)
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact hp k l hkl hll hlt hx' hy'
  · exact hp l k hll hkl hlt hy' hx'

theorem vac_mem_allItems_of_face {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {it : RItem}
    (hit : it ∈ Record.faceReading f) : it ∈ r.allItems :=
  List.mem_flatMap.mpr ⟨f, hf, (faceReading_mem_iff _ _).mp hit⟩

/-- An item with the key of a crossing (not a readout key) is a side of it. -/
theorem vac_key_side (hk : r.ItemsKeyed) {κ : ℕ} (hκ : κ ∉ r.readoutKeys) {it : RItem} (hit : it ∈ r.allItems)
    (he : it.key = κ) : it.side = some false ∨ it.side = some true := by
  rcases hs : it.side with _ | b
  · exact absurd (he ▸ (hk.2 it hit).2 hs) hκ
  · cases b <;> simp

/-- **The items with the key `κ` of a crossing** are its near side `n`, in the face `fi`, and its far side `g`, in
the face `fj`. -/
theorem vac_key_cases (hk : r.ItemsKeyed) {κ : ℕ} (hκ : κ ∉ r.readoutKeys) {fi fj : ℕ} (hfi : fi < r.faces.length)
    (hfj : fj < r.faces.length) {n g : RItem} (hn : n ∈ Record.faceReading r.faces[fi]) (hnp : n.vacPair = (κ, some false))
    (hg : g ∈ Record.faceReading r.faces[fj]) (hgp : g.vacPair = (κ, some true)) {k : ℕ} (hkl : k < r.faces.length)
    {it : RItem} (hit : it ∈ Record.faceReading r.faces[k]) (he : it.key = κ) :
    (k = fi ∧ it.vacPair = n.vacPair) ∨ (k = fj ∧ it.vacPair = g.vacPair) := by
  rcases vac_key_side hk hκ (vac_mem_allItems_of_face (List.getElem_mem hkl) hit) he with hs | hs
  · have hp : it.vacPair = n.vacPair := by rw [hnp]; simp [RItem.vacPair, he, hs]
    exact Or.inl ⟨vac_pair_face_eq hk hkl hfi hit hn hp, hp⟩
  · have hp : it.vacPair = g.vacPair := by rw [hgp]; simp [RItem.vacPair, he, hs]
    exact Or.inr ⟨vac_pair_face_eq hk hkl hfj hit hg hp, hp⟩

theorem not_mem_of_pairs_nodup {A : List RItem} {x : RItem} {B : List RItem}
    (h : ((A ++ x :: B).map RItem.vacPair).Nodup) {it : RItem} (hit : it ∈ A ++ B) : it.vacPair ≠ x.vacPair := by
  intro he
  rw [List.map_append, List.map_cons] at h
  rcases List.mem_append.mp hit with hA | hB
  · exact (List.nodup_append.mp h).2.2 _ (List.mem_map_of_mem hA) _ List.mem_cons_self he
  · exact (List.nodup_cons.mp (List.nodup_append.mp h).2.1).1 (he ▸ List.mem_map_of_mem hB)

/-- **The keys at the bigon**: in the reading `A n` of the disk and `B g C` of the face beyond, with `n` and `g`
the near and far sides of the crossing `κ`, no other item has the key `κ`, nor any item of another face. -/
theorem vac_keys (hk : r.ItemsKeyed) {κ : ℕ} (hκ : κ ∉ r.readoutKeys) {fi fj : ℕ} (hfi : fi < r.faces.length)
    (hfj : fj < r.faces.length) (hne : fi ≠ fj) {A B C : List RItem} {n g : RItem}
    (hA : Record.faceReading r.faces[fi] = A ++ [n]) (hnp : n.vacPair = (κ, some false))
    (hB : Record.faceReading r.faces[fj] = B ++ g :: C) (hgp : g.vacPair = (κ, some true)) :
    (∀ it ∈ A, it.key ≠ κ) ∧ (∀ it ∈ B ++ C, it.key ≠ κ) ∧
      ∀ k (hkl : k < r.faces.length), k ≠ fi → k ≠ fj → ∀ it ∈ Record.faceReading r.faces[k], it.key ≠ κ := by
  have hn : n ∈ Record.faceReading r.faces[fi] := by rw [hA]; simp
  have hg : g ∈ Record.faceReading r.faces[fj] := by rw [hB]; simp
  have ndA := vac_pairs_face hk (List.getElem_mem hfi)
  have ndB := vac_pairs_face hk (List.getElem_mem hfj)
  rw [hA] at ndA; rw [hB] at ndB
  refine ⟨fun it hit he => ?_, fun it hit he => ?_, fun k hkl hk₁ hk₂ it hit he => ?_⟩
  · have hit' : it ∈ Record.faceReading r.faces[fi] := by rw [hA]; exact List.mem_append_left _ hit
    rcases vac_key_cases hk hκ hfi hfj hn hnp hg hgp hfi hit' he with ⟨-, hp⟩ | ⟨h, -⟩
    · exact not_mem_of_pairs_nodup (B := []) ndA (by simpa using hit) hp
    · exact hne h
  · have hit' : it ∈ Record.faceReading r.faces[fj] := by
      rw [hB]; rcases List.mem_append.mp hit with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
    rcases vac_key_cases hk hκ hfi hfj hn hnp hg hgp hfj hit' he with ⟨h, -⟩ | ⟨-, hp⟩
    · exact hne h.symm
    · exact not_mem_of_pairs_nodup ndB hit hp
  · rcases vac_key_cases hk hκ hfi hfj hn hnp hg hgp hkl hit he with ⟨h, -⟩ | ⟨h, -⟩
    · exact hk₁ h
    · exact hk₂ h

end Pairs

end SymPlGH.Paper.Section14Record
