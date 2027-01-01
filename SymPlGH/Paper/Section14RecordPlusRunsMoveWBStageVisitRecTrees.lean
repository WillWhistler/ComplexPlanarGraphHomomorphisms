module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVisitTrees
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvTreesRec
public import SymPlGH.Paper.Section14RecordMoveWBClearPassInvRecTrees

/-!
# The crossings of the record after the visit (Theorem 14.10, `The diagram`)

The record before the contents of the visit of the unshaded bigon (`WBVisitKeys.visitBase`) has the crossings of the
record before the visit but `κQ` on the vertex trees, the crossings of the hanging trees, and the new crossings: above
every visited root, on the leg of every visited corner leaf, at the root of every hanging tree on an edge of `F₁`
(`WBVisitKeys.visitBase_cross`); the passages are direct above the roots and at the hanging trees, inverse on the legs
(`WBVisitKeys.visitBase_invs`); the readout leaves stay (`WBVisitKeys.visitBase_reads`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

namespace WBVisitKeys

variable {r : Record} {V : WBVisitKeys}

/-- The crossings of a hanging tree after the visit: the crossing at its root, then its own. -/
theorem stretchAfter_cross (s : ℕ × List (Bool × RTree)) (x : ℕ × ℕ) :
    x ∈ ((V.stretchAfter r s).2.map Prod.snd).flatMap RTree.crossingsKN ↔
      x ∈ (s.2.map Prod.snd).flatMap RTree.crossingsKN ∨
        (s.1 ∈ V.host r ∧ ∃ j < s.2.length, x = (V.fringeKey r s.1 j, V.PQ)) := by
  unfold stretchAfter
  split
  · next hs =>
    simp only [List.mem_flatMap, List.mem_map, List.mem_mapIdx]
    constructor
    · rintro ⟨t, ⟨y, ⟨j, hj, rfl⟩, rfl⟩, hx⟩
      simp only [RTree.crossingsKN, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact .inr ⟨hs, j, hj, rfl⟩
      · exact .inl ⟨_, ⟨_, List.getElem_mem hj, rfl⟩, hx⟩
    · rintro (⟨t, ⟨y, hy, rfl⟩, hx⟩ | ⟨-, j, hj, rfl⟩)
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
        exact ⟨_, ⟨_, ⟨j, hj, rfl⟩, rfl⟩, by simp [RTree.crossingsKN, hx]⟩
      · exact ⟨_, ⟨_, ⟨j, hj, rfl⟩, rfl⟩, by simp [RTree.crossingsKN]⟩
  · next hs =>
    constructor
    · exact .inl
    · rintro (h | ⟨h, -⟩)
      · exact h
      · exact absurd h hs

theorem stretchAfter_invs (s : ℕ × List (Bool × RTree)) (x : ℕ × Bool) :
    x ∈ ((V.stretchAfter r s).2.map Prod.snd).flatMap RTree.crossingsKI ↔
      x ∈ (s.2.map Prod.snd).flatMap RTree.crossingsKI ∨
        (s.1 ∈ V.host r ∧ ∃ j < s.2.length, x = (V.fringeKey r s.1 j, false)) := by
  unfold stretchAfter
  split
  · next hs =>
    simp only [List.mem_flatMap, List.mem_map, List.mem_mapIdx]
    constructor
    · rintro ⟨t, ⟨y, ⟨j, hj, rfl⟩, rfl⟩, hx⟩
      simp only [RTree.crossingsKI, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact .inr ⟨hs, j, hj, rfl⟩
      · exact .inl ⟨_, ⟨_, List.getElem_mem hj, rfl⟩, hx⟩
    · rintro (⟨t, ⟨y, hy, rfl⟩, hx⟩ | ⟨-, j, hj, rfl⟩)
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
        exact ⟨_, ⟨_, ⟨j, hj, rfl⟩, rfl⟩, by simp [RTree.crossingsKI, hx]⟩
      · exact ⟨_, ⟨_, ⟨j, hj, rfl⟩, rfl⟩, by simp [RTree.crossingsKI]⟩
  · next hs =>
    constructor
    · exact .inl
    · rintro (h | ⟨h, -⟩)
      · exact h
      · exact absurd h hs

theorem stretchAfter_reads (s : ℕ × List (Bool × RTree)) :
    ((V.stretchAfter r s).2.map Prod.snd).flatMap RTree.readoutsKND = (s.2.map Prod.snd).flatMap RTree.readoutsKND := by
  unfold stretchAfter
  split
  · simp only [List.flatMap_map]
    rw [List.mapIdx_eq_zipIdx_map, List.flatMap_map]
    conv_rhs => rw [← List.zipIdx_map_fst 0 s.2, List.flatMap_map]
    rfl
  · rfl

/-- The crossings of a vertex tree after the visit. -/
theorem vertexTree_cross (v : ℕ × RTree) (x : ℕ × ℕ) :
    x ∈ (V.vertexTree r v).2.crossingsKN ↔ (x ∈ v.2.crossingsKN ∧ x.1 ≠ V.kQ) ∨
      (V.visited r v.1 = true ∧ x = (V.cornerKey v.1, V.PQ)) ∨
      ∃ c ∈ v.2.cornerNames, ∃ k, V.leafKey r c = some k ∧ x = (k, V.PQ) := by
  have hin : x ∈ (V.innerTree r v.2).crossingsKN ↔ (x ∈ v.2.crossingsKN ∧ x.1 ≠ V.kQ) ∨
      ∃ c ∈ v.2.cornerNames, ∃ k, V.leafKey r c = some k ∧ x = (k, V.PQ) := by
    unfold innerTree
    rw [RTree.mem_crossingsKN_visitLeaves, RTree.mem_crossingsKN_dropKey, RTree.dropKey_cornerNames]
  rw [vertexTree_snd]
  split
  · next hv =>
    simp only [RTree.crossingsKN, List.mem_cons, hin, hv, true_and]
    tauto
  · next hv =>
    rw [hin]
    simp only [hv, Bool.false_eq_true, false_and, false_or]

theorem vertexTree_invs (v : ℕ × RTree) (x : ℕ × Bool) :
    x ∈ (V.vertexTree r v).2.crossingsKI ↔ (x ∈ v.2.crossingsKI ∧ x.1 ≠ V.kQ) ∨
      (V.visited r v.1 = true ∧ x = (V.cornerKey v.1, false)) ∨
      ∃ c ∈ v.2.cornerNames, ∃ k, V.leafKey r c = some k ∧ x = (k, true) := by
  have hin : x ∈ (V.innerTree r v.2).crossingsKI ↔ (x ∈ v.2.crossingsKI ∧ x.1 ≠ V.kQ) ∨
      ∃ c ∈ v.2.cornerNames, ∃ k, V.leafKey r c = some k ∧ x = (k, true) := by
    unfold innerTree
    rw [RTree.mem_crossingsKI_visitLeaves, RTree.mem_crossingsKI_dropKey, RTree.dropKey_cornerNames]
  rw [vertexTree_snd]
  split
  · next hv =>
    simp only [RTree.crossingsKI, List.mem_cons, hin, hv, true_and]
    tauto
  · next hv =>
    rw [hin]
    simp only [hv, Bool.false_eq_true, false_and, false_or]

theorem vertexTree_reads (v : ℕ × RTree) : (V.vertexTree r v).2.readoutsKND = v.2.readoutsKND := by
  rw [vertexTree_snd]
  unfold innerTree
  split <;> simp [RTree.readoutsKND, RTree.readoutsKND_visitLeaves, RTree.readoutsKND_dropKey]

/-- **The crossings of the record before the contents of the visit.** -/
theorem visitBase_cross (x : ℕ × ℕ) :
    x ∈ Record.crossingItems (V.visitBase r) ↔
      (∃ v ∈ r.vertexTrees, x ∈ v.2.crossingsKN ∧ x.1 ≠ V.kQ) ∨ x ∈ r.stretchTrees.flatMap RTree.crossingsKN ∨
      (∃ v ∈ r.vertexTrees, V.visited r v.1 = true ∧ x = (V.cornerKey v.1, V.PQ)) ∨
      (∃ v ∈ r.vertexTrees, ∃ c ∈ v.2.cornerNames, ∃ k, V.leafKey r c = some k ∧ x = (k, V.PQ)) ∨
      (∃ s ∈ r.stretches, s.1 ∈ V.host r ∧ ∃ j < s.2.length, x = (V.fringeKey r s.1 j, V.PQ)) := by
  have hsplit : Record.crossingItems (V.visitBase r) =
      r.vertexTrees.flatMap (fun v => (V.vertexTree r v).2.crossingsKN) ++
        r.stretches.flatMap (fun s => ((V.stretchAfter r s).2.map Prod.snd).flatMap RTree.crossingsKN) := by
    unfold Record.crossingItems
    rw [Record.trees_split, List.flatMap_append]
    simp only [visitBase_vertexTrees, Record.stretchTrees, visitBase_stretches, List.flatMap_map, List.flatMap_assoc]
  have hst : r.stretchTrees.flatMap RTree.crossingsKN =
      r.stretches.flatMap (fun s => (s.2.map Prod.snd).flatMap RTree.crossingsKN) := by
    unfold Record.stretchTrees; rw [List.flatMap_assoc]
  rw [hsplit, List.mem_append, hst]
  have h₁ : x ∈ r.vertexTrees.flatMap (fun v => (V.vertexTree r v).2.crossingsKN) ↔
      (∃ v ∈ r.vertexTrees, x ∈ v.2.crossingsKN ∧ x.1 ≠ V.kQ) ∨
      (∃ v ∈ r.vertexTrees, V.visited r v.1 = true ∧ x = (V.cornerKey v.1, V.PQ)) ∨
      (∃ v ∈ r.vertexTrees, ∃ c ∈ v.2.cornerNames, ∃ k, V.leafKey r c = some k ∧ x = (k, V.PQ)) := by
    simp only [List.mem_flatMap, vertexTree_cross]
    constructor
    · rintro ⟨v, hv, h | h | h⟩
      · exact .inl ⟨v, hv, h⟩
      · exact .inr (.inl ⟨v, hv, h⟩)
      · exact .inr (.inr ⟨v, hv, h⟩)
    · rintro (⟨v, hv, h⟩ | ⟨v, hv, h⟩ | ⟨v, hv, h⟩)
      · exact ⟨v, hv, .inl h⟩
      · exact ⟨v, hv, .inr (.inl h)⟩
      · exact ⟨v, hv, .inr (.inr h)⟩
  have h₂ : x ∈ r.stretches.flatMap (fun s => ((V.stretchAfter r s).2.map Prod.snd).flatMap RTree.crossingsKN) ↔
      x ∈ r.stretches.flatMap (fun s => (s.2.map Prod.snd).flatMap RTree.crossingsKN) ∨
      (∃ s ∈ r.stretches, s.1 ∈ V.host r ∧ ∃ j < s.2.length, x = (V.fringeKey r s.1 j, V.PQ)) := by
    simp only [List.mem_flatMap (l := r.stretches), stretchAfter_cross]
    constructor
    · rintro ⟨s, hs, h | h⟩
      · exact .inl ⟨s, hs, h⟩
      · exact .inr ⟨s, hs, h⟩
    · rintro (⟨s, hs, h⟩ | ⟨s, hs, h⟩)
      · exact ⟨s, hs, .inl h⟩
      · exact ⟨s, hs, .inr h⟩
  rw [h₁, h₂]
  constructor
  · rintro ((h | h | h) | (h | h))
    · exact .inl h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr (.inr h)))
  · rintro (h | h | h | h | h)
    · exact .inl (.inl h)
    · exact .inr (.inl h)
    · exact .inl (.inr (.inl h))
    · exact .inl (.inr (.inr h))
    · exact .inr (.inr h)

/-- **The passages of the crossings of the record before the contents of the visit.** -/
theorem visitBase_invs (x : ℕ × Bool) :
    x ∈ Record.crossingInvs (V.visitBase r) ↔
      (∃ v ∈ r.vertexTrees, x ∈ v.2.crossingsKI ∧ x.1 ≠ V.kQ) ∨ x ∈ r.stretchTrees.flatMap RTree.crossingsKI ∨
      (∃ v ∈ r.vertexTrees, V.visited r v.1 = true ∧ x = (V.cornerKey v.1, false)) ∨
      (∃ v ∈ r.vertexTrees, ∃ c ∈ v.2.cornerNames, ∃ k, V.leafKey r c = some k ∧ x = (k, true)) ∨
      (∃ s ∈ r.stretches, s.1 ∈ V.host r ∧ ∃ j < s.2.length, x = (V.fringeKey r s.1 j, false)) := by
  have hsplit : Record.crossingInvs (V.visitBase r) =
      r.vertexTrees.flatMap (fun v => (V.vertexTree r v).2.crossingsKI) ++
        r.stretches.flatMap (fun s => ((V.stretchAfter r s).2.map Prod.snd).flatMap RTree.crossingsKI) := by
    unfold Record.crossingInvs
    rw [Record.trees_split, List.flatMap_append]
    simp only [visitBase_vertexTrees, Record.stretchTrees, visitBase_stretches, List.flatMap_map, List.flatMap_assoc]
  have hst : r.stretchTrees.flatMap RTree.crossingsKI =
      r.stretches.flatMap (fun s => (s.2.map Prod.snd).flatMap RTree.crossingsKI) := by
    unfold Record.stretchTrees; rw [List.flatMap_assoc]
  rw [hsplit, List.mem_append, hst]
  have h₁ : x ∈ r.vertexTrees.flatMap (fun v => (V.vertexTree r v).2.crossingsKI) ↔
      (∃ v ∈ r.vertexTrees, x ∈ v.2.crossingsKI ∧ x.1 ≠ V.kQ) ∨
      (∃ v ∈ r.vertexTrees, V.visited r v.1 = true ∧ x = (V.cornerKey v.1, false)) ∨
      (∃ v ∈ r.vertexTrees, ∃ c ∈ v.2.cornerNames, ∃ k, V.leafKey r c = some k ∧ x = (k, true)) := by
    simp only [List.mem_flatMap, vertexTree_invs]
    constructor
    · rintro ⟨v, hv, h | h | h⟩
      · exact .inl ⟨v, hv, h⟩
      · exact .inr (.inl ⟨v, hv, h⟩)
      · exact .inr (.inr ⟨v, hv, h⟩)
    · rintro (⟨v, hv, h⟩ | ⟨v, hv, h⟩ | ⟨v, hv, h⟩)
      · exact ⟨v, hv, .inl h⟩
      · exact ⟨v, hv, .inr (.inl h)⟩
      · exact ⟨v, hv, .inr (.inr h)⟩
  have h₂ : x ∈ r.stretches.flatMap (fun s => ((V.stretchAfter r s).2.map Prod.snd).flatMap RTree.crossingsKI) ↔
      x ∈ r.stretches.flatMap (fun s => (s.2.map Prod.snd).flatMap RTree.crossingsKI) ∨
      (∃ s ∈ r.stretches, s.1 ∈ V.host r ∧ ∃ j < s.2.length, x = (V.fringeKey r s.1 j, false)) := by
    simp only [List.mem_flatMap (l := r.stretches), stretchAfter_invs]
    constructor
    · rintro ⟨s, hs, h | h⟩
      · exact .inl ⟨s, hs, h⟩
      · exact .inr ⟨s, hs, h⟩
    · rintro (⟨s, hs, h⟩ | ⟨s, hs, h⟩)
      · exact ⟨s, hs, .inl h⟩
      · exact ⟨s, hs, .inr h⟩
  rw [h₁, h₂]
  constructor
  · rintro ((h | h | h) | (h | h))
    · exact .inl h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr (.inr h)))
  · rintro (h | h | h | h | h)
    · exact .inl (.inl h)
    · exact .inr (.inl h)
    · exact .inl (.inr (.inl h))
    · exact .inl (.inr (.inr h))
    · exact .inr (.inr h)

theorem visitBase_reads : Record.readoutItems (V.visitBase r) = Record.readoutItems r := by
  unfold Record.readoutItems
  rw [Record.trees_split, Record.trees_split, List.flatMap_append, List.flatMap_append]
  simp only [visitBase_vertexTrees, Record.stretchTrees, visitBase_stretches, List.flatMap_map, List.flatMap_assoc]
  congr 1
  · exact List.flatMap_congr fun v _ => vertexTree_reads v
  · exact List.flatMap_congr fun s _ => by have := stretchAfter_reads (r := r) (V := V) s; simpa [List.flatMap_map] using this

end WBVisitKeys

end SymPlGH.Paper.Section14Record
