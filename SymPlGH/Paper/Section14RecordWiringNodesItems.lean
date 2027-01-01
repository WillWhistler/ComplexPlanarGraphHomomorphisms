module

public import SymPlGH.Paper.Section14RecordWiringNodesWrites
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2PieceItems
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeCapRecord
public import SymPlGH.Paper.Section14RecordMoveWLPInvWords
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormMerge
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormAbsorb

/-!
# Consecutive items in the readings of a record (Lemma 14.39 (b))

The items of one dart of a face are consecutive in its round (`infix_faceReading_of_mem`), and so is every interval of
them (`Record.itemsConsecutive_of_infix`). The sides of two crossings that a merging joins, and the near side, the
readout leaf and the far side that an absorption joins, stand together in every entry where one of them stands
(`mergeSegs_near`, `absorbSegs_near`). A crossing of a tree of a record with distinct keys is read with its passage
(`Record.passHead_of_mem`), so the items of a tree read as its pieces (`Record.intervalPieces_wlpItemPair`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

theorem infix_faceReading_of_mem {f : List ℕ × List (List RItem) × ℕ} {its : List RItem} (h : its ∈ f.2.1) :
    its <:+: Record.faceReading f := by
  unfold Record.faceReading; exact List.infix_of_mem_flatten (List.mem_reverse.2 h)

/-- **An interval of the items of a dart, read as nodes, is consecutive in a round.** -/
theorem Record.itemsConsecutive_of_infix {s : Record} {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ s.faces)
    {g : List RItem} (hg : g <:+: Record.faceReading f) {L : List (ℕ × Bool)}
    (hL : L <:+: g.map s.wlpItemPair ∨ wlpDualPairs L <:+: g.map s.wlpItemPair) : s.ItemsConsecutive L := by
  have hm : g.map s.wlpItemPair <:+: (Record.faceReading f).map s.wlpItemPair := hg.map _
  rcases hL with h | h
  · exact ⟨f, hf, .inl (h.trans hm)⟩
  · exact ⟨f, hf, .inr (h.trans hm)⟩

/-- **The two near sides of a merging stand together** where the near side of the first does. -/
theorem mergeSegs_near {k₁ k₂ p₁ p₂ : ℕ} {l : List RItem} (h : MergeSegs k₁ k₂ p₁ p₂ l)
    (hm : (⟨k₁, some false, p₁⟩ : RItem) ∈ l) :
    [(⟨k₁, some false, p₁⟩ : RItem), ⟨k₂, some false, p₂⟩] <:+: l := by
  obtain ⟨segs, rfl, hs⟩ := h
  obtain ⟨g, hg, hmg⟩ := List.mem_flatten.1 hm
  rcases hs g hg with hfree | rfl | rfl
  · exact absurd ⟨Or.inl rfl, rfl⟩ (hfree _ hmg)
  · exact List.infix_of_mem_flatten hg
  · simp at hmg

/-- **The near side, the readout leaf and the far side of an absorption stand together** where the near side does. -/
theorem absorbSegs_near {kc kr pc z : ℕ} {l : List RItem} (h : AbsorbSegs kc kr pc z l)
    (hm : (⟨kc, some false, pc⟩ : RItem) ∈ l) :
    [(⟨kc, some false, pc⟩ : RItem), ⟨kr, none, z⟩, ⟨kc, some true, pc⟩] <:+: l := by
  obtain ⟨segs, rfl, hs⟩ := h
  obtain ⟨g, hg, hmg⟩ := List.mem_flatten.1 hm
  rcases hs g hg with hfree | rfl
  · exact absurd (Or.inl ⟨rfl, rfl⟩) (hfree _ hmg)
  · exact List.infix_of_mem_flatten hg

theorem keys_nodup_of_mem {l : List RTree} (h : (l.flatMap RTree.keys).Nodup) {t : RTree} (ht : t ∈ l) :
    t.keys.Nodup := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ht
  simp only [List.flatMap_append, List.flatMap_cons] at h
  exact (List.nodup_append.1 (List.nodup_append.1 h).2.1).1

/-- **A crossing of a tree of a record with distinct keys is read with its passage.** -/
theorem Record.passHead_of_mem {s : Record} (hnd : (s.rtrees.flatMap RTree.keys).Nodup) {t : RTree}
    (ht : t ∈ s.rtrees) {κ : ℕ} {b : Bool} (hk : (κ, b) ∈ t.crossingsKI) :
    ((s.rtrees.map (RTree.invOf κ)).reduceOption).headD false = b :=
  invOf_headD_of_mem hnd ht (RTree.invOf_of_crossingsKI t hk (keys_nodup_of_mem hnd ht))

theorem Record.wlpItemPair_eq_sideDualOf (s : Record) (it : RItem) :
    s.wlpItemPair it = (it.node, sideDualOf (fun κ => ((s.rtrees.map (RTree.invOf κ)).reduceOption).headD false) it) := by
  obtain ⟨key, side, node⟩ := it
  rcases side with _ | _ | _ <;> rfl

/-- **The items of trees of a record with distinct keys read as their pieces.** -/
theorem Record.intervalPieces_wlpItemPair {s : Record} (hnd : (s.rtrees.flatMap RTree.keys).Nodup)
    {fs : List (Bool × RTree)} (hfs : ∀ g ∈ fs, g.2 ∈ s.rtrees) :
    (intervalItems fs).map s.wlpItemPair = intervalPieces fs := by
  rw [intervalPieces_items (fun κ => ((s.rtrees.map (RTree.invOf κ)).reduceOption).headD false) fs
    fun g hg kb hkb => Record.passHead_of_mem hnd (hfs g hg) hkb]
  exact List.map_congr_left fun it _ => Record.wlpItemPair_eq_sideDualOf s it

theorem Record.wlpItemPair_near {s : Record} {κ p : ℕ} {b : Bool}
    (h : ((s.rtrees.map (RTree.invOf κ)).reduceOption).headD false = b) :
    s.wlpItemPair ⟨κ, some false, p⟩ = (p, !b) := by
  unfold Record.wlpItemPair; rw [h]

theorem Record.wlpItemPair_far {s : Record} {κ p : ℕ} {b : Bool}
    (h : ((s.rtrees.map (RTree.invOf κ)).reduceOption).headD false = b) :
    s.wlpItemPair ⟨κ, some true, p⟩ = (p, b) := by
  unfold Record.wlpItemPair; rw [h]

theorem Record.wlpItemPair_read (s : Record) (κ p : ℕ) : s.wlpItemPair ⟨κ, none, p⟩ = (p, false) := rfl

end SymPlGH.Paper.Section14Record
