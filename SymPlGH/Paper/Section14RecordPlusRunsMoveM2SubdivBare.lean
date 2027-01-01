module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivShape
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivStub

/-!
# The letters of the readings after the subdivision, when the interval has no piece (Lemma 14.8)

When the moved interval has no piece it has no item, and the subdivision adds no side of `K₀`: every face reads the
items of the re-rooted record (`M2SlotFacts.reading_bare`), so the letters of its reading are those of the re-rooted
record (`M2SlotFacts.slots_bare`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {P : PlusData} (Cat : PlusCatalogue P)

/-- **An interval without pieces has no items.** -/
theorem intervalItems_eq_nil {fs : List (Bool × RTree)} (h : intervalPieces fs = []) : intervalItems fs = [] := by
  have e : (intervalItems fs).map RItem.node = (intervalPieces fs).map Prod.fst := by
    unfold intervalItems intervalPieces
    rw [List.map_flatMap, List.map_flatMap]
    exact List.flatMap_congr fun f _ => RTree.nodes_ritems_pieces f.2
  rw [h, List.map_nil] at e
  exact List.map_eq_nil_iff.mp e

theorem m2EntryBare_nil (old : ℕ → List RItem) (Lb rc ra na nc i : ℕ) :
    m2EntryBare old Lb rc ra na nc [] i = if i = Lb then old Lb ++ (old rc).drop nc else old i := by
  unfold m2EntryBare
  split_ifs <;> simp

variable {Cat} {v rs : Record} {d fa fW : ℕ} {A B : List ℕ} (hs : m2Subdiv v d = some rs)
  (F : M2SlotFacts v d fa fW A B) (hps : intervalPieces (v.m2Fz d) = [])
include hs F hps

/-- **Without pieces, every face of the subdivision reads the items of the re-rooted record.** -/
theorem M2SlotFacts.reading_bare {g : ℕ} (hg : g < v.faces.length) :
    Record.faceReading (rs.faces.getD g ([], [], 0)) = Record.faceReading ((v.m2Relab d).faces.getD g ([], [], 0)) := by
  have hmov : intervalItems (v.m2Fz d) = [] := intervalItems_eq_nil hps
  set relab := relabel v.keyBound ((v.m2Tx d).keys ++ (v.m2Tx' d).keys) with hrelab
  set Lb := v.graph.L (v.graph.R (v.m2z d)) with hLb
  set rc := v.graph.R (v.graph.L (v.m2z d)) with hrc
  set nc := (v.stretchItems (v.graph.L (v.m2z d))).length with hnc
  have hE : ∀ f i, v.m2SubdivE d f i = if i = Lb then v.m2Old d f Lb ++ (v.m2Old d f rc).drop nc else v.m2Old d f i := by
    intro f i
    unfold Record.m2SubdivE
    rw [if_pos hps, hmov, m2EntryBare_nil]
  rw [m2Subdiv_faceReading hs hg]
  by_cases hgW : g = fW
  · subst hgW
    rw [F.filterW, m2Relab_faceReading_map hg, F.readW]
    have hndW : (A ++ Lb :: B).Nodup := by
      rw [← F.filterW]; exact (F.nodupLen g hg).1.filter _
    have hrel := W_rel (F := faceItems (v.faces[g])) (relab := relab) (rc := rc) (z := v.m2z d) (Lb := Lb)
      (nc := nc) (moved := intervalItems (v.m2Fz d)) (A := A) (B := B) F.movedW F.relabId
    rw [hrel, hmov]
    obtain ⟨hA, hB⟩ := nodup_ne_of hndW
    simp only [List.reverse_append, List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.append_assoc]
    rw [List.flatMap_congr (l := B.reverse) (g := fun i => (faceItems (v.faces[g]) i).map relab)
        fun i hi => by rw [hE, if_neg (hB i (List.mem_reverse.mp hi))]; rfl,
      List.flatMap_congr (l := A.reverse) (g := fun i => (faceItems (v.faces[g]) i).map relab)
        fun i hi => by rw [hE, if_neg (hA i (List.mem_reverse.mp hi))]; rfl,
      hE, if_pos rfl]
    simp only [List.append_assoc]; rfl
  · rw [m2Relab_faceReading hg (F.nodupLen g hg).1 (F.nodupLen g hg).2,
      List.filter_eq_self.mpr fun i hi => F.otherKeep g hg hgW i hi]
    refine List.flatMap_congr fun i hi => ?_
    rw [hE, if_neg]
    intro e
    exact hgW (face_idx_unique F.disjoint hg F.hfW (by rw [hLb] at e; rw [← e]; exact List.mem_reverse.mp hi) F.LbW)

/-- **Without pieces, the letters of the readings of the subdivision are those of the re-rooted record.** -/
theorem M2SlotFacts.slots_bare
    (hIL : ∀ n < v.program.length, Record.itemLen Cat rs n = Record.itemLen Cat v n)
    (hN : ∀ g (hg : g < v.faces.length), ∀ i, ∀ it ∈ faceItems (v.faces[g]) i, it.node < v.program.length)
    {g : ℕ} (hg : g < v.faces.length) :
    Record.readingSlots Cat rs g = Record.readingSlots Cat (v.m2Relab d) g := by
  rw [readingSlots_eq_flatMap, readingSlots_eq_flatMap, F.reading_bare hs hps hg]
  have hgood : ∀ it ∈ Record.faceReading ((v.m2Relab d).faces.getD g ([], [], 0)), it.node < v.program.length := by
    intro it hit
    rw [m2Relab_faceReading_map hg] at hit
    obtain ⟨it₀, h₀, rfl⟩ := List.mem_map.mp hit
    obtain ⟨i, -, hi⟩ := mem_faceReading_items (F.nodupLen g hg).1 (F.nodupLen g hg).2 h₀
    rw [relabel_node]; exact hN g hg i it₀ hi
  exact slotsOf_congr' Cat fun it hit => hIL _ (hgood it hit)

end SymPlGH.Paper.Section14Record
