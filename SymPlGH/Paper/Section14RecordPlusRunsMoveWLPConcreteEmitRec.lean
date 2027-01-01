module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitSwap

/-!
# A record with a face replaced and a tree changed (Lemma 14.40)

`Record.swapRec s fi R c' h tf` is the record `s` with the face `fi` reading `R` with the content `c'` (its darts
kept), and the tree `tf T` in place of the tree `T` of every vertex with the root dart `h`. When the reading `R` is
the reading of `s` at `fi` with the item of a readout leaf `κ₀` on the node `pD` before it or after it, and `tf`
keeps the crossings and adds that readout leaf to a tree of the vertex `h`, the new record has the program, the
expressions, the crossings and the faces away from `fi` of `s`, its readout leaves are those of `s` and the new one,
and its slots at `fi` are those of `s` with the letters of the new readout (`Record.swapRec_*`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-- **The record with the face `fi` replaced and the trees of the vertex `h` changed** (see the head of the file). -/
def Record.swapRec (s : Record) (fi : ℕ) (R : List RItem) (c' h : ℕ) (tf : RTree → RTree) : Record :=
  { s with
    faces := s.faces.set fi ((s.faces.getD fi ([], [], 0)).1, [R], c')
    vertexTrees := s.vertexTrees.map fun v => if v.1 = h then (v.1, tf v.2) else v }

section Rec

variable {s : Record} {fi : ℕ} {R : List RItem} {c' h : ℕ} {tf : RTree → RTree}

theorem Record.swapRec_program : (s.swapRec fi R c' h tf).program = s.program := rfl

theorem Record.swapRec_exprs : (s.swapRec fi R c' h tf).exprs = s.exprs := rfl

theorem Record.swapRec_length : (s.swapRec fi R c' h tf).faces.length = s.faces.length := List.length_set ..

theorem Record.swapRec_other {f : ℕ} (hf : f ≠ fi) :
    (s.swapRec fi R c' h tf).faces.getD f ([], [], 0) = s.faces.getD f ([], [], 0) := by
  show (s.faces.set fi _).getD f _ = _
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_set_ne (Ne.symm hf)]

theorem Record.swapRec_fi (hfi : fi < s.faces.length) :
    (s.swapRec fi R c' h tf).faces.getD fi ([], [], 0) = ((s.faces.getD fi ([], [], 0)).1, [R], c') := by
  show (s.faces.set fi _).getD fi _ = _
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_set_self hfi]; rfl

theorem Record.swapRec_content_fi (hfi : fi < s.faces.length) :
    Record.faceContent (s.swapRec fi R c' h tf) fi = c' := by
  unfold Record.faceContent; rw [Record.swapRec_fi hfi]

theorem Record.swapRec_reading_fi (hfi : fi < s.faces.length) :
    Record.faceReading ((s.swapRec fi R c' h tf).faces.getD fi ([], [], 0)) = R := by
  rw [Record.swapRec_fi hfi]; simp [Record.faceReading]

theorem Record.swapRec_trees :
    Record.trees (s.swapRec fi R c' h tf) =
      (s.vertexTrees.map fun v => if v.1 = h then tf v.2 else v.2) ++
        s.stretches.flatMap fun st => st.2.map Prod.snd := by
  unfold Record.trees Record.swapRec
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro v _
  simp only [Function.comp]
  split <;> rfl

theorem Record.swapRec_crossingItems (hc : ∀ T, (tf T).crossingsKN = T.crossingsKN) :
    Record.crossingItems (s.swapRec fi R c' h tf) = Record.crossingItems s := by
  unfold Record.crossingItems
  rw [Record.swapRec_trees]
  unfold Record.trees
  simp only [List.flatMap_append, List.flatMap_map]
  congr 1
  apply List.flatMap_congr
  intro v _
  split
  · exact hc v.2
  · rfl

theorem Record.swapRec_crossingInvs (hc : ∀ T, (tf T).crossingsKI = T.crossingsKI) :
    Record.crossingInvs (s.swapRec fi R c' h tf) = Record.crossingInvs s := by
  unfold Record.crossingInvs
  rw [Record.swapRec_trees]
  unfold Record.trees
  simp only [List.flatMap_append, List.flatMap_map]
  congr 1
  apply List.flatMap_congr
  intro v _
  split
  · exact hc v.2
  · rfl

/-- The readout leaves of the new record: those of `s`, and the new one at a tree of the vertex `h`. -/
theorem Record.swapRec_readouts {x : ℕ × ℕ × ℕ} {Q : RTree → Prop}
    (hr : ∀ T, x ∈ (tf T).readoutsKND ↔ x ∈ T.readoutsKND ∨ Q T) :
    x ∈ Record.readoutItems (s.swapRec fi R c' h tf) ↔
      x ∈ Record.readoutItems s ∨ ∃ T, (h, T) ∈ s.vertexTrees ∧ Q T := by
  unfold Record.readoutItems
  rw [Record.swapRec_trees]
  unfold Record.trees
  simp only [List.flatMap_append, List.flatMap_map, List.mem_append, List.mem_flatMap]
  constructor
  · rintro (⟨v, hv, hx⟩ | hx)
    · split at hx
      · rename_i hvh
        rcases (hr v.2).mp hx with hx | hq
        · exact .inl (.inl ⟨v, hv, hx⟩)
        · exact .inr ⟨v.2, by rw [← hvh]; exact hv, hq⟩
      · exact .inl (.inl ⟨v, hv, hx⟩)
    · exact .inl (.inr hx)
  · rintro ((⟨v, hv, hx⟩ | hx) | hh)
    · refine .inl ⟨v, hv, ?_⟩
      split
      · exact (hr v.2).mpr (.inl hx)
      · exact hx
    · exact .inr hx
    · obtain ⟨T, hT, hq⟩ := hh
      refine .inl ⟨(h, T), hT, ?_⟩
      simp only [if_true]
      exact (hr T).mpr (.inr hq)

/-- The slots of the new face: the letters of the new readout before or after the old slots. -/
theorem Record.swapRec_slots {P : PlusData} (Cat : PlusCatalogue P) (hfi : fi < s.faces.length) {κ₀ pD : ℕ}
    {side : Bool}
    (hR : R = if side then ⟨κ₀, none, pD⟩ :: Record.faceReading (s.faces.getD fi ([], [], 0))
      else Record.faceReading (s.faces.getD fi ([], [], 0)) ++ [⟨κ₀, none, pD⟩]) :
    Record.readingSlots Cat (s.swapRec fi R c' h tf) fi =
      if side then swapSlots Cat s κ₀ pD ++ Record.readingSlots Cat s fi
      else Record.readingSlots Cat s fi ++ swapSlots Cat s κ₀ pD := by
  unfold Record.readingSlots
  rw [Record.swapRec_reading_fi hfi, hR]
  have hi : ∀ R', Record.itemLen Cat (s.swapRec fi R' c' h tf) = Record.itemLen Cat s := fun _ => rfl
  simp only [hi]
  cases side
  · simp [swapSlots, RItem.sideCode]
  · simp [swapSlots, RItem.sideCode]

end Rec

end SymPlGH.Paper.Section14Record
