module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivAlign
public import SymPlGH.Paper.Section14RecordPlusRunsLegLengths
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivOld

/-!
# The letters of the targets of the contents (Lemma 14.8)

The ports of a list of items have as many letters as the datum of the string of the items (`pLen_ports_flat`), the
same over an extended program (`flatLenItems_ext`). The target of the expansion of the content of a face has as many
letters as the reading of the face (`length_runTgt_tagF`), on a record whose contents read the strings of their
readings; so does the re-rooted record (`length_readingSlots_m2Relab`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

theorem pLen_ports_flat (ws : WordProgram) (l : List Item) (hl : ∀ it ∈ l, it.InProgram ws) :
    Cat.pLen ws (Cat.ports ws l) = flatLenItems (Cat := Cat) (ws := ws) l := by
  rw [← length_tgtL_idPorts' Cat ws _ 0, length_tgtL_idPorts_items _ hl]

theorem flatLenItems_ext (ws more : WordProgram) (l : List Item) (hl : ∀ it ∈ l, it.InProgram ws) :
    flatLenItems (Cat := Cat) (ws := ws ++ more) l = flatLenItems (Cat := Cat) (ws := ws) l := by
  unfold flatLenItems; rw [itemsWord_append_prog ws more l hl]

theorem length_slotsOf_map_relabel (r : Record) (B : ℕ) (N : List ℕ) (l : List RItem) :
    (slotsOf Cat r (l.map (relabel B N))).length = (slotsOf Cat r l).length := by
  rw [length_slotsOf, length_slotsOf, List.map_map]
  congr 1
  exact List.map_congr_left fun it _ => by simp [relabel_node]

/-- **The re-rooted record reads as many letters in each face.** -/
theorem length_readingSlots_m2Relab (r : Record) (d : ℕ) {g : ℕ} (hg : g < r.faces.length) :
    (Record.readingSlots Cat (r.m2Relab d) g).length = (Record.readingSlots Cat r g).length := by
  rw [readingSlots_eq, readingSlots_eq, m2Relab_faceReading_map hg, List.getD_eq_getElem _ _ hg]
  exact length_slotsOf_map_relabel _ _ _ _

/-- **The target of the expansion of the content of a face has as many letters as the reading of the face.** -/
theorem length_runTgt_tagF {r : Record} (hI : RunInvCore K r) (hcov : Record.Covered Cat K r)
    (hl : Cat.WordsListed r.program) (hold : Cat.OldWords r.program)
    (hCW : ∀ f ∈ r.faces, (nodeValue K r f.2.2).tgt = (Record.faceReading f).flatMap r.itemWord)
    {g : ℕ} (hg : g < r.faces.length) :
    (runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r g) 0).length = (Record.readingSlots Cat r g).length := by
  have hmem : r.faces[g] ∈ r.faces := List.getElem_mem hg
  obtain ⟨tgt, ht⟩ := hI.contentLegs _ hmem
  rw [← faceContent_getElem hg] at ht
  unfold Record.tagF
  rw [(Record.nodeTagged_lengths hl hold hI.typed hcov ht 0).2]
  obtain ⟨src', tgt', he, -, hw, hon⟩ := hI.typed _ (content_lt_core hI hg)
  rw [ht] at he
  cases he
  rw [pLen_ports_flat _ _ (fun it hit => hon it (List.mem_append_right _ hit))]
  unfold flatLenItems
  rw [hw, faceContent_getElem hg, hCW _ hmem, length_flatW_flatMap_itemWord, readingSlots_eq,
    List.getD_eq_getElem _ _ hg]

end SymPlGH.Paper.Section14Record
