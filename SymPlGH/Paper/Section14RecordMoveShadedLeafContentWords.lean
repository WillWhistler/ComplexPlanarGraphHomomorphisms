module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafPipelineChain
public import SymPlGH.Paper.Section14RecordEntranceFaces

/-!
# A content spelling the strings of its reading (proof of Lemma 14.23, `Boxes`)

When the content of a face spells, in groups that merge to the strings of the items of the reading of the face, its
target items stand, item by item of the reading, at lists of program items of the lengths of the strings of the
items, and its target is the string of the reading (`Record.FaceW.content_of_coarse`): the fields `contentItems` and
`contentWord` of the invariants of the run at that face.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **A content spelling the strings of its reading, in merged groups, stands at its items and reads its string.** -/
theorem Record.FaceW.content_of_coarse {s : Record} (hg : s.GState K Kt letters bank Gen) {fi : ℕ}
    (hfi : fi < s.faces.length) {B : List (List Word)} (h : s.FaceW K fi B.flatten)
    (hB : B.map List.flatten = (Record.faceReading s.faces[fi]).map s.itemWord) :
    (∃ its : List (List Item), s.exprLegs K s.faces[fi].2.2 = some ([], its.flatten) ∧
      List.Forall₂ (fun (it : RItem) (l : List Item) => (itemsWord s.program l).length =
        (s.program.word it.node).length) (Record.faceReading s.faces[fi]) its) ∧
      (nodeValue K s s.faces[fi].2.2).tgt = (Record.faceReading s.faces[fi]).flatMap s.itemWord := by
  obtain ⟨fm, hfo, S, G, hc, -, hW, -⟩ := h.coarsen
  obtain ⟨hfm, hnode⟩ := Record.formOfNode_mem_node hfo
  have hcon : s.contentOf fi = s.faces[fi].2.2 := by
    unfold Record.contentOf; rw [List.getD_eq_getElem _ _ hfi]
  rw [hcon] at hnode
  rw [hB] at hW
  rw [hnode] at hc
  refine ⟨⟨G, hc, ?_⟩, ?_⟩
  · have h1 := congrArg (List.map List.length) hW
    have key : (Record.faceReading s.faces[fi]).map (fun it => (s.program.word it.node).length) =
        G.map (fun l => (itemsWord s.program l).length) := by
      calc (Record.faceReading s.faces[fi]).map (fun it => (s.program.word it.node).length)
          = (Record.faceReading s.faces[fi]).map (List.length ∘ s.itemWord) :=
            List.map_congr_left fun it _ => (itemWord_length' s it).symm
        _ = G.map (List.length ∘ itemsWord s.program) := by simpa only [List.map_map] using h1
        _ = G.map (fun l => (itemsWord s.program l).length) := rfl
    exact (forall₂_of_map_eq key).imp fun _ _ h => h.symm
  · obtain ⟨src, tgt, he', -, ht, -⟩ := hg.old.typed s.faces[fi].2.2 (by rw [← hnode]; exact (hg.sound fm hfm).1)
    rw [hc] at he'
    simp only [Option.some.injEq, Prod.mk.injEq] at he'
    obtain ⟨-, rfl⟩ := he'
    rw [← ht, itemsWord_flatten_map, ← hW, List.flatMap_def]

end SymPlGH.Paper.Section14Record
