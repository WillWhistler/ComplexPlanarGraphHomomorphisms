module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsPreMerge
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsFlip
public import SymPlGH.Paper.Section14RecordPlusRunsSharedLeaf

/-!
# The runs of the shaded bigon: the end of the row before the juxtaposition (proof of Lemma 14.23)

After the cups the new crossings of the grafts stand with the direct passage, their far sides at the places of the
moved items and their near sides after the moved items (`Record.sbPreFlip`). Exchanging the sides of these crossings
and inverting their passages (`Record.FlipItems`) gives the record before the juxtaposition (`Record.sbPreMerge`,
`Record.sbPreFlip_flip`). A record whose faces read the same items and hold the same contents, over the same program,
expressions and trees, has the same diagram (`Record.sameDiagram_of_faces`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **Two records over the same program, expressions and trees whose faces read the same items and hold the same
contents have the same diagram.** -/
theorem Record.sameDiagram_of_faces {s s' : Record} (hp : s'.program = s.program) (he : s'.exprs = s.exprs)
    (hvt : s'.vertexTrees = s.vertexTrees) (hst : s'.stretches = s.stretches)
    (hlen : s'.faces.length = s.faces.length) (hc : ∀ f, Record.faceContent s' f = Record.faceContent s f)
    (hr : ∀ f, Record.faceReading (s'.faces.getD f ([], [], 0)) = Record.faceReading (s.faces.getD f ([], [], 0))) :
    Record.SameDiagram Cat K s s' := by
  have htr : s'.trees = s.trees := by unfold Record.trees; rw [hvt, hst]
  have hwords : Record.legWords Cat K s' = Record.legWords Cat K s := by
    funext i j; unfold Record.legWords; rw [hp, he]
  have hall : ∀ it, it ∈ s'.allItems ↔ it ∈ s.allItems := by
    intro it
    have key : ∀ (t : Record), it ∈ t.allItems ↔ ∃ f < t.faces.length,
        it ∈ Record.faceReading (t.faces.getD f ([], [], 0)) := by
      intro t
      unfold Record.allItems
      constructor
      · intro h
        obtain ⟨F, hF, hit⟩ := List.mem_flatMap.mp h
        obtain ⟨f, hf, rfl⟩ := List.getElem_of_mem hF
        exact ⟨f, hf, by rw [List.getD_eq_getElem _ _ hf]; exact (faceReading_mem_iff _ _).mpr hit⟩
      · rintro ⟨f, hf, hit⟩
        rw [List.getD_eq_getElem _ _ hf] at hit
        exact List.mem_flatMap.mpr ⟨_, List.getElem_mem hf, (faceReading_mem_iff _ _).mp hit⟩
    rw [key, key, hlen]
    exact exists_congr fun f => and_congr Iff.rfl (by rw [hr])
  have hcr : Record.crossingItems s' = Record.crossingItems s := by unfold Record.crossingItems; rw [htr]
  have hro : Record.readoutItems s' = Record.readoutItems s := by unfold Record.readoutItems; rw [htr]
  refine ⟨hp, hlen, fun f => by rw [hc, nodeTagged_congr hp he], fun f => ?_, hcr, hro,
    by unfold Record.crossingInvs; rw [htr], fun f _ e _ => ?_, fun f _ e _ => ?_, fun f _ e _ => ?_, fun q hq => ?_⟩
  · unfold Record.readingSlots Record.itemLen; rw [hr, hp]
  · unfold Record.markerLeaf Record.legLeaf; rw [hp, he]
  · unfold Record.runStarts Record.legLeaving Record.legAux Record.legLetter; rw [hwords]
  · unfold Record.markerAux Record.legAux Record.legLetter; rw [hwords]
  · refine (sharedLeaf_congr (K := K) hp he (fun p => ?_) q).mp hq
    rw [mem_itemNodes, mem_itemNodes, hcr, hro]
    refine or_congr ?_ Iff.rfl
    simp only [List.mem_map]
    exact exists_congr fun it => and_congr (hall it) Iff.rfl

theorem flipItem_flipItem (S : List ℕ) (it : RItem) : flipItem S (flipItem S it) = it := by
  unfold flipItem
  by_cases h : it.key ∈ S
  · obtain ⟨κ, s, p⟩ := it
    simp only at h
    simp [h]
    cases s <;> simp
  · simp [h]

end SymPlGH.Paper.Section14Record
