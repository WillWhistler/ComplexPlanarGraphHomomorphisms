module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitTrack
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteNodes
public import SymPlGH.Paper.Section14RecordPlusRunsSharedLeaf

/-!
# The emission without an exposed wire (Lemma 14.11, Lemma 14.40)

Without a displacement wire on the side of the hub the emission writes nothing: the emitted vector before its last
rotation is the aligned form, there is no readout, and the record `Record.wlpTrackEmit` has the diagram of
`Record.wlpTrackPre`, its bigon reading the aligned reading over the aligned node (`Record.wlpTrackEmit_same_none`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

section None

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ)

theorem hubAddReadout_none_id : hubAddReadout none = id := by
  funext T; rfl

/-- **The record with no exposed wire has the diagram of the record before.** -/
theorem Record.wlpTrackEmit_same_none {r F : Record} {d : ℕ} {U : Option (ℕ × ℕ × Bool)}
    (hM : (r.leafAligned ops d).2.sideWire (r.hubSide d) = none) (hF : LeafFaces r d U)
    (hPread : Record.faceReading ((r.wlpTrackPre ops cT dT d F).faces.getD (r.wlpBigonIdx d) ([], [], 0)) =
      r.wlpAlignedReading d)
    (hPc : Record.faceContent (r.wlpTrackPre ops cT dT d F) (r.wlpBigonIdx d) = (r.leafAligned ops d).2.node) :
    Record.SameDiagram Cat K (r.wlpTrackPre ops cT dT d F) (r.wlpTrackEmit ops cT dT d F) := by
  obtain ⟨-, -, -, -, hlen⟩ := Record.wlpTrackPre_basics ops cT dT r F d
  set s := r.wlpTrackPre ops cT dT d F with hs
  have hfi : r.wlpBigonIdx d < s.faces.length := by rw [hlen]; exact faceWith_idx_lt r d ⟨_, hF.bigon.1, hF.bigon.2⟩
  have hro : r.leafReadout (leafEmission ops cT dT) d = none := by
    unfold Record.leafReadout leafEmission; simp only; rw [hM]; rfl
  have hnode : r.wlpEmitNode ops cT d = (r.leafAligned ops d).2.node := by
    unfold Record.wlpEmitNode emitStep; rw [hM]
  have hread : r.wlpEmitReading ops cT dT d = Record.faceReading (s.faces.getD (r.wlpBigonIdx d) ([], [], 0)) := by
    unfold Record.wlpEmitReading
    rw [hro, hPread, show _root_.SymPlGH.Paper.Section14Record.readoutItems none = [] from rfl]
    split <;> simp
  rw [Record.wlpTrackEmit_eq, hro, hubAddReadout_none_id, hnode, hread]
  set s' := s.swapRec (r.wlpBigonIdx d) (Record.faceReading (s.faces.getD (r.wlpBigonIdx d) ([], [], 0)))
    (r.leafAligned ops d).2.node (r.graph.leafR₂ d) id with hs'
  have hcont : ∀ f, Record.faceContent s' f = Record.faceContent s f := by
    intro f
    by_cases hf : f = r.wlpBigonIdx d
    · subst hf; rw [Record.swapRec_content_fi hfi, hPc]
    · unfold Record.faceContent; rw [Record.swapRec_other hf]
  have hreadf : ∀ f, Record.faceReading (s'.faces.getD f ([], [], 0)) = Record.faceReading (s.faces.getD f ([], [], 0)) := by
    intro f
    by_cases hf : f = r.wlpBigonIdx d
    · subst hf; rw [Record.swapRec_reading_fi hfi]
    · rw [Record.swapRec_other hf]
  have htrees : Record.trees s' = Record.trees s := by
    rw [Record.swapRec_trees]
    unfold Record.trees
    congr 1
    apply List.map_congr_left
    intro v _
    split <;> rfl
  have hitems : ∀ it, it ∈ s'.allItems ↔ it ∈ s.allItems := by
    intro it
    rw [Record.allItems_eq, Record.allItems_eq]
    simp only [List.mem_flatMap]
    constructor
    · rintro ⟨fc, hfc, hit⟩
      obtain ⟨f, hf, rfl⟩ := List.getElem_of_mem hfc
      have hf' : f < s.faces.length := by rw [← Record.swapRec_length]; exact hf
      have := hreadf f
      rw [List.getD_eq_getElem _ _ hf, List.getD_eq_getElem _ _ hf'] at this
      refine ⟨s.faces[f], List.getElem_mem hf', ?_⟩
      rw [← faceReading_mem_iff] at hit ⊢
      rw [← this]; exact hit
    · rintro ⟨fc, hfc, hit⟩
      obtain ⟨f, hf, rfl⟩ := List.getElem_of_mem hfc
      have hf' : f < s'.faces.length := by rw [Record.swapRec_length]; exact hf
      have := hreadf f
      rw [List.getD_eq_getElem _ _ hf', List.getD_eq_getElem _ _ hf] at this
      refine ⟨s'.faces[f], List.getElem_mem hf', ?_⟩
      rw [← faceReading_mem_iff] at hit ⊢
      rw [this]; exact hit
  have hcr : Record.crossingItems s' = Record.crossingItems s := by unfold Record.crossingItems; rw [htrees]
  have hro' : Record.readoutItems s' = Record.readoutItems s := by unfold Record.readoutItems; rw [htrees]
  refine
    { program := rfl, len := Record.swapRec_length, tag := fun f => by rw [hcont]; rfl,
      slots := fun f => by unfold Record.readingSlots; rw [hreadf]; rfl,
      crossings := hcr, readouts := hro',
      invs := by unfold Record.crossingInvs; rw [htrees],
      leaf := fun _ _ _ _ => rfl, starts := fun _ _ _ _ => rfl, aux := fun _ _ _ _ => rfl,
      shared := fun q h => ?_ }
  refine (sharedLeaf_congr (r := s) (r' := s') rfl rfl (fun p => ?_) q).mp h
  unfold Record.itemNodes
  simp only [List.mem_append, List.mem_map]
  rw [hcr, hro']
  constructor
  · rintro ((⟨it, hit, rfl⟩ | h) | h)
    · exact .inl (.inl ⟨it, (hitems it).mp hit, rfl⟩)
    · exact .inl (.inr h)
    · exact .inr h
  · rintro ((⟨it, hit, rfl⟩ | h) | h)
    · exact .inl (.inl ⟨it, (hitems it).mpr hit, rfl⟩)
    · exact .inl (.inr h)
    · exact .inr h

end None

end SymPlGH.Paper.Section14Record
