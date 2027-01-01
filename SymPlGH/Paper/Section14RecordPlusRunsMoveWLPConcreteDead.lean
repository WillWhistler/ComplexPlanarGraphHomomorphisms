module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsTail
public import SymPlGH.Paper.Section14RecordMoveWLPDeadLeaf

/-!
# The empty leaf tree left out keeps the diagram (Lemma 14.11, proof of Lemma 14.23)

Two records over the same program and expressions whose faces read the same items and hold the same contents, and
whose trees give the same crossings, readouts and orientations, have the same diagram
(`Record.sameDiagram_of_items`). The record after the move for one term at an unshaded doubled leaf with the empty leaf
tree left out of the stretches (`wlpDead`) differs from the record after the move by one empty equality tensor at most,
so it has the same diagram (`wlpDead_sameDiagram`) and keeps the runs of the diagram (`wlpDead_plusRunInvW`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **Two records over the same program and expressions whose faces read the same items and hold the same contents,
and whose trees give the same crossings, readouts and orientations, have the same diagram.** -/
theorem Record.sameDiagram_of_items {s s' : Record} (hp : s'.program = s.program) (he : s'.exprs = s.exprs)
    (hlen : s'.faces.length = s.faces.length) (hc : ∀ f, Record.faceContent s' f = Record.faceContent s f)
    (hr : ∀ f, Record.faceReading (s'.faces.getD f ([], [], 0)) = Record.faceReading (s.faces.getD f ([], [], 0)))
    (hcr : Record.crossingItems s' = Record.crossingItems s) (hro : Record.readoutItems s' = Record.readoutItems s)
    (hinv : Record.crossingInvs s' = Record.crossingInvs s) :
    Record.SameDiagram Cat K s s' := by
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
  refine ⟨hp, hlen, fun f => by rw [hc, nodeTagged_congr hp he], fun f => ?_, hcr, hro, hinv,
    fun f _ e _ => ?_, fun f _ e _ => ?_, fun f _ e _ => ?_, fun q hq => ?_⟩
  · unfold Record.readingSlots Record.itemLen; rw [hr, hp]
  · unfold Record.markerLeaf Record.legLeaf; rw [hp, he]
  · unfold Record.runStarts Record.legLeaving Record.legAux Record.legLetter; rw [hwords]
  · unfold Record.markerAux Record.legAux Record.legLetter; rw [hwords]
  · refine (sharedLeaf_congr (K := K) hp he (fun p => ?_) q).mp hq
    rw [mem_itemNodes, mem_itemNodes, hcr, hro]
    simp only [List.mem_map, hall]

variable {letters : List ℕ} {Kt : SymPlGH.Decision.Even.Open.OpenKit} {bank : Bool → ℕ → Prop}
  {Gen : NVal → Prop} {ops : KitFormOps K Kt letters bank Gen} {lk : LeafEmission}

/-- **The empty leaf tree left out keeps the diagram** of the record after the move for one term. -/
theorem wlpDead_sameDiagram {r R : Record} {d : ℕ} (h : wlpStep ops lk r d = some R) (hS : LeafShape r d) :
    Record.SameDiagram Cat K R (wlpDead r d R) := by
  have key : ∀ {β : Type} (g : RTree → List β), g (.equality .nil) = [] →
      (wlpDead r d R).trees.flatMap g = R.trees.flatMap g := by
    intro β g hg
    show (wlpDead r d R).rtrees.flatMap g = R.rtrees.flatMap g
    obtain ⟨l₁, l₂, ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩⟩ := wlpDead_rtrees h hS
    · rw [e₁, e₂]; simp [List.flatMap_append, hg]
    · rw [e₁, e₂]
  refine Record.sameDiagram_of_items rfl rfl rfl (fun _ => rfl) (fun _ => rfl) ?_ ?_ ?_
  · unfold Record.crossingItems; exact key _ (by simp [RTree.crossingsKN, RForest.crossingsKN])
  · unfold Record.readoutItems; exact key _ (by simp [RTree.readoutsKND, RForest.readoutsKND])
  · unfold Record.crossingInvs; exact key _ (by simp [RTree.crossingsKI, RForest.crossingsKI])

/-- **The empty leaf tree left out keeps the runs of the diagram.** -/
theorem wlpDead_plusRunInvW {r R : Record} {d : ℕ} (h : wlpStep ops lk r d = some R) (hS : LeafShape r d)
    (hR : PlusRunInvW Cat K R) : PlusRunInvW Cat K (wlpDead r d R) :=
  (wlpDead_sameDiagram h hS).plusRunInvW hR

end SymPlGH.Paper.Section14Record
