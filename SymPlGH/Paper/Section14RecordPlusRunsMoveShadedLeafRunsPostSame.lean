module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsPostFinal

/-!
# A record with the crossings and readout leaves of a state has the diagram of a record with the same readings
(Lemma 14.40)

A record with the crossings and readout leaves of a state and the faces `L` (`Record.withState`) has the diagram of a
record `Y` with the same program and expressions, whose faces have the readings and the contents of `L`, whose
crossings are those of the state and whose readout leaves are those of the state (`Record.sameDiagramM_withState`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **A record with the crossings and readout leaves of a state has the diagram of a record with the same readings,
crossings and readout leaves.** -/
theorem Record.sameDiagramM_withState {X Y : Record} {σ : NState} {L : List (List ℕ × List (List RItem) × ℕ)}
    (hp : Y.program = X.program) (he : Y.exprs = X.exprs)
    (hF : Y.faces.map Record.faceRC = L.map Record.faceRC)
    (hcr : ∀ c, c ∈ Y.trees.flatMap RTree.crossT ↔ c ∈ σ.cross)
    (hnd : ((Y.trees.flatMap RTree.crossT).map Prod.fst).Nodup)
    (hrd : ∀ x, x ∈ Record.readoutItems Y ↔ x ∈ σ.reads) :
    Record.SameDiagramM Cat K (X.withState σ L) Y := by
  set W₁ := X.withState σ L with hW₁
  have hRC : ∀ f, Record.faceRC (Y.faces.getD f ([], [], 0)) = Record.faceRC (W₁.faces.getD f ([], [], 0)) := by
    intro f; rw [Record.faceRC_getD, Record.faceRC_getD, hF]; rfl
  have hlen : Y.faces.length = W₁.faces.length := by
    have := congrArg List.length hF; simp only [List.length_map] at this; exact this
  have hread : ∀ f, Record.faceReading (Y.faces.getD f ([], [], 0)) =
      Record.faceReading (W₁.faces.getD f ([], [], 0)) := fun f => congrArg Prod.fst (hRC f)
  have hcont : ∀ f, Record.faceContent Y f = Record.faceContent W₁ f := fun f => by
    have e := congrArg Prod.snd (hRC f); exact e
  have hp' : Y.program = W₁.program := hp
  have he' : Y.exprs = W₁.exprs := he
  have hil : Record.itemLen Cat Y = Record.itemLen Cat W₁ := by
    funext q; unfold Record.itemLen; rw [hp']
  have hwords : Record.legWords Cat K Y = Record.legWords Cat K W₁ := by
    funext i j; unfold Record.legWords; rw [hp', he']
  have eTW : Record.nodeTagged Cat K W₁ = Record.nodeTagged Cat K Y := by
    funext i; unfold Record.nodeTagged Record.exprLegs; rw [← hp', ← he']
  have hcrI : ∀ x, x ∈ Record.crossingItems Y ↔ x ∈ Record.crossingItems W₁ := by
    intro x
    rw [hW₁, Record.withState_cross]
    show x ∈ Y.trees.flatMap RTree.crossingsKN ↔ _
    rw [← crossT_kn_flat]
    simp only [List.mem_map]
    constructor
    · rintro ⟨c, hc, rfl⟩; exact ⟨c, (hcr c).mp hc, rfl⟩
    · rintro ⟨c, hc, rfl⟩; exact ⟨c, (hcr c).mpr hc, rfl⟩
  have hrdI : ∀ x, x ∈ Record.readoutItems Y ↔ x ∈ Record.readoutItems W₁ := by
    intro x
    rw [hW₁, Record.withState_reads]
    exact hrd x
  have hinv : ∀ κ, (Record.crossingInvs Y).lookup κ = (Record.crossingInvs W₁).lookup κ := by
    intro κ
    rw [hW₁, Record.withState_invs]
    show (Y.trees.flatMap RTree.crossingsKI).lookup κ = _
    rw [← crossT_ki_flat]
    exact (lookup_ki_eq hnd κ (fun c hc => (hcr c).mpr hc) (fun c hc _ => (hcr c).mp hc)).symm
  have hAll : ∀ it, it ∈ Y.allItems ↔ it ∈ W₁.allItems := by
    intro it
    rw [mem_allItems_faces, mem_allItems_faces, hlen]
    simp only [hread]
  have hn : ∀ p, p ∈ Record.itemNodes Y ↔ p ∈ Record.itemNodes W₁ := by
    intro p
    unfold Record.itemNodes
    simp only [List.mem_append, List.mem_map, hAll, hcrI, hrdI]
  refine ⟨hp', hlen, fun f => ?_, fun f => ?_, fun κ p => hcrI _, fun κ p d' => hrdI _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcont, eTW]
  · unfold Record.readingSlots
    rw [hread, hil]
  · funext κ c
    unfold Record.sideDual
    rw [hinv]
  · intro f _ e _
    unfold Record.markerLeaf Record.legLeaf; rw [hp', he']
  · intro f _ e _
    unfold Record.runStarts Record.legLeaving Record.legAux Record.legLetter; rw [hwords]
  · intro f _ e _
    unfold Record.markerAux Record.legAux Record.legLetter; rw [hwords]
  · intro q hq
    exact (sharedLeaf_congr (K := K) (r := W₁) (r' := Y) hp' he' hn q).mp hq

end SymPlGH.Paper.Section14Record
