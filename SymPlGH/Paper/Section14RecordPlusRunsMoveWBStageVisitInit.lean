module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVisitFold
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVacHead

/-!
# The start of the visit, followed (Lemma 14.40)

The row of the runs of the visit of the unshaded bigon (Theorem 14.10, `The diagram`) starts from the record `r`
before the visit: the record with the program and the expressions of the record `R` after the visit and the trees and
faces of `r` (`Record.withPEOf`) follows the visit with no cup placed, reading the old readings with the old contents
(`VisitTrack.start`). The keys of the trees of `r` name their nodes, the keys being distinct (`Record.keyNode_of_nodup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open WBVisitKeys

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **Distinct keys of the trees name their nodes.** -/
theorem Record.keyNode_of_nodup {r : Record} (hk : (r.rtrees.flatMap RTree.keys).Nodup) : r.KeyNode := by
  set M : List (ℕ × ℕ) := r.trees.flatMap fun t => t.crossingsKN ++ t.readoutsKND.map fun x => (x.1, x.2.1) with hM
  have hperm : (M.map Prod.fst).Perm (r.rtrees.flatMap RTree.keys) := by
    rw [hM, List.map_flatMap]
    show (r.rtrees.flatMap _).Perm _
    refine flatMap_perm_pointwise _ _ (fun t => ?_) r.rtrees
    rw [List.map_append, List.map_map, RTree.crossingKeys_map]
    have e : (Prod.fst ∘ fun x : ℕ × ℕ × ℕ => (x.1, x.2.1)) = Prod.fst := rfl
    rw [e, RTree.readoutKeys_map]
    exact (RTree.keys_perm_split t).symm
  have hnd : (M.map Prod.fst).Nodup := hperm.nodup_iff.mpr hk
  have hmem : ∀ {κ p : ℕ}, ((κ, p) ∈ Record.crossingItems r ∨ ∃ e, (κ, p, e) ∈ Record.readoutItems r) →
      (κ, p) ∈ M := by
    intro κ p h
    rcases h with h | ⟨e, h⟩
    · obtain ⟨t, ht, hc⟩ := List.mem_flatMap.mp h
      exact List.mem_flatMap.mpr ⟨t, ht, List.mem_append_left _ hc⟩
    · obtain ⟨t, ht, hc⟩ := List.mem_flatMap.mp h
      exact List.mem_flatMap.mpr ⟨t, ht, List.mem_append_right _ (List.mem_map.mpr ⟨_, hc, rfl⟩)⟩
  intro κ p p' h₁ h₂
  have e := List.inj_on_of_nodup_map hnd (hmem h₁) (hmem h₂) rfl
  exact (Prod.mk.inj e).2

namespace VisitTrack

variable {r R : Record} {V : WBVisitKeys}

/-- **The start of the visit, followed** (see the head of the file). -/
theorem start {letters : List ℕ} (B : VisitBaseFacts r V) (hS : StageInv K letters r) (hE : r.Extends R)
    (hSR : StageInv K letters R) (hcovR : Record.Covered Cat K R) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
    (hK : K.DetachedLocal) (htr : Cat.TransColour) (hP : PlusInv Cat K r) (hFC : FaceCover Cat K r)
    (hne : r.faces ≠ []) :
    VisitTrack Cat K r R V (r.withPEOf R) ∅ (fun g => faceO r g) (fun g => (V.visitBase r).contentOf g) := by
  obtain ⟨hch, hF⟩ := Record.stageHead_links (Cat := Cat) hS hE hSR hcovR hCat hNew hK htr hP hFC hne
  have hruns : PlusRunInvW Cat K (r.withPEOf R) := plusRunInvW_of_links (rs := [r.withProgOf R, r.withPEOf R]) hP.runs hch
  obtain ⟨more, hmore⟩ := hE.program
  have hcr : Record.crossingItems (r.withPEOf R) = Record.crossingItems r := rfl
  have hrd : Record.readoutItems (r.withPEOf R) = Record.readoutItems r := rfl
  have hinv : Record.crossingInvs (r.withPEOf R) = Record.crossingInvs r := rfl
  refine ⟨hruns, hF, ?_, rfl, rfl, rfl, rfl, fun g _ => rfl, fun g => ?_, fun j hj => absurd hj (by simp),
    fun x => by simp [hcr], hrd, fun κ => by simp [hinv], fun κ => by simp [hinv],
    fun it hit => .inl (B.itemKey it hit), fun it _ => ⟨rfl, fun h => ?_⟩⟩
  · intro κ p p' h₁ h₂
    exact Record.keyNode_of_nodup hS.keysNodup h₁ h₂
  · rw [visitBase_contentOf_any]; rfl
  · exact WBVisitKeys.itemWord_extend (s := r) (s' := r.withPEOf R) rfl hmore h

end VisitTrack

end SymPlGH.Paper.Section14Record
