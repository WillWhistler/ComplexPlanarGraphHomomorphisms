module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafCoverEnds
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedMergeSb
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeExpansion

/-!
# The merged face after the shaded doubled leaf, its content ending in a rotation or a closing (proof of Lemma 14.23)

Away from the final digon the content of the merged face after the shaded doubled leaf ends in the closings of the
removed crossings of the hub, or else in the rotation by the white corner of the hub, or else in the closing of the
block `V` of the closed tree of the leaf against its dual. When one of these lists is not empty the content reads the
ports of its target items by identity leaves, and the merged face is covered (`shadedLeafOpAt_mergedCover`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **A face whose content ends on identities in the record is covered**, in a covered record. -/
theorem faceCoverAt_of_portsEnd {letters : List ℕ} {R : Record} (hS : StageInv K letters R)
    (hl : Cat.WordsListed R.program) (hold : Cat.OldWords R.program) (hcov : R.Covered Cat K) {f : ℕ}
    (hf : f < R.faces.length) {rf : Record × BVForm} (hE : SLPortsEnd Cat K rf) (hext : rf.1.Extends R)
    (hc : Record.faceContent R f = rf.2.node) : FaceCoverAt (Cat := Cat) (K := K) R f := by
  refine faceCoverAt_of_portsOut hS hf fun t ht => ?_
  obtain ⟨x, hx⟩ := Record.plusAt_some hl hold hS.typed hcov ht
  rw [nodeTagged_of_plusAt Cat K hx]
  rw [hc] at ht hx
  exact hE R hext hS.typed x t ⟨hx, ht⟩

section Merged

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)

/-- **The content of the merged face ends on identities** when the removed crossings of the hub, the white corner of
the hub or the block of the closed tree of the leaf is not empty. -/
theorem slCl_portsEnd (r : Record) (d N : ℕ)
    (hne : r.slStubsH d ≠ [] ∨ r.slSegR d ≠ [] ∨ r.slV d ≠ []) :
    SLPortsEnd Cat K ((r.slCl ops scale d N).1, (r.slCl ops scale d N).2.1) := by
  by_cases h₁ : r.slStubsH d = []
  · have e : ((r.slCl ops scale d N).1, (r.slCl ops scale d N).2.1) = r.slRf₄ ops scale d N := by
      unfold Record.slCl; rw [h₁]; rfl
    rw [e]
    by_cases h₂ : r.slSegR d = []
    · have e' : r.slRf₄ ops scale d N = r.slRf₃ ops scale d N := by
        unfold Record.slRf₄; rw [h₂]; rfl
      rw [e']
      have hV : r.slV d ≠ [] := by
        rcases hne with h | h | h
        · exact absurd h₁ h
        · exact absurd h₂ h
        · exact h
      exact SLPortsEnd.retire ops scale _ _ _ _ _ _ _ _ _ hV
    · exact SLPortsEnd.rotItems ops _ _ (by simpa using h₂)
  · exact SLPortsEnd.stubCloses _ _ _ h₁

/-- **The merged face after the shaded doubled leaf is covered** when its content does not end in the juxtaposition
of the box: the removed crossings of the hub, the white corner of the hub or the block of the closed tree of the
leaf is not empty. -/
theorem shadedLeafOpAt_mergedCover {r r' : Record} {d : ℕ} (h : shadedLeafOpAt ops test scale r d = some r')
    (hf : r.graph.slFinal d = false) (hS : StageInv K letters r') (hl : Cat.WordsListed r'.program)
    (hold : Cat.OldWords r'.program) (hcov : r'.Covered Cat K)
    (hne : r.slStubsH d ≠ [] ∨ r.slSegR d ≠ [] ∨ r.slV d ≠ []) (hlt : faceOf r (r.graph.L d) < r.faces.length) :
    FaceCoverAt (Cat := Cat) (K := K) r' (faceOf r (r.graph.L d)) := by
  obtain ⟨N, -, hp, he, -, hfa⟩ := shadedLeafOpAt_nonfinal ops test scale h hf
  have hlt' : faceOf r (r.graph.L d) < r'.faces.length := by rw [hfa, List.length_mapIdx]; exact hlt
  refine faceCoverAt_of_portsEnd hS hl hold hcov hlt' (slCl_portsEnd ops scale r d N hne)
    ⟨⟨[], by rw [hp]; simp⟩, ⟨[], by rw [he]; simp⟩⟩ ?_
  unfold Record.faceContent
  rw [hfa, List.getD_eq_getElem _ _ (by rw [List.length_mapIdx]; exact hlt), List.getElem_mapIdx, if_pos rfl]
  rfl

end Merged

end SymPlGH.Paper.Section14Record
