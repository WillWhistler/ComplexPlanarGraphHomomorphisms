module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedCupBlocks
public import SymPlGH.Paper.Section14RecordPlusRunsFaceSlots

/-!
# The cover of the merged face after the shaded bigon (Lemma 14.23)

The merged face of the record after the shaded bigon (`Record.sbF`) is the face `Record.sbMi` (the first face when one
of the two faces across the bigon was the first, the last one otherwise); its content is the merged content of the
pipeline (`Record.sbF_faceContent_mi`). The expansion of the merged content comes from the juxtaposition of the
expansions of the two old contents, each taken by its steps, by the steps of the rotation to the reading and the
closings (`Record.nodeTagged_sbPipe`). When at least one of these last steps is made, every occurrence in a port of
the target stands at the target of the merged content, and the merged face is covered (`Record.sbF_mergedCover`);
otherwise the expansion of the merged content is the juxtaposition itself.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-! ## A face covered by the occurrences at its target -/

/-- **A face whose content carries the occurrences of its ports at its target is covered**, at a record of a stage
covered by the catalogue. -/
theorem Record.faceCoverAt_of_portBlocks {letters : List ℕ} {r : Record} (hS : StageInv K letters r)
    (hl : Cat.WordsListed r.program) (hold : Cat.OldWords r.program) (hcov : r.Covered Cat K) {f : ℕ}
    (hf : f < r.faces.length) {t : List Item} (h : r.exprLegs K (Record.faceContent r f) = some ([], t))
    (hPB : ∀ q < r.program.length, PortBlocks Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r f))
      (Cat.ports r.program t) (Cat.flatAddr r.program q)) :
    Record.SlotOcc Cat K r (Cat.ports r.program t) (Record.readingSlots Cat r f)
      ((tgtL (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r f)) 0).map
        (WPos.content f)) :=
  Record.slotOcc_of_portBlocks hf (Record.pLen_faceTarget hS hf h).symm
    (Record.tgtL_faceContent_length hS hl hold hcov hf h) hPB

/-! ## The merged face -/

namespace Record

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (r : Record) (d : ℕ)

/-- **The place of the merged face** among the faces after the shaded bigon. -/
def sbMi : ℕ := if r.sbI₁ d = 0 ∨ r.sbI₂ d = 0 then 0 else (r.sb d).faces.length - 1

theorem sbF_faces_length : (r.sbF d ops).faces.length = (r.sb d).faces.length := by
  show ((r.sb d).faces.modify _ _).length = _
  rw [List.length_modify]

theorem sb_faces_pos : 0 < (r.sb d).faces.length := List.length_pos_of_mem (r.sb_merged_mem d)

theorem sbMi_lt : r.sbMi d < (r.sbF d ops).faces.length := by
  rw [sbF_faces_length]
  have := r.sb_faces_pos d
  unfold sbMi; split <;> omega

theorem sbF_faceContent_mi : Record.faceContent (r.sbF d ops) (r.sbMi d) = (r.sbPipe d ops).contentOf 0 := by
  have hlt : r.sbMi d < (r.sb d).faces.length := by have := r.sbMi_lt ops d; rwa [sbF_faces_length] at this
  unfold Record.faceContent
  show (((r.sb d).faces.modify (if r.sbI₁ d = 0 ∨ r.sbI₂ d = 0 then 0 else (r.sb d).faces.length - 1)
    fun f => (f.1, f.2.1, (r.sbPipe d ops).contentOf 0)).getD (r.sbMi d) ([], [], 0)).2.2 = _
  rw [List.getD_eq_getElem _ _ (by rw [List.length_modify]; exact hlt), List.getElem_modify]
  simp [sbMi]

end Record

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **The merged face after the shaded bigon is covered, or its content is the juxtaposition**: when the rotation to
the reading or a closing is made, every occurrence in a port of the target of the merged content stands at its
target and the merged face is covered; otherwise the expansion of the merged content is the juxtaposition of the
expansions of the two old contents, each taken by its steps. -/
theorem Record.sbF_mergedCover (hCat : Cat.FlatRename) (hK : K.DetachedLocal) {r : Record} {d : ℕ}
    (hI : RunInv K r) (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p))
    (hfs : r.FormsSound K Kt) (hFS : SBFaceShape r d) (hcov : r.Covered Cat K) (hl : Cat.WordsListed r.program)
    (hold : Cat.OldWords r.program) (hS' : StageInv K letters (r.sbF d ops))
    (hl' : Cat.WordsListed (r.sbF d ops).program) (hold' : Cat.OldWords (r.sbF d ops).program)
    (hcov' : (r.sbF d ops).Covered Cat K) :
    (∀ t : List Item, (r.sbF d ops).exprLegs K (Record.faceContent (r.sbF d ops) (r.sbMi d)) = some ([], t) →
      Record.SlotOcc Cat K (r.sbF d ops) (Cat.ports (r.sbF d ops).program t)
        (Record.readingSlots Cat (r.sbF d ops) (r.sbMi d))
        ((tgtL (Cat.plusProgram (r.sbF d ops).program)
          (Record.nodeTagged Cat K (r.sbF d ops) (Record.faceContent (r.sbF d ops) (r.sbMi d))) 0).map
            (WPos.content (r.sbMi d)))) ∨
    ∃ (x₁ x₂ y₁ y₂ : CExpr P.R.signature) (t₁ t₂ u₁ u₂ : List Item),
      Record.ExpAt Cat K (r.sbF d ops) (r.sbF₁ d).2.2 x₁ t₁ ∧ Record.ExpAt Cat K (r.sbF d ops) (r.sbF₂ d).2.2 x₂ t₂ ∧
      SbSteps Cat (r.sbF d ops).program (x₁, t₁) (y₁, u₁) ∧ SbSteps Cat (r.sbF d ops).program (x₂, t₂) (y₂, u₂) ∧
      Record.ExpAt Cat K (r.sbF d ops) ((r.sbPipe d ops).contentOf 0) (.tensor y₂ y₁) (u₂ ++ u₁) := by
  have hR : (r.sbPipe d ops).Extends (r.sbF d ops) := ⟨⟨[], (List.append_nil _).symm⟩, ⟨[], (List.append_nil _).symm⟩⟩
  obtain ⟨x₁, x₂, y₁, y₂, z, t₁, t₂, u₁, u₂, v, X₁, X₂, s₁, s₂, s, hz⟩ :=
    Record.nodeTagged_sbPipe ops hCat hK hI hon hfs hFS hcov hl hold hR hS'.typed
  rcases Relation.ReflTransGen.cases_tail s with e | ⟨b, -, hb⟩
  · right
    rw [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨x₁, x₂, y₁, y₂, t₁, t₂, u₁, u₂, X₁, X₂, s₁, s₂, hz⟩
  · left
    intro t ht
    rw [Record.sbF_faceContent_mi] at ht ⊢
    rw [hz.2] at ht
    cases ht
    have htag : Record.nodeTagged Cat K (r.sbF d ops) ((r.sbPipe d ops).contentOf 0) = z := by
      have e : Record.plusAt Cat (Cat.legTag (r.sbF d ops).program) K (r.sbF d ops) ((r.sbPipe d ops).contentOf 0) = some z := hz.1
      unfold Record.plusAt at e
      unfold Record.nodeTagged; rw [e]; rfl
    have h' := Record.faceCoverAt_of_portBlocks hS' hl' hold' hcov' (r.sbMi_lt ops d)
      (by rw [Record.sbF_faceContent_mi]; exact hz.2)
      (fun q _ => by rw [Record.sbF_faceContent_mi, htag]; exact portBlocks_of_sbStep hb _)
    rw [Record.sbF_faceContent_mi] at h'
    exact h'

end SymPlGH.Paper.Section14Record
