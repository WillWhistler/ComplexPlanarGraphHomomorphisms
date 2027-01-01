module

public import SymPlGH.Paper.Section14RecordPlusRunsFormStepsAt
public import SymPlGH.Paper.Section14RecordFormCodesInvRun

/-!
# The runs of a stored form from its runs on the expansions (Lemma 14.39, the stored forms)

At a record of the run that is covered by the catalogue, the runs of the map of a stored form of a content against
its node on their expansions (`Record.FormAtX`), with distinct codes of the markers of the map, are the runs of the
stored form (`Record.formRuns_of_formAtX`): the codes of the map name nodes below the map, those of another content
nodes below that content, and the two lists of nodes are disjoint (`Record.BelowSep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

theorem markers_inj_of_codes_nodup {c : CExpr P.R.signature} (h : (codesAt c 0).Nodup) :
    ∀ e ∈ markers c, ∀ e' ∈ markers c, e.2.1 = e'.2.1 → e = e' := by
  rw [← markers_codes] at h
  intro e he e' he' hee
  exact List.inj_on_of_nodup_map h he he' hee

/-- **The runs of a stored form of a content from its runs on the expansions** (see the head of the file). -/
theorem Record.formRuns_of_formAtX (htr : Cat.TransColour) {R : Record} (hcov : R.Covered Cat K) (hi : RunInv K R)
    {fm : BVForm} (hfm : fm ∈ R.forms) (H : Record.FormAtX Cat K R fm.map fm.node)
    (hnd : (codesAt (Record.nodeTagged Cat K R fm.map) 0).Nodup) : Record.FormRuns Cat K R fm := by
  obtain ⟨-, back, fwd, bBack, bFwd, NewM, NewC, X⟩ := H
  refine ⟨back, fwd, bBack, bFwd, NewM, NewC,
    formRunsE_of_formRunsX X rfl rfl rfl rfl rfl rfl (fun _ => Iff.rfl) (markers_inj_of_codes_nodup hnd) ?_⟩
  intro e he f hf hne e' he' heq
  have h₁ := markers_code_reach_len htr hcov fm.map e he
  have h₂ := markers_code_reach_len htr hcov _ e' he'
  rw [heq] at h₁
  have hF : R.faces.getD f ([], [], 0) ∈ R.faces := by
    rw [List.getD_eq_getElem _ _ hf]; exact List.getElem_mem hf
  exact hi.belowSep.2.2 _ hF fm hfm (fun h => hne (by unfold Record.faceContent; exact h.symm)) _ h₂ h₁

end SymPlGH.Paper.Section14Record
