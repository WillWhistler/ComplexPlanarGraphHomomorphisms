module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVacHead
public import SymPlGH.Paper.Section14RecordWiringSeriesOccs

/-!
# The head of the row of a stage of the unshaded bigon sends the old occurrences back (Lemma 14.39 (b))

The head of the row of a stage (`Record.stageHead_links`) is a growth of the program and a record with the same
diagram; so every occurrence of an old node after it has an occurrence of the same letter before it
(`Record.stageHead_occBack`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **The head of the row of a stage sends the old occurrences back.** -/
theorem Record.stageHead_occBack {letters : List ℕ} {r F : Record} (hS : StageInv K letters r)
    (hE : r.Extends F) (hSF : StageInv K letters F) (hcovF : Record.Covered Cat K F)
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (htr : Cat.TransColour)
    (hP : PlusInv Cat K r) (hFC : FaceCover Cat K r) (hne : r.faces ≠ []) :
    Record.OccBack Cat K r.program.length r (r.withPEOf F) := by
  obtain ⟨more, hmore⟩ := hE.program
  obtain ⟨new, hnew⟩ := hE.exprs
  have hgrow : Record.ProgGrow r (r.withProgOf F) := ⟨⟨more, hmore⟩, rfl, rfl, rfl, rfl, rfl⟩
  have E : Record.ExtOK Cat K r (r.withProgOf F) := ⟨hCat, hNew, hK, hS.growInv, hP.covered, hgrow⟩
  have hPR : PlusInv Cat K (r.withProgOf F) := plusInv_extend Cat K hCat hNew hK hS.growInv hgrow hP
  have hFR : FaceCover Cat K (r.withProgOf F) := faceCover_extend hCat hNew hK hS.growInv hgrow hP hFC
  have hEr : r.Extends (r.withProgOf F) := ⟨⟨more, hmore⟩, ⟨[], (List.append_nil r.exprs).symm⟩⟩
  have hTr : (r.withProgOf F).WellTyped K :=
    wellTyped_extend ⟨hS.backward, hS.exprsBelow, hS.typed, hK⟩ hEr
      (fun i h₁ h₂ => absurd h₂ (by show ¬ i < r.exprs.length; omega))
  have hle : r.program.length ≤ F.program.length := by rw [hmore, List.length_append]; omega
  have hbelow : ∀ e ∈ (r.withProgOf F).exprs, e.NodesBelow (r.withProgOf F).program.length := fun e he =>
    ENode.nodesBelow_mono hle e (hS.exprsBelow e he)
  have hlt : ∀ f, Record.faceContent (r.withProgOf F) f < (r.withProgOf F).exprs.length := by
    intro f
    rcases stageInv_faceContent_lt hS f with h | h
    · exact h
    · exact absurd h hne
  have hSD : Record.SameDiagram Cat K (r.withProgOf F) (r.withPEOf F) :=
    Record.sameDiagram_grow htr hCat hK (by show Backward F.program; exact hSF.backward) hTr hbelow
      hS.exprBackward hPR.covered rfl (by show F.exprs = r.exprs ++ new; exact hnew) rfl rfl rfl hlt
  exact Record.OccBack.trans (E.oldOccBack le_rfl).1 (hSD.occBack _) hPR.runs E.prefix.length_le

end SymPlGH.Paper.Section14Record
