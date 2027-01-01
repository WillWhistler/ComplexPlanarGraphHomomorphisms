module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsHead
public import SymPlGH.Paper.Section14RecordWiringSeriesKinds

/-!
# The head of the row of the shaded bigon sends the old occurrences back (Lemma 14.39 (b), (d))

The program grows to that of the move (`Record.ExtOK`), the two vertex trees are re-rooted (`Record.RerootItems`) and
the expressions grow to those of the move (`Record.SameDiagram`); each sends the occurrences of the old nodes back
(`Record.sbHead_oldOccs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

section Head

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) {r : Record} {d : ℕ}

set_option maxHeartbeats 1000000 in
/-- **The head of the row of the shaded bigon sends the old occurrences back**: from the record before the move to the
record after the re-rooting with the program and the expressions of the move, every occurrence of a node of the program
before the move has an occurrence of the same letter before the move. -/
theorem Record.sbHead_oldOccs (hI : RunInv K r) (h : SBShape r d) (hfs : r.FormsSound K Kt) (hFS : SBFaceShape r d)
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (htr : Cat.TransColour)
    (hRF : RunInv K (r.sbF d ops)) (hcovF : Record.Covered Cat K (r.sbF d ops))
    (hP : PlusInv Cat K r) (hFC : FaceCover Cat K r) :
    Record.OldOccs Cat K r.program.length r (r.sbRrE d ops) := by
  -- the growth of the program
  have hgrow : Record.ProgGrow r (r.sbR d ops) := by
    obtain ⟨⟨m, hm⟩, -⟩ := Record.sb_extends hI d
    obtain ⟨c, hc, -⟩ := sbF_program r d ops
    exact ⟨⟨m ++ c, by show (r.sbF d ops).program = _; rw [hc, hm, List.append_assoc]⟩, rfl, rfl, rfl, rfl, rfl⟩
  have E : Record.ExtOK Cat K r (r.sbR d ops) := ⟨hCat, hNew, hK, hI.growInv, hP.covered, hgrow⟩
  have hPR : PlusInv Cat K (r.sbR d ops) := plusInv_extend Cat K hCat hNew hK hI.growInv hgrow hP
  have hFR : FaceCover Cat K (r.sbR d ops) := faceCover_extend hCat hNew hK hI.growInv hgrow hP hFC
  -- the re-rooting
  have hRI := Record.sbRr_rerootItems hI h ops
  have hPRr : PlusInv Cat K (r.sbRr d ops) := plusInv_reroot Cat K hRI hPR
  have hFRr : FaceCover Cat K (r.sbRr d ops) := faceCover_reroot hRI hFR
  -- the growth of the expressions
  have hEr : r.Extends (r.sbF d ops) := Record.sb_extends_sbF (Cat := Cat) ops hI hfs hFS
  obtain ⟨new, hnew⟩ := hEr.exprs
  obtain ⟨more, hmore⟩ := hEr.program
  have hErr : r.Extends (r.sbRr d ops) := ⟨⟨more, hmore⟩, ⟨[], (List.append_nil r.exprs).symm⟩⟩
  have hTrr : (r.sbRr d ops).WellTyped K :=
    wellTyped_extend ⟨hI.backward, hI.exprsBelow, hI.typed, hK⟩ hErr
      (fun i h₁ h₂ => absurd h₂ (by show ¬ i < r.exprs.length; omega))
  have hbelow : ∀ e ∈ (r.sbRr d ops).exprs, e.NodesBelow (r.sbRr d ops).program.length := fun e he =>
    ENode.nodesBelow_mono (by show r.program.length ≤ (r.sbF d ops).program.length; rw [hmore]; simp)
      e (hI.exprsBelow e he)
  have hfl : 0 < r.faces.length := by have := hFS.i₁_lt; omega
  have hlt : ∀ f, Record.faceContent (r.sbRr d ops) f < (r.sbRr d ops).exprs.length := by
    intro f
    have e : Record.faceContent (r.sbRr d ops) f = Record.faceContent r f := by
      unfold Record.faceContent
      rw [hRI.face_getD]
      rfl
    rw [e]
    show Record.faceContent r f < r.exprs.length
    by_cases hf : f < r.faces.length
    · obtain ⟨its, hl, -⟩ := hI.contentItems _ (List.getElem_mem hf)
      have := Record.exprLegs_lt hl
      show (r.faces.getD f ([], [], 0)).2.2 < _
      rw [List.getD_eq_getElem _ _ hf]; exact this
    · obtain ⟨its, hl, -⟩ := hI.contentItems _ (List.getElem_mem hfl)
      have := Record.exprLegs_lt hl
      show (r.faces.getD f ([], [], 0)).2.2 < _
      rw [List.getD_eq_default _ _ (by omega)]
      show 0 < _; omega
  have hSD : Record.SameDiagram Cat K (r.sbRr d ops) (r.sbRrE d ops) :=
    Record.sameDiagram_grow htr hCat hK hRF.backward hTrr hbelow hI.exprBackward hPRr.covered rfl
      (by show (r.sbF d ops).exprs = r.exprs ++ new; exact hnew) rfl rfl rfl hlt
  exact ((E.oldOccs le_rfl).trans hRI.oldOccs).trans hSD.oldOccs

end Head

end SymPlGH.Paper.Section14Record
