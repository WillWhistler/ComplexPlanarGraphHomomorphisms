module

public import SymPlGH.Paper.Section14RecordWiringSeriesKinds
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsHead

/-!
# The occurrences of the old nodes along the head of the row of the shaded doubled leaf (Lemma 14.39 (d), proof of
Lemma 14.23)

From a record of the run to the record of the start of the row of the shaded doubled leaf, the program grows to the
program of the normal forms (`Record.slGrow`) and to the program of the record `R` after the move (`Record.slR`), the
two vertex trees of the bigon are re-rooted (`Record.slRr`) and the expressions grow to those of `R`
(`Record.slRrE`). Along these operations the old nodes occur only where they occurred (`Record.slHead_oldOccs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

section Head

variable {r R : Record} {d : ℕ}

set_option maxHeartbeats 1000000 in
/-- **The head of the row of the shaded doubled leaf: the old occurrences go back**, from a record of the run to the
record after the re-rooting with the program and the expressions of `R`, the nodes below `N` (at most those of the
program of the record) taken as old. -/
theorem Record.slHead_oldOccs (hI : RunInv K r) (h : SLShape r d) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
    (hK : K.DetachedLocal) (htr : Cat.TransColour) (hcovr : Record.Covered Cat K r)
    (hG : Record.GrowInv K (r.slGrow d))
    (hP : PlusInv Cat K (r.slGrow d))
    (hRp : ∃ more, R.program = r.slProgram d ++ more) (hRe : ∃ new, R.exprs = r.exprs ++ new)
    (hRB : Backward R.program) (hfl : 0 < r.faces.length) {N : ℕ} (hN : N ≤ r.program.length) :
    Record.OldOccs Cat K N r (r.slRrE R d) := by
  obtain ⟨m, hm⟩ := hRp
  obtain ⟨new, hnew⟩ := hRe
  obtain ⟨m₀, hm₀⟩ := Record.slProgram_extends hI d
  -- the program of the normal forms
  have E₀ : Record.ExtOK Cat K r (r.slGrow d) := ⟨hCat, hNew, hK, hI.growInv, hcovr, Record.slGrow_progGrow hI d⟩
  -- the growth of the program
  have hgrow : Record.ProgGrow (r.slGrow d) (r.slR R) := ⟨⟨m, hm⟩, rfl, rfl, rfl, rfl, rfl⟩
  have E : Record.ExtOK Cat K (r.slGrow d) (r.slR R) := ⟨hCat, hNew, hK, hG, hP.covered, hgrow⟩
  have hPR : PlusInv Cat K (r.slR R) := plusInv_extend Cat K hCat hNew hK hG hgrow hP
  -- the re-rooting
  have hRI := Record.slRr_rerootItems hI h R
  have hPRr : PlusInv Cat K (r.slRr R d) := plusInv_reroot Cat K hRI hPR
  -- the growth of the expressions
  have hErr : r.Extends (r.slRr R d) :=
    ⟨⟨m₀ ++ m, by show R.program = _; rw [hm, hm₀, List.append_assoc]⟩, ⟨[], (List.append_nil r.exprs).symm⟩⟩
  have hTrr : (r.slRr R d).WellTyped K :=
    wellTyped_extend ⟨hI.backward, hI.exprsBelow, hI.typed, hK⟩ hErr
      (fun i h₁ h₂ => absurd h₂ (by show ¬ i < r.exprs.length; omega))
  have hbelow : ∀ e ∈ (r.slRr R d).exprs, e.NodesBelow (r.slRr R d).program.length := fun e he =>
    ENode.nodesBelow_mono (by show r.program.length ≤ R.program.length; rw [hm, hm₀]; simp)
      e (hI.exprsBelow e he)
  have hlt : ∀ f, Record.faceContent (r.slRr R d) f < (r.slRr R d).exprs.length := by
    intro f
    have e : Record.faceContent (r.slRr R d) f = Record.faceContent r f := by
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
  have hSD : Record.SameDiagram Cat K (r.slRr R d) (r.slRrE R d) :=
    Record.sameDiagram_grow htr hCat hK hRB hTrr hbelow hI.exprBackward hPRr.covered rfl
      (by show R.exprs = r.exprs ++ new; exact hnew) rfl rfl rfl hlt
  have hN₁ : N ≤ (r.slGrow d).program.length := by
    show N ≤ (r.slProgram d).length; rw [hm₀, List.length_append]; omega
  exact ((E₀.oldOccs hN).trans (E.oldOccs hN₁)).trans (hRI.oldOccs.trans hSD.oldOccs)

end Head

end SymPlGH.Paper.Section14Record
