module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivContent
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivReadings
public import SymPlGH.Paper.Section14RecordPlusRunsMoveCupSub
public import SymPlGH.Paper.Section14RecordPlusRunsMoveCloseDiagram

/-!
# The faces of the subdivision away from `ra` (Lemma 14.8)

A face of the subdivision without the dart `ra` keeps its content, whose expansion is the old one renamed
(`m2Subdiv_tagF_old`); so it has the letters, the joins and the target of the face of the re-rooted record
(`m2Subdiv_old_runs`). The content of the face of `ra` is the top of the cups (`m2Subdiv_faceContent`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {v rs : Record} {d : ℕ}
  (hs : m2Subdiv v d = some rs)
include hs

theorem m2Subdiv_faces_length : rs.faces.length = v.faces.length := by
  rw [m2Subdiv_faces hs, List.length_map]

/-- **The content of a face of the subdivision**: the top of the cups for the face of `ra`, the old content for
another face. -/
theorem m2Subdiv_faceContent {g : ℕ} (hg : g < v.faces.length) :
    Record.faceContent rs g = if v.m2Ra d ∈ (v.faces[g]).1 then
      cupChainTop (v.m2Pn d) (v.faces[g]).2.2 v.exprs.length else (v.faces[g]).2.2 := by
  unfold Record.faceContent
  rw [m2Subdiv_faces hs, List.getD_eq_getElem _ _ (by simpa using hg), List.getElem_map]
  rfl

omit hs in
theorem faceContent_getElem {r : Record} {g : ℕ} (hg : g < r.faces.length) :
    Record.faceContent r g = (r.faces[g]).2.2 := by
  unfold Record.faceContent; rw [List.getD_eq_getElem _ _ hg]

theorem m2Subdiv_ren (hCat : Cat.FlatRename) (hB : Backward v.program) :
    ProgRename (Cat.plusProgram v.program) (Cat.plusProgram rs.program) (extRen Cat v rs) :=
  PlusCatalogue.plusProgram_progRename _ (progExt_of_extends Cat hCat hB (m2Subdiv_extends hs)).flat

omit hs in
theorem tagF_m2Relab (g : ℕ) : Record.tagF Cat K (v.m2Relab d) g = Record.tagF Cat K v g := by
  unfold Record.tagF
  rw [m2Relab_faceContent, nodeTagged_congr (r := v) (r' := v.m2Relab d) rfl rfl]

/-- **A face of the subdivision away from `ra` expands as before, renamed.** -/
theorem m2Subdiv_tagF_old (hCat : Cat.FlatRename) (hK : K.DetachedLocal) (hI : RunInvCore K v)
    (hcov : Record.Covered Cat K v) {g : ℕ} (hg : g < v.faces.length) (hra : v.m2Ra d ∉ (v.faces[g]).1) :
    Record.tagF Cat K rs g = renameP (extRen Cat v rs) (Record.tagF Cat K (v.m2Relab d) g) := by
  rw [tagF_m2Relab]
  unfold Record.tagF
  rw [m2Subdiv_faceContent hs hg, if_neg hra, faceContent_getElem hg]
  exact m2Subdiv_tagged_old hs hCat hK hI hcov (by rw [← faceContent_getElem hg]; exact content_lt_core hI hg)

/-- **A face of the subdivision away from `ra` has the letters, the joins and the target of the face of the
re-rooted record.** -/
theorem m2Subdiv_old_runs (hCat : Cat.FlatRename) (hK : K.DetachedLocal) (hI : RunInvCore K v)
    (hcov : Record.Covered Cat K v) {g : ℕ} (hg : g < v.faces.length) (hra : v.m2Ra d ∉ (v.faces[g]).1) :
    (∀ y, RunLetter (Cat.plusProgram rs.program) (Record.tagF Cat K rs g) y ↔
      RunLetter (Cat.plusProgram (v.m2Relab d).program) (Record.tagF Cat K (v.m2Relab d) g) y) ∧
    (∀ a b φ, RunJoins (Cat.plusProgram rs.program) (Record.tagF Cat K rs g) 0 a b φ ↔
      RunJoins (Cat.plusProgram (v.m2Relab d).program) (Record.tagF Cat K (v.m2Relab d) g) 0 a b φ) ∧
    runTgt (Cat.plusProgram rs.program) (Record.tagF Cat K rs g) 0 =
      runTgt (Cat.plusProgram (v.m2Relab d).program) (Record.tagF Cat K (v.m2Relab d) g) 0 := by
  have hR := m2Subdiv_ren hs hCat hI.backward
  rw [m2Subdiv_tagF_old hs hCat hK hI hcov hg hra]
  exact ⟨fun y => runLetter_progRename hR _ y, fun a b φ => runJoins_progRename hR _ 0 a b φ,
    runTgt_progRename hR _ 0⟩

end SymPlGH.Paper.Section14Record
