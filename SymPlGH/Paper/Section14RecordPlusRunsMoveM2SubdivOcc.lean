module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveRenOcc
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivOld
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivLens
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeLegs
public import SymPlGH.Paper.Section14RecordMoveM2Assembly
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2NoLetters

/-!
# The occurrences of the old contents after the subdivision of the contraction (Lemma 14.8, Lemma 14.40)

After the subdivision `rs = m2Subdiv v d`, the content of a face without the dart `ra` expands to its old expansion,
renamed (`m2Subdiv_tagF_old`), and so does the content of the face of `ra` before its cups. So the occurrences of the
old nodes in them, their letters and the steps of their chains are the old ones (`m2Subdiv_occ_other`,
`m2Subdiv_step_other`, `m2Subdiv_occ_ren`, `m2Subdiv_step_ren`, `m2Subdiv_letterEq`), the new nodes do not occur in
them (`m2Subdiv_new_other`, `m2Subdiv_new_ren`), and the old nodes of the program are kept (`m2Subdiv_oldNode`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}
variable {v rs : Record} {d : ℕ} (hs : m2Subdiv v d = some rs)
include hs

theorem m2Subdiv_flatExt (hCat : Cat.FlatRename) (hB : Backward v.program) : Cat.FlatExt v.program rs.program :=
  (progExt_of_extends Cat hCat hB (m2Subdiv_extends hs)).flat

/-- **The old nodes of the program are kept.** -/
theorem m2Subdiv_oldNode {q : ℕ} (hq : q < v.program.length) :
    rs.program.getD q .empty = (v.m2Relab d).program.getD q .empty := by
  obtain ⟨more, hm⟩ := m2Subdiv_program_ext hs
  rw [hm]; exact List.getD_append _ _ _ _ hq

/-- **Every letter node of the subdivision is an old node.** -/
theorem m2Subdiv_oldLeaf {q : ℕ} (h : ∃ c o, rs.program.getD q .empty = .letter c o) : q < v.program.length := by
  rw [m2Subdiv_program hs] at h
  exact m2Nf_letter_old v d h

section Old

variable (hCat : Cat.FlatRename) (hB : Backward v.program) {q : ℕ} (hq : q < v.program.length)
include hCat hB hq

theorem m2Subdiv_letterEq (B : OccBlock) (p : ℕ) :
    blockLetter (Cat.plusProgram rs.program) (Cat.flatAddr rs.program q) B p =
      blockLetter (Cat.plusProgram (v.m2Relab d).program) (Cat.flatAddr (v.m2Relab d).program q) B p :=
  blockLetter_extRen (m2Subdiv_flatExt hs hCat hB) hq B p

/-- **The occurrences of an old node in a renamed old content are the old ones.** -/
theorem m2Subdiv_occ_ren (c : CExpr P.R.signature) (B : OccBlock) :
    OccAt (Cat.plusProgram rs.program) (renameP (extRen Cat v rs) c) (Cat.flatAddr rs.program q) B ↔
      OccAt (Cat.plusProgram (v.m2Relab d).program) c (Cat.flatAddr (v.m2Relab d).program q) B :=
  occAt_extRen (m2Subdiv_flatExt hs hCat hB) hq c B

theorem m2Subdiv_step_ren (c : CExpr P.R.signature) (B B' : OccBlock) :
    ChainStep (Cat.plusProgram rs.program) (renameP (extRen Cat v rs) c) (Cat.flatAddr rs.program q) B B' ↔
      ChainStep (Cat.plusProgram (v.m2Relab d).program) c (Cat.flatAddr (v.m2Relab d).program q) B B' :=
  chainStep_extRen (m2Subdiv_flatExt hs hCat hB) hq c B B'

variable (hK : K.DetachedLocal) (hI : RunInvCore K v) (hcov : Record.Covered Cat K v) {g : ℕ}
  (hg : g < v.faces.length) (hra : v.m2Ra d ∉ (v.faces[g]).1)
include hK hI hcov hg hra

/-- **The occurrences of an old node in a face away from `ra` are the old ones.** -/
theorem m2Subdiv_occ_other (B : OccBlock) :
    OccAt (Cat.plusProgram rs.program) (Record.tagF Cat K rs g) (Cat.flatAddr rs.program q) B ↔
      OccAt (Cat.plusProgram (v.m2Relab d).program) (Record.tagF Cat K (v.m2Relab d) g)
        (Cat.flatAddr (v.m2Relab d).program q) B := by
  rw [m2Subdiv_tagF_old hs hCat hK hI hcov hg hra]; exact m2Subdiv_occ_ren hs hCat hB hq _ B

theorem m2Subdiv_step_other (B B' : OccBlock) :
    ChainStep (Cat.plusProgram rs.program) (Record.tagF Cat K rs g) (Cat.flatAddr rs.program q) B B' ↔
      ChainStep (Cat.plusProgram (v.m2Relab d).program) (Record.tagF Cat K (v.m2Relab d) g)
        (Cat.flatAddr (v.m2Relab d).program q) B B' := by
  rw [m2Subdiv_tagF_old hs hCat hK hI hcov hg hra]; exact m2Subdiv_step_ren hs hCat hB hq _ B B'

end Old

section New

variable (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hB : Backward v.program) {q : ℕ}
  (hnew : v.program.length ≤ q) (hq : q < rs.program.length)
include hCat hNew hB hnew hq

/-- **A new node does not occur in a renamed old content.** -/
theorem m2Subdiv_new_ren (c : CExpr P.R.signature) (B : OccBlock) :
    ¬ OccAt (Cat.plusProgram rs.program) (renameP (extRen Cat v rs) c) (Cat.flatAddr rs.program q) B :=
  occAt_extRen_new (m2Subdiv_flatExt hs hCat hB) hNew hB (m2Subdiv_program_ext hs) hnew hq c B

/-- **A new node does not occur in a face away from `ra`.** -/
theorem m2Subdiv_new_other (hK : K.DetachedLocal) (hI : RunInvCore K v) (hcov : Record.Covered Cat K v) {g : ℕ}
    (hg : g < v.faces.length) (hra : v.m2Ra d ∉ (v.faces[g]).1) (B : OccBlock) :
    ¬ OccAt (Cat.plusProgram rs.program) (Record.tagF Cat K rs g) (Cat.flatAddr rs.program q) B := by
  rw [m2Subdiv_tagF_old hs hCat hK hI hcov hg hra]; exact m2Subdiv_new_ren hs hCat hNew hB hnew hq _ B

end New

end SymPlGH.Paper.Section14Record
