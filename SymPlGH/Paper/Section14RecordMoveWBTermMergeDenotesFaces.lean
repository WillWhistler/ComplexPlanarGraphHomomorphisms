module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeDenotesBase
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeStepsContent
public import SymPlGH.Paper.Section14RecordMoveM2InvRunExprs

/-!
# The unshaded bigon on records: the faces the merge keeps (Theorem 14.10)

A record whose program extends the old one and whose old expression nodes keep their values reads every face of the
old record with the same legs, and every old content with the same map (`merge_kept_faces`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {K : RecordKit} {letters : List ℕ}

/-- **The faces that the merge keeps read as before.** -/
theorem merge_kept_faces {r r' : Record} {nm : Naming} (hS : StageInv K letters r) {more : WordProgram}
    (hprog : r'.program = r.program ++ more) (hval : ∀ j < r.exprs.length, nodeValue K r' j = nodeValue K r j) :
    ∀ F ∈ r.faces, (∀ its ∈ F.2.1, readingLegs r'.program nm its = readingLegs r.program nm its) ∧
      contentMap K r' F.2.2 = contentMap K r F.2.2 := by
  intro F hF
  refine ⟨fun its hits => ?_, ?_⟩
  · unfold readingLegs
    refine List.flatMap_congr fun it hit => ?_
    have hn : it.node < r.program.length := allItems_node_lt_mg hS it
      (List.mem_flatMap.mpr ⟨F, hF, List.mem_flatten.mpr ⟨its, hits, hit⟩⟩)
    simp only [RItem.legs, hprog, WordProgram.word_append _ _ hn]
  · funext l
    obtain ⟨its, hl₁⟩ := hS.contentItems F hF
    simp only [contentMap, hval _ (lt_of_exprLegs_some hl₁.1)]

end SymPlGH.Paper.Section14Record
