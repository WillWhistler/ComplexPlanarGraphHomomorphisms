module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveCovered
public import SymPlGH.Paper.Section14RecordMoveWBClearPassInvExprs

/-!
# The stages of the unshaded bigon keep the record covered (Theorem 14.10)

A stage that only appends nodes to the program and to the expressions keeps the old nodes covered
(`PlusCatalogue.nodeCovered_ext`). A new node that is a cup, an identity, a placed cup, a closing or a node without
reference to the catalogue is covered as soon as it refers to the program (`nodeCovered_of_plain`), so such a stage
keeps the record covered (`covered_of_extends`). The pass of a deleted corner across a stretch appends two chains of
placed cups (`passRec_covered`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **A node without reference to the catalogue or the kit**: no box of a fixed tensor, no transport, no map of a
rotation, no detached tree. -/
def ENode.Plain : ENode → Prop
  | .fixed _ _ _ => False
  | .fixedMap _ _ _ => False
  | .transport _ _ _ => False
  | .detached _ _ => False
  | .rotMap _ _ _ _ => False
  | _ => True

/-- **A plain node referring to the program is covered.** -/
theorem nodeCovered_of_plain {ws : WordProgram} {e : ENode} (hp : e.Plain) (hb : e.NodesBelow ws.length) :
    Cat.NodeCovered ws K e := by
  cases e <;> first | exact hp.elim | exact hb

/-- **A stage that appends nodes keeps the record covered** when its new nodes are covered. -/
theorem covered_of_extends (hCat : Cat.FlatRename) (hK : K.DetachedLocal) {r r' : Record}
    (hB : Backward r.program) (hbelow : ∀ e ∈ r.exprs, e.NodesBelow r.program.length)
    (hcov : Record.Covered Cat K r) (h : r.Extends r')
    (hnew : ∀ e ∈ r'.exprs, e ∉ r.exprs → Cat.NodeCovered r'.program K e) : Record.Covered Cat K r' := by
  have hP := progExt_of_extends Cat hCat hB h
  intro e he
  by_cases ho : e ∈ r.exprs
  · exact PlusCatalogue.nodeCovered_ext Cat hP K hK e (hbelow e ho) (hcov e ho)
  · exact hnew e he ho

/-- **A stage that appends plain nodes keeps the record covered**, its expressions referring to its program. -/
theorem covered_of_extends_plain (hCat : Cat.FlatRename) (hK : K.DetachedLocal) {r r' : Record}
    (hB : Backward r.program) (hbelow : ∀ e ∈ r.exprs, e.NodesBelow r.program.length)
    (hcov : Record.Covered Cat K r) (h : r.Extends r')
    (hbelow' : ∀ e ∈ r'.exprs, e.NodesBelow r'.program.length) (hplain : ∀ e ∈ r'.exprs, e ∉ r.exprs → e.Plain) :
    Record.Covered Cat K r' :=
  covered_of_extends hCat hK hB hbelow hcov h fun e he ho => nodeCovered_of_plain (hplain e he ho) (hbelow' e he)

/-! ## The pass of a deleted corner -/

section Pass

variable {letters : List ℕ} {r : Record} {k : ℕ}

/-- **The pass of a deleted corner across a stretch keeps the record covered**: it appends placed cups on the nodes
of the pieces. -/
theorem passRec_covered (hCat : Cat.FlatRename) (hK : K.DetachedLocal) (hS : StageInv K letters r)
    (hs : PassSpot r k) (hcov : Record.Covered Cat K r) : Record.Covered Cat K (r.passRec k) := by
  refine covered_of_extends_plain hCat hK hS.backward hS.exprsBelow hcov (passRec_extends hS hs)
    (passRec_exprsBelow hS hs) fun e he ho => ?_
  rw [passRec_exprs hs.fz_ne, List.mem_append, List.mem_append] at he
  rcases he with (he | he) | he
  · exact absurd he ho
  · obtain ⟨p, b, j, rfl⟩ := mem_cupChain _ _ _ _ _ _ he; trivial
  · obtain ⟨p, b, j, rfl⟩ := mem_cupChain _ _ _ _ _ _ he; trivial

end Pass

end SymPlGH.Paper.Section14Record
