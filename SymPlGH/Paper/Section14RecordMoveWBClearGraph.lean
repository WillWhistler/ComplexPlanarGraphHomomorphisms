module

public import SymPlGH.Paper.Section14RecordMoveWBClearRec
public import SymPlGH.Paper.Section14RecordMoveWBClearPassInvParts
public import SymPlGH.Paper.Section14RecordMoveClearVertexCounts

/-!
# The clearing of a white bigon keeps the dart code (proof of Theorem 14.10, `Clearing`)

Every stage of the clearing of a white bigon on records (`Record.wbClearRec`) keeps the dart code: the clearings of the
two vertices, the passes (plain or wrapped), the change of listing and the crossing on the stem read by the passage.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

theorem Record.passRec_graph_eq (r : Record) (k : ℕ) : (r.passRec k).graph = r.graph := by
  by_cases h : r.passFz k = []
  · rw [passRec_of_eq r k h]
  · exact passRec_graph h

theorem Record.wrapFix_graph (s : Record) (fm : BVForm) (n p : ℕ) : (s.wrapFix ops fm n p).graph = s.graph := rfl

theorem Record.pushWords_graph (s : Record) (more : WordProgram) : (s.pushWords more).graph = s.graph := rfl

theorem Record.wrapPassRec_graph (r : Record) (k fi : ℕ) : (r.wrapPassRec k fi ops).graph = r.graph := by
  show ((r.relistPlain fi (r.wrapJ fi)).passRec k).graph = r.graph
  rw [Record.passRec_graph_eq]; rfl

theorem Record.passAuto_graph (r : Record) (k i : ℕ) : (r.passAuto ops k i).graph = r.graph := by
  unfold Record.passAuto
  split
  · exact Record.passRec_graph_eq r k
  · exact Record.wrapPassRec_graph ops r k _

theorem Record.relistKeep_graph (r : Record) (fi j : ℕ) : (r.relistKeep fi j).graph = r.graph := rfl

theorem Record.relistFix_graph (r : Record) (fi j : ℕ) : (r.relistFix ops fi j).graph = r.graph := rfl

theorem Record.relistAuto_graph (r : Record) (fi j : ℕ) : (r.relistAuto ops fi j).graph = r.graph := by
  unfold Record.relistAuto
  split
  · rfl
  · rfl

theorem Record.wbPassFirst_graph (r : Record) (k i : ℕ) : (Record.wbPassFirst ops r k i).graph = r.graph := by
  unfold Record.wbPassFirst
  split
  · rfl
  · exact Record.passAuto_graph ops r k i

theorem Record.wbPassLast_graph (r : Record) (k i : ℕ) : (Record.wbPassLast ops r k i).graph = r.graph := by
  unfold Record.wbPassLast
  split
  · split
    · rfl
    · exact Record.relistAuto_graph ops r _ _
  · exact Record.passAuto_graph ops r k i

theorem Record.flipCrossing_graph (r : Record) (κ p : ℕ) : (r.flipCrossing κ p).graph = r.graph := rfl

theorem Record.flipStem_graph (r : Record) (j : ℕ) : (r.flipStem j).graph = r.graph := by
  unfold Record.flipStem
  split
  · rfl
  · rfl

/-- **The clearing of a white bigon keeps the dart code.** -/
theorem Record.wbClearRec_graph (r : Record) (i : ℕ) : (Record.wbClearRec ops r i).graph = r.graph := by
  unfold Record.wbClearRec
  rw [Record.flipStem_graph, Record.wbPassLast_graph, Record.wbPassFirst_graph, Record.clearVertex_graph,
    Record.clearVertex_graph]

end SymPlGH.Paper.Section14Record
