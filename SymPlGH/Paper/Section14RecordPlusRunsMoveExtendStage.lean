module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveExtend
public import SymPlGH.Paper.Section14RecordMoveWBPieces

/-!
# The expansions of the old contents of an extended record, at the records of a stage

As `Section14RecordPlusRunsMoveExtend`, for a record that keeps the invariants of a stage of the unshaded bigon
(`StageInv`) instead of those of the run: the expansion with markers of an old node of the expressions in an
extended record is its old expansion with the ports renamed (`nodeTagged_extend_stage`), so its letters, joins,
targets, markers and the occurrences of the old nodes of the program in it are the old ones.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {letters : List ℕ} {r r' : Record}

/-- **The expansion with markers of an old node of an extended record is the old one, renamed.** -/
theorem nodeTagged_extend_stage (hCat : Cat.FlatRename) (hK : K.DetachedLocal) (hI : StageInv K letters r)
    (hcov : Record.Covered Cat K r) (h : r.Extends r') {c : ℕ} (hc : c < r.exprs.length) :
    Record.nodeTagged Cat K r' c = renameP (extRen Cat r r') (Record.nodeTagged Cat K r c) := by
  have hE := progExt_of_extends Cat hCat hI.backward h
  have hon := itemsOn_of_wellTyped hI.typed
  obtain ⟨new, hn⟩ := h.exprs
  have key := PlusCatalogue.plusFrom_ren hE (PlusCatalogue.legTag_legRen Cat hE.flat) K hK (r.exprLegs K)
    (r'.exprLegs K) r.exprs new
    (fun j hj => exprLegs_extend hK h hI.backward hI.exprsBelow hon j hj)
    (fun j _ x hx => hon j x hx) (fun i hi => hI.exprBackward i hi) hI.exprsBelow (fun e he => hcov e he) c hc
  unfold Record.nodeTagged
  rw [hn, key]
  cases (Cat.plusFrom r.program (Cat.legTag r.program) K (r.exprLegs K) 0 [] r.exprs).getD c none with
  | none =>
      simp only [Option.map_none, Option.getD_none, renameP, renamePort, extRen]
      rw [PlusCatalogue.plusRen_emptyAddr _ hE.flat]
  | some x => rfl

section Facts

variable (hCat : Cat.FlatRename) (hK : K.DetachedLocal) (hI : StageInv K letters r) (hcov : Record.Covered Cat K r)
  (h : r.Extends r')
include hCat hK hI hcov h

omit hK hcov in
theorem extRen_progRename_stage :
    ProgRename (Cat.plusProgram r.program) (Cat.plusProgram r'.program) (extRen Cat r r') :=
  PlusCatalogue.plusProgram_progRename _ (progExt_of_extends Cat hCat hI.backward h).flat

theorem runLetter_nodeTagged_extend_stage {c : ℕ} (hc : c < r.exprs.length) (x : ℕ × ℕ) :
    RunLetter (Cat.plusProgram r'.program) (Record.nodeTagged Cat K r' c) x ↔
      RunLetter (Cat.plusProgram r.program) (Record.nodeTagged Cat K r c) x := by
  rw [nodeTagged_extend_stage hCat hK hI hcov h hc]
  exact runLetter_progRename (extRen_progRename_stage hCat hI h) _ x

theorem runJoins_nodeTagged_extend_stage {c : ℕ} (hc : c < r.exprs.length) (o : ℕ) (x y : ℕ × ℕ) (φ : Bool) :
    RunJoins (Cat.plusProgram r'.program) (Record.nodeTagged Cat K r' c) o x y φ ↔
      RunJoins (Cat.plusProgram r.program) (Record.nodeTagged Cat K r c) o x y φ := by
  rw [nodeTagged_extend_stage hCat hK hI hcov h hc]
  exact runJoins_progRename (extRen_progRename_stage hCat hI h) _ o x y φ

theorem runTgt_nodeTagged_extend_stage {c : ℕ} (hc : c < r.exprs.length) (o : ℕ) :
    runTgt (Cat.plusProgram r'.program) (Record.nodeTagged Cat K r' c) o =
      runTgt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r c) o := by
  rw [nodeTagged_extend_stage hCat hK hI hcov h hc]
  exact runTgt_progRename (extRen_progRename_stage hCat hI h) _ o

theorem runSrc_nodeTagged_extend_stage {c : ℕ} (hc : c < r.exprs.length) (o : ℕ) :
    runSrc (Cat.plusProgram r'.program) (Record.nodeTagged Cat K r' c) o =
      runSrc (Cat.plusProgram r.program) (Record.nodeTagged Cat K r c) o := by
  rw [nodeTagged_extend_stage hCat hK hI hcov h hc]
  exact runSrc_progRename (extRen_progRename_stage hCat hI h) _ o

theorem markers_nodeTagged_extend_stage {c : ℕ} (hc : c < r.exprs.length) :
    markers (Record.nodeTagged Cat K r' c) =
      (markers (Record.nodeTagged Cat K r c)).map fun m => (m.1, m.2.1, renamePort (extRen Cat r r') m.2.2) := by
  rw [nodeTagged_extend_stage hCat hK hI hcov h hc]
  exact markers_progRename (extRen_progRename_stage hCat hI h) _

theorem leavesFrom_nodeTagged_extend_stage {c : ℕ} (hc : c < r.exprs.length) (o : ℕ) :
    leavesFrom (Record.nodeTagged Cat K r' c) o =
      (leavesFrom (Record.nodeTagged Cat K r c) o).map fun e => (e.1, renameP (extRen Cat r r') e.2) := by
  rw [nodeTagged_extend_stage hCat hK hI hcov h hc]
  exact leavesFrom_renameP _ _ o

theorem occLetter_nodeTagged_extend_stage {c : ℕ} (hc : c < r.exprs.length) {q : ℕ} (hq : q < r.program.length)
    (p : ℕ) (x : ℕ × ℕ) :
    OccLetter (Cat.plusProgram r'.program) (Record.nodeTagged Cat K r' c) (Cat.flatAddr r'.program q) p x ↔
      OccLetter (Cat.plusProgram r.program) (Record.nodeTagged Cat K r c) (Cat.flatAddr r.program q) p x := by
  rw [nodeTagged_extend_stage hCat hK hI hcov h hc,
    ← PlusCatalogue.plusRen_flatAddr _ (progExt_of_extends Cat hCat hI.backward h).flat q hq]
  exact occLetter_progRename (extRen_progRename_stage hCat hI h) _ _ p x

end Facts

/-! ## The items of an extended program -/

section Items

variable (Cat)

/-- **An old node of the program keeps its number of letters** over an extended program. -/
theorem itemLen_extend (h : ∃ more, r'.program = r.program ++ more) {q : ℕ} (hq : q < r.program.length) :
    Record.itemLen Cat r' q = Record.itemLen Cat r q := by
  obtain ⟨more, hm⟩ := h
  unfold Record.itemLen
  rw [hm, WordProgram.word_append _ _ hq]

/-- **The letters of the reading of a face** over an extended program, the items on old nodes. -/
theorem readingSlots_extend (h : ∃ more, r'.program = r.program ++ more) {f f' : ℕ}
    (hread : Record.faceReading (r'.faces.getD f' ([], [], 0)) = Record.faceReading (r.faces.getD f ([], [], 0)))
    (hon : ∀ it ∈ Record.faceReading (r.faces.getD f ([], [], 0)), it.node < r.program.length) :
    Record.readingSlots Cat r' f' = Record.readingSlots Cat r f := by
  unfold Record.readingSlots
  rw [hread]
  refine List.flatMap_congr fun it hit => ?_
  rw [itemLen_extend Cat h (hon it hit)]

end Items

end SymPlGH.Paper.Section14Record
