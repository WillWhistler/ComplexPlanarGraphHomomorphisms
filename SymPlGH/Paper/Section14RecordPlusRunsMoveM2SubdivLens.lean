module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivStub
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivContent
public import SymPlGH.Paper.Section14RecordPlusRunsMoveExtendStage
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivShape
public import SymPlGH.Paper.Section14RecordPlusCloseNodes
public import SymPlGH.Paper.Section14RecordPlusRunsChainOcc

/-!
# The letters of the node of the pieces after the subdivision (Lemma 14.8)

The subdivision extends the program of the record (`m2Subdiv_program_ext`), so the old nodes keep their numbers of
letters (`m2Subdiv_itemLen`); the node of the string of the pieces has as many letters as the moved items
(`m2Subdiv_itemLen_Y`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {P : PlusData} (Cat : PlusCatalogue P)

theorem length_flatW_crossWord (ws : WordProgram) (p : ℕ) (inv : Bool) :
    (Cat.flatW (crossWord ws p inv)).length = (Cat.flatW (ws.word p)).length := by
  unfold crossWord PlusCatalogue.flatW
  split_ifs
  · rw [PlusCatalogue.flatMap_wl_dualWord, length_dualWord]
  · rfl

theorem length_flatW_piecesWord (ws : WordProgram) (ps : List (ℕ × Bool)) :
    (Cat.flatW (piecesWord ws ps)).length = ((ps.map Prod.fst).map fun p => (Cat.flatW (ws.word p)).length).sum := by
  induction ps with
  | nil => simp [piecesWord, PlusCatalogue.flatW]
  | cons x ps ih =>
    have e : piecesWord ws (x :: ps) = pieceWord ws x ++ piecesWord ws ps := by simp [piecesWord]
    rw [e, PlusCatalogue.flatW_append, List.length_append, ih]
    simp only [pieceWord, length_flatW_crossWord, List.map_cons, List.sum_cons]

theorem length_slotG_flatMap (r : Record) (l : List RItem) :
    (l.flatMap (slotG Cat r)).length = ((l.map RItem.node).map fun p => Record.itemLen Cat r p).sum := by
  induction l with
  | nil => rfl
  | cons it l ih => simp [List.flatMap_cons, slotG, ih]

variable {v rs : Record} {d : ℕ} (hs : m2Subdiv v d = some rs)
include hs

theorem m2Subdiv_program_ext : ∃ more, rs.program = v.program ++ more := (m2Subdiv_extends hs).program

theorem m2Subdiv_itemLen {n : ℕ} (hn : n < v.program.length) : Record.itemLen Cat rs n = Record.itemLen Cat v n :=
  itemLen_extend Cat (m2Subdiv_program_ext hs) hn

/-- **The node of the string of the pieces has as many letters as the moved items.** -/
theorem m2Subdiv_itemLen_Y (hB : Backward v.program) (hps : intervalPieces (v.m2Fz d) ≠ [])
    (hlt : ∀ x ∈ intervalPieces (v.m2Fz d), x.1 < v.program.length) :
    Record.itemLen Cat rs (v.m2Wy d).2 = ((intervalItems (v.m2Fz d)).flatMap (slotG Cat v)).length := by
  unfold Record.itemLen
  rw [m2Subdiv_program hs, m2Nf_word_pieces' hB hps hlt, length_flatW_piecesWord, length_slotG_flatMap]
  have h : (intervalItems (v.m2Fz d)).map RItem.node = (intervalPieces (v.m2Fz d)).map Prod.fst := by
    simp only [intervalItems, intervalPieces, List.map_flatMap]
    exact List.flatMap_congr fun (f : Bool × RTree) _ => RTree.nodes_ritems_pieces f.2
  rw [h]
  rfl

end SymPlGH.Paper.Section14Record
