module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivCovers
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivYOccs
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivOcc
public import SymPlGH.Paper.Section14RecordMoveM2Counts

/-!
# The cover of the cup ports at the subdivision of the contraction (Lemma 14.8, Lemma 14.40)

At the subdivision `rs = m2Subdiv v d` with pieces, an occurrence of an old node in the ports of the pieces stands, as
a block, at the moved side of its item (`m2Subdiv_coverC`): the port of each piece holds the occurrences in the side
port of its moved item (`m2Subdiv_piecePorts`), and the moved items are items of the re-rooted trees
(`M2RelabFacts.moved_cross`, `M2RelabFacts.moved_read`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

theorem m2Pn_length (v : Record) (d : ℕ) :
    (v.m2Pn d).length = (intervalPieces (v.m2Fz d)).length := length_pieceNodes_counts _ _

variable {v rs : Record} {d : ℕ} (hs : m2Subdiv v d = some rs)
  (hF : Cat.FlatCat) (hCat : Cat.FlatRename) (hI : RunInvCore K v)
  (hB' : Backward rs.program) (hps : intervalPieces (v.m2Fz d) ≠ []) (F : M2RelabFacts v d)
  (hrel : (intervalItems (v.m2Fz d)).map (relabel v.keyBound ((v.m2Tx d).keys ++ (v.m2Tx' d).keys)) =
    intervalItems (v.m2Fz d))
include hs hF hCat hI hB' hps F hrel

theorem m2Subdiv_pn_items : (v.m2Pn d).length = (intervalItems (v.m2Fz d)).length := by
  rw [m2Pn_length, F.moved_pieces hrel, List.length_map]

/-- **The port of each piece against the side port of its moved item.** -/
theorem m2Subdiv_piecePorts {q : ℕ} (hq : q < v.program.length) :
    ∀ j (hj : j < (intervalItems (v.m2Fz d)).length),
      portOccs (Cat.plusProgram rs.program) (Cat.flatAddr rs.program q)
          (Cat.flatAddr rs.program ((v.m2Pn d)[j]'(by rw [m2Subdiv_pn_items hs hF hCat hI hB' hps F hrel]; exact hj)),
            false) =
        portOccs (Cat.plusProgram (v.m2Relab d).program) (Cat.flatAddr (v.m2Relab d).program q)
          (Cat.flatAddr (v.m2Relab d).program ((intervalItems (v.m2Fz d))[j]).node,
            Record.sideDual (v.m2Relab d) ((intervalItems (v.m2Fz d))[j]).key ((intervalItems (v.m2Fz d))[j]).sideCode) ∧
      Cat.plen rs.program (Cat.flatAddr rs.program ((v.m2Pn d)[j]'(by
          rw [m2Subdiv_pn_items hs hF hCat hI hB' hps F hrel]; exact hj)), false) =
        Record.itemLen Cat (v.m2Relab d) ((intervalItems (v.m2Fz d))[j]).node := by
  intro j hj
  set items := intervalItems (v.m2Fz d)
  have hlen := m2Subdiv_pn_items hs hF hCat hI hB' hps F hrel
  have hpsl : j < (intervalPieces (v.m2Fz d)).length := by rw [F.moved_pieces hrel, List.length_map]; exact hj
  have hjn : j < (v.m2Pn d).length := by omega
  -- the program of the subdivision extends the writing of the pieces
  have hwy : v.m2Wy d = writePieces v.program (intervalPieces (v.m2Fz d)) := by
    unfold Record.m2Wy m2Write; rw [if_neg hps]
  obtain ⟨m₂, h₂⟩ := RTree.norm_grow
    (m2Merge (intervalPieces (v.m2Fz d)) (2 * v.keyBound) (v.m2Wy d).2 (v.m2Tx d) (v.m2Tx' d))
    ((v.m2Wy d).1, 2 * v.keyBound + 1)
  have hext : ∃ more, rs.program = (writePieces v.program (intervalPieces (v.m2Fz d))).1 ++ more :=
    ⟨m₂, by rw [m2Subdiv_program hs, ← hwy]; unfold Record.m2Nf; exact h₂⟩
  have hy : ((v.m2Pn d)[j], (intervalPieces (v.m2Fz d))[j]) ∈ (v.m2Pn d).zip (intervalPieces (v.m2Fz d)) := by
    have := List.getElem_mem (l := (v.m2Pn d).zip (intervalPieces (v.m2Fz d))) (n := j) (by simp; omega)
    simpa using this
  obtain ⟨h1, h2⟩ := piecePort_old hF hB' hext (m2Pieces_below hI) hI.backward hy hq
  have hpj : (intervalPieces (v.m2Fz d))[j] = (items[j].node, sideDualOf (Record.cupInvAt (v.m2Relab d)) items[j]) := by
    simp only [F.moved_pieces hrel, List.getElem_map, items]
  rw [hpj] at h1 h2
  have hmem : items[j] ∈ items := List.getElem_mem hj
  have hsd : Record.sideDual (v.m2Relab d) items[j].key items[j].sideCode =
      sideDualOf (Record.cupInvAt (v.m2Relab d)) items[j] := by
    cases hside : items[j].side with
    | some b => exact (F.moved_cross hrel hmem hside).2
    | none => exact (F.moved_read hrel hmem hside).2
  have hnode : items[j].node < v.program.length := by
    have := m2Pieces_below (d := d) hI _ (List.getElem_mem hpsl)
    rw [hpj] at this; exact this
  have hE := m2Subdiv_flatExt hs hCat hI.backward
  have hR := extRen_prog hE
  refine ⟨?_, ?_⟩
  · rw [h1, hsd, ← extRen_flat hE hq, ← extRen_flat hE hnode]
    exact portOccs_progRename hR (Cat.flatAddr v.program q) (Cat.flatAddr v.program items[j].node,
      sideDualOf (Record.cupInvAt (v.m2Relab d)) items[j])
  · rw [h2, plen_eq]
    have hnl : items[j].node < rs.program.length := by
      obtain ⟨more, hm⟩ := m2Subdiv_program_ext hs; rw [hm]; simp; omega
    exact (itemLen_eq_qLen (Cat := Cat) hnl).symm.trans (m2Subdiv_itemLen Cat hs hnode)

/-- **An occurrence of an old node in the ports of the pieces stands at the moved side of its item.** -/
theorem m2Subdiv_coverC {q : ℕ} (hq : q < v.program.length) (T : List WPos) :
    Record.PortCoverB Cat K (v.m2Relab d) rs.program q (Cat.ports rs.program (fwdItems (v.m2Pn d)))
      ((intervalItems (v.m2Fz d)).flatMap (slotG Cat v)) T := by
  rw [ports_fwdItems_piecePorts]
  have hlen := m2Subdiv_pn_items hs hF hCat hI hB' hps F hrel
  have hqlen : Cat.qLen rs.program (Cat.flatAddr rs.program q) = Record.itemLen Cat (v.m2Relab d) q := by
    have hql : q < rs.program.length := by obtain ⟨more, hm⟩ := m2Subdiv_program_ext hs; rw [hm]; simp; omega
    exact (itemLen_eq_qLen (Cat := Cat) hql).symm.trans (m2Subdiv_itemLen Cat hs hq)
  exact portCoverB_pieces (r := v.m2Relab d) hlen (m2Subdiv_piecePorts hs hF hCat hI hB' hps F hrel hq) hq
    (fun it hit => ⟨fun b hb => (F.moved_cross hrel hit hb).1, fun hn => (F.moved_read hrel hit hn).1⟩) hqlen T

end SymPlGH.Paper.Section14Record
