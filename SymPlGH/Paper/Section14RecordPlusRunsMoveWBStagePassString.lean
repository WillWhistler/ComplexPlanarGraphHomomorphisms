module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStagePassTop
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivYOccs
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2PieceOccs
public import SymPlGH.Paper.Section14RecordPlusRunsMoveRotChain
public import SymPlGH.Paper.Section14RecordPlusRunsMoveCloseDiagram

/-!
# The string of the moved stretch in the grown record (Theorem 14.10, `Clearing`; Lemma 14.40)

At a pass by a new crossing the program of the pass is the program before it with the string `Y` of the pieces of the
moved stretch written after it (`writePieces`). In the program of the expansion an occurrence of a node in the port of
a piece is an occurrence in `Y` at the place of the piece (`passY_catL`), an occurrence of an old node in `Y` is one in
the port of a piece (`passY_catR`), a new node occurs at most once in `Y` (`passY_new`), and `Y` has as many letters of
the datum as the ports of the pieces (`passY_len`) and as the moved items (`passY_moved`). The key of the new crossing is
above every key of the trees and the items (`passKey_fresh_facts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {letters : List ℕ} {r : Record} {k : ℕ}

section Fresh

variable (hS : StageInv K letters r) (hs : PassSpot r k) (hf : r.passFresh k = true)
include hS hs hf

theorem passFound_none_of_fresh : r.passFound k = none := by
  obtain ⟨-, -, -, -, -, -, -, hfr, -, -⟩ := passWs_facts hS hs
  rw [hfr] at hf
  exact Option.isNone_iff_eq_none.mp hf

/-- **At a pass by a new crossing the program is the program with the string of the pieces, and the node of the
crossing is the node of that string.** -/
theorem passWs_fresh : r.passWs k = (r.passWy k).1 ∧ r.passNode k = (r.passWy k).2 := by
  have h := passFound_none_of_fresh hS hs hf
  unfold Record.passWs Record.passNode Record.passPc
  rw [h]
  exact ⟨rfl, rfl⟩

theorem passGrown_program_fresh : (r.passGrown k).program = (writePieces r.program (intervalPieces (r.passFz k))).1 := by
  rw [passGrown_program, passRec_program hs.fz_ne, (passWs_fresh hS hs hf).1]; rfl

theorem passNode_fresh : r.passNode k = (writePieces r.program (intervalPieces (r.passFz k))).2 :=
  (passWs_fresh hS hs hf).2

/-- The invariant of the writing of the pieces, in the grown record. -/
theorem passFoldInv (hF : Cat.FlatCat) : ∃ C, FoldInv Cat (r.passGrown k).program r.program.length
    (writePieces r.program (intervalPieces (r.passFz k))) (r.passPn k) C := by
  have hB : Backward (r.passGrown k).program := by
    rw [passGrown_program, passRec_program hs.fz_ne]; exact (passWs_facts hS hs).2.1
  exact writePieces_foldInv hF hB hs.pieces_ne hS.backward (passPieces_below hS)
    ⟨[], by rw [passGrown_program_fresh hS hs hf, List.append_nil]⟩

/-- **An occurrence in the port of a piece is an occurrence in `Y` at its place.** -/
theorem passY_catL (hF : Cat.FlatCat) {q : ℕ} (hq : q < (r.passGrown k).program.length) {L₀ R₀ : List (ℕ × Bool)}
    {w : ℕ × Bool} {kd' : ℕ × Bool}
    (hW : Cat.ports (r.passGrown k).program (fwdItems (r.passPn k)) = L₀ ++ w :: R₀)
    (hk : kd' ∈ portOccs (Cat.plusProgram (r.passGrown k).program) (Cat.flatAddr (r.passGrown k).program q) w) :
    (Cat.pLen (r.passGrown k).program L₀ + kd'.1, kd'.2) ∈ portOccs (Cat.plusProgram (r.passGrown k).program)
      (Cat.flatAddr (r.passGrown k).program q) (Cat.flatAddr (r.passGrown k).program (r.passNode k), false) := by
  obtain ⟨C, I⟩ := passFoldInv hS hs hf hF
  rw [ports_fwdItems_piecePorts] at hW
  rw [passNode_fresh hS hs hf]
  exact I.occ_Y hq hW hk

/-- **An occurrence of an old node in `Y` is one in the port of a piece.** -/
theorem passY_catR (hF : Cat.FlatCat) {q : ℕ} (hq : q < r.program.length) {kd : ℕ × Bool}
    (hk : kd ∈ portOccs (Cat.plusProgram (r.passGrown k).program) (Cat.flatAddr (r.passGrown k).program q)
      (Cat.flatAddr (r.passGrown k).program (r.passNode k), false)) :
    ∃ L₀ w R₀ kd', Cat.ports (r.passGrown k).program (fwdItems (r.passPn k)) = L₀ ++ w :: R₀ ∧
      kd' ∈ portOccs (Cat.plusProgram (r.passGrown k).program) (Cat.flatAddr (r.passGrown k).program q) w ∧
      kd = (Cat.pLen (r.passGrown k).program L₀ + kd'.1, kd'.2) := by
  obtain ⟨C, I⟩ := passFoldInv hS hs hf hF
  rw [ports_fwdItems_piecePorts]
  rw [passNode_fresh hS hs hf] at hk
  have hlen : r.program.length ≤ (r.passGrown k).program.length := by
    rw [passGrown_program, passRec_program hs.fz_ne]
    obtain ⟨⟨m, hm⟩, -⟩ := passWs_facts hS hs; rw [hm]; simp
  exact I.occ_pieces (by omega) hq hk

/-- **A new node occurs at most once in `Y`.** -/
theorem passY_new (hF : Cat.FlatCat) {q : ℕ} (hnew : r.program.length ≤ q) (hq : q < (r.passGrown k).program.length)
    {kd kd' : ℕ × Bool}
    (hk : kd ∈ portOccs (Cat.plusProgram (r.passGrown k).program) (Cat.flatAddr (r.passGrown k).program q)
      (Cat.flatAddr (r.passGrown k).program (r.passNode k), false))
    (hk' : kd' ∈ portOccs (Cat.plusProgram (r.passGrown k).program) (Cat.flatAddr (r.passGrown k).program q)
      (Cat.flatAddr (r.passGrown k).program (r.passNode k), false)) : kd = kd' := by
  obtain ⟨C, I⟩ := passFoldInv hS hs hf hF
  have hB : Backward (r.passGrown k).program := by
    rw [passGrown_program, passRec_program hs.fz_ne]; exact (passWs_facts hS hs).2.1
  rw [passNode_fresh hS hs hf] at hk hk'
  exact I.occ_new_unique hF hB (by rw [passGrown_program_fresh hS hs hf]) hq hnew hk hk'

/-- **`Y` has as many letters of the datum as the ports of the pieces.** -/
theorem passY_len (hF : Cat.FlatCat) :
    Record.itemLen Cat (r.passGrown k) (r.passNode k) =
      Cat.pLen (r.passGrown k).program (Cat.ports (r.passGrown k).program (fwdItems (r.passPn k))) := by
  obtain ⟨C, I⟩ := passFoldInv hS hs hf hF
  have hY : r.passNode k < (r.passGrown k).program.length := by
    rw [passGrown_program, passRec_program hs.fz_ne]; exact (passWs_facts hS hs).2.2.1
  rw [itemLen_eq_qLen hY, ports_fwdItems_piecePorts, ← I.plen, plen_eq, passNode_fresh hS hs hf]

/-- **`Y` reads the strings of the moved items.** -/
theorem passY_word : (r.passGrown k).program.word (r.passNode k) = (r.passMoved k).flatMap (r.passGrown k).itemWord := by
  obtain ⟨-, -, -, hYw, -⟩ := passWy_facts hS hs
  rw [passGrown_program_fresh hS hs hf, passNode_fresh hS hs hf]
  show (r.passWy k).1.word (r.passWy k).2 = _
  rw [hYw, ← flatten_map_pieceWord, ← passPieces_words hS hs, List.flatMap_def]
  congr 1
  refine List.map_congr_left fun it hit => ?_
  have hmem : it ∈ r.allItems := by
    obtain ⟨gW, hgW, pre, post, hea⟩ := hs.face_a
    have haW : r.passA k ∈ gW.1 := by rw [hea]; simp
    have hOa := passO_a hS hs hgW haW
    rw [passO_eq_fresh hS hs hf hgW haW] at hOa
    exact faceItems_mem_allItems hS hs hf hgW haW (by rw [hOa]; exact List.mem_append_left _ hit)
  rw [passGrown_itemWord hS hs hmem, passRec_itemWord_old hS hs hmem]

end Fresh

end SymPlGH.Paper.Section14Record
