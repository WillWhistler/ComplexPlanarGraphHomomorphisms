module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStagePassString
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2PieceItems
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2MovedItems
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivCovers
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivMoved

/-!
# The moved items of a pass and the ports of their pieces (Theorem 14.10, `Clearing`; Lemma 14.40)

The pieces of the moved stretch are the nodes of the moved items, each read as the side of its item reads it
(`passPieces_items`). In the grown record the port of the node of the piece `j`, read forwards, holds the occurrences
of the old nodes at the side port of the moved item `j`, with as many letters (`passPiece_port`); so an occurrence in
the ports of the pieces stands at the moved side of its item (`passCoverC`), and the moved items have the letters of
`Y` (`passMoved_slots`).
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

theorem passMoved_mem_allItems {it : RItem} (hit : it ∈ r.passMoved k) : it ∈ r.allItems := by
  obtain ⟨gW, hgW, pre, post, hea⟩ := hs.face_a
  have haW : r.passA k ∈ gW.1 := by rw [hea]; simp
  have hOa := passO_a hS hs hgW haW
  rw [passO_eq_fresh hS hs hf hgW haW] at hOa
  exact faceItems_mem_allItems hS hs hf hgW haW (by rw [hOa]; exact List.mem_append_left _ hit)

omit hf in
/-- **A moved item is a side of a crossing or a readout leaf of the record.** -/
theorem passMoved_data {it : RItem} (hit : it ∈ r.passMoved k) :
    (∀ b, it.side = some b → ∃ inv, (it.key, it.node) ∈ Record.crossingItems r ∧ (it.key, inv) ∈ Record.crossingInvs r) ∧
      (it.side = none → ∃ e, (it.key, it.node, e) ∈ Record.readoutItems r) := by
  unfold Record.passMoved intervalItems at hit
  obtain ⟨g, hg, hitg⟩ := List.mem_flatMap.mp hit
  have hgt : g.2 ∈ r.trees := stretchOf_trees _ g hg
  obtain ⟨h1, h2⟩ := RTree.ritems_data g.2 it hitg
  refine ⟨fun b hb => ?_, fun hn => ?_⟩
  · obtain ⟨inv, hinv⟩ := h1 b hb
    refine ⟨inv, List.mem_flatMap.mpr ⟨g.2, hgt, ?_⟩, List.mem_flatMap.mpr ⟨g.2, hgt, ?_⟩⟩
    · rw [RTree.crossingsKN_eq]; exact List.mem_map.mpr ⟨_, hinv, rfl⟩
    · rw [RTree.crossingsKI_eq]; exact List.mem_map.mpr ⟨_, hinv, rfl⟩
  · obtain ⟨e, he⟩ := h2 hn
    exact ⟨e, List.mem_flatMap.mpr ⟨g.2, hgt, he⟩⟩

omit hf in
/-- **The pieces of the moved stretch are the nodes of the moved items, read as their sides read them.** -/
theorem passPieces_items :
    intervalPieces (r.passFz k) = (r.passMoved k).map fun it => (it.node, Record.sideDual r it.key it.sideCode) := by
  have hnd := crossingInvs_keys_nodup (t := r) hS.keysNodup
  set inv : ℕ → Bool := fun κ => ((Record.crossingInvs r).lookup κ).getD false with hinv
  rw [intervalPieces_items inv (r.passFz k) (fun g hg kb hkb => by
    have hgt : g.2 ∈ r.trees := stretchOf_trees _ g hg
    have hm : kb ∈ Record.crossingInvs r := List.mem_flatMap.mpr ⟨g.2, hgt, hkb⟩
    show ((Record.crossingInvs r).lookup kb.1).getD false = kb.2
    rw [lookup_of_mem_nodup hnd hm]; rfl)]
  unfold Record.passMoved
  refine List.map_congr_left fun it hit => ?_
  congr 1
  unfold sideDualOf Record.sideDual RItem.sideCode
  rcases hside : it.side with _ | _ | _
  · simp [readSide]
  · obtain ⟨inv', -, hm⟩ := (passMoved_data hS hs hit).1 false hside
    simp [nearSide, hinv, lookup_of_mem_nodup hnd hm]
  · obtain ⟨inv', -, hm⟩ := (passMoved_data hS hs hit).1 true hside
    simp [farSide, hinv, lookup_of_mem_nodup hnd hm]

theorem passPn_length_moved : (r.passPn k).length = (r.passMoved k).length := by
  rw [Record.passPn, length_pieceNodes, passPieces_items hS hs, List.length_map]

/-- **The port of the piece `j` holds the occurrences of the old nodes at the side port of the moved item `j`.** -/
theorem passPiece_port (hF : Cat.FlatCat) {q : ℕ} (hq : q < r.program.length) :
    ∀ j (hj : j < (r.passMoved k).length),
      portOccs (Cat.plusProgram (r.passGrown k).program) (Cat.flatAddr (r.passGrown k).program q)
          (Cat.flatAddr (r.passGrown k).program ((r.passPn k)[j]'(by rw [passPn_length_moved hS hs hf]; exact hj)),
            false) =
        portOccs (Cat.plusProgram (r.passGrown k).program) (Cat.flatAddr (r.passGrown k).program q)
          (Cat.flatAddr (r.passGrown k).program ((r.passMoved k)[j]).node,
            Record.sideDual (r.passGrown k) ((r.passMoved k)[j]).key ((r.passMoved k)[j]).sideCode) ∧
      Cat.plen (r.passGrown k).program
          (Cat.flatAddr (r.passGrown k).program ((r.passPn k)[j]'(by rw [passPn_length_moved hS hs hf]; exact hj)),
            false) = Record.itemLen Cat (r.passGrown k) ((r.passMoved k)[j]).node := by
  intro j hj
  have hB : Backward (r.passGrown k).program := by
    rw [passGrown_program, passRec_program hs.fz_ne]; exact (passWs_facts hS hs).2.1
  have hlenP := passPn_length_moved hS hs hf
  have hjp : j < (intervalPieces (r.passFz k)).length := by rw [passPieces_items hS hs, List.length_map]; exact hj
  have hy : ((r.passPn k)[j]'(by omega), (intervalPieces (r.passFz k))[j]) ∈
      (pieceNodes r.program (intervalPieces (r.passFz k))).zip (intervalPieces (r.passFz k)) := by
    rw [List.mem_iff_getElem]
    exact ⟨j, by simp [length_pieceNodes]; exact hjp, by simp [Record.passPn]⟩
  obtain ⟨h1, h2⟩ := piecePort_old hF hB ⟨[], by rw [passGrown_program_fresh hS hs hf, List.append_nil]⟩
    (passPieces_below hS) hS.backward hy hq
  have hpj : (intervalPieces (r.passFz k))[j] =
      (((r.passMoved k)[j]).node, Record.sideDual r ((r.passMoved k)[j]).key ((r.passMoved k)[j]).sideCode) := by
    simp only [passPieces_items hS hs, List.getElem_map]
  rw [hpj] at h1 h2
  refine ⟨h1, ?_⟩
  rw [h2, plen_eq, itemLen_eq_qLen]
  have hmem := passMoved_mem_allItems hS hs hf (List.getElem_mem hj)
  have hl := node_lt_of_allItems hS hmem
  rw [passGrown_program, passRec_program hs.fz_ne]
  obtain ⟨⟨m, hm⟩, -⟩ := passWs_facts hS hs
  rw [hm]; simp; omega

/-- **The moved items have the letters of `Y`.** -/
theorem passMoved_slots :
    (Record.itemSlots Cat (r.passGrown k) (r.passMoved k)).length = Record.itemLen Cat (r.passGrown k) (r.passNode k) := by
  unfold Record.itemLen
  rw [passY_word hS hs hf, length_flatW_flatMap_itemWord]
  rfl

end Fresh

end SymPlGH.Paper.Section14Record
