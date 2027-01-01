module

public import SymPlGH.Problem.Marked.MarkedBoundaryCurrent
public import SymPlGH.Problem.Marked.MarkedBoundarySeamContinuation

/-!
# Currents on the retained intervals of a marked seam

The left interval stays in its original order and the right
interval follows the reflected order. Both keep their old
compensated currents at the new numbered port positions.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

open PlanarHom.MultiGraph
open scoped Classical

variable {l r a b c : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {u : Fin (a+b) → Bool} {v : Fin (c+b) → Bool}
  (G : ResidueBoundaryGadget R u) (H : ResidueBoundaryGadget R v)

set_option backward.isDefEq.respectTransparency false in
/-- When the left piece keeps an interval, both its literal mark
rows and its incidence degree survive at the original positions of
the joined boundary. -/
theorem joinMarkedSeam_keptLeft
    (matched : ∀ j : Fin b, u (Fin.natAdd a j) = v (Fin.natAdd c j))
    (law : G.MarkedSeamLaw H) (i : Fin a) :
    let J := G.joinMarkedSeam H matched law
    let p : J.SeamPieceVertex := .inl i
    let q : G.SeamPieceVertex := .inl i
    J.seamPiece.degree p = G.seamPiece.degree q ∧
      J.seamPieceLeftRows p = G.seamPieceLeftRows q ∧
      J.seamPieceRightRows p = G.seamPieceRightRows q := by
  dsimp only
  let J := G.joinMarkedSeam H matched law
  let O := G.markedSeamOccurrence H matched
  let old : G.SeamPieceVertex := .inl i
  let kept : G.MarkedSeamVertex H := .inl (Fin.castAdd c i)
  have port : J.ports (Fin.castAdd c i) = O.vertexNumber kept := rfl
  have tag : shoreSide (O.vertexNumber kept) = G.seamPieceSide old := by
    have read := O.vertexNumber_side kept
    simpa only [O,markedSeamOccurrence,kept,markedSeamSide,boundarySeamSort,Fin.addCases_left,old] using read
  have degree : (G.markedSeamGraph H).degree kept = G.seamPiece.degree old := by
    simpa only [markedSeamGraph,kept,old,seamLeft,Nat.add_zero] using
      boundarySeam_degree_left G.seamPiece H.seamPiece old
  obtain ⟨left,right⟩ := Prod.mk.inj (G.markedSeamRows_kept_left H i)
  change J.seamPiece.degree _ = _ ∧ J.seamPieceLeftRows _ = _ ∧ J.seamPieceRightRows _ = _
  refine ⟨?_,?_,?_⟩
  · rw [J.seamPiece_degree,J.seamPieceNumber_kept,port]
    exact (O.vertexDegree_numbered kept).trans degree
  · rw [seamPieceLeftRows,J.seamPieceNumber_kept,port]
    rcases read : O.vertexNumber kept with x | y
    · change G.markedSeamLeftRows H (O.vertexNumber.symm (.inl x)) = _
      rw [← read,Equiv.symm_apply_apply]
      exact left
    · change [] = _
      rw [read] at tag
      rcases old_read : G.seamPieceNumber old with x | y
      · simp [seamPieceSide,old_read,shoreSide] at tag
      · change [] = Sum.elim G.input.leftMarks (fun _ => []) (G.seamPieceNumber old)
        rw [old_read]
        rfl
  · rw [seamPieceRightRows,J.seamPieceNumber_kept,port]
    rcases read : O.vertexNumber kept with x | y
    · change [] = _
      rw [read] at tag
      rcases old_read : G.seamPieceNumber old with x | y
      · change [] = Sum.elim (fun _ => []) G.input.rightMarks (G.seamPieceNumber old)
        rw [old_read]
        rfl
      · simp [seamPieceSide,old_read,shoreSide] at tag
    · change G.markedSeamRightRows H (O.vertexNumber.symm (.inr y)) = _
      rw [← read,Equiv.symm_apply_apply]
      exact right


variable (matched : ∀ j : Fin b, u (Fin.natAdd a j) = v (Fin.natAdd c j))
  (law : G.MarkedSeamLaw H)

/-- The complete exterior current word is computed from the two
original pieces in their inherited order. -/
theorem joinMarkedSeam_portCurrent :
    (G.joinMarkedSeam H matched law).portCurrent = boundarySeamWord G.portCurrent H.portCurrent := by
  let J := G.joinMarkedSeam H matched law
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · obtain ⟨degree,left,right⟩ := G.joinMarkedSeam_keptLeft H matched law j
    have read := J.seamPieceCurrent_eq (.inl j)
    have source := G.seamPieceCurrent_eq (.inl j)
    rw [degree,left,right,source,J.seamPieceNumber_kept,G.seamPieceNumber_kept] at read
    simpa only [portCurrent,boundarySeamWord,Fin.append_left] using read.symm
  · obtain ⟨degree,left,right⟩ := G.joinMarkedSeam_keptRight H matched law j
    have read := J.seamPieceCurrent_eq (a := a) (b := c) (.inr (.inl j))
    have source := H.seamPieceCurrent_eq (.inl j.rev)
    rw [degree,left,right,source,J.seamPieceNumber_shared,H.seamPieceNumber_kept] at read
    simpa only [portCurrent,boundarySeamWord,Fin.append_right] using read.symm

end SymPlGH.TwoSorted.ResidueBoundaryGadget
