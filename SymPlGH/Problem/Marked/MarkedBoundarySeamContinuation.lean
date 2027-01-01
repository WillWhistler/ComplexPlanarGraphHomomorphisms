module

public import SymPlGH.Problem.Marked.MarkedBoundarySeamAssembly

/-!
# Preserved marks and incidences on a retained seam interval

An interval retained from one piece keeps its original mark words and
degree after numbering. It can be used in the next join with exactly
the residue condition on the original two source intervals.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

open PlanarHom.MultiGraph
open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree)
open scoped Classical

variable {l r a b c : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {u : Fin (a+b) → Bool} {v : Fin (c+b) → Bool}
  (G : ResidueBoundaryGadget R u) (H : ResidueBoundaryGadget R v)

set_option backward.isDefEq.respectTransparency false in
/-- When the right piece keeps an interval, both its literal mark
rows and its incidence degree survive at the reversed positions of
the joined boundary. -/
theorem joinMarkedSeam_keptRight
    (matched : ∀ j : Fin b, u (Fin.natAdd a j) = v (Fin.natAdd c j))
    (law : G.MarkedSeamLaw H) (i : Fin c) :
    let J := G.joinMarkedSeam H matched law
    let p : J.SeamPieceVertex := .inr (.inl i)
    let q : H.SeamPieceVertex := .inl i.rev
    J.seamPiece.degree p = H.seamPiece.degree q ∧
      J.seamPieceLeftRows p = H.seamPieceLeftRows q ∧
      J.seamPieceRightRows p = H.seamPieceRightRows q := by
  dsimp only
  let J := G.joinMarkedSeam H matched law
  let O := G.markedSeamOccurrence H matched
  let old : H.SeamPieceVertex := .inl i.rev
  let kept : G.MarkedSeamVertex H := .inl (Fin.natAdd a i)
  have port : J.ports (Fin.natAdd a i) = O.vertexNumber kept := rfl
  have tag : shoreSide (O.vertexNumber kept) = H.seamPieceSide old := by
    have read := O.vertexNumber_side kept
    simpa only [O,markedSeamOccurrence,kept,markedSeamSide,boundarySeamSort,Fin.addCases_right,old] using read
  have degree : (G.markedSeamGraph H).degree kept = H.seamPiece.degree old := by
    simpa only [markedSeamGraph,kept,old,seamRight,Fin.rev_rev,Nat.add_zero] using
      boundarySeam_degree_right G.seamPiece H.seamPiece old
  obtain ⟨left,right⟩ := Prod.mk.inj (G.markedSeamRows_kept_right H i)
  change J.seamPiece.degree _ = _ ∧ J.seamPieceLeftRows _ = _ ∧ J.seamPieceRightRows _ = _
  refine ⟨?_,?_,?_⟩
  · rw [J.seamPiece_degree,J.seamPieceNumber_shared,port]
    exact (O.vertexDegree_numbered kept).trans degree
  · rw [seamPieceLeftRows,J.seamPieceNumber_shared,port]
    rcases read : O.vertexNumber kept with x | y
    · change G.markedSeamLeftRows H (O.vertexNumber.symm (.inl x)) = _
      rw [← read,Equiv.symm_apply_apply]
      exact left
    · change [] = _
      rw [read] at tag
      rcases old_read : H.seamPieceNumber old with x | y
      · simp [seamPieceSide,old_read,shoreSide] at tag
      · change [] = Sum.elim H.input.leftMarks (fun _ => []) (H.seamPieceNumber old)
        rw [old_read]
        rfl
  · rw [seamPieceRightRows,J.seamPieceNumber_shared,port]
    rcases read : O.vertexNumber kept with x | y
    · change [] = _
      rw [read] at tag
      rcases old_read : H.seamPieceNumber old with x | y
      · change [] = Sum.elim (fun _ => []) H.input.rightMarks (H.seamPieceNumber old)
        rw [old_read]
        rfl
      · simp [seamPieceSide,old_read,shoreSide] at tag
    · change G.markedSeamRightRows H (O.vertexNumber.symm (.inr y)) = _
      rw [← read,Equiv.symm_apply_apply]
      exact right

end SymPlGH.TwoSorted.ResidueBoundaryGadget
