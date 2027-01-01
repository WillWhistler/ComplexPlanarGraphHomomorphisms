module

public import SymPlGH.Problem.Marked.MarkedBoundarySeamGraph

/-!
# Actual marked seam assembly

Only the joined ports become new private sites. Their concatenated
mark words must pay the summed degree modulo the original order.
Every other private vertex keeps the law it already had.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

open PlanarHom PlanarHom.MultiGraph
open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree)
open scoped Classical

variable {l r a b c : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {u : Fin (a+b) → Bool} {v : Fin (c+b) → Bool}
  (G : ResidueBoundaryGadget R u) (H : ResidueBoundaryGadget R v)

/-- The exact local residue test at each newly private seam site.
The test uses the old graph degrees and the two old mark rows. -/
def MarkedSeamLaw : Prop :=
  ∀ j : Fin b,
    let leftPort : G.SeamPieceVertex := .inr (.inl j)
    let rightPort : H.SeamPieceVertex := .inr (.inl j)
    let degree := G.seamPiece.degree leftPort + H.seamPiece.degree rightPort
    (G.seamPieceSide leftPort = false →
      (((G.seamPieceLeftRows leftPort ++ H.seamPieceLeftRows rightPort).map R.left_grade).sum) %
        R.leftOrder = degree % R.leftOrder) ∧
    (G.seamPieceSide leftPort = true →
      (((G.seamPieceRightRows leftPort ++ H.seamPieceRightRows rightPort).map R.right_grade).sum) %
        R.rightOrder = degree % R.rightOrder)

private theorem pieceLeftRows_legal (p : G.PrivateVertex)
    (left : G.seamPieceSide (.inr (.inr p)) = false) :
    ((G.seamPieceLeftRows (.inr (.inr p))).map R.left_grade).sum % R.leftOrder =
      G.seamPiece.degree (.inr (.inr p)) % R.leftOrder := by
  rw [G.seamPiece_degree,G.seamPieceNumber_private]
  rcases read : p.val with x | y
  · have off := p.property
    rw [read] at off
    simpa only [seamPieceLeftRows,G.seamPieceNumber_private,read,Sum.elim_inl,boundaryVertexDegree]
      using G.legal.1 x off
  · simp [seamPieceSide,read,shoreSide] at left

private theorem pieceRightRows_legal (p : G.PrivateVertex)
    (right : G.seamPieceSide (.inr (.inr p)) = true) :
    ((G.seamPieceRightRows (.inr (.inr p))).map R.right_grade).sum % R.rightOrder =
      G.seamPiece.degree (.inr (.inr p)) % R.rightOrder := by
  rw [G.seamPiece_degree,G.seamPieceNumber_private]
  rcases read : p.val with x | y
  · simp [seamPieceSide,read,shoreSide] at right
  · have off := p.property
    rw [read] at off
    simpa only [seamPieceRightRows,G.seamPieceNumber_private,read,Sum.elim_inr,boundaryVertexDegree]
      using G.legal.2 y off

/-- Incidence counting gives the required left residue law at every
private site of the joined ordered occurrence graph. -/
theorem markedSeamLeftRows_legal (law : G.MarkedSeamLaw H) (p : G.MarkedSeamVertex H)
    (left : G.markedSeamSide H p = false) (off : p ∉ Set.range (G.markedSeamPorts H)) :
    ((G.markedSeamLeftRows H p).map R.left_grade).sum % R.leftOrder =
      (G.markedSeamGraph H).degree p % R.leftOrder := by
  rcases p with i | (j | (p | p))
  · exact (off ⟨i,rfl⟩).elim
  · have degree : (G.markedSeamGraph H).degree (.inr (.inl j)) =
        G.seamPiece.degree (.inr (.inl j)) + H.seamPiece.degree (.inr (.inl j)) :=
      boundarySeam_degree_left G.seamPiece H.seamPiece (.inr (.inl j))
    rw [degree,markedSeamLeftRows_shared]
    exact (law j).1 left
  · have degree : (G.markedSeamGraph H).degree (.inr (.inr (.inl p))) =
        G.seamPiece.degree (.inr (.inr p)) := by
      simpa only [Nat.add_zero,markedSeamGraph,seamLeft] using boundarySeam_degree_left G.seamPiece H.seamPiece (.inr (.inr p))
    rw [degree]
    exact G.pieceLeftRows_legal p left
  · have degree : (G.markedSeamGraph H).degree (.inr (.inr (.inr p))) =
        H.seamPiece.degree (.inr (.inr p)) := by
      simpa only [Nat.add_zero,markedSeamGraph,seamRight] using boundarySeam_degree_right G.seamPiece H.seamPiece (.inr (.inr p))
    rw [degree]
    exact H.pieceLeftRows_legal p left

/-- Incidence counting gives the required right residue law at every
private site of the joined ordered occurrence graph. -/
theorem markedSeamRightRows_legal (law : G.MarkedSeamLaw H) (p : G.MarkedSeamVertex H)
    (right : G.markedSeamSide H p = true) (off : p ∉ Set.range (G.markedSeamPorts H)) :
    ((G.markedSeamRightRows H p).map R.right_grade).sum % R.rightOrder =
      (G.markedSeamGraph H).degree p % R.rightOrder := by
  rcases p with i | (j | (p | p))
  · exact (off ⟨i,rfl⟩).elim
  · have degree : (G.markedSeamGraph H).degree (.inr (.inl j)) =
        G.seamPiece.degree (.inr (.inl j)) + H.seamPiece.degree (.inr (.inl j)) :=
      boundarySeam_degree_left G.seamPiece H.seamPiece (.inr (.inl j))
    rw [degree,markedSeamRightRows_shared]
    exact (law j).2 right
  · have degree : (G.markedSeamGraph H).degree (.inr (.inr (.inl p))) =
        G.seamPiece.degree (.inr (.inr p)) := by
      simpa only [Nat.add_zero,markedSeamGraph,seamLeft] using boundarySeam_degree_left G.seamPiece H.seamPiece (.inr (.inr p))
    rw [degree]
    exact G.pieceRightRows_legal p right
  · have degree : (G.markedSeamGraph H).degree (.inr (.inr (.inr p))) =
        H.seamPiece.degree (.inr (.inr p)) := by
      simpa only [Nat.add_zero,markedSeamGraph,seamRight] using boundarySeam_degree_right G.seamPiece H.seamPiece (.inr (.inr p))
    rw [degree]
    exact H.pieceRightRows_legal p right

set_option backward.isDefEq.respectTransparency false in
/-- Assemble and number an actual marked interval join in the
original residue language. The displayed word is its exterior
port order, with no additional physical ports. -/
def joinMarkedSeam
    (matched : ∀ j : Fin b, u (Fin.natAdd a j) = v (Fin.natAdd c j))
    (law : G.MarkedSeamLaw H) : ResidueBoundaryGadget R (boundarySeamWord u v) := by
  let O := G.markedSeamOccurrence H matched
  let ports := O.portNumber (G.markedSeamPorts H)
  let layout := G.markedSeamDrawing H
  let input : FieldedInput P := {
    graph := O.planeInput layout.drawing
    leftMarks := fun i => G.markedSeamLeftRows H (O.vertexNumber.symm (.inl i))
    rightMarks := fun i => G.markedSeamRightRows H (O.vertexNumber.symm (.inr i)) }
  refine ⟨input,ports,fun i =>
    (O.vertexNumber_side (G.markedSeamPorts H i)).trans (G.markedSeamPorts_typed H i),
    O.planeInput_ordered layout,?_⟩
  have private_old (p : G.MarkedSeamVertex H) (off : O.vertexNumber p ∉ Set.range ports) :
      p ∉ Set.range (G.markedSeamPorts H) := by
    rintro ⟨i,eq⟩
    exact off ⟨i,congrArg O.vertexNumber eq⟩
  constructor
  · intro i off
    let p := O.vertexNumber.symm (.inl i)
    have index : O.vertexNumber p = .inl i := O.vertexNumber.apply_symm_apply _
    have side := O.vertexNumber_side p
    rw [index] at side
    have degree := O.vertexDegree_numbered p
    rw [index] at degree
    change input.graph.val.leftDegree i = (G.markedSeamGraph H).degree p at degree
    change ((G.markedSeamLeftRows H p).map R.left_grade).sum % R.leftOrder =
      input.graph.val.leftDegree i % R.leftOrder
    rw [degree]
    exact G.markedSeamLeftRows_legal H law p side.symm
      (private_old p (by rw [index]; exact off))
  · intro i off
    let p := O.vertexNumber.symm (.inr i)
    have index : O.vertexNumber p = .inr i := O.vertexNumber.apply_symm_apply _
    have side := O.vertexNumber_side p
    rw [index] at side
    have degree := O.vertexDegree_numbered p
    rw [index] at degree
    change input.graph.val.rightDegree i = (G.markedSeamGraph H).degree p at degree
    change ((G.markedSeamRightRows H p).map R.right_grade).sum % R.rightOrder =
      input.graph.val.rightDegree i % R.rightOrder
    rw [degree]
    exact G.markedSeamRightRows_legal H law p side.symm
      (private_old p (by rw [index]; exact off))

end SymPlGH.TwoSorted.ResidueBoundaryGadget
