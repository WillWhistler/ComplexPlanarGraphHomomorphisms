module

public import SymPlGH.Problem.Fielded.FieldedOccurrenceChart
public import SymPlGH.Problem.BoundarySeamAddressedMarks
public import SymPlGH.Problem.Marked.MarkedBoundarySeamAssembly

/-!
# Exact marked incidence of an addressed join

The joined gadget numbers the original edge occurrences and
concatenates the original mark words at each retained origin.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

open PlanarHom.MultiGraph
open scoped Classical

variable {l r a b c : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {u : Fin (a+b) → Bool} {v : Fin (c+b) → Bool}
    (G : ResidueBoundaryGadget R u) (H : ResidueBoundaryGadget R v)
    (matched : ∀ j : Fin b, u (Fin.natAdd a j) = v (Fin.natAdd c j))

abbrev MarkedJoinOccurrenceChart.O := G.markedSeamOccurrence H matched
open MarkedJoinOccurrenceChart

private theorem leftOrigin_tag {p : G.MarkedSeamVertex H} {x : G.SeamPieceVertex}
    (origin : seamLeftOrigin p = some x) :
    G.seamPieceSide x = G.markedSeamSide H p := by
  rw [← (seamLeftOrigin_eq_some p x).mp origin]
  exact (boundarySeamSort_left G.seamPieceSide H.seamPieceSide x).symm

include matched in
private theorem rightOrigin_tag {p : G.MarkedSeamVertex H} {x : H.SeamPieceVertex}
    (origin : seamRightOrigin p = some x) :
    H.seamPieceSide x = G.markedSeamSide H p := by
  rw [← (seamRightOrigin_eq_some p x).mp origin]
  exact (boundarySeamSort_right G.seamPieceSide H.seamPieceSide (G.markedSeam_match H matched) x).symm

private theorem emptyLeft {n : ℕ} {word : Fin n → Bool}
    (K : ResidueBoundaryGadget R word) (x : K.OldVertex) (tag : shoreSide x = true) :
    leftFieldWord K.input x = [] := by
  cases x with
  | inl _ => cases tag
  | inr _ => rfl

private theorem emptyRight {n : ℕ} {word : Fin n → Bool}
    (K : ResidueBoundaryGadget R word) (x : K.OldVertex) (tag : shoreSide x = false) :
    rightFieldWord K.input x = [] := by
  cases x with
  | inl _ => rfl
  | inr _ => cases tag

include matched in
theorem leftRows_otherShore (p : G.MarkedSeamVertex H) (tag : G.markedSeamSide H p = true) :
    G.markedSeamLeftRows H p = [] := by
  rw [G.markedSeamLeftRows_origins]
  have left : (seamLeftOrigin p).elim [] G.seamPieceLeftRows = [] := by
    rcases read : seamLeftOrigin p with _ | x
    · rfl
    · exact emptyLeft G (G.seamPieceNumber x) ((leftOrigin_tag G H read).trans tag)
  have right : (seamRightOrigin p).elim [] H.seamPieceLeftRows = [] := by
    rcases read : seamRightOrigin p with _ | x
    · rfl
    · exact emptyLeft H (H.seamPieceNumber x) ((rightOrigin_tag G H matched read).trans tag)
  rw [left,right]
  rfl

include matched in
theorem rightRows_otherShore (p : G.MarkedSeamVertex H) (tag : G.markedSeamSide H p = false) :
    G.markedSeamRightRows H p = [] := by
  rw [G.markedSeamRightRows_origins]
  have left : (seamLeftOrigin p).elim [] G.seamPieceRightRows = [] := by
    rcases read : seamLeftOrigin p with _ | x
    · rfl
    · exact emptyRight G (G.seamPieceNumber x) ((leftOrigin_tag G H read).trans tag)
  have right : (seamRightOrigin p).elim [] H.seamPieceRightRows = [] := by
    rcases read : seamRightOrigin p with _ | x
    · rfl
    · exact emptyRight H (H.seamPieceNumber x) ((rightOrigin_tag G H matched read).trans tag)
  rw [left,right]
  rfl

variable (law : G.MarkedSeamLaw H)
abbrev MarkedJoinOccurrenceChart.J := G.joinMarkedSeam H matched law

/-- Recall the unnumbered graph of the very same physical join. -/
def markedJoinChart :
    FieldedOccurrenceChart (J G H matched law).input (G.markedSeamGraph H) (G.markedSeamSide H)
      (G.markedSeamLeftRows H) (G.markedSeamRightRows H) where
  incidence := (O G H matched).numbering.symm
  tag x := by
    let number := (O G H matched).vertexNumber
    exact ((O G H matched).vertexNumber_side (number.symm x)).symm.trans
      (congrArg shoreSide (number.apply_symm_apply x))
  leftWord x := by
    rcases x with i | i
    · rfl
    · change [] = G.markedSeamLeftRows H ((O G H matched).vertexNumber.symm (.inr i))
      have tag := (O G H matched).vertexNumber_side ((O G H matched).vertexNumber.symm (.inr i))
      rw [Equiv.apply_symm_apply] at tag
      exact (leftRows_otherShore G H matched _ tag.symm).symm
  rightWord x := by
    rcases x with i | i
    · change [] = G.markedSeamRightRows H ((O G H matched).vertexNumber.symm (.inl i))
      have tag := (O G H matched).vertexNumber_side ((O G H matched).vertexNumber.symm (.inl i))
      rw [Equiv.apply_symm_apply] at tag
      exact (rightRows_otherShore G H matched _ tag.symm).symm
    · rfl

/-- The marked join chart sends the `i`-th joined port to the exterior vertex `i`. -/
theorem markedJoinChart_port (i : Fin (a+c)) :
    (markedJoinChart G H matched law).incidence.vertex ((J G H matched law).ports i) = .inl i :=
  (O G H matched).vertexNumber.symm_apply_apply (.inl i)

end SymPlGH.TwoSorted.ResidueBoundaryGadget
