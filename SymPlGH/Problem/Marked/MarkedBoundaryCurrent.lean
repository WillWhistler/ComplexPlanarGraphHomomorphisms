module

public import SymPlGH.Problem.Marked.MarkedBoundarySeamAssembly
public import Mathlib.Data.ZMod.Basic

/-!
# Compensated currents on ordered marked ports

The incidence degree minus the total mark grade is read in the
appropriate shore modulus. A seam is legal when its two exposed
currents sum to zero on their common shore.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree)
open scoped Classical BigOperators

variable {l r : ℕ} {P : Presentation l r}

/-- A port current: residues on both shores. -/
abbrev ResiduePalette.PortCurrent (R : ResiduePalette P) := ZMod R.leftOrder × ZMod R.rightOrder

/-- The current of a vertex of a given degree and marks. -/
def ResiduePalette.currentAt (R : ResiduePalette P) (degree : ℕ)
    (left : List (Fin P.leftFields.length)) (right : List (Fin P.rightFields.length)) : R.PortCurrent :=
  ((degree : ZMod R.leftOrder) - (left.map R.left_grade).sum,
    (degree : ZMod R.rightOrder) - (right.map R.right_grade).sum)

/-- The current of a vertex of an input. -/
def ResiduePalette.vertexCurrent (R : ResiduePalette P) (input : FieldedInput P)
    (v : ShoreVertices input.graph.val) : R.PortCurrent :=
  R.currentAt (boundaryVertexDegree input.graph.val v)
    (Sum.elim input.leftMarks (fun _ => []) v)
    (Sum.elim (fun _ => []) input.rightMarks v)

/-- The current in the common shore vanishes when the two old
boundary sites are joined and made private. -/
def ResiduePalette.CurrentNeutral (R : ResiduePalette P) (side : Bool) (current : R.PortCurrent) : Prop :=
  if side then current.2 = 0 else current.1 = 0

namespace ResidueBoundaryGadget

variable {R : ResiduePalette P} {n : ℕ} {word : Fin n → Bool}
  (G : ResidueBoundaryGadget R word)

/-- The current at a port. -/
def portCurrent (i : Fin n) : R.PortCurrent :=
  R.vertexCurrent G.input (G.ports i)

variable {a b c : ℕ} {u : Fin (a+b) → Bool} {v : Fin (c+b) → Bool}
  (L : ResidueBoundaryGadget R u) (H : ResidueBoundaryGadget R v)

/-- The current of a seam piece vertex, computed from its degree and rows, is the vertex current of
    its number in the input. -/
theorem seamPieceCurrent_eq (p : L.SeamPieceVertex) :
    R.currentAt (L.seamPiece.degree p) (L.seamPieceLeftRows p) (L.seamPieceRightRows p) =
      R.vertexCurrent L.input (L.seamPieceNumber p) := by
  rw [L.seamPiece_degree]
  rfl

/-- The physical seam test is exactly the cancellation of the
currents of the original exposed rows. -/
theorem markedSeamLaw_of_portCurrents
    (neutral : ∀ j : Fin b,
      R.CurrentNeutral (u (Fin.natAdd a j))
        (L.portCurrent (Fin.natAdd a j) + H.portCurrent (Fin.natAdd c j))) :
    L.MarkedSeamLaw H := by
  intro j
  let p : L.SeamPieceVertex := .inr (.inl j)
  let q : H.SeamPieceVertex := .inr (.inl j)
  have first : R.currentAt (L.seamPiece.degree p) (L.seamPieceLeftRows p) (L.seamPieceRightRows p) =
      L.portCurrent (Fin.natAdd a j) := by
    rw [L.seamPieceCurrent_eq]
    simp only [p,L.seamPieceNumber_shared,portCurrent]
  have second : R.currentAt (H.seamPiece.degree q) (H.seamPieceLeftRows q) (H.seamPieceRightRows q) =
      H.portCurrent (Fin.natAdd c j) := by
    rw [H.seamPieceCurrent_eq]
    simp only [q,H.seamPieceNumber_shared,portCurrent]
  have tag : u (Fin.natAdd a j) = L.seamPieceSide p := by
    simpa only [p,seamPieceSide,L.seamPieceNumber_shared] using (L.typed (Fin.natAdd a j)).symm
  have law := neutral j
  rw [tag,← first,← second] at law
  change (L.seamPieceSide p = false →
      ((L.seamPieceLeftRows p ++ H.seamPieceLeftRows q).map R.left_grade).sum ≡
        L.seamPiece.degree p + H.seamPiece.degree q [MOD R.leftOrder]) ∧
    (L.seamPieceSide p = true →
      ((L.seamPieceRightRows p ++ H.seamPieceRightRows q).map R.right_grade).sum ≡
        L.seamPiece.degree p + H.seamPiece.degree q [MOD R.rightOrder])
  constructor
  · intro read
    simp only [ResiduePalette.CurrentNeutral,read,Bool.false_eq_true,ite_false,ResiduePalette.currentAt,
      Prod.fst_add] at law
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simp only [List.map_append,List.sum_append,Nat.cast_add]
    linear_combination -law
  · intro read
    simp only [ResiduePalette.CurrentNeutral,read,ite_true,ResiduePalette.currentAt,Prod.snd_add] at law
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simp only [List.map_append,List.sum_append,Nat.cast_add]
    linear_combination -law

end ResidueBoundaryGadget
end SymPlGH.TwoSorted
