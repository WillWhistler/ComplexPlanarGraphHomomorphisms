module

public import SymPlGH.Problem.Marked.MarkedDiscControlledSeries
public import SymPlGH.Problem.Native.NativeRectangularSeams

/-!
# Sew the final output interval of a rectangular marked coupon

The first output interval stays on the boundary. Every edge of the
two marked pieces belongs to the measured join, and only the final
output interval is identified with the second coupon's input.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH.TwoSorted.ResidueBoundaryGadget SymPlGH.TwoSorted.NativeRailPiece
open scoped Classical BigOperators

variable {l r a d b c : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {u : Fin a → Bool} {h : Fin d → Bool} {v : Fin b → Bool} {w : Fin c → Bool}
  {p : Fin a → R.PortCurrent} {t : Fin d → R.PortCurrent}
  {q : Fin b → R.PortCurrent} {s : Fin c → R.PortCurrent}
  (G : MarkedRectangularOperator R u (Fin.append h v) p (Fin.append t q))
  (H : MarkedRectangularOperator R v w q s)

local notation "Colour" => Fin l ⊕ Fin r

theorem output_append {X : Type} (x : Fin a → X) (y : Fin d → X) (z : Fin b → X) :
    operatorContour x (Fin.append y z) ∘ Fin.cast (Nat.add_assoc a d b) =
      Fin.append (operatorContour x y) z :=
  (Fin.append_assoc (x ∘ Fin.rev) y z).symm

/-- Cut the source contour at the end of its retained output
interval. The first piece keeps its original drawing and ports. -/
def finalOutputSeamSource : ResidueBoundaryGadget R (Fin.append (operatorContour u h) v) :=
  G.gadget.retypeMarkedBoundary (Nat.add_assoc a d b) (output_append u h v)

theorem seamSource_current (i : Fin ((a+d)+b)) :
    G.finalOutputSeamSource.portCurrent i =
      G.gadget.portCurrent (Fin.cast (Nat.add_assoc a d b) i) :=
  congrFun (G.gadget.retypeMarkedBoundary_current (Nat.add_assoc a d b) (output_append u h v)) i

theorem seam_matched (j : Fin b) :
    Fin.append (operatorContour u h) v (Fin.natAdd (a+d) j) =
      operatorContour w v (Fin.natAdd c j) := by
  simp only [Fin.append_right,operatorContour]

theorem seam_legal : G.finalOutputSeamSource.MarkedSeamLaw H.gadget.turnOperatorCut :=
  G.finalOutputSeamSource.markedSeamLaw_of_portCurrents H.gadget.turnOperatorCut (by
    intro j
    rw [Fin.append_right,seamSource_current,H.gadget.turnOperatorCut_exitCurrent]
    have pos : Fin.cast (Nat.add_assoc a d b) (Fin.natAdd (a+d) j) =
        Fin.natAdd a (Fin.natAdd d j) := by
      apply Fin.ext
      simp only [Fin.val_cast,Fin.val_natAdd]
      omega
    rw [pos]
    have front := G.exit (Fin.natAdd d j)
    rw [Fin.append_right,Fin.append_right] at front
    convert R.currentNeutral_add (v j) front (H.entry j) using 1
    abel)

/-- The exact marked interval join before associating its
exterior outputs. The seam uses each original directed port once. -/
def finalOutputMarkedJoin : ResidueBoundaryGadget R
    (boundarySeamWord (Fin.append (operatorContour u h) v) (operatorContour w v)) :=
  G.finalOutputSeamSource.joinMarkedSeam H.gadget.turnOperatorCut
    (seam_matched (u := u) (h := h) (w := w)) (seam_legal G H)

private theorem seamExterior {X : Type} (x : Fin a → X) (y : Fin d → X) (z : Fin c → X) (j : Fin b → X) :
    boundarySeamWord (Fin.append (operatorContour x y) j) (operatorContour z j) =
      Fin.append (operatorContour x y) z := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;>
    simp only [boundarySeamWord,Fin.append_left,Fin.append_right,operatorContour,
      Function.comp_apply,Fin.rev_rev]

theorem exterior_read :
    boundarySeamWord (Fin.append (operatorContour u h) v) (operatorContour w v) ∘
      Fin.cast (Nat.add_assoc a d c).symm = operatorContour u (Fin.append h w) := by
  rw [seamExterior,← output_append]
  funext i
  simp only [Function.comp_apply,Fin.cast_cast,Fin.cast_eq_self]

def finalOutputGadget : ResidueBoundaryGadget R (operatorContour u (Fin.append h w)) :=
  (G.finalOutputMarkedJoin H).retypeMarkedBoundary (Nat.add_assoc a d c).symm exterior_read

theorem final_output_current (i : Fin (a+(d+c))) :
    (G.finalOutputGadget H).portCurrent i =
      boundarySeamWord G.finalOutputSeamSource.portCurrent H.gadget.turnOperatorCut.portCurrent
        (Fin.cast (Nat.add_assoc a d c).symm i) := by
  unfold finalOutputGadget
  rw [retypeMarkedBoundary_current,Function.comp_apply,finalOutputMarkedJoin,joinMarkedSeam_portCurrent]

/-- Compose only along the final output interval, retaining the
earlier output of the first coupon and the full output of the second. -/
def seriesFinalOutput : MarkedRectangularOperator R u (Fin.append h w) p (Fin.append t s) where
  gadget := G.finalOutputGadget H
  entry i := by
    rw [final_output_current]
    have pos : Fin.cast (Nat.add_assoc a d c).symm (Fin.castAdd (d+c) i.rev) =
        Fin.castAdd c (Fin.castAdd d i.rev) := by apply Fin.ext; rfl
    rw [pos,boundarySeamWord,Fin.append_left,seamSource_current]
    have pos' : Fin.cast (Nat.add_assoc a d b) (Fin.castAdd b (Fin.castAdd d i.rev)) =
        Fin.castAdd (d+b) i.rev := by apply Fin.ext; rfl
    rw [pos']
    exact G.entry i
  exit i := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [final_output_current,Fin.append_left,Fin.append_left]
      have pos : Fin.cast (Nat.add_assoc a d c).symm (Fin.natAdd a (Fin.castAdd c j)) =
          Fin.castAdd c (Fin.natAdd a j) := by apply Fin.ext; rfl
      rw [pos,boundarySeamWord,Fin.append_left,seamSource_current]
      have pos' : Fin.cast (Nat.add_assoc a d b) (Fin.castAdd b (Fin.natAdd a j)) =
          Fin.natAdd a (Fin.castAdd b j) := by apply Fin.ext; rfl
      rw [pos']
      simpa only [Fin.append_left] using G.exit (Fin.castAdd b j)
    · rw [final_output_current,Fin.append_right,Fin.append_right]
      have pos : Fin.cast (Nat.add_assoc a d c).symm (Fin.natAdd a (Fin.natAdd d j)) =
          Fin.natAdd (a+d) j := by
        apply Fin.ext
        simp only [Fin.val_cast,Fin.val_natAdd]
        omega
      rw [pos,boundarySeamWord,Fin.append_right,H.gadget.turnOperatorCut_entryCurrent]
      exact H.exit j

end SymPlGH.TwoSorted.MarkedRectangularOperator
