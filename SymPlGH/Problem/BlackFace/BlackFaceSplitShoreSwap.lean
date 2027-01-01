module

public import SymPlGH.Problem.BlackFace.BlackFaceRootShoreSwap

/-!
# Exchange the shores of an ordered checkerboard splitter

Both incoming and both outgoing work pairs keep their class-then-
fine order. The exchanged graph preserves every occurrence and
mark, and its state action reindexes only the shore labels.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH.TwoSorted.ResidueBoundaryGadget
open scoped Classical BigOperators Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {grade : R.PortCurrent} {n : ℕ}

local notation "Tail[" s "]" => checkerboardTailShore s
local notation "Pair[" s "]" => Fin.append Tail[s] Tail[s]

theorem split_tail_swap (g : R.PortCurrent) (k : ℕ) (i : Fin 2) :
    (checkerboardTailCurrent (R := R.transpose) g.swap k i).swap = checkerboardTailCurrent g k i := by
  fin_cases i
  · exact (congrArg (fun c : R.transpose.PortCurrent => c.swap)
      (checkerboardWorkCurrent_eq (R := R.transpose) g.swap k)).trans
        (checkerboardWorkCurrent_eq (R := R) g k).symm
  · rfl

theorem split_output_current_swap (g : R.PortCurrent) (k : ℕ) (i : Fin 4) :
    (Fin.append (checkerboardTailCurrent (R := R.transpose) g.swap 0)
      (checkerboardTailCurrent g.swap k) i).swap =
      Fin.append (checkerboardTailCurrent g 0) (checkerboardTailCurrent g k) i := by
  let oldFirst := checkerboardTailCurrent (R := R.transpose) g.swap 0
  let old_last := checkerboardTailCurrent (R := R.transpose) g.swap k
  let first := checkerboardTailCurrent g 0
  let last := checkerboardTailCurrent g k
  change (Fin.append oldFirst old_last i).swap = Fin.append first last i
  refine @Fin.addCases 2 2 (fun j => (Fin.append oldFirst old_last j).swap = Fin.append first last j) ?_ ?_ i
  · intro j
    exact (congrArg (fun c : R.transpose.PortCurrent => c.swap) (Fin.append_left oldFirst old_last j)).trans
      ((split_tail_swap (R := R) g 0 j).trans (Fin.append_left first last j).symm)
  · intro j
    exact (congrArg (fun c : R.transpose.PortCurrent => c.swap) (Fin.append_right oldFirst old_last j)).trans
      ((split_tail_swap (R := R) g k j).trans (Fin.append_right first last j).symm)

theorem split_input_shore_swap (i : Fin 2) : (! (Tail[false] i)) = Tail[true] i := by
  fin_cases i <;> rfl

theorem split_output_shore_swap (i : Fin 4) : (! (Pair[false] i)) = Pair[true] i := by
  fin_cases i <;> rfl

theorem split_contour_swap :
    operatorContour (Bool.not ∘ Tail[false]) (Bool.not ∘ Pair[false]) =
      operatorContour Tail[true] Pair[true] :=
  congrArg₂ operatorContour (funext split_input_shore_swap) (funext split_output_shore_swap)

variable (G : CheckerboardSiteSplit (R := R.transpose) false grade.swap n)

/-- The exchanged actual split at the original right currents. -/
def swapLeftSiteSplit : CheckerboardSiteSplit (R := R) true grade n where
  gadget := split_contour_swap ▸ G.swapShores.gadget
  entry i := by
    have ports := castMarkedWord_current (R := R) split_contour_swap G.swapShores.gadget (Fin.castAdd 4 i.rev)
    have current := split_tail_swap (R := R) grade (n+1) i
    have law := congrArg₂ R.CurrentNeutral (split_input_shore_swap i).symm
      (congrArg₂ (fun a b : R.PortCurrent => a+b) ports current.symm)
    exact law.mpr (G.swapShores.entry i)
  exit i := by
    have ports := castMarkedWord_current (R := R) split_contour_swap G.swapShores.gadget (Fin.natAdd 2 i)
    have current := split_output_current_swap (R := R) grade n i
    have law := congrArg₂ R.CurrentNeutral (split_output_shore_swap i).symm
      (congrArg₂ (fun a b : R.PortCurrent => a-b) ports current.symm)
    exact law.mpr (G.swapShores.exit i)

end SymPlGH.TwoSorted.MarkedRectangularOperator
