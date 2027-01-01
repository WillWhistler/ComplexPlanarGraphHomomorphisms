module

public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardSite

/-!
# A checkerboard splitter from a single COPY centre

The first two arms retain the fine and class inputs in reversed
contour order. Four adjacent outgoing arms carry the first class,
first fine colour, remaining class and remaining fine colour.
Their total current compensates the retained class input.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH.TwoSorted.ResidueBoundaryGadget
open scoped Classical BigOperators Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {side : Bool} {grade : R.PortCurrent} {n : ℕ}

local notation "one[" x "]" => (fun _ : Fin 1 => x)
local notation "PairWord" => checkerboardTailShore side

variable
    (unit : MarkedRectangularOperator R one[side] one[side] one[0] one[0])
    (keep : MarkedRectangularOperator R one[side] one[side]
      one[-checkerboardWorkCurrent grade (n+1)] one[-checkerboardWorkCurrent grade (n+1)])
    (first : MarkedRectangularOperator R one[side] one[side] one[grade] one[grade])
    (last : MarkedRectangularOperator R one[side] one[side]
      one[checkerboardWorkCurrent grade n] one[checkerboardWorkCurrent grade n])

abbrev splitFan := (unit.parallel keep).parallel ((first.parallel unit).parallel (last.parallel unit))

theorem pair_shore (side : Bool) (i : Fin 2) : checkerboardTailShore side i = side := by
  fin_cases i <;> rfl

theorem splitFan_shore (side : Bool) (i : Fin 6) :
    Fin.append (checkerboardTailShore side) (Fin.append (checkerboardTailShore side) (checkerboardTailShore side)) i = side := by
  fin_cases i <;> rfl

theorem splitFan_contour (side : Bool) :
    Fin.append (checkerboardTailShore side) (Fin.append (checkerboardTailShore side) (checkerboardTailShore side)) =
      operatorContour (checkerboardTailShore side) (Fin.append (checkerboardTailShore side) (checkerboardTailShore side)) := by
  funext i
  fin_cases i <;> rfl

theorem splitFan_neutral (side : Bool) (grade : R.PortCurrent) (n : ℕ) : R.CurrentNeutral side
    (∑ i : Fin 6, Fin.append (Fin.append (one[0] : Fin 1 → R.PortCurrent) one[-checkerboardWorkCurrent grade (n+1)])
      (Fin.append (Fin.append one[grade] one[0]) (Fin.append one[checkerboardWorkCurrent grade n] one[0])) i) := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change R.CurrentNeutral side (0 + (-checkerboardWorkCurrent grade (n+1) +
    (grade + (0 + (checkerboardWorkCurrent grade n + (0 + 0))))))
  simp only [checkerboardWorkCurrent,zero_add,add_zero,add_comm grade,neg_add_cancel]
  cases side <;> rfl

theorem splitFan_retained (grade : R.PortCurrent) (n : ℕ) (i : Fin 2) :
    (Fin.append (one[0] : Fin 1 → R.PortCurrent) one[-checkerboardWorkCurrent grade (n+1)]) i.rev =
      -(checkerboardTailCurrent grade (n+1) i) := by
  fin_cases i
  · rfl
  · exact neg_zero.symm

abbrev splitInputsCopied :=
  (splitFan unit keep first last).copyInputs side (splitFan_shore side) (splitFan_neutral side grade n)

theorem splitCopied_current (i : Fin 6) :
    (splitFan_contour side ▸ splitInputsCopied unit keep first last : ResidueBoundaryGadget R
      (operatorContour PairWord (Fin.append PairWord PairWord))).portCurrent i =
      (splitFan unit keep first last).gadget.portCurrent (Fin.natAdd 6 i) :=
  (castMarkedWord_current (splitFan_contour side) (splitInputsCopied unit keep first last) i).trans
    (copyInputs_current (splitFan unit keep first last) side (splitFan_shore side) (splitFan_neutral side grade n) i)

/-- The six actual arms meet through the ordered neutral input
closure. The exterior intervals retain their original roles. -/
def checkerboardSplitWithCopy : CheckerboardSiteSplit (R := R) side grade n where
  gadget := splitFan_contour side ▸ splitInputsCopied unit keep first last
  entry i := by
    rw [splitCopied_current unit keep first last (Fin.castAdd 4 i.rev),pair_shore]
    have e := (splitFan unit keep first last).exit (Fin.castAdd 4 i.rev)
    change R.CurrentNeutral (Fin.append PairWord (Fin.append PairWord PairWord) (Fin.castAdd 4 i.rev))
      ((splitFan unit keep first last).gadget.portCurrent (Fin.natAdd 6 (Fin.castAdd 4 i.rev)) -
        Fin.append (Fin.append (one[0] : Fin 1 → R.PortCurrent) one[-checkerboardWorkCurrent grade (n+1)])
          (Fin.append (checkerboardTailCurrent grade 0) (checkerboardTailCurrent grade n))
          (Fin.castAdd 4 i.rev)) at e
    simpa only [Fin.append_left,pair_shore,splitFan_retained,sub_neg_eq_add] using e
  exit i := by
    rw [splitCopied_current unit keep first last (Fin.natAdd 2 i)]
    have e := (splitFan unit keep first last).exit (Fin.natAdd 2 i)
    change R.CurrentNeutral (Fin.append PairWord (Fin.append PairWord PairWord) (Fin.natAdd 2 i))
      ((splitFan unit keep first last).gadget.portCurrent (Fin.natAdd 6 (Fin.natAdd 2 i)) -
        Fin.append (Fin.append (one[0] : Fin 1 → R.PortCurrent) one[-checkerboardWorkCurrent grade (n+1)])
          (Fin.append (checkerboardTailCurrent grade 0) (checkerboardTailCurrent grade n))
          (Fin.natAdd 2 i)) at e
    simpa only [Fin.append_right] using e

variable (unitScale keepScale : P.field.K)
    (unitRead : ∀ x z : Fin l ⊕ Fin r, unit.table one[x] one[z] =
      if z = x ∧ shoreSide x = side then unitScale else 0)
    (keepRead : ∀ x z : Fin l ⊕ Fin r, keep.table one[x] one[z] =
      if z = x ∧ shoreSide x = side then keepScale else 0)

end SymPlGH.TwoSorted.MarkedRectangularOperator
