module

public import SymPlGH.Problem.Marked.MarkedRectangularOperator
public import SymPlGH.Problem.Marked.MarkedReturnGram

/-!
# Placed adjoints for rectangular marked operators

The adjoint reuses the original positioned cut, with complementary
edge bundles and conjugate mark labels. Turning the cut exchanges
its two words and negates the physical currents.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open Matrix
open scoped Classical

variable {l r a b c : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent} {s : Fin c → R.PortCurrent}
  (G : MarkedRectangularOperator R u v p q)

/-- The embedded table of a series composite is the product of the embedded tables. -/
theorem table_map_series (H : MarkedRectangularOperator R v w q s) (read : P.field.K →+* ℂ) :
    (G.series H).table.map read = H.table.map read * G.table.map read := by
  rw [G.table_series H,Matrix.map_mul]

/-- The reflected rectangular map has the original output word at
its input, and the original input word at its output. -/
def adjoint (M : MarkedMirrorPlacement R) : MarkedRectangularOperator R v u q p where
  gadget := (G.gadget.conjugateMarked M).turnOperatorCut
  entry j := by
    rw [ResidueBoundaryGadget.turnOperatorCut_entryCurrent,ResidueBoundaryGadget.conjugateMarked_current]
    have opposite := R.currentNeutral_neg (v j) (G.exit j)
    rwa [neg_sub,sub_eq_neg_add] at opposite
  exit j := by
    rw [ResidueBoundaryGadget.turnOperatorCut_exitCurrent,ResidueBoundaryGadget.conjugateMarked_current]
    have opposite := R.currentNeutral_neg (u j) (G.entry j)
    rwa [neg_add,← sub_eq_add_neg] at opposite

/-- With the exact conjugate labels, the realized matrix of this
placed gadget is the adjoint on the complete physical cut. -/
theorem table_map_adjoint (M : MarkedMirrorPlacement R) (read : P.field.K →+* ℂ)
    (edge : ∀ x y, read (P.block x y ^ (M.period-1)) = star (read (P.block x y)))
    (left : ∀ m x, read (P.leftFields.get (M.leftLabel m) x) = star (read (P.leftFields.get m x)))
    (right : ∀ m y, read (P.rightFields.get (M.rightLabel m) y) = star (read (P.rightFields.get m y))) :
    (G.adjoint M).table.map read = (G.table.map read)ᴴ := by
  ext x y
  change read ((G.gadget.conjugateMarked M).turnOperatorCut.tensor (operatorContour y x)) =
    star (read (G.gadget.tensor (operatorContour x y)))
  rw [ResidueBoundaryGadget.turnOperatorCut_tensor]
  exact G.gadget.conjugateMarked_tensor M read ((starRingEnd ℂ).comp read) edge left right _

end SymPlGH.TwoSorted.MarkedRectangularOperator
