module

public import SymPlGH.Problem.Marked.MarkedSeriesJointCoordinate
public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardLocalReads
public import SymPlGH.Problem.Marked.MarkedOperatorSubgraphs

/-!
# The original continuation and its named inlet in a marked series
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH.Record.CheckerboardSiteCoupon (sameLocalInput sameLocalInput_number)
open SymPlGH.TwoSorted.NativeRailPiece PlanarHom.MultiGraph SymPlGH.TwoSorted.NativeSeamGraph

variable {l r a b c : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent} {s : Fin c → R.PortCurrent}
  (G : MarkedRectangularOperator R u v p q) (H : MarkedRectangularOperator R v w q s)

private theorem matched (j : Fin b) :
    operatorContour u v (Fin.natAdd a j) = operatorContour w v (Fin.natAdd c j) := by
  simp only [operatorContour,Fin.append_right]

end SymPlGH.TwoSorted.MarkedRectangularOperator
