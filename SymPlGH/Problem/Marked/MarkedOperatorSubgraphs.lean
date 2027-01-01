module

public import SymPlGH.Problem.Marked.MarkedParallelOccurrenceChart
public import SymPlGH.Problem.Native.NativeRectangularSeams
public import SymPlGH.Problem.Ordered.OrderedBoundarySeamDegree
public import PlanarHom.IncidenceEmbedding

/-!
# Keep a placed operator as a subgraph of a physical series or product
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open PlanarHom.MultiGraph

variable {l r a b c d : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {u : Fin a → Bool} {v : Fin b → Bool} {x : Fin c → Bool} {y : Fin d → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent} {s : Fin c → R.PortCurrent} {t : Fin d → R.PortCurrent}
  (G : MarkedRectangularOperator R u v p q)

variable (H : MarkedRectangularOperator R v x q s)

private theorem seriesMatched (j : Fin b) :
    operatorContour u v (Fin.natAdd a j) = operatorContour x v (Fin.natAdd c j) := by
  simp only [operatorContour,Fin.append_right]

end SymPlGH.TwoSorted.MarkedRectangularOperator
