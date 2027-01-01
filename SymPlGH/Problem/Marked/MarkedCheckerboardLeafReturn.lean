module

public import SymPlGH.Core.Checkerboard.CheckerboardLeafReturn
public import SymPlGH.Problem.Marked.MarkedChartSewing

/-!
# The marked table of the sealed leaf

The passage moves the first of the two copied controls
through the old state. The other control and the old
packet output retain their actual words and currents.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH.CopyPartition
open scoped Classical Matrix Kronecker

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {host : Fin a → Bool} {packet : Fin b → Bool}
  {h : Fin a → R.PortCurrent} {p : Fin b → R.PortCurrent}
  {C X : Type} [Fintype C] [Fintype X] [DecidableEq C] [DecidableEq X]

local notation "Colour" => Fin l ⊕ Fin r
local notation "Δ" => (coordinateCopy : Matrix (C × C) C ℂ)

end SymPlGH.TwoSorted.MarkedRectangularOperator
