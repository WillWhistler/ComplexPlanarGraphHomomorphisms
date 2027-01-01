module

public import SymPlGH.Problem.Marked.MarkedCheckerboardEncounter
public import SymPlGH.Problem.Marked.MarkedChartSewing

/-!
# The exact terminal encounter on the marked word

At the end of a physical leg, the comparison replaces the
old passage followed by that leg's encoder. The two marked
tables have the same supported read and a known field ratio.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH.CopyPartition
open scoped Classical Matrix Kronecker

variable {l r a b c d : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {host : Fin a → Bool} {old : Fin b → Bool} {target : Fin c → Bool} {bank : Fin d → Bool}
  {h : Fin a → R.PortCurrent} {p : Fin b → R.PortCurrent}
  {q : Fin c → R.PortCurrent} {s : Fin d → R.PortCurrent}
  {I X Y Z : Type} [Fintype I] [Fintype X] [Fintype Y] [Fintype Z]
  [DecidableEq I] [DecidableEq X] [DecidableEq Z]

local notation "Colour" => Fin l ⊕ Fin r

end SymPlGH.TwoSorted.MarkedRectangularOperator
