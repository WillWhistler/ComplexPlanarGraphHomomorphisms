module

public import SymPlGH.Problem.Marked.MarkedCheckerboardEncounter
public import SymPlGH.Problem.Marked.MarkedChartSewing

/-!
# Slide the COPY seam through a marked encounter

The two placements leave the original packet, the surviving
control, and the target encoder in that order. Each side
has its own field multiplier from the same supported cuts.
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
  [DecidableEq I] [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

local notation "Colour" => Fin l ⊕ Fin r
local notation "Iₕ" => (1 : Matrix I I ℂ)
local notation "Iₓ" => (1 : Matrix X X ℂ)
local notation "Iᵧ" => (1 : Matrix Y Y ℂ)

end SymPlGH.TwoSorted.MarkedRectangularOperator
