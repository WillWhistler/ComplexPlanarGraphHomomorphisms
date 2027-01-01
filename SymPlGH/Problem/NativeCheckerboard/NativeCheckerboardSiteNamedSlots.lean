module

public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardSite

/-!
# Read a native site against its named arm and leaf slots

The physical head reads a fixed whole class vector at every
arm. Matching each arm with its adjacent leaf gives the same
product of its named arm entries and named leaf entries, with
all root and split factors intact.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open Matrix
open scoped BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
variable {site target : Bool} {grade p leaf : R.PortCurrent}

local notation "one[" b "]" => (fun _ : Fin 1 => b)
local notation "Colour" => Fin l ⊕ Fin r

variable
  (arm : MarkedRectangularOperator R one[site] one[site] one[grade] one[grade])
  (unit : MarkedRectangularOperator R one[site] one[site] one[0] one[0])
  (primal : MarkedRectangularOperator R one[site] one[target] one[p] one[leaf])
  (dual : MarkedRectangularOperator R one[site] one[target] one[-p] one[-leaf])
  (steps : ∀ k, CheckerboardSiteSplit (R := R) site grade k) (n : ℕ)
  (root : MarkedRectangularOperator R one[site] (checkerboardTailShore site)
    one[checkerboardWorkCurrent grade n] (checkerboardTailCurrent grade n))

end SymPlGH.TwoSorted.MarkedRectangularOperator
