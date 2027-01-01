module

public import SymPlGH.Problem.Marked.MarkedUnbendTail
public import SymPlGH.Problem.Marked.MarkedSuccessiveProbeRead

/-!
# The supported read when turning a final dual output

The dual chart contributes conjugate coefficients in reverse
physical order. Turning its port interval to the input puts
those coefficients in the input adjoint.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open scoped Matrix Classical Kronecker BigOperators

variable {l r a b c : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool}
  {p : Fin a → R.PortCurrent} {s : Fin b → R.PortCurrent} {q : Fin c → R.PortCurrent}

local notation "Colour" => Fin l ⊕ Fin r

end SymPlGH.TwoSorted.MarkedRectangularOperator
