module

public import SymPlGH.Problem.Marked.MarkedInputCopy
public import SymPlGH.Problem.Marked.MarkedRectangularParallel

/-!
# A neutral code label on a charged carrier

The signed return and the continuing wire keep the physical
colour. The third arm reads the neutral code on the same
identified vertex. The exposed code label precedes the
continuing carrier.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open scoped Classical BigOperators

variable {l r m : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
  {label : Fin m → Bool} {g : R.PortCurrent}
  (forward : MarkedRectangularOperator R (fun _ : Fin 1 => side) (fun _ : Fin 1 => side)
    (fun _ => g) (fun _ => g))
  (back : MarkedRectangularOperator R (fun _ : Fin 1 => side) (fun _ : Fin 1 => side)
    (fun _ => -g) (fun _ => -g))
  (code : MarkedRectangularOperator R (fun _ : Fin 1 => side) label (fun _ => 0) (fun _ => 0))

local notation "Colour" => Fin l ⊕ Fin r

end SymPlGH.TwoSorted.MarkedRectangularOperator
