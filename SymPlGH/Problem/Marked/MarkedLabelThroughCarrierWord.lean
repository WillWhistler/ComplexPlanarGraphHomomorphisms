module

public import SymPlGH.Problem.Marked.MarkedLabelThroughTwoCarriers
public import SymPlGH.Problem.Marked.MarkedUniformOperators

/-!
# A native label passage through an ordered carrier word

Use the primitive passage and parallel spectator wires at every cut.
The output preserves the order of the original carriers and puts
the label after the last carrier.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open scoped Classical Matrix

variable {l r a : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {label : Fin a → Bool} {current : Fin a → R.PortCurrent}
  {side : Bool} {charge : R.PortCurrent}

local notation "Colour" => Fin l ⊕ Fin r
local notation "one[" x "]" => (fun _ : Fin 1 => x)

private theorem appendConstant {X : Type*} (x : X) (m n : ℕ) :
    Fin.append (fun _ : Fin m => x) (fun _ : Fin n => x) = fun _ => x := by
  funext i
  exact Fin.addCases (fun j => Fin.append_left _ _ j) (fun j => Fin.append_right _ _ j) i

variable (wire : MarkedRectangularOperator R one[side] one[side] one[charge] one[charge])

variable (cross : MarkedRectangularOperator R
  (Fin.append label one[side]) (Fin.append one[side] label)
  (Fin.append current one[charge]) (Fin.append one[charge] current))

end SymPlGH.TwoSorted.MarkedRectangularOperator
