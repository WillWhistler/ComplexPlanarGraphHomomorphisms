module

public import SymPlGH.Problem.Marked.MarkedDecoderProduct
public import SymPlGH.Problem.Ordered.OrderedPortSubstitution

/-!
# Ordered input blocks of the placed decoder product

The literal product has the canonical consecutive input blocks,
including their compensated currents. The original factor pins
are read at their exact numbered positions.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH.OrderedGraphDisk (blockPins blockPins_at blockPins_splitLast)
open scoped Classical BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}

local notation "One" => (fun _ : Fin 1 => side)
local notation "Colour" => Fin l ⊕ Fin r

section Inputs

variable {a b m : ℕ} {u : Fin a → Bool} {v : Fin b → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
  (G : MarkedRectangularOperator R u v p q)

private def castInputWord {u' : Fin a → Bool} {p' : Fin a → R.PortCurrent}
    (uw : u = u') (pw : p = p') : MarkedRectangularOperator R u' v p' q := by
  subst u' p'
  exact G

private theorem table_castInputWord {u' : Fin a → Bool} {p' : Fin a → R.PortCurrent}
    (uw : u = u') (pw : p = p') (y : Fin b → Colour) (x : Fin a → Colour) :
    (castInputWord G uw pw).table y x = G.table y x := by
  subst u' p'
  rfl

end Inputs

end SymPlGH.TwoSorted.MarkedRectangularOperator
