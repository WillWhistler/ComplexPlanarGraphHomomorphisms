module

public import SymPlGH.Problem.Cyclic.CyclicSquareWire
public import SymPlGH.Problem.Marked.MarkedTypedCutRead

/-!
# Contract a fired comparison over the colours of its original half-word
-/

@[expose] public section

noncomputable section
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open scoped Classical

variable {q a b n : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {w : Fin n → Bool} {p : Fin n → R.PortCurrent}

local notation "Colour" => Fin q ⊕ Fin q
local notation "K" => P.field.K

/-- Label each position by its original shore and its own square colour. -/
def shorePinWord (u : Fin a → Bool) (z : Fin a → Fin q) : Fin a → Colour :=
  fun i => cyclicShoreColour (u i) (z i)

end SymPlGH.TwoSorted.MarkedRectangularOperator
