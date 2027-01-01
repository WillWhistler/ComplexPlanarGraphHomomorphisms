module

public import SymPlGH.Problem.Checkerboard.CheckerboardEncoderBank

/-!
# The marked bank comparison in a COPY context

The encoder comparison can be followed by an original placed
map. On one branch of the original neutral COPY it then keeps
the other control wire and the complete numbered output cut.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedCheckerboardEncoder

open SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.UniformNeutralMarkedOperator
open scoped Matrix Classical Kronecker

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
    {I Y : Type} [Fintype I] [DecidableEq I] {colour : I ↪ (Fin l ⊕ Fin r)}
    {embed : P.field.K →+* ℂ} {H : Matrix I I ℂ}
    {word : Fin n → Bool} {currents : Fin n → R.PortCurrent}

local notation "Encoder" => MarkedCheckerboardEncoder R side colour embed H
local notation "pin" => singleHostNumbering colour
local notation "site" => (fun _ : Fin 1 => side)
local notation "host" => neutralChannelWord side

end SymPlGH.TwoSorted.MarkedCheckerboardEncoder
