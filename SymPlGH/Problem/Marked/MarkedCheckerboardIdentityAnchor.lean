module

public import SymPlGH.Core.Checkerboard.CheckerboardMixedIdentityAnchor
public import SymPlGH.Problem.Marked.MarkedCheckerboardEncoder
public import SymPlGH.Problem.Marked.MarkedBoundaryUnitPadding
public import SymPlGH.Problem.Marked.MarkedOperatorCup

/-!
# The original code identity and two-unit anchor

The state uses the marked wire bent onto both host rails,
followed by the actual code projector. The anchor puts that
projector before two isolated exposed vertices. The exact
normalizing factor is the cardinal of the one-site shore.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
    {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] {colour : I ↪ (Fin l ⊕ Fin r)}
    {embed : P.field.K →+* ℂ}

local notation "site" => (fun _ : Fin 1 => side)
local notation "host" => Fin.append site site
local notation "pin" => singleHostNumbering colour
local notation "pins" => returnAppendPins pin pin
local notation "empty" => (Fin.elim0 : Fin 0 → Bool)
local notation "emptyPin" => (fun (_ : Unit) => (Fin.elim0 : Fin 0 → Fin l ⊕ Fin r))

variable (projector : MarkedRectangularOperator R
    (Fin.append (fun _ : Fin 1 => side) (fun _ : Fin 1 => side))
    (Fin.append (fun _ : Fin 1 => side) (fun _ : Fin 1 => side)) 0 0)

end SymPlGH.TwoSorted
