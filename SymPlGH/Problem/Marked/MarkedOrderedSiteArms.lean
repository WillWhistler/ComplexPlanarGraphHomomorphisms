module

public import SymPlGH.Problem.Marked.MarkedUniformOperators
public import SymPlGH.Problem.Marked.MarkedInputCopy

/-!
# Put the arms of a marked vertex in contour order

Each incidence, mark reader or corner reader has one site port and
one exterior port. Parallel composition retains their chosen order
and both current rows. Gathering the site ports identifies the
original centre and concatenates its mark words.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open scoped Classical BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
local notation "Colour" => Fin l ⊕ Fin r

end SymPlGH.TwoSorted.MarkedRectangularOperator
