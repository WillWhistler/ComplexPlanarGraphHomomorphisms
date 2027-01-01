module

public import SymPlGH.Problem.Marked.MarkedCentreAnchorMenu

/-!
# The suffix sum on an original typed anchor

A declared last sort is supplied by its native marked unit. An
unsorted padding coordinate carries no ports and contributes the
size of the common alphabet. The prefix stays on its own marked
word through either construction.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.Record SymPlGH.TwoSorted.AnchorWord SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical BigOperators

variable {l r d : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {LabelSort Key : Type} (sortOf : Fin d → LabelSort) {dimension : Key → ℕ}

local notation "K" => P.field.K
local notation "Profile[" n "]" => (Fin n → Option LabelSort)
local notation "Assignment[" n "]" => (Fin n → Fin d)
local notation "Colour" => Fin l ⊕ Fin r

/-- Place the sum of all original labels of one typed anchor. -/
structure MarkedAnchorSum {A : Type} [Fintype A] (chart : MarkedAnchorChart R A) where
  placed : MarkedRectangularOperator R (Fin.elim0 : Fin 0 → Bool) chart.side Fin.elim0 chart.current
  scale : Kˣ
  read : placed.act (1 : PortState P 0) = (scale : K) • ∑ a : A, chart.state a

namespace MarkedCentreOutputs

variable (outputs : MarkedCentreOutputs R dimension)
variable (atom : ∀ s, MarkedAnchorChart R (SortedLabel sortOf s))
variable (menu : MarkedAnchorMenu atom)
variable (identityWord : ∀ w : AnchorWord LabelSort, MarkedAnchorRoute
  (MarkedAnchorChart.word atom w) (MarkedAnchorChart.word atom w) id)

local notation "C" => MarkedCentreOutputs.withTypedInputs sortOf outputs atom

end MarkedCentreOutputs
end SymPlGH.TwoSorted
