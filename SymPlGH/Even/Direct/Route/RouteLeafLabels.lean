module

public import SymPlGH.Even.Direct.Route.RouteTableLifts
public import SymPlGH.Even.Direct.Route.RouteIslandLabels

/-!
# The leaf labels of the island cores

Lemma 14.37. The labels of the enlarged leaves read by the lifts of the table (`leafOfCore`) are
the leaf labels of the island cores (`coreLeafL`): both are the labels of kind `dl`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

/-- **The labels of the enlarged leaves are the leaf labels of the cores.** -/
theorem leafOfCore_eq_coreLeafL (coreOf : ℕ → Option CoreKind) : leafOfCore coreOf = coreLeafL coreOf := by
  funext l
  unfold leafOfCore coreLeafL
  rcases coreOf l with _ | k
  · rfl
  · cases k <;> rfl

end SymPlGH.Record.Direct
