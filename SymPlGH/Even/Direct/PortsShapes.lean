module

public import SymPlGH.Even.Direct.State

/-!
# The owners of a state have ports

Lemmas 14.20 and 14.34 (every owner recipe is typed by the labels of its
ports). Every owner node of a state carries at least one port (`PortsShapes`): the moves of the route create owners on
the ribbons they rewrite.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

/-- **Every owner of a state has a port** (Lemmas 14.20 and 14.34). -/
def PortsShapes (p : MacroState) : Prop :=
  ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → v.2 ≠ []

end SymPlGH.Record.Direct
