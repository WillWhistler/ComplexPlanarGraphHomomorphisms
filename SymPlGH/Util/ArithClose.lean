module

public import Lean

/-!
# Closing arithmetic side goals

`len_tac` closes a bound on lengths or sizes: by `omega`, by `simp` and then `omega`, or by `simp`.
-/

@[expose] public meta section

/-- Close a bound on lengths or sizes: by `omega`, by `simp` and then `omega`, or by `simp`. -/
macro "len_tac" : tactic => `(tactic| first | omega | (simp; omega) | simp)
