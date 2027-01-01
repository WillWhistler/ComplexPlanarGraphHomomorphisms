module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicConstraintCompiledDiagonal

/-!
# A public constraint with no global variables

If the public variable bound is zero, its occurrence row is empty.
The compiled actual identification remains a width-zero diagonal,
whose sole matrix entry is the original nullary table value times the
explicit unit scalar. No positive-width placement route is needed.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Problem.CSP
open SymPlGH.Complexity

variable {F : Type} [Field F] {d : ℕ}

/-- A constraint over no variables has empty scope. -/
theorem RawConstraint.scope_nil_of_zeroGlobal
    (item : RawConstraint)
    (hbound : ∀ value ∈ item.scope, value < 0) :
    item.scope = [] := by
  cases hscope : item.scope with
  | nil => rfl
  | cons value rest =>
      have hlt := hbound value (by simp [hscope])
      omega

end SymPlGH.Bridge
