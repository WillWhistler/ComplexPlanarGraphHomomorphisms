module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuDependentUnarySections

/-!
# Unary tensor closure of Boolean product type

The dependent-contraction branch of Cai–Fu Theorem 3.5 uses the
elementary fact that adjoining one unary factor preserves product
type. The old equality and disequality relations shift one port to
the right, and the new first port gets the unary weight.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.CSP
open SymPlGH.GHStatement
open scoped Classical BigOperators

/-- Move one old equality or disequality relation one port past a
new leading unary port. -/
def caiFuPortParitySucc {n : ℕ}
    (relation : BooleanPortParity n) :
    BooleanPortParity (n + 1) where
  left := relation.left.succ
  right := relation.right.succ
  unequal := relation.unequal

/-- The shifted parity relation holds exactly when the original holds on the tail. -/
@[simp] theorem caiFuPortParitySucc_holds
    {n : ℕ} (relation : BooleanPortParity n)
    (bits : Fin (n + 1) → Fin 2) :
    (caiFuPortParitySucc relation).Holds bits ↔
      relation.Holds (Fin.tail bits) := by
  cases relation with
  | mk left right unequal =>
      cases unequal <;>
        rfl

end SymPlGH.Bridge
