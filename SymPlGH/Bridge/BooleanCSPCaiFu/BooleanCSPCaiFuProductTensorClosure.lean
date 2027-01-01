module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuRankTwoTensorObstruction

/-!
# Product-type closure under disjoint tensor factors

Cai–Fu Theorem 3.5 repeatedly reconstructs a table as a tensor
product of a smaller exceptional block and common factors. This
module gives the exact ordered-port closure law for the
product-type predicate. It includes equality and disequality factors
on both sides, so no primitive-factor normal form is assumed.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.CSP
open SymPlGH.GHStatement
open scoped Classical BigOperators

/-- Move a relation into the first tensor block. -/
def caiFuPortParityCastAdd {n m : ℕ}
    (relation : BooleanPortParity n) :
    BooleanPortParity (n + m) where
  left := relation.left.castAdd m
  right := relation.right.castAdd m
  unequal := relation.unequal

/-- Move a relation into the second tensor block. -/
def caiFuPortParityNatAdd {n m : ℕ}
    (relation : BooleanPortParity m) :
    BooleanPortParity (n + m) where
  left := relation.left.natAdd n
  right := relation.right.natAdd n
  unequal := relation.unequal

/-- The left-shifted parity relation holds exactly when the original holds on the left ports. -/
@[simp] theorem caiFuPortParityCastAdd_holds
    {n m : ℕ} (relation : BooleanPortParity n)
    (bits : Fin (n + m) → Fin 2) :
    (caiFuPortParityCastAdd (m := m) relation).Holds bits ↔
      relation.Holds (fun i => bits (i.castAdd m)) := by
  cases relation with
  | mk left right unequal =>
      cases unequal <;> rfl

/-- The right-shifted parity relation holds exactly when the original holds on the right ports. -/
@[simp] theorem caiFuPortParityNatAdd_holds
    {n m : ℕ} (relation : BooleanPortParity m)
    (bits : Fin (n + m) → Fin 2) :
    (caiFuPortParityNatAdd (n := n) relation).Holds bits ↔
      relation.Holds (fun j => bits (j.natAdd n)) := by
  cases relation with
  | mk left right unequal =>
      cases unequal <;> rfl

end SymPlGH.Bridge
