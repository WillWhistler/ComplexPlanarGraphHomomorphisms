module

public import SymPlGH.Problem.Finite.FiniteGroupSignedGateRaw
public import SymPlGH.Core.Finite.FiniteGroupSignedChargeIndexedChain
public import Mathlib.Tactic

/-!
# Semantic interface for raw signed charge-gate rows

The row compiler emits two equality rows and the signed gates in
reverse word order. Given exact interpretation equations for the
chosen fixed-language labels, satisfaction of every printed row is
equivalent to the numbered chain equations. The interpretation
hypotheses remain explicit so a concrete language adapter must
verify the actual gate tables and support scopes.
-/

@[expose] public section

namespace SymPlGH.Problem.CSP

open SymPlGH.Core.RankedRootedTree
open scoped Classical

variable {G : Type} [Group G]

/- The support-aware form also needs only the printed equality rows. -/

/-- The product of finitely many zero-one indicators is the indicator
that every predicate in the list holds. -/
theorem list_indicator_product
    {α R : Type} [MonoidWithZero R]
    (rows : List α) (predicate : α → Prop) :
    (rows.map (fun row =>
      if predicate row then (1 : R) else 0)).prod =
        if ∀ row ∈ rows, predicate row then 1 else 0 := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
      by_cases hrow : predicate row
      · simp [hrow, ih]
      · simp [hrow]

end SymPlGH.Problem.CSP
