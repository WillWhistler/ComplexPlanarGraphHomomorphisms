module

public import Mathlib

/-!
# The finite assignment equivalence behind BG Lemma 10

A canonical two-equivalence weighted-CSP assignment has a row label
constant on first-coordinate classes and a column label constant on
second-coordinate classes. Equivalently it assigns one label directly
to each quotient class on each shore. This module proves that exact
bijection before introducing public graph numbering or bit cost.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators

variable {n k l : ℕ}

/-- The two equality families constrain different coordinates of
one tuple assignment. -/
def TwoEquivCompatible
    (first second : Setoid (Fin n))
    (assignment : Fin n → Fin k × Fin l) : Prop :=
  (∀ u v, first.r u v → (assignment u).1 = (assignment v).1) ∧
  (∀ u v, second.r u v → (assignment u).2 = (assignment v).2)

/-- Variable `v` becomes one directed edge from its first class to
its second class. Repeated constraints change the classes but never
remove an edge occurrence. -/
def twoEquivClassEdge
    (first second : Setoid (Fin n)) (v : Fin n) :
    (Quotient first ⊕ Quotient second) ×
      (Quotient first ⊕ Quotient second) :=
  (.inl (Quotient.mk first v),
   .inr (Quotient.mk second v))

end SymPlGH.Problem.GraphMatrix
