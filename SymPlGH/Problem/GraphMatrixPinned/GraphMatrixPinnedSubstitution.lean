module

public import SymPlGH.Problem.GraphMatrixTwo.GraphMatrixTwoEquivEncodedSource

/-!
# Substitution with singleton and diagonal unary constraints

A pinned canonical weighted-CSP instance has two equality families,
singleton constraints on variable labels, and unary constraints that
select entries of a fixed diagonal relation. These predicates do not
depend on the matrix entries. Applying a semiring homomorphism to the
matrix therefore commutes with the pinned partition value.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators

variable {k l : ℕ}

/-- The unary constraints of a canonical weighted-CSP instance. A list
can contain repeated or conflicting singleton constraints. -/
def TwoEquivPinnedCompatible
    (input : TwoEquivCode)
    (pins : List (Fin input.val.1.val.variableCount ×
      (Fin k × Fin l)))
    (diagonal : List (Fin input.val.1.val.variableCount))
    (diagonalRelation : Fin k × Fin l → Prop)
    (assignment : Fin input.val.1.val.variableCount → Fin k × Fin l) : Prop :=
  TwoEquivCompatible
      (componentRootSetoid (edgesOfCode input.val.1))
      (componentRootSetoid (twoEquivSecondEdges input)) assignment ∧
    (∀ pin ∈ pins, assignment pin.1 = pin.2) ∧
    (∀ vertex ∈ diagonal,
      diagonalRelation (assignment vertex))

/-- Weighted value with singleton pins and a selected unary relation.
For square matrices, taking `diagonalRelation p := p.1 = p.2` gives
the diagonal relation of BG's `WCSPKD`. An empty diagonal list gives
the singleton-pinned `WCSPK` value. -/
noncomputable def twoEquivPinnedValue
    {R : Type*} [CommSemiring R]
    (M : Fin k → Fin l → R) (input : TwoEquivCode)
    (pins : List (Fin input.val.1.val.variableCount ×
      (Fin k × Fin l)))
    (diagonal : List (Fin input.val.1.val.variableCount))
    (diagonalRelation : Fin k × Fin l → Prop) : R :=
  ∑ assignment : Fin input.val.1.val.variableCount → Fin k × Fin l,
    if TwoEquivPinnedCompatible input pins diagonal
        diagonalRelation assignment then
      ∏ vertex : Fin input.val.1.val.variableCount,
        M (assignment vertex).1 (assignment vertex).2
    else 0

/-- Matrix entry mapping commutes with every pinned value. -/
theorem twoEquivPinnedValue_map
    {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (M : Fin k → Fin l → R)
    (input : TwoEquivCode)
    (pins : List (Fin input.val.1.val.variableCount ×
      (Fin k × Fin l)))
    (diagonal : List (Fin input.val.1.val.variableCount))
    (diagonalRelation : Fin k × Fin l → Prop) :
    twoEquivPinnedValue (fun i j => f (M i j)) input pins
      diagonal diagonalRelation =
      f (twoEquivPinnedValue M input pins diagonal
        diagonalRelation) := by
  classical
  unfold twoEquivPinnedValue
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro assignment _
  by_cases h : TwoEquivPinnedCompatible input pins diagonal
      diagonalRelation assignment
  · simp [h, map_prod]
  · simp [h]

/-- BG's extended substitution identity for a fixed integer point,
including contradictory pins and diagonal restrictions. -/
theorem twoEquivPinnedValue_eval
    (B : Fin k → Fin l → Polynomial ℤ)
    (input : TwoEquivCode)
    (pins : List (Fin input.val.1.val.variableCount ×
      (Fin k × Fin l)))
    (diagonal : List (Fin input.val.1.val.variableCount))
    (diagonalRelation : Fin k × Fin l → Prop)
    (point : ℤ) :
    twoEquivPinnedValue
      (fun i j => Polynomial.eval point (B i j)) input pins
      diagonal diagonalRelation =
      Polynomial.eval point
        (twoEquivPinnedValue B input pins diagonal
          diagonalRelation) := by
  simpa only [Polynomial.coe_evalRingHom] using
    twoEquivPinnedValue_map (Polynomial.evalRingHom point)
      B input pins diagonal diagonalRelation

end SymPlGH.Problem.GraphMatrix
