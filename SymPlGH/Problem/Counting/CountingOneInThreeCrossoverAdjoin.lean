module

public import SymPlGH.Problem.Counting.CountingOneInThreeCrossoverFormula

/-!
# Adjoining the counted crossover to a numbered formula

The old variables retain their indices. Two chosen variables become the
crossing inputs, while the other fifteen variables belong to the fixed
twelve-clause crossover. This is a formula operation; no planar embedding
or replacement of a crossing site is asserted here.
-/

@[expose] public section

namespace SymPlGH.Problem

namespace PositiveOneInThreeCNF

/-- Apply a variable map to the three occurrences of one clause. -/
def mapClause {n m : ℕ} (f : Fin n → Fin m)
    (clause : Fin n × Fin n × Fin n) :
    Fin m × Fin m × Fin m :=
  (f clause.1, f clause.2.1, f clause.2.2)

/-- Variables `0,1` of the fixed crossover are existing variables;
variables `2–16` are fresh. -/
def crossoverVariableMap {n : ℕ} (x y : Fin n)
    (index : Fin 17) : Fin (n + 15) :=
  if index = 0 then Fin.castAdd 15 x
  else if index = 1 then Fin.castAdd 15 y
  else Fin.natAdd n ⟨index.val - 2, by omega⟩

/-- The crossover variable `0` is `x`. -/
@[simp] theorem crossoverVariableMap_zero {n : ℕ} (x y : Fin n) :
    crossoverVariableMap x y 0 = Fin.castAdd 15 x := by
  simp [crossoverVariableMap]

/-- The crossover variable `1` is `y`. -/
@[simp] theorem crossoverVariableMap_one {n : ℕ} (x y : Fin n) :
    crossoverVariableMap x y 1 = Fin.castAdd 15 y := by
  simp [crossoverVariableMap]

/-- The other crossover variables are the new variables. -/
@[simp] theorem crossoverVariableMap_tail {n : ℕ} (x y : Fin n)
    (j : Fin 15) :
    crossoverVariableMap x y ⟨j.val + 2, by omega⟩ =
      Fin.natAdd n j := by
  apply Fin.ext
  simp [crossoverVariableMap]

/-- The fixed crossover's clauses, with its first two ports attached
to the selected old variables. -/
def crossoverClauses {n : ℕ} (x y : Fin n) :
    List (Fin (n + 15) × Fin (n + 15) × Fin (n + 15)) :=
  oneInThreeCrossoverFormula.clauses.map
    (mapClause (crossoverVariableMap x y))

/-- The canonical extension assigns the fifteen new variables from
the unique satisfying crossover state at the two selected input bits. -/
def extendCrossover {n : ℕ} (x y : Fin n)
    (old : Fin n → Bool) : Fin (n + 15) → Bool :=
  Fin.append old (fun j : Fin 15 =>
    oneInThreeCrossoverBitsOfState
      (oneInThreeCrossoverState (old x) (old y))
        ⟨j.val + 2, by omega⟩)

/-- The extended assignment agrees with the old one on old variables. -/
@[simp] theorem extendCrossover_old {n : ℕ} (x y : Fin n)
    (old : Fin n → Bool) (i : Fin n) :
    extendCrossover x y old (Fin.castAdd 15 i) = old i := by
  simp [extendCrossover]

/-- The extended assignment on new variables is the crossover state. -/
@[simp] theorem extendCrossover_new {n : ℕ} (x y : Fin n)
    (old : Fin n → Bool) (j : Fin 15) :
    extendCrossover x y old (Fin.natAdd n j) =
      oneInThreeCrossoverBitsOfState
        (oneInThreeCrossoverState (old x) (old y))
          ⟨j.val + 2, by omega⟩ := by
  simp [extendCrossover]

end PositiveOneInThreeCNF

end SymPlGH.Problem
