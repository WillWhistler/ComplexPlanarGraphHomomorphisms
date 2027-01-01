module

public import SymPlGH.Problem.Counting.CountingOneInThreeCrossoverAdjoin

/-!
# Splicing the counted crossover into two literal occurrences

A site identifies one row and one of its three ordered occurrences.
The two sites may be in the same clause, or may refer to repeated
variables. The fixed crossover copies the selected old variables to
fresh ports `2,3`; these fresh ports replace the selected occurrences.
The resulting formula has exactly the old number of models. Geometry
of an embedded crossing and physical production of the output word
are treated separately.
-/

@[expose] public section

namespace SymPlGH.Problem

namespace PositiveOneInThreeCNF

/-- A literal occurrence has a clause index and a slot index. -/
abbrev OccurrenceSite (formula : PositiveOneInThreeCNF) :=
  Fin formula.clauses.length × Fin 3

/-- The variable occupying one of the three clause slots. -/
def clauseEntry {n : ℕ} (clause : Fin n × Fin n × Fin n)
    (slot : Fin 3) : Fin n :=
  ![clause.1, clause.2.1, clause.2.2] slot

/-- The original variable at a numbered occurrence site. -/
def occurrenceVariable (formula : PositiveOneInThreeCNF)
    (site : formula.OccurrenceSite) : Fin formula.varCount :=
  clauseEntry (formula.clauses.get site.1) site.2

/-- Original or substituted variable at one occurrence. If both
sites coincide, the first crossing port has precedence. -/
def crossoverSpliceEntry (formula : PositiveOneInThreeCNF)
    (first second : formula.OccurrenceSite)
    (row : Fin formula.clauses.length) (slot : Fin 3) :
    Fin (formula.varCount + 15) :=
  if (row, slot) = first then Fin.natAdd formula.varCount (0 : Fin 15)
  else if (row, slot) = second then
    Fin.natAdd formula.varCount (1 : Fin 15)
  else Fin.castAdd 15 (clauseEntry (formula.clauses.get row) slot)

/-- Each old clause is rebuilt at the same row index and in the same
three occurrence slots, with the two selected slots replaced. -/
def crossoverSpliceClauses (formula : PositiveOneInThreeCNF)
    (first second : formula.OccurrenceSite) :
    List (Fin (formula.varCount + 15) × Fin (formula.varCount + 15) ×
      Fin (formula.varCount + 15)) :=
  List.ofFn (fun row : Fin formula.clauses.length =>
    (crossoverSpliceEntry formula first second row 0,
     crossoverSpliceEntry formula first second row 1,
     crossoverSpliceEntry formula first second row 2))

/-- Replace two selected occurrences by the copied output ports of
the fixed planar crossover and append its twelve clauses. -/
def spliceCrossover (formula : PositiveOneInThreeCNF)
    (first second : formula.OccurrenceSite) :
    PositiveOneInThreeCNF where
  varCount := formula.varCount + 15
  clauses := formula.crossoverSpliceClauses first second ++
    crossoverClauses (formula.occurrenceVariable first)
      (formula.occurrenceVariable second)

end PositiveOneInThreeCNF

end SymPlGH.Problem
