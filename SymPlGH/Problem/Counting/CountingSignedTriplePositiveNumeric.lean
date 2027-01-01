module

public import SymPlGH.Problem.Counting.CountingSignedTripleOneInThreeLayout
public import SymPlGH.Problem.Counting.CountingOneInThreeWordProgram
public import SymPlGH.Problem.Counting.CountingExactThreeRawCNF

/-!
# Numeric positive one-in-three clauses for signed triples

This is the proof-free arithmetic table printed by the source-word
compiler. The three entries of a signed clause are ordered occurrences;
repeated literals remain repeated occurrences. The agreement theorem
below connects the numeric table to the typed construction.
-/

@[expose] public section

namespace SymPlGH.Problem.SignedTriplePositiveNumeric

/-- A numeric signed literal: a variable and a sign. -/
abbrev RawLiteral := ℕ × Bool
/-- A numeric signed triple. -/
abbrev RawTriple := RawLiteral × RawLiteral × RawLiteral
/-- A numeric positive clause: three variables. -/
abbrev RawClause := ℕ × ℕ × ℕ

/-- The number of variables of the positive formula: `n + 4n + 12c + 2`. -/
def positiveVarCount (varCount clauses : ℕ) : ℕ :=
  varCount + varCount * 4 + clauses * 12 + 2

/-- The slot of a negation gadget variable. -/
def negationSlot (varCount index slot : ℕ) : ℕ :=
  varCount + 4 * index + slot

/-- The slot of a clause gadget variable. -/
def clauseSlot (varCount index stage slot : ℕ) : ℕ :=
  varCount + 4 * varCount + 12 * index + 4 * stage + slot

/-- The slot of a literal: the variable if positive, its negation slot otherwise. -/
def literalSlot (varCount : ℕ) (literal : RawLiteral) : ℕ :=
  if literal.2 then literal.1 else negationSlot varCount literal.1 1

/-- The positive clauses of the negation gadget of a variable. -/
def negationClauses (varCount index : ℕ) : List RawClause :=
  let x := index
  let e := negationSlot varCount index 0
  let n := negationSlot varCount index 1
  let i := negationSlot varCount index 2
  let j := negationSlot varCount index 3
  [(x, i, n), (x, j, n), (e, i, j)]

/-- The positive clauses of the gadget of a signed triple. -/
def clauseClauses (varCount clauseCount index : ℕ)
    (triple : RawTriple) : List RawClause :=
  let x := literalSlot varCount triple.1
  let y := literalSlot varCount triple.2.1
  let z := literalSlot varCount triple.2.2
  let e₀ := clauseSlot varCount index 0 0
  let n₀ := clauseSlot varCount index 0 1
  let i₀ := clauseSlot varCount index 0 2
  let j₀ := clauseSlot varCount index 0 3
  let e₁ := clauseSlot varCount index 1 0
  let n₁ := clauseSlot varCount index 1 1
  let i₁ := clauseSlot varCount index 1 2
  let j₁ := clauseSlot varCount index 1 3
  let e₂ := clauseSlot varCount index 2 0
  let n₂ := clauseSlot varCount index 2 1
  let i₂ := clauseSlot varCount index 2 2
  let j₂ := clauseSlot varCount index 2 3
  [(x, i₀, n₀), (y, j₀, n₀), (e₀, i₀, j₀),
    (n₀, i₁, n₁), (n₀, j₁, n₁), (e₁, i₁, j₁),
    (n₁, i₂, n₂), (z, j₂, n₂), (e₂, i₂, j₂),
    (positiveVarCount varCount clauseCount - 2, n₂, n₂)]

/-- All positive clauses of the compiled formula. -/
def positiveClauses (varCount : ℕ)
    (clauses : List RawTriple) : List RawClause :=
  let count := clauses.length
  [(positiveVarCount varCount count - 2,
      positiveVarCount varCount count - 1,
      positiveVarCount varCount count - 1)] ++
    (List.range varCount).flatMap
      (negationClauses varCount) ++
    (clauses.mapIdx fun index triple =>
      clauseClauses varCount count index triple).flatten

/-- The numeric form of a signed literal. -/
def eraseLiteral {n : ℕ} (literal : Fin n × Bool) : RawLiteral :=
  (literal.1.val, literal.2)

/-- The numeric form of a signed triple. -/
def eraseTriple {n : ℕ}
    (triple : SignedTriple n) : RawTriple :=
  (eraseLiteral triple.1,
    eraseLiteral triple.2.1,
    eraseLiteral triple.2.2)

private theorem trueSlot_val (formula : SignedTripleCNF) :
    formula.trueSlot.val =
      positiveVarCount formula.varCount formula.clauses.length - 2 := by
  rfl

private theorem falseSlot_val (formula : SignedTripleCNF) :
    formula.falseSlot.val =
      positiveVarCount formula.varCount formula.clauses.length - 1 := by
  rfl

/-- The numeric negation clauses are the typed negation clauses. -/
theorem negationClauses_typed (formula : SignedTripleCNF)
    (index : Fin formula.varCount) :
    negationClauses formula.varCount index.val =
      (formula.negationClauses index).map
        OneInThreeWordProgram.rawClause := by
  rfl

/-- The numeric literal slot is the typed literal slot. -/
theorem literalSlot_typed (formula : SignedTripleCNF)
    (literal : Fin formula.varCount × Bool) :
    literalSlot formula.varCount (eraseLiteral literal) =
      (formula.literalSlot literal).val := by
  cases h : literal.2 <;>
    simp [literalSlot, SignedTripleCNF.literalSlot,
      SignedTripleCNF.inputSlot, SignedTripleCNF.negationSlot,
      negationSlot, eraseLiteral, h]

/-- The numeric clause clauses are the typed clause clauses. -/
theorem clauseClauses_typed (formula : SignedTripleCNF)
    (index : Fin formula.clauses.length) :
    clauseClauses formula.varCount formula.clauses.length
        index.val (eraseTriple (formula.clauseAt index)) =
      (formula.clauseClauses index).map
        OneInThreeWordProgram.rawClause := by
  simp [clauseClauses, SignedTripleCNF.clauseClauses,
    literalSlot_typed,
    SignedTripleCNF.clauseSlot, SignedTripleCNF.clauseAt,
    clauseSlot, eraseTriple,
    OneInThreeWordProgram.rawClause, trueSlot_val,
    positiveVarCount]

/-- The numeric positive clauses of a signed formula are the raw clauses of its positive formula. -/
theorem positiveClauses_typed (formula : SignedTripleCNF) :
    positiveClauses formula.varCount
        (formula.clauses.map eraseTriple) =
      formula.positiveFormula.clauses.map
        OneInThreeWordProgram.rawClause := by
  have hneg :
      (List.range formula.varCount).flatMap
          (negationClauses formula.varCount) =
        (List.ofFn (fun index : Fin formula.varCount =>
          formula.negationClauses index)).flatten.map
            OneInThreeWordProgram.rawClause := by
    rw [← List.map_coe_finRange_eq_range]
    simp only [List.ofFn_eq_map, List.flatMap_def,
      List.map_flatten, List.map_map, Function.comp_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro index _
    exact negationClauses_typed formula index
  have hclause :
      ((formula.clauses.map eraseTriple).mapIdx fun index triple =>
          clauseClauses formula.varCount formula.clauses.length
            index triple).flatten =
        (List.ofFn (fun index : Fin formula.clauses.length =>
          formula.clauseClauses index)).flatten.map
            OneInThreeWordProgram.rawClause := by
    rw [List.mapIdx_eq_ofFn]
    simp only [List.map_flatten, List.map_ofFn,
      List.getElem_map, List.length_map, Function.comp_def]
    apply congrArg List.flatten
    congr 1
    funext index
    simpa [SignedTripleCNF.clauseAt] using
      clauseClauses_typed formula index
  simpa [positiveClauses, SignedTripleCNF.positiveFormula,
    trueSlot_val, falseSlot_val, hneg, hclause,
    OneInThreeWordProgram.rawClause]

end SymPlGH.Problem.SignedTriplePositiveNumeric
