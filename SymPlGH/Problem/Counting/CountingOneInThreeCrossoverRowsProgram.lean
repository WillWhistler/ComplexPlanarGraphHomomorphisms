module

public import SymPlGH.Problem.Counting.CountingOneInThreeCrossoverSpliceRaw
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Physical twelve-row crossover table

Given canonical binary `n,x,y`, a fixed framed twelve-clause template
is mapped by a standard TM2. Template indices `0,1` become old
variables `x,y`; template indices `2–16` become `n,...,n+14`.
-/

@[expose] public section

namespace SymPlGH.Problem.OneInThreeCrossoverRowsProgram

open SymPlGH.Complexity.Structured
open OneInThreeSpliceRaw

abbrev CountingOneInThreeCrossoverRowsProgram.N := natBitEncoding
open CountingOneInThreeCrossoverRowsProgram
abbrev CountingOneInThreeCrossoverRowsProgram.Pair := prodBitEncoding N N
abbrev CountingOneInThreeCrossoverRowsProgram.Triple := prodBitEncoding N Pair
abbrev CountingOneInThreeCrossoverRowsProgram.Context := prodBitEncoding N Pair
abbrev IndexInput := prodBitEncoding Context N
abbrev CountingOneInThreeCrossoverRowsProgram.ClauseInput := prodBitEncoding Context Triple
abbrev CountingOneInThreeCrossoverRowsProgram.Rows := listBitEncoding Triple

noncomputable def CountingOneInThreeCrossoverRowsProgram.contextField :
    Program ((ℕ × (ℕ × ℕ)) × ℕ) (ℕ × (ℕ × ℕ))
      IndexInput Context :=
  projectFirst Context N

noncomputable def indexField :
    Program ((ℕ × (ℕ × ℕ)) × ℕ) ℕ IndexInput N :=
  projectSecond Context N

noncomputable def CountingOneInThreeCrossoverRowsProgram.nField :
    Program ((ℕ × (ℕ × ℕ)) × ℕ) ℕ IndexInput N :=
  (projectFirst N Pair).comp contextField

noncomputable def xyField :
    Program ((ℕ × (ℕ × ℕ)) × ℕ) (ℕ × ℕ)
      IndexInput Pair :=
  (projectSecond N Pair).comp contextField

noncomputable def xField :
    Program ((ℕ × (ℕ × ℕ)) × ℕ) ℕ IndexInput N :=
  (projectFirst N N).comp xyField

noncomputable def yField :
    Program ((ℕ × (ℕ × ℕ)) × ℕ) ℕ IndexInput N :=
  (projectSecond N N).comp xyField

noncomputable def isIndex (fixed : ℕ) :
    Program ((ℕ × (ℕ × ℕ)) × ℕ) Bool
      IndexInput boolBitEncoding :=
  equal.comp
    (indexField.fanout (constant IndexInput N fixed))

noncomputable def CountingOneInThreeCrossoverRowsProgram.shifted :
    Program ((ℕ × (ℕ × ℕ)) × ℕ) ℕ IndexInput N :=
  add.comp
    (nField.fanout
      (subtract.comp
        (indexField.fanout (constant IndexInput N 2))))

/-- Physical variable map from the fixed template to the enlarged
formula, including the two old boundary variables. -/
noncomputable def variableMap :
    Program ((ℕ × (ℕ × ℕ)) × ℕ) ℕ IndexInput N :=
  (selectByBool N).comp
    ((isIndex 0).fanout
      (xField.fanout
        ((selectByBool N).comp
          ((isIndex 1).fanout (yField.fanout shifted)))))

/-- `variableMap` computes `crossoverVariable`. -/
@[simp] theorem variableMap_run (n x y index : ℕ) :
    variableMap.run ((n, (x, y)), index) =
      crossoverVariable n x y index := by
  simp [variableMap, crossoverVariable, shifted, isIndex,
    xField, yField, nField, indexField, contextField, xyField]

noncomputable def clauseContext :
    Program ((ℕ × (ℕ × ℕ)) × (ℕ × ℕ × ℕ))
      (ℕ × (ℕ × ℕ)) ClauseInput Context :=
  projectFirst Context Triple

noncomputable def CountingOneInThreeCrossoverRowsProgram.clauseField :
    Program ((ℕ × (ℕ × ℕ)) × (ℕ × ℕ × ℕ))
      (ℕ × ℕ × ℕ) ClauseInput Triple :=
  projectSecond Context Triple

noncomputable def CountingOneInThreeCrossoverRowsProgram.firstIndex :
    Program ((ℕ × (ℕ × ℕ)) × (ℕ × ℕ × ℕ))
      ℕ ClauseInput N :=
  (projectFirst N Pair).comp clauseField

noncomputable def remainingIndices :
    Program ((ℕ × (ℕ × ℕ)) × (ℕ × ℕ × ℕ))
      (ℕ × ℕ) ClauseInput Pair :=
  (projectSecond N Pair).comp clauseField

noncomputable def CountingOneInThreeCrossoverRowsProgram.secondIndex :
    Program ((ℕ × (ℕ × ℕ)) × (ℕ × ℕ × ℕ))
      ℕ ClauseInput N :=
  (projectFirst N N).comp remainingIndices

noncomputable def thirdIndex :
    Program ((ℕ × (ℕ × ℕ)) × (ℕ × ℕ × ℕ))
      ℕ ClauseInput N :=
  (projectSecond N N).comp remainingIndices

/-- Map all three occurrences of one fixed clause. -/
noncomputable def clause :
    Program ((ℕ × (ℕ × ℕ)) × (ℕ × ℕ × ℕ))
      (ℕ × ℕ × ℕ) ClauseInput Triple :=
  (variableMap.comp (clauseContext.fanout firstIndex)).fanout
    ((variableMap.comp (clauseContext.fanout secondIndex)).fanout
      (variableMap.comp (clauseContext.fanout thirdIndex)))

/-- The clause program writes the rows of a clause. -/
@[simp] theorem clause_run (n x y : ℕ)
    (entry : ℕ × ℕ × ℕ) :
    clause.run ((n, (x, y)), entry) =
      crossoverClause n x y entry := by
  rcases entry with ⟨a, b, c⟩
  simp [clause, crossoverClause, clauseContext, clauseField,
    firstIndex, secondIndex, thirdIndex, remainingIndices]

/-- A fixed template physically printed and then mapped under the
retained numeric context. -/
noncomputable def rows :
    Program (ℕ × (ℕ × ℕ)) (List (ℕ × ℕ × ℕ))
      Context Rows :=
  (retainedWordRow clause).comp
    ((Program.identity Context).fanout
      (constant Context Rows fixedCrossoverClauses))

/-- The rows program prints the twelve crossover clauses for `n, x, y`. -/
@[simp] theorem rows_run (n x y : ℕ) :
    rows.run (n, (x, y)) = crossoverClauses n x y := by
  simp [rows, crossoverClauses]

end SymPlGH.Problem.OneInThreeCrossoverRowsProgram
