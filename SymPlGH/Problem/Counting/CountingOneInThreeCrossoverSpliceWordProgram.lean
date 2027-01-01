module

public import SymPlGH.Problem.Counting.CountingOneInThreeSpliceSiteProgram
public import SymPlGH.Complexity.Structured.FramedListAppend

/-!
# Physical public-word writer for a two-occurrence crossover splice

The input is a source-paid unary variable width, two binary occurrence
sites, and a canonical framed numeric clause table. Standard TM2
programs retrieve the two old variables, replace the selected slots,
construct the fixed twelve crossover clauses, append the two tables,
add fifteen to the unary width, and print the exact public formula
word. The theorem below identifies this output with the typed
parsimonious splice for every valid pair of sites.

This structured-input writer is not a parser from the official
positive-one-in-three formula word. Nor does it certify that the
larger incidence graph's embedding admits a crossing replacement.
-/

@[expose] public section

namespace SymPlGH.Problem.OneInThreeCrossoverSpliceWordProgram

open SymPlGH.Statement
open SymPlGH.Bridge
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open OneInThreeSpliceRaw

abbrev CountingOneInThreeCrossoverSpliceWordProgram.N := natBitEncoding
open CountingOneInThreeCrossoverSpliceWordProgram
noncomputable abbrev CountingOneInThreeCrossoverSpliceWordProgram.U := ThreeCNF.bitizedUnaryCountEncoding
abbrev CountingOneInThreeCrossoverSpliceWordProgram.Site := prodBitEncoding N N
abbrev CountingOneInThreeCrossoverSpliceWordProgram.Sites := prodBitEncoding Site Site
abbrev CountingOneInThreeCrossoverSpliceWordProgram.Triple := prodBitEncoding N Site
abbrev CountingOneInThreeCrossoverSpliceWordProgram.Rows := listBitEncoding Triple
noncomputable abbrev CountingOneInThreeCrossoverSpliceWordProgram.Source := prodBitEncoding U (prodBitEncoding Sites Rows)
abbrev CountingOneInThreeCrossoverSpliceWordProgram.B := alphabetWordBitEncoding

noncomputable def widthField :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      List (ℕ × ℕ × ℕ))) ℕ Source U :=
  projectFirst U (prodBitEncoding Sites Rows)

noncomputable def CountingOneInThreeCrossoverSpliceWordProgram.sourceFields :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      List (ℕ × ℕ × ℕ)))
      (((ℕ × ℕ) × (ℕ × ℕ)) × List (ℕ × ℕ × ℕ))
      Source (prodBitEncoding Sites Rows) :=
  projectSecond U (prodBitEncoding Sites Rows)

noncomputable def CountingOneInThreeCrossoverSpliceWordProgram.sitesField :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      List (ℕ × ℕ × ℕ)))
      ((ℕ × ℕ) × (ℕ × ℕ)) Source Sites :=
  (projectFirst Sites Rows).comp sourceFields

noncomputable def clausesField :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      List (ℕ × ℕ × ℕ)))
      (List (ℕ × ℕ × ℕ)) Source Rows :=
  (projectSecond Sites Rows).comp sourceFields

noncomputable def binaryWidth :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      List (ℕ × ℕ × ℕ))) ℕ Source N :=
  PublicUnaryCount.toBinary.comp widthField

noncomputable def oldContext :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      List (ℕ × ℕ × ℕ)))
      (ℕ × ((ℕ × ℕ) × (ℕ × ℕ)))
      Source (prodBitEncoding N Sites) :=
  binaryWidth.fanout sitesField

/-- Physical source clause row scan with the two sites retained. -/
noncomputable def oldRows :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      List (ℕ × ℕ × ℕ)))
      (List (ℕ × ℕ × ℕ)) Source Rows :=
  OneInThreeSpliceOldRowsProgram.rows.comp
    (oldContext.fanout clausesField)

/-- `oldRows` computes `spliceOldClauses`. -/
@[simp] theorem oldRows_run (n : ℕ)
    (first second : ℕ × ℕ)
    (clauses : List (ℕ × ℕ × ℕ)) :
    oldRows.run (n, ((first, second), clauses)) =
      spliceOldClauses n first second clauses := by
  simp [oldRows, oldContext, binaryWidth,
    widthField, sitesField, sourceFields, clausesField]

noncomputable def gadgetContext :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      List (ℕ × ℕ × ℕ)))
      (ℕ × (ℕ × ℕ)) Source Triple :=
  binaryWidth.fanout
    (OneInThreeSpliceSiteProgram.firstVariable.fanout
      OneInThreeSpliceSiteProgram.secondVariable)

/-- Physical construction of all twelve appended crossover rows. -/
noncomputable def gadgetRows :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      List (ℕ × ℕ × ℕ)))
      (List (ℕ × ℕ × ℕ)) Source Rows :=
  OneInThreeCrossoverRowsProgram.rows.comp gadgetContext

/-- `gadgetRows` computes `crossoverClauses`. -/
@[simp] theorem gadgetRows_run (n : ℕ)
    (first second : ℕ × ℕ)
    (clauses : List (ℕ × ℕ × ℕ)) :
    gadgetRows.run (n, ((first, second), clauses)) =
      crossoverClauses n
        (rawEntry (clauses[first.1]?.getD (0, 0, 0)) first.2)
        (rawEntry (clauses[second.1]?.getD (0, 0, 0)) second.2) := by
  simp [gadgetRows, gadgetContext, binaryWidth, widthField]

/-- Physically append the transformed old clauses and fixed crossover
clauses in the precise semantic order. -/
noncomputable def allRows :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      List (ℕ × ℕ × ℕ)))
      (List (ℕ × ℕ × ℕ)) Source Rows :=
  (appendFramedList Triple).comp (oldRows.fanout gadgetRows)

/-- `allRows` computes `spliceClauses`. -/
@[simp] theorem allRows_run (n : ℕ)
    (first second : ℕ × ℕ)
    (clauses : List (ℕ × ℕ × ℕ)) :
    allRows.run (n, ((first, second), clauses)) =
      spliceClauses n first second
        (rawEntry (clauses[first.1]?.getD (0, 0, 0)) first.2)
        (rawEntry (clauses[second.1]?.getD (0, 0, 0)) second.2)
        clauses := by
  simp [allRows, spliceClauses]

/-- The fifteen new variables are paid for by an actual unary-width
addition machine. -/
noncomputable def enlargedWidth :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      List (ℕ × ℕ × ℕ))) ℕ Source U :=
  PublicUnaryCount.addPublicUnary.comp
    (widthField.fanout (constant Source U 15))

/-- The enlarged width is `n + 15`. -/
@[simp] theorem enlargedWidth_run (n : ℕ)
    (first second : ℕ × ℕ)
    (clauses : List (ℕ × ℕ × ℕ)) :
    enlargedWidth.run (n, ((first, second), clauses)) =
      n + 15 := by
  simp [enlargedWidth, widthField]

/-- Complete checked standard-TM2 writer for the official formula
word on source-paid structured input. -/
noncomputable def word :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      List (ℕ × ℕ × ℕ)))
      (List Alphabet) Source B :=
  OneInThreeWordProgram.word.comp
    (enlargedWidth.fanout allRows)

/-- The splice word program writes the public word of the formula with the two-occurrence crossover
    splice. -/
@[simp] theorem word_run (n : ℕ)
    (first second : ℕ × ℕ)
    (clauses : List (ℕ × ℕ × ℕ)) :
    word.run (n, ((first, second), clauses)) =
      OneInThreeWordProgram.word.run
        (n + 15,
          spliceClauses n first second
            (rawEntry (clauses[first.1]?.getD (0, 0, 0)) first.2)
            (rawEntry (clauses[second.1]?.getD (0, 0, 0)) second.2)
            clauses) := by
  simp [word]

/-- For every typed formula and two valid occurrence sites, the
physically written word is the official word of the parsimonious
formula-level crossover splice. -/
theorem word_typed
    (formula : PositiveOneInThreeCNF)
    (first second : formula.OccurrenceSite) :
    word.run
      (formula.varCount,
        ((rawSite first, rawSite second),
          formula.clauses.map OneInThreeWordProgram.rawClause)) =
      (formula.spliceCrossover first second).encode := by
  rw [word_run]
  have hx := OneInThreeSpliceSiteProgram.firstVariable_typed
    formula first second
  have hy := OneInThreeSpliceSiteProgram.secondVariable_typed
    formula first second
  simp only [OneInThreeSpliceSiteProgram.firstVariable_run] at hx
  simp only [OneInThreeSpliceSiteProgram.secondVariable_run] at hy
  rw [hx, hy]
  exact splice_word_typed formula first second

end SymPlGH.Problem.OneInThreeCrossoverSpliceWordProgram
