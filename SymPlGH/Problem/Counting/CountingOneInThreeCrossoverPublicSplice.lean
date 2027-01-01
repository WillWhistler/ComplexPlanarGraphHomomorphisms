module

public import SymPlGH.Problem.Counting.CountingOneInThreePublicClauseParser
public import SymPlGH.Problem.Counting.CountingOneInThreeCrossoverSpliceWordProgram

/-!
# Public-input crossover splice with supplied occurrence sites

The first stage parses the exact positive-one-in-three public formula
word into its unary width and framed numeric clauses. Two supplied
binary occurrence sites are then routed to the checked physical splice
writer. On typed in-range sites, the output is exactly the official
word of the parsimonious formula splice. This is an exact reduction
component; the crossing sites are inputs.
-/

@[expose] public section

namespace SymPlGH.Problem.OneInThreeCrossoverPublicSplice

open SymPlGH.Statement
open SymPlGH.Bridge
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open OneInThreePublicEncoding
open OneInThreeSpliceRaw

abbrev CountingOneInThreeCrossoverPublicSplice.N := natBitEncoding
open CountingOneInThreeCrossoverPublicSplice
noncomputable abbrev CountingOneInThreeCrossoverPublicSplice.U := ThreeCNF.bitizedUnaryCountEncoding
abbrev CountingOneInThreeCrossoverPublicSplice.Site := prodBitEncoding N N
abbrev CountingOneInThreeCrossoverPublicSplice.Sites := prodBitEncoding Site Site
abbrev CountingOneInThreeCrossoverPublicSplice.Triple := prodBitEncoding N Site
abbrev CountingOneInThreeCrossoverPublicSplice.Rows := listBitEncoding Triple
noncomputable abbrev CountingOneInThreeCrossoverPublicSplice.Parsed := prodBitEncoding U Rows
noncomputable abbrev CountingOneInThreeCrossoverPublicSplice.Input := prodBitEncoding Sites bitizedFields
noncomputable abbrev CountingOneInThreeCrossoverPublicSplice.Source := prodBitEncoding U (prodBitEncoding Sites Rows)
abbrev CountingOneInThreeCrossoverPublicSplice.B := alphabetWordBitEncoding

/-- The outer public pair scanner separates the unary count from the
nested clause table; the latter is parsed into canonical triple frames. -/
noncomputable def formulaFields :
    Program (ℕ × List (ℕ × ℕ × ℕ))
      (ℕ × List (ℕ × ℕ × ℕ)) bitizedFields Parsed :=
  ((Program.identity U).parallel
    OneInThreePublicClauseParser.clauses).comp
      (OneInThreePublicPairParser.pairFields
        ThreeCNF.encodeUnaryCount clauseTableWord
        ThreeCNF.encodeUnaryCount_injective
        clauseTableWord_injective
        (by intro count
            simp [ThreeCNF.encodeUnaryCount]))

/-- The formula fields program returns its input unchanged. -/
@[simp] theorem formulaFields_run
    (n : ℕ) (clauses : List (ℕ × ℕ × ℕ)) :
    formulaFields.run (n, clauses) = (n, clauses) := by
  change (n, OneInThreePublicClauseParser.clauses.run clauses) =
    (n, clauses)
  rw [OneInThreePublicClauseParser.clauses_run]

/-- Parse the public formula while retaining both supplied site pairs,
then route the fields into the structured-input splice writer. -/
noncomputable def source :
    Program (((ℕ × ℕ) × (ℕ × ℕ)) ×
      (ℕ × List (ℕ × ℕ × ℕ)))
      (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
        List (ℕ × ℕ × ℕ))) Input Source := by
  let parsed := (Program.identity Sites).parallel formulaFields
  let parseOutput := prodBitEncoding Sites Parsed
  let sites := projectFirst Sites Parsed
  let fields := projectSecond Sites Parsed
  let width := (projectFirst U Rows).comp fields
  let clauses := (projectSecond U Rows).comp fields
  exact (width.fanout (sites.fanout clauses)).comp parsed

/-- The source program rearranges the input. -/
@[simp] theorem source_run
    (first second : ℕ × ℕ) (n : ℕ)
    (clauses : List (ℕ × ℕ × ℕ)) :
    source.run ((first, second), (n, clauses)) =
      (n, ((first, second), clauses)) := by
  simp [source, formulaFields_run]

/-- Complete public-input standard-TM2 crossover-splice writer with
two explicitly supplied binary occurrence sites. -/
noncomputable def word :
    Program (((ℕ × ℕ) × (ℕ × ℕ)) ×
      (ℕ × List (ℕ × ℕ × ℕ)))
      (List Alphabet) Input B :=
  OneInThreeCrossoverSpliceWordProgram.word.comp source

/-- The splice program writes the public word of the formula with a crossover spliced at the two
    occurrence sites. -/
@[simp] theorem word_run
    (first second : ℕ × ℕ) (n : ℕ)
    (clauses : List (ℕ × ℕ × ℕ)) :
    word.run ((first, second), (n, clauses)) =
      OneInThreeCrossoverSpliceWordProgram.word.run
        (n, ((first, second), clauses)) := by
  simp [word]

/-- The parser/writer computes exactly the typed parsimonious splice,
starting with the formula's official public encoding and valid sites. -/
theorem word_typed
    (formula : PositiveOneInThreeCNF)
    (first second : formula.OccurrenceSite) :
    word.run
      ((rawSite first, rawSite second),
        (formula.varCount,
          formula.clauses.map OneInThreeWordProgram.rawClause)) =
      (formula.spliceCrossover first second).encode := by
  rw [word_run]
  exact OneInThreeCrossoverSpliceWordProgram.word_typed
    formula first second

end SymPlGH.Problem.OneInThreeCrossoverPublicSplice
