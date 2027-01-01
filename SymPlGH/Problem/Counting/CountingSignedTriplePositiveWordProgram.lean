module

public import SymPlGH.Problem.Counting.CountingSignedTriplePositiveRowsProgram
public import SymPlGH.Problem.Counting.CountingExactThreeRawCNFDeserializer

/-!
# Official source-word to positive one-in-three word

The program parses the genuine exact-width signed-three-CNF public word,
selects its ordered signed occurrences, writes the positive clause table,
and serializes the exact official one-in-three word. The input parser is
total on arbitrary raw numeric rows; equality with the typed target is
proved for the public exact-width source class.
-/

@[expose] public section

namespace SymPlGH.Problem.SignedTriplePositiveWordProgram

open SymPlGH.Statement
open SymPlGH.Bridge
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SignedTriplePositiveNumeric

abbrev CountingSignedTriplePositiveWordProgram.N := natBitEncoding
open CountingSignedTriplePositiveWordProgram
noncomputable abbrev CountingSignedTriplePositiveWordProgram.U := ThreeCNF.bitizedUnaryCountEncoding
abbrev CountingSignedTriplePositiveWordProgram.L := prodBitEncoding N boolBitEncoding
abbrev CountingSignedTriplePositiveWordProgram.R := listBitEncoding L
abbrev RS := listBitEncoding R
abbrev CountingSignedTriplePositiveWordProgram.T := prodBitEncoding L (prodBitEncoding L L)
abbrev CountingSignedTriplePositiveWordProgram.TS := listBitEncoding T
abbrev CountingSignedTriplePositiveWordProgram.C := prodBitEncoding N (prodBitEncoding N N)
abbrev CountingSignedTriplePositiveWordProgram.CS := listBitEncoding C
noncomputable abbrev RawFields_countingSignedTriplePositiveWordProgram := prodBitEncoding U RS
noncomputable abbrev TripleFields := prodBitEncoding U TS
noncomputable abbrev TargetFields := prodBitEncoding U CS

noncomputable def tripleFields :
    Program (ℕ × List (List RawLiteral))
      (ℕ × List RawTriple) RawFields_countingSignedTriplePositiveWordProgram TripleFields :=
  (Program.identity U).parallel
    SignedTripleRawRowProgram.rows

noncomputable def targetFields :
    Program (ℕ × List RawTriple)
      (ℕ × List RawClause) TripleFields TargetFields :=
  SignedTriplePositiveRowsProgram.positiveCountPublic.fanout
    SignedTriplePositiveRowsProgram.positiveClauses

/-- A checked structured program whose result is a *word*, including
the literal official brackets, commas, and unary target variable count. -/
noncomputable def word :
    Program (ℕ × List (List RawLiteral))
      (List Alphabet)
      ThreeCNF.bitizedRawFormulaFieldsEncoding
      alphabetWordBitEncoding :=
  OneInThreeWordProgram.word.comp
    (targetFields.comp
      (tripleFields.comp
        ThreeCNF.bitizedRawFormulaFieldsToCanonical))

/-- The positive word program writes the public word of the positive one-in-three formula compiled
    from the signed source. -/
@[simp] theorem word_run (fields : ℕ × List (List RawLiteral)) :
    word.run fields =
      OneInThreeWordProgram.word.run
        (positiveVarCount fields.1
            (fields.2.map SignedTripleRawRowProgram.rawTriple).length,
          SignedTriplePositiveNumeric.positiveClauses fields.1
            (fields.2.map SignedTripleRawRowProgram.rawTriple)) := by
  rcases fields with ⟨varCount, clauses⟩
  change OneInThreeWordProgram.word.run
      (targetFields.run
        (tripleFields.run
          (ThreeCNF.bitizedRawFormulaFieldsToCanonical.run
            (varCount, clauses)))) = _
  rw [ThreeCNF.bitizedRawFormulaFieldsToCanonical_run]
  simp [targetFields, tripleFields]

/-- On every exact-width typed source, the writer emits the target's
exact official positive one-in-three word. -/
theorem word_typed (formula : ThreeCNF.ExactThreeCNF) :
    word.run
      (formula.formula.varCount,
        formula.formula.clauses.map
          (List.map ThreeCNF.rawLiteral)) =
      formula.signedTripleView.positiveFormula.encode := by
  rw [word_run]
  have hrows := SignedTripleRawRowProgram.rows_typed formula
  simp only [SignedTripleRawRowProgram.rows_run] at hrows
  rw [hrows]
  have htable :=
    SignedTriplePositiveNumeric.positiveClauses_typed
      formula.signedTripleView
  have htable' :
      SignedTriplePositiveNumeric.positiveClauses
          formula.formula.varCount
          (formula.signedTripleView.clauses.map eraseTriple) =
        formula.signedTripleView.positiveFormula.clauses.map
          OneInThreeWordProgram.rawClause := by
    simpa [ThreeCNF.ExactThreeCNF.signedTripleView] using htable
  rw [htable']
  simpa [SignedTriplePositiveNumeric.positiveVarCount,
    SignedTripleCNF.positiveVarCount,
    SignedTripleCNF.positiveFormula,
    ThreeCNF.ExactThreeCNF.signedTripleView] using
    OneInThreeWordProgram.word_typed
      formula.signedTripleView.positiveFormula

/-- Erasing finite-bound proofs from the public exact-width source
preserves its complete official word. -/
theorem source_word_typed (formula : ThreeCNF.ExactThreeCNF) :
    ThreeCNF.rawFormulaFieldsStatementWord
      (formula.formula.varCount,
        formula.formula.clauses.map
          (List.map ThreeCNF.rawLiteral)) =
      formula.encode := by
  change ThreeCNF.rawCNFWord formula.formula.varCount
      (formula.formula.clauses.map
        (List.map ThreeCNF.rawLiteral)) =
        formula.formula.encode
  exact ThreeCNF.rawCNFWord_eq_encode formula.formula

end SymPlGH.Problem.SignedTriplePositiveWordProgram
