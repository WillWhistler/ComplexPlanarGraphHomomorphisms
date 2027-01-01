module

public import SymPlGH.Problem.Counting.CountingSignedTriplePositiveLocalProgram
public import SymPlGH.Problem.Counting.CountingUnaryCountTranscoder
public import SymPlGH.Complexity.Structured.UnaryMultiplication
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListSingleton

/-!
# Source-paid table writer for signed-triple positive clauses

The public unary source width and the physical clause frames pay for all
new variables and rows. The two repeated-occurrence pins are printed
literally. An indexed retained-row host supplies each clause's actual
position; no binary field controls the outer loop.
-/

@[expose] public section

namespace SymPlGH.Problem.SignedTriplePositiveRowsProgram

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SignedTriplePositiveNumeric

abbrev CountingSignedTriplePositiveRowsProgram.N := natBitEncoding
open CountingSignedTriplePositiveRowsProgram
noncomputable abbrev CountingSignedTriplePositiveRowsProgram.U := ThreeCNF.bitizedUnaryCountEncoding
abbrev CountingSignedTriplePositiveRowsProgram.F := unaryNatBitEncoding
abbrev CountingSignedTriplePositiveRowsProgram.L := prodBitEncoding N boolBitEncoding
abbrev CountingSignedTriplePositiveRowsProgram.T := prodBitEncoding L (prodBitEncoding L L)
abbrev CountingSignedTriplePositiveRowsProgram.C := prodBitEncoding N (prodBitEncoding N N)
abbrev CountingSignedTriplePositiveRowsProgram.CS := listBitEncoding C
abbrev CountingSignedTriplePositiveRowsProgram.TS := listBitEncoding T
noncomputable abbrev CountingSignedTriplePositiveRowsProgram.I := prodBitEncoding U TS
abbrev CountingSignedTriplePositiveRowsProgram.P := prodBitEncoding N N

noncomputable def CountingSignedTriplePositiveRowsProgram.sourceCount :
    Program (ℕ × List RawTriple) ℕ I U :=
  projectFirst U TS

noncomputable def sourceCountFramed :
    Program (ℕ × List RawTriple) ℕ I F :=
  PublicUnaryCount.toFramed.comp sourceCount

noncomputable def sourceCountBinary :
    Program (ℕ × List RawTriple) ℕ I N :=
  PublicUnaryCount.toBinary.comp sourceCount

noncomputable def CountingSignedTriplePositiveRowsProgram.triples :
    Program (ℕ × List RawTriple) (List RawTriple) I TS :=
  projectSecond U TS

noncomputable def clauseCountFramed :
    Program (ℕ × List RawTriple) ℕ I F :=
  (framedListLengthUnary T).comp triples

noncomputable def clauseCountBinary :
    Program (ℕ × List RawTriple) ℕ I N :=
  unaryToBinary.comp clauseCountFramed

noncomputable def binaryCounts :
    Program (ℕ × List RawTriple) (ℕ × ℕ) I P :=
  sourceCountBinary.fanout clauseCountBinary

noncomputable def scaledFramed
    (value : Program (ℕ × List RawTriple) ℕ I F)
    (factor : ℕ) :
    Program (ℕ × List RawTriple) ℕ I F :=
  mulUnary.comp
    (value.fanout (constant I F factor))

/-- The full target variable count, still physically unary. -/
noncomputable def positiveCountFramed :
    Program (ℕ × List RawTriple) ℕ I F :=
  addUnary.comp
    ((addUnary.comp
      ((addUnary.comp
        (sourceCountFramed.fanout
          (scaledFramed sourceCountFramed 4))).fanout
        (scaledFramed clauseCountFramed 12))).fanout
      (constant I F 2))

/-- `positiveCountFramed` computes `positiveVarCount`. -/
@[simp] theorem positiveCountFramed_run
    (varCount : ℕ) (clauses : List RawTriple) :
    positiveCountFramed.run (varCount, clauses) =
      positiveVarCount varCount clauses.length := by
  simp [positiveCountFramed, scaledFramed,
    sourceCountFramed, sourceCount, clauseCountFramed,
    triples, positiveVarCount]

/-- The polynomial-time program sending `(varCount, clauses)` to `positiveVarCount varCount
    clauses.length`. -/
noncomputable def positiveCountPublic :
    Program (ℕ × List RawTriple) ℕ I U :=
  PublicUnaryCount.FramedToPublic.toPublic.comp
    positiveCountFramed

/-- `positiveCountPublic` computes `positiveVarCount`. -/
@[simp] theorem positiveCountPublic_run
    (varCount : ℕ) (clauses : List RawTriple) :
    positiveCountPublic.run (varCount, clauses) =
      positiveVarCount varCount clauses.length := by
  simp [positiveCountPublic]

noncomputable def binaryScale
    (factor : ℕ)
    (value : Program (ℕ × List RawTriple) ℕ I N) :
    Program (ℕ × List RawTriple) ℕ I N :=
  multiplication.comp
    (value.fanout (constant I N factor))

noncomputable def CountingSignedTriplePositiveRowsProgram.trueSlot :
    Program (ℕ × List RawTriple) ℕ I N :=
  add.comp
    ((add.comp
      (sourceCountBinary.fanout
        (binaryScale 4 sourceCountBinary))).fanout
      (binaryScale 12 clauseCountBinary))

noncomputable def CountingSignedTriplePositiveRowsProgram.falseSlot :
    Program (ℕ × List RawTriple) ℕ I N :=
  successor.comp trueSlot

noncomputable def pinClause :
    Program (ℕ × List RawTriple) RawClause I C :=
  trueSlot.fanout (falseSlot.fanout falseSlot)

noncomputable def pinClauses :
    Program (ℕ × List RawTriple) (List RawClause) I CS :=
  (singletonFramedList C).comp pinClause

noncomputable def negationRows :
    Program (ℕ × List RawTriple) (List (List RawClause))
      I (listBitEncoding CS) :=
  (retainedWordRow
    SignedTriplePositiveLocalProgram.negationClauses).comp
      (sourceCountBinary.fanout
        (unaryRange.comp sourceCountFramed))

noncomputable def negationClauses_countingSignedTriplePositiveRowsProgram :
    Program (ℕ × List RawTriple) (List RawClause) I CS :=
  (flattenFramedList C).comp negationRows

noncomputable def clauseRows :
    Program (ℕ × List RawTriple) (List (List RawClause))
      I (listBitEncoding CS) :=
  (retainedWordRow
    SignedTriplePositiveLocalProgram.clauseClauses).comp
      (binaryCounts.fanout
        ((enumerateFramedList T).comp triples))

noncomputable def clauseClauses_countingSignedTriplePositiveRowsProgram :
    Program (ℕ × List RawTriple) (List RawClause) I CS :=
  (flattenFramedList C).comp clauseRows

/-- Physical full table writer over a public unary source count and
framed ordered signed triples. -/
noncomputable def positiveClauses :
    Program (ℕ × List RawTriple) (List RawClause) I CS :=
  (appendFramedList C).comp
    (((appendFramedList C).comp
      (pinClauses.fanout negationClauses_countingSignedTriplePositiveRowsProgram)).fanout
      clauseClauses_countingSignedTriplePositiveRowsProgram)

/-- The positive clauses program computes the positive clauses. -/
@[simp] theorem positiveClauses_run
    (varCount : ℕ) (clauses : List RawTriple) :
    positiveClauses.run (varCount, clauses) =
      SignedTriplePositiveNumeric.positiveClauses
        varCount clauses := by
  simp [positiveClauses, pinClauses, pinClause,
    trueSlot, falseSlot, negationClauses_countingSignedTriplePositiveRowsProgram,
    negationRows, clauseClauses_countingSignedTriplePositiveRowsProgram, clauseRows,
    binaryCounts, sourceCountBinary,
    sourceCountFramed, clauseCountBinary,
    clauseCountFramed, sourceCount, triples,
    binaryScale,
    SignedTriplePositiveNumeric.positiveClauses,
    SignedTriplePositiveNumeric.positiveVarCount]
  simp [List.flatMap_def, List.mapIdx_eq_ofFn,
    List.map_ofFn, Function.comp_def,
    SignedTriplePositiveLocalProgram.clauseClauses_run]

end SymPlGH.Problem.SignedTriplePositiveRowsProgram
