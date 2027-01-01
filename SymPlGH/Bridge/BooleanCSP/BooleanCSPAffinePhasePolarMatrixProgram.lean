module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPAffinePhaseStrictEvents
public import SymPlGH.Complexity.Structured.BooleanCurveEventTable
public import SymPlGH.Complexity.Structured.UnaryRange

/-!
# Source-paid global affine polar matrix

Each matrix cell scans the full framed ordered-polar event row and
XORs the events whose numeric variable IDs match the requested row
and column. Two unary source-range traversals print a square matrix
in row-major order. The physical variable-count field is unary, so
the output area is paid by the input word.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)
    {ι : P.K} (tables : FixedLanguageAffinePhaseTables P language ι)

abbrev N_booleanCSPAffinePhasePolarMatrixProgram := natBitEncoding
private abbrev NN := prodBitEncoding N_booleanCSPAffinePhasePolarMatrixProgram N_booleanCSPAffinePhasePolarMatrixProgram
abbrev Events := listBitEncoding indexedBooleanPairRowEncoding
abbrev BooleanCSPAffinePhasePolarMatrixProgram.Vars := listBitEncoding N_booleanCSPAffinePhasePolarMatrixProgram
open BooleanCSPAffinePhasePolarMatrixProgram

/-- XOR all physically printed polar events at one ordered pair of
declared variable IDs. -/
noncomputable def fixedAffineGlobalPolarCellProgram :
    Program ((List IndexedBooleanPairRow × ℕ) × ℕ) Bool
      (prodBitEncoding (prodBitEncoding Events N_booleanCSPAffinePhasePolarMatrixProgram) N_booleanCSPAffinePhasePolarMatrixProgram)
      boolBitEncoding := by
  let source := prodBitEncoding (prodBitEncoding Events N_booleanCSPAffinePhasePolarMatrixProgram) N_booleanCSPAffinePhasePolarMatrixProgram
  let retained := projectFirst (prodBitEncoding Events N_booleanCSPAffinePhasePolarMatrixProgram) N_booleanCSPAffinePhasePolarMatrixProgram
  let events := (projectFirst Events N_booleanCSPAffinePhasePolarMatrixProgram).comp retained
  let first := (projectSecond Events N_booleanCSPAffinePhasePolarMatrixProgram).comp retained
  let second := projectSecond (prodBitEncoding Events N_booleanCSPAffinePhasePolarMatrixProgram) N_booleanCSPAffinePhasePolarMatrixProgram
  let position := first.fanout second
  exact booleanCurveEventParityProgram.comp
    (position.fanout events)

/-- The polar cell program reads one entry of the global polar matrix from the pair events. -/
@[simp] theorem fixedAffineGlobalPolarCellProgram_run
    (events : List IndexedBooleanPairRow) (first second : ℕ) :
    fixedAffineGlobalPolarCellProgram.run
      ((events, first), second) =
        booleanCurveEventParity events (first, second) := rfl

/-- Scan all column IDs for one retained row ID and physical event
list. -/
noncomputable def fixedAffineGlobalPolarRowProgram :
    Program ((List IndexedBooleanPairRow × List ℕ) × ℕ)
      (List Bool)
      (prodBitEncoding (prodBitEncoding Events Vars) N_booleanCSPAffinePhasePolarMatrixProgram)
      (listBitEncoding boolBitEncoding) := by
  let source := prodBitEncoding (prodBitEncoding Events Vars) N_booleanCSPAffinePhasePolarMatrixProgram
  let retained := projectFirst (prodBitEncoding Events Vars) N_booleanCSPAffinePhasePolarMatrixProgram
  let events := (projectFirst Events Vars).comp retained
  let columns := (projectSecond Events Vars).comp retained
  let first := projectSecond (prodBitEncoding Events Vars) N_booleanCSPAffinePhasePolarMatrixProgram
  let innerInput := (events.fanout first).fanout columns
  exact (retainedWordRow fixedAffineGlobalPolarCellProgram).comp
    innerInput

/-- The global polar row program lists the event parities of `first` with each column. -/
@[simp] theorem fixedAffineGlobalPolarRowProgram_run
    (events : List IndexedBooleanPairRow)
    (columns : List ℕ) (first : ℕ) :
    fixedAffineGlobalPolarRowProgram.run
      ((events, columns), first) =
        columns.map fun second =>
          booleanCurveEventParity events (first, second) := rfl

/-- Complete Boolean polar matrix from the charged numeric CSP
source. Both row and column ranges are generated from the declared
unary variable bound. -/
noncomputable def fixedAffineGlobalPolarMatrixProgram :
    Program RawInstance BooleanMatrix
      RawInstance.complexityBitEncoding
      booleanMatrixEncoding :=
  (retainedWordRow fixedAffineGlobalPolarRowProgram).comp
    (((fixedAffineAllPolarEventsProgram P language tables).fanout
      (unaryRange.comp RawInstance.variableCountUnaryProgram)).fanout
        (unaryRange.comp RawInstance.variableCountUnaryProgram))

/-- The polar matrix program lists the global polar matrix row by row over the variables. -/
@[simp] theorem fixedAffineGlobalPolarMatrixProgram_run
    (code : RawInstance) :
    (fixedAffineGlobalPolarMatrixProgram P language tables).run code =
      (List.range code.variableCount).map fun first =>
        (List.range code.variableCount).map fun second =>
          booleanCurveEventParity
            ((fixedAffineAllPolarEventsProgram
              P language tables).run code) (first, second) := by
  simp [fixedAffineGlobalPolarMatrixProgram]

end SymPlGH.Bridge
