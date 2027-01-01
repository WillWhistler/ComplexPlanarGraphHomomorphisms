module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPUnaryProductFixedLookup
public import SymPlGH.Problem.CSPWholeFreeVariableScalar
public import SymPlGH.Complexity.Structured.IndexedRetainedWordRow

/-!
# Source-paid unary product occurrence factors

Each physical constraint scope is traversed in its stored port order.
The generated port index and the stored fixed-language label select a
pair of unary weights. The output retains the numeric variable ID, so
it can be folded once for each declared variable.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (data : FixedLanguageUnaryTensorData P language)

abbrev N_booleanCSPUnaryProductOccurrencePrinter := natBitEncoding
noncomputable abbrev BooleanCSPUnaryProductOccurrencePrinter.PairBits :=
  prodBitEncoding P.bitEncoding P.bitEncoding
open BooleanCSPUnaryProductOccurrencePrinter
noncomputable abbrev BooleanCSPUnaryProductOccurrencePrinter.OccurrenceBits :=
  prodBitEncoding N_booleanCSPUnaryProductOccurrencePrinter (PairBits P)

/-- For a fixed numeric label, port index and variable ID, print the
variable ID and the corresponding pair of fixed local weights. -/
noncomputable def fixedUnaryProductOccurrenceProgram :
    Program (ℕ × (ℕ × ℕ)) (ℕ × (P.K × P.K))
      (prodBitEncoding N_booleanCSPUnaryProductOccurrencePrinter (prodBitEncoding N_booleanCSPUnaryProductOccurrencePrinter N_booleanCSPUnaryProductOccurrencePrinter))
      (OccurrenceBits P) :=
  ((projectSecond N_booleanCSPUnaryProductOccurrencePrinter N_booleanCSPUnaryProductOccurrencePrinter).comp
    (projectSecond N_booleanCSPUnaryProductOccurrencePrinter (prodBitEncoding N_booleanCSPUnaryProductOccurrencePrinter N_booleanCSPUnaryProductOccurrencePrinter))).fanout
      ((fixedUnaryProductPairLookupProgram P language data).comp
        ((projectFirst N_booleanCSPUnaryProductOccurrencePrinter (prodBitEncoding N_booleanCSPUnaryProductOccurrencePrinter N_booleanCSPUnaryProductOccurrencePrinter)).fanout
          ((projectFirst N_booleanCSPUnaryProductOccurrencePrinter N_booleanCSPUnaryProductOccurrencePrinter).comp
            (projectSecond N_booleanCSPUnaryProductOccurrencePrinter (prodBitEncoding N_booleanCSPUnaryProductOccurrencePrinter N_booleanCSPUnaryProductOccurrencePrinter)))))

/-- The occurrence program pairs a variable with the looked-up factor pair. -/
@[simp] theorem fixedUnaryProductOccurrenceProgram_run
    (label port variableID : ℕ) :
    (fixedUnaryProductOccurrenceProgram P language data).run
      (label, (port, variableID)) =
      (variableID,
        (fixedUnaryProductPairLookupProgram P language data).run
          (label, port)) := rfl

/-- Print one ordered row of labelled port factors. The zero-based
port index is generated from physical scope frames. -/
noncomputable def fixedUnaryProductConstraintOccurrencesProgram :
    Program RawConstraint (List (ℕ × (P.K × P.K)))
      RawConstraint.bitEncoding
      (listBitEncoding (OccurrenceBits P)) :=
  (indexedRetainedWordRow
    (fixedUnaryProductOccurrenceProgram P language data)).comp
      (RawConstraint.labelProgram.fanout RawConstraint.scopeProgram)

/-- The constraint occurrences program lists the occurrences of a constraint. -/
@[simp] theorem fixedUnaryProductConstraintOccurrencesProgram_run
    (item : RawConstraint) :
    (fixedUnaryProductConstraintOccurrencesProgram P language data).run
      item =
      item.scope.mapIdx fun port variableID =>
        (variableID,
          (fixedUnaryProductPairLookupProgram P language data).run
            (item.label, port)) := by
  simp [fixedUnaryProductConstraintOccurrencesProgram]

/-- All local unary factors, in constraint and port order. -/
noncomputable def fixedUnaryProductAllOccurrencesProgram :
    Program RawInstance (List (ℕ × (P.K × P.K)))
      RawInstance.complexityBitEncoding
      (listBitEncoding (OccurrenceBits P)) :=
  (flattenFramedList (OccurrenceBits P)).comp
    ((mapFramedList
      (fixedUnaryProductConstraintOccurrencesProgram P language data)).comp
        RawInstance.constraintsFrameProgram)

/-- The all-occurrences program lists the occurrences of all constraints. -/
@[simp] theorem fixedUnaryProductAllOccurrencesProgram_run
    (code : RawInstance) :
    (fixedUnaryProductAllOccurrencesProgram P language data).run code =
      code.constraints.flatMap fun item =>
        item.scope.mapIdx fun port variableID =>
          (variableID,
            (fixedUnaryProductPairLookupProgram P language data).run
              (item.label, port)) := by
  change (code.constraints.map
    (fixedUnaryProductConstraintOccurrencesProgram P language data).run).flatten = _
  simp only [List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro item _
  exact fixedUnaryProductConstraintOccurrencesProgram_run P language data item

end SymPlGH.Bridge
