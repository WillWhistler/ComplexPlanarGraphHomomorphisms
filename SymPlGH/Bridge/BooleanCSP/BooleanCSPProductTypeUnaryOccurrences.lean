module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPProductTypeUnaryLookup
public import SymPlGH.Problem.CSPWholeFreeVariableScalar
public import SymPlGH.Complexity.Structured.IndexedRetainedWordRow

/-!
# Source-paid unary occurrences for product-type Boolean CSPs

Each physical constraint scope is traversed in its stored port order.
The generated port index and stored fixed-language label select a
pair of unary weights. The numeric variable ID is retained so the
factors can later be multiplied separately at each source variable.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (data : FixedLanguageProductTypeData P language)

abbrev N_booleanCSPProductTypeUnaryOccurrences := natBitEncoding
noncomputable abbrev BooleanCSPProductTypeUnaryOccurrences.PairBits :=
  prodBitEncoding P.bitEncoding P.bitEncoding
open BooleanCSPProductTypeUnaryOccurrences
noncomputable abbrev BooleanCSPProductTypeUnaryOccurrences.OccurrenceBits :=
  prodBitEncoding N_booleanCSPProductTypeUnaryOccurrences (PairBits P)

/-- One physical port occurrence with selected fixed unary weights. -/
noncomputable def fixedProductTypeUnaryOccurrenceProgram :
    Program (ℕ × (ℕ × ℕ)) (ℕ × (P.K × P.K))
      (prodBitEncoding N_booleanCSPProductTypeUnaryOccurrences (prodBitEncoding N_booleanCSPProductTypeUnaryOccurrences N_booleanCSPProductTypeUnaryOccurrences))
      (OccurrenceBits P) :=
  ((projectSecond N_booleanCSPProductTypeUnaryOccurrences N_booleanCSPProductTypeUnaryOccurrences).comp
    (projectSecond N_booleanCSPProductTypeUnaryOccurrences (prodBitEncoding N_booleanCSPProductTypeUnaryOccurrences N_booleanCSPProductTypeUnaryOccurrences))).fanout
      ((fixedProductTypeUnaryPairLookupProgram P language data).comp
        ((projectFirst N_booleanCSPProductTypeUnaryOccurrences (prodBitEncoding N_booleanCSPProductTypeUnaryOccurrences N_booleanCSPProductTypeUnaryOccurrences)).fanout
          ((projectFirst N_booleanCSPProductTypeUnaryOccurrences N_booleanCSPProductTypeUnaryOccurrences).comp
            (projectSecond N_booleanCSPProductTypeUnaryOccurrences (prodBitEncoding N_booleanCSPProductTypeUnaryOccurrences N_booleanCSPProductTypeUnaryOccurrences)))))

/-- The unary occurrence program pairs a variable with the looked-up unary pair. -/
@[simp] theorem fixedProductTypeUnaryOccurrenceProgram_run
    (label port variableID : ℕ) :
    (fixedProductTypeUnaryOccurrenceProgram P language data).run
      (label, (port, variableID)) =
      (variableID,
        (fixedProductTypeUnaryPairLookupProgram
          P language data).run (label, port)) := rfl

/-- Ordered unary factors at all ports of one physical constraint. -/
noncomputable def fixedProductTypeConstraintUnaryOccurrencesProgram :
    Program RawConstraint (List (ℕ × (P.K × P.K)))
      RawConstraint.bitEncoding
      (listBitEncoding (OccurrenceBits P)) :=
  (indexedRetainedWordRow
    (fixedProductTypeUnaryOccurrenceProgram P language data)).comp
      (RawConstraint.labelProgram.fanout RawConstraint.scopeProgram)

/-- The unary occurrences program lists the unary occurrences of a constraint. -/
@[simp] theorem fixedProductTypeConstraintUnaryOccurrencesProgram_run
    (item : RawConstraint) :
    (fixedProductTypeConstraintUnaryOccurrencesProgram
      P language data).run item =
      item.scope.mapIdx fun port variableID =>
        (variableID,
          (fixedProductTypeUnaryPairLookupProgram
            P language data).run (item.label, port)) := by
  simp [fixedProductTypeConstraintUnaryOccurrencesProgram]

/-- All physically selected unary factors, ordered by source
constraint and then by local port. -/
noncomputable def fixedProductTypeAllUnaryOccurrencesProgram :
    Program RawInstance (List (ℕ × (P.K × P.K)))
      RawInstance.complexityBitEncoding
      (listBitEncoding (OccurrenceBits P)) :=
  (flattenFramedList (OccurrenceBits P)).comp
    ((mapFramedList
      (fixedProductTypeConstraintUnaryOccurrencesProgram
        P language data)).comp
        RawInstance.constraintsFrameProgram)

/-- The all-occurrences program lists the unary occurrences of all constraints. -/
@[simp] theorem fixedProductTypeAllUnaryOccurrencesProgram_run
    (code : RawInstance) :
    (fixedProductTypeAllUnaryOccurrencesProgram
      P language data).run code =
      code.constraints.flatMap fun item =>
        item.scope.mapIdx fun port variableID =>
          (variableID,
            (fixedProductTypeUnaryPairLookupProgram
              P language data).run (item.label, port)) := by
  change (code.constraints.map
    (fixedProductTypeConstraintUnaryOccurrencesProgram
      P language data).run).flatten = _
  simp only [List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro item _
  exact fixedProductTypeConstraintUnaryOccurrencesProgram_run
    P language data item

end SymPlGH.Bridge
