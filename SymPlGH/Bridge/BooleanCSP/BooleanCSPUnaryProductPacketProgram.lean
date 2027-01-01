module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPUnaryProductOccurrencePrinter
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.UnaryRange
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Statement.FieldListProductProgram

/-!
# Source-paid unary product packet

The physical CSP code determines all local factors. For each declared
variable, a framed scan of the complete occurrence list selects its
factors and multiplies each Boolean coordinate. A separate framed scan
multiplies the fixed scalar selected by every constraint label.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (data : FixedLanguageUnaryTensorData P language)

abbrev N_booleanCSPUnaryProductPacketProgram := natBitEncoding
noncomputable abbrev BooleanCSPUnaryProductPacketProgram.K := P.bitEncoding
open BooleanCSPUnaryProductPacketProgram
noncomputable abbrev BooleanCSPUnaryProductPacketProgram.PairBits := prodBitEncoding (K P) (K P)
noncomputable abbrev BooleanCSPUnaryProductPacketProgram.OccurrenceBits := prodBitEncoding N_booleanCSPUnaryProductPacketProgram (PairBits P)
noncomputable abbrev OccurrenceListBits :=
  listBitEncoding (OccurrenceBits P)
noncomputable abbrev BooleanCSPUnaryProductPacketProgram.PairListBits := listBitEncoding (PairBits P)

/-- Select the local factor pair exactly when its stored variable ID
matches the current variable. Every other occurrence contributes
the multiplicative identity to both coordinates. -/
noncomputable def fixedUnaryProductSelectedOccurrenceProgram :
    Program (ℕ × (ℕ × (P.K × P.K))) (P.K × P.K)
      (prodBitEncoding N_booleanCSPUnaryProductPacketProgram (OccurrenceBits P)) (PairBits P) := by
  let input := prodBitEncoding N_booleanCSPUnaryProductPacketProgram (OccurrenceBits P)
  let vertex := projectFirst N_booleanCSPUnaryProductPacketProgram (OccurrenceBits P)
  let occurrence := projectSecond N_booleanCSPUnaryProductPacketProgram (OccurrenceBits P)
  let occurrenceVertex :=
    (projectFirst N_booleanCSPUnaryProductPacketProgram (PairBits P)).comp occurrence
  let occurrenceWeights :=
    (projectSecond N_booleanCSPUnaryProductPacketProgram (PairBits P)).comp occurrence
  let condition := equal.comp (vertex.fanout occurrenceVertex)
  let one := constant input (PairBits P) (1, 1)
  exact (selectByBool (PairBits P)).comp
    (condition.fanout (occurrenceWeights.fanout one))

/-- The selected occurrence program keeps the weights of occurrences at the vertex. -/
@[simp] theorem fixedUnaryProductSelectedOccurrenceProgram_run
    (vertex occurrenceVertex : ℕ) (weights : P.K × P.K) :
    (fixedUnaryProductSelectedOccurrenceProgram P).run
      (vertex, (occurrenceVertex, weights)) =
        if occurrenceVertex = vertex then weights else (1, 1) := by
  simp [fixedUnaryProductSelectedOccurrenceProgram, eq_comm]

/-- Multiply the two coordinates of a printed factor-pair row. -/
noncomputable def fixedUnaryProductPairRowProductProgram :
    Program (List (P.K × P.K)) (P.K × P.K)
      (PairListBits P) (PairBits P) := by
  let left := P.fieldListProduct.comp
    (mapFramedList (projectFirst (K P) (K P)))
  let right := P.fieldListProduct.comp
    (mapFramedList (projectSecond (K P) (K P)))
  exact left.fanout right

/-- The pair row product program multiplies the weight pairs coordinatewise. -/
@[simp] theorem fixedUnaryProductPairRowProductProgram_run
    (weights : List (P.K × P.K)) :
    (fixedUnaryProductPairRowProductProgram P).run weights =
      ((weights.map Prod.fst).prod,
        (weights.map Prod.snd).prod) := rfl

/-- Product of all occurrence factors attached to one declared
numeric variable, at both Boolean colours. -/
noncomputable def fixedUnaryProductVariableWeightsProgram :
    Program (List (ℕ × (P.K × P.K)) × ℕ) (P.K × P.K)
      (prodBitEncoding (OccurrenceListBits P) N_booleanCSPUnaryProductPacketProgram) (PairBits P) :=
  (fixedUnaryProductPairRowProductProgram P).comp
    ((retainedWordRow
      (fixedUnaryProductSelectedOccurrenceProgram P)).comp
        (swapProduct (OccurrenceListBits P) N_booleanCSPUnaryProductPacketProgram))

/-- The variable weights program multiplies the unary weights at one vertex. -/
@[simp] theorem fixedUnaryProductVariableWeightsProgram_run
    (occurrences : List (ℕ × (P.K × P.K))) (vertex : ℕ) :
    (fixedUnaryProductVariableWeightsProgram P).run
      (occurrences, vertex) =
      (((occurrences.map fun occurrence =>
          if occurrence.1 = vertex then occurrence.2.1 else 1).prod),
       ((occurrences.map fun occurrence =>
          if occurrence.1 = vertex then occurrence.2.2 else 1).prod)) := by
  simp only [fixedUnaryProductVariableWeightsProgram,
    Program.comp_run, swapProduct_run, retainedWordRow_run,
    fixedUnaryProductPairRowProductProgram_run,
    List.map_map, Function.comp_def, Prod.mk.injEq]
  constructor
  · congr 1
    apply List.map_congr_left
    rintro ⟨occurrenceVertex, weights⟩ _
    simp [fixedUnaryProductSelectedOccurrenceProgram_run]
    split_ifs <;> rfl
  · congr 1
    apply List.map_congr_left
    rintro ⟨occurrenceVertex, weights⟩ _
    simp [fixedUnaryProductSelectedOccurrenceProgram_run]
    split_ifs <;> rfl

/-- Print one two-coordinate weight for every variable in the
physically declared unary variable range. -/
noncomputable def fixedUnaryProductAllVariableWeightsProgram :
    Program RawInstance (List (P.K × P.K))
      RawInstance.complexityBitEncoding (PairListBits P) :=
  (retainedWordRow
    (fixedUnaryProductVariableWeightsProgram P)).comp
      ((fixedUnaryProductAllOccurrencesProgram P language data).fanout
        (unaryRange.comp RawInstance.variableCountUnaryProgram))

/-- The variable weights program computes the weight pair of each variable. -/
@[simp] theorem fixedUnaryProductAllVariableWeightsProgram_run
    (code : RawInstance) :
    (fixedUnaryProductAllVariableWeightsProgram P language data).run
      code =
      (List.range code.variableCount).map fun vertex =>
        (fixedUnaryProductVariableWeightsProgram P).run
          ((fixedUnaryProductAllOccurrencesProgram P language data).run
            code, vertex) := by
  simp [fixedUnaryProductAllVariableWeightsProgram]

/-- Multiply one fixed local scalar for every physical constraint
occurrence, including nullary constraints. -/
noncomputable def fixedUnaryProductAllScalarsProgram :
    Program RawInstance P.K
      RawInstance.complexityBitEncoding (K P) :=
  P.fieldListProduct.comp
    ((mapFramedList
      ((fixedUnaryProductScalarLookupProgram P language data).comp
        RawConstraint.labelProgram)).comp
      RawInstance.constraintsFrameProgram)

/-- The all-scalars program multiplies the scalars of all constraints. -/
@[simp] theorem fixedUnaryProductAllScalarsProgram_run
    (code : RawInstance) :
    (fixedUnaryProductAllScalarsProgram P language data).run code =
      (code.constraints.map fun item =>
        (fixedUnaryProductScalarLookupProgram P language data).run
          item.label).prod := rfl

/-- The complete uniform standard-TM2 product packet printer.
Its correctness on checked source codes is proved separately. -/
noncomputable def fixedUnaryProductPacketProgram :
    Program RawInstance (P.K × List (P.K × P.K))
      RawInstance.complexityBitEncoding
      (prodBitEncoding (K P) (PairListBits P)) :=
  (fixedUnaryProductAllScalarsProgram P language data).fanout
    (fixedUnaryProductAllVariableWeightsProgram P language data)

/-- The packet program pairs the scalar product with the variable weights. -/
@[simp] theorem fixedUnaryProductPacketProgram_run
    (code : RawInstance) :
    (fixedUnaryProductPacketProgram P language data).run code =
      ((fixedUnaryProductAllScalarsProgram P language data).run code,
       (fixedUnaryProductAllVariableWeightsProgram P language data).run
        code) := rfl

end SymPlGH.Bridge
