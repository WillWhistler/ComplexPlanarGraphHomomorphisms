module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPProductTypeUnaryOccurrencesCorrect
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPUnaryProductPacketProgram

/-!
# Source-paid variable weights for Boolean product-type CSPs

The generic unary-product per-variable scan is reused on the
product-type occurrence row. It prints two exact fixed-field weights
per declared source variable; binary parity factors are handled
separately. Isolates receive the pair `(1, 1)`.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (data : FixedLanguageProductTypeData P language)

noncomputable abbrev BooleanCSPProductTypeVariableWeights.PairBits :=
  prodBitEncoding P.bitEncoding P.bitEncoding
open BooleanCSPProductTypeVariableWeights
noncomputable abbrev BooleanCSPProductTypeVariableWeights.PairListBits :=
  listBitEncoding (PairBits P)

/-- Print the total unary weight at both colours for every declared
numeric source variable, in variable-ID order. -/
noncomputable def fixedProductTypeAllVariableWeightsProgram :
    Program RawInstance (List (P.K × P.K))
      RawInstance.complexityBitEncoding (PairListBits P) :=
  (retainedWordRow
    (fixedUnaryProductVariableWeightsProgram P)).comp
      ((fixedProductTypeAllUnaryOccurrencesProgram
        P language data).fanout
          (unaryRange.comp RawInstance.variableCountUnaryProgram))

/-- The variable weights program computes the weight pair of each variable. -/
@[simp] theorem fixedProductTypeAllVariableWeightsProgram_run
    (code : RawInstance) :
    (fixedProductTypeAllVariableWeightsProgram P language data).run
      code =
      (List.range code.variableCount).map fun vertex =>
        (fixedUnaryProductVariableWeightsProgram P).run
          ((fixedProductTypeAllUnaryOccurrencesProgram
            P language data).run code, vertex) := by
  simp [fixedProductTypeAllVariableWeightsProgram]

/-- The physical two-coordinate scan is the semantic unary product
at each Boolean colour, including repeated local ports. -/
theorem fixedProductTypeVariableWeightsProgram_checked
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (vertex : Fin code.variableCount) :
    (fixedUnaryProductVariableWeightsProgram P).run
      ((fixedProductTypeAllUnaryOccurrencesProgram
        P language data).run code, vertex.val) =
      ((data.instanceFactorization P language code hwell).variableWeight
          (code.denoteWeighted language hwell) vertex 0,
       (data.instanceFactorization P language code hwell).variableWeight
          (code.denoteWeighted language hwell) vertex 1) := by
  rw [fixedUnaryProductVariableWeightsProgram_run]
  apply Prod.ext
  · have h := fixedProductTypeOccurrenceColour_checked
      P language data code hwell vertex 0
    change (((fixedProductTypeAllUnaryOccurrencesProgram
      P language data).run code).map
        (fun occurrence =>
          if occurrence.1 = vertex.val then occurrence.2.1 else 1)).prod =
      (data.instanceFactorization P language code hwell).variableWeight
        (code.denoteWeighted language hwell) vertex 0 at h
    exact h
  · have h := fixedProductTypeOccurrenceColour_checked
      P language data code hwell vertex 1
    change (((fixedProductTypeAllUnaryOccurrencesProgram
      P language data).run code).map
        (fun occurrence =>
          if occurrence.1 = vertex.val then occurrence.2.2 else 1)).prod =
      (data.instanceFactorization P language code hwell).variableWeight
        (code.denoteWeighted language hwell) vertex 1 at h
    exact h

/-- On checked source codes, the whole physical row matches the
semantic unary weights in declared variable order. -/
theorem fixedProductTypeAllVariableWeightsProgram_checked
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily) :
    (fixedProductTypeAllVariableWeightsProgram P language data).run
      code =
      List.ofFn fun vertex : Fin code.variableCount =>
        ((data.instanceFactorization P language code hwell).variableWeight
            (code.denoteWeighted language hwell) vertex 0,
         (data.instanceFactorization P language code hwell).variableWeight
            (code.denoteWeighted language hwell) vertex 1) := by
  rw [fixedProductTypeAllVariableWeightsProgram_run,
    ← List.map_coe_finRange_eq_range, List.map_map,
    List.ofFn_eq_map]
  apply List.map_congr_left
  intro vertex _
  exact fixedProductTypeVariableWeightsProgram_checked
    P language data code hwell vertex

end SymPlGH.Bridge
