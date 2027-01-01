module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPProductTypeUnaryOccurrences
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Checked source semantics of product-type unary occurrences

The costed occurrence printer selects the fixed local unary pair at
each physical constraint port. On checked numeric sources the flat
row is exactly the ordered list of semantic unary factors, including
repeated references to one source variable.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped BigOperators
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (data : FixedLanguageProductTypeData P language)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)

/-- Each checked constraint row prints its denoted variable and
fixed local unary pair at every ordered port. -/
theorem fixedProductTypeConstraintUnaryOccurrencesProgram_checked
    (constraint : Fin code.constraints.length) :
    (fixedProductTypeConstraintUnaryOccurrencesProgram
      P language data).run (code.constraintAt constraint) =
      List.ofFn fun port : Fin (language.arity
          (code.labelAt hwell constraint)) =>
        ((code.variableAt hwell constraint port).val,
         (data.unary (code.labelAt hwell constraint) port 0,
          data.unary (code.labelAt hwell constraint) port 1)) := by
  rw [fixedProductTypeConstraintUnaryOccurrencesProgram_run,
    code.constraintAt_scope_eq_ofFn_variableAt hwell constraint,
    List.mapIdx_eq_ofFn]
  simp only [List.length_ofFn, List.get_ofFn]
  congr 1
  funext port
  exact congrArg (fun weights =>
    ((code.variableAt hwell constraint port).val, weights))
    (fixedProductTypeUnaryPairLookupProgram_valid P language data
      (code.labelAt hwell constraint) port)

/-- The flat physical row is the canonical ordered occurrence row. -/
theorem fixedProductTypeAllUnaryOccurrencesProgram_checked :
    (fixedProductTypeAllUnaryOccurrencesProgram
      P language data).run code =
      (List.ofFn fun constraint : Fin code.constraints.length =>
        List.ofFn fun port : Fin (language.arity
            (code.labelAt hwell constraint)) =>
          ((code.variableAt hwell constraint port).val,
           (data.unary (code.labelAt hwell constraint) port 0,
            data.unary (code.labelAt hwell constraint) port 1))).flatten := by
  change (code.constraints.map
    (fixedProductTypeConstraintUnaryOccurrencesProgram
      P language data).run).flatten = _
  conv_lhs => rw [code.constraints_eq_ofFn_constraintAt]
  rw [List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext constraint
  exact fixedProductTypeConstraintUnaryOccurrencesProgram_checked
    P language data code hwell constraint

private theorem prod_flatten_map {A : Type*}
    (rows : List (List A)) (f : A → P.K) :
    ((rows.flatten).map f).prod =
      (rows.map fun row => (row.map f).prod).prod := by
  induction rows with
  | nil => simp
  | cons row rest _ => simp [List.prod_append, Function.comp_def]

def BooleanCSPProductTypeUnaryOccurrencesCorrect.pairColour (colour : Fin 2)
    (weights : P.K × P.K) : P.K :=
  if colour = 0 then weights.1 else weights.2
open BooleanCSPProductTypeUnaryOccurrencesCorrect

private theorem pairColour_unary
    (label : Fin language.signatureCount)
    (port : Fin (language.arity label)) (colour : Fin 2) :
    pairColour P colour
      (data.unary label port 0, data.unary label port 1) =
        data.unary label port colour := by
  fin_cases colour <;> simp [pairColour]

/-- The product of printed occurrences at a declared variable and
colour is its exact semantic unary weight. -/
theorem fixedProductTypeOccurrenceColour_checked
    (vertex : Fin code.variableCount) (colour : Fin 2) :
    (((fixedProductTypeAllUnaryOccurrencesProgram
      P language data).run code).map
      fun occurrence =>
        if occurrence.1 = vertex.val then
          pairColour P colour occurrence.2 else 1).prod =
      (data.instanceFactorization P language code hwell).variableWeight
        (code.denoteWeighted language hwell) vertex colour := by
  rw [fixedProductTypeAllUnaryOccurrencesProgram_checked
    P language data code hwell, prod_flatten_map]
  simp only [List.map_ofFn, List.prod_ofFn]
  change _ = ∏ constraint : Fin code.constraints.length,
    ∏ port : Fin (language.arity (code.labelAt hwell constraint)),
      if code.variableAt hwell constraint port = vertex then
        data.unary (code.labelAt hwell constraint) port colour else 1
  apply Finset.prod_congr rfl
  intro constraint _
  simp only [Function.comp_def]
  rw [List.map_ofFn, List.prod_ofFn]
  apply Finset.prod_congr rfl
  intro port _
  simp [pairColour_unary, Fin.ext_iff]

end SymPlGH.Bridge
