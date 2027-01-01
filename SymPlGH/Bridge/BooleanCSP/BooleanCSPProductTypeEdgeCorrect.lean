module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPProductTypeEdgePrinter

/-!
# Correctness of the physical product-type edge printer

On a checked numeric CSP, every printed numeric edge has exactly the
two variable IDs and equality/disequality bit prescribed by its fixed
local factor. In particular, repeated ports become self-edges rather
than being silently deduplicated.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (data : FixedLanguageProductTypeData P language)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)

/-- One physically printed constraint row is its exact semantic list
of variable-ID parity factors. -/
theorem fixedProductTypeConstraintEdgesProgram_checked
    (constraint : Fin code.constraints.length) :
    (fixedProductTypeConstraintEdgesProgram P language data).run
      (code.constraintAt constraint) =
        (data.relations (code.labelAt hwell constraint)).map
          fun relation =>
            ((code.variableAt hwell constraint relation.left).val,
             ((code.variableAt hwell constraint relation.right).val,
               relation.unequal)) := by
  rw [fixedProductTypeConstraintEdgesProgram_run]
  have hlabel : (code.constraintAt constraint).label =
      (code.labelAt hwell constraint).val := rfl
  rw [hlabel, fixedProductTypeRelationLookupProgram_valid P language data
    (code.labelAt hwell constraint)]
  rw [code.constraintAt_scope_eq_ofFn_variableAt hwell constraint]
  rw [List.map_map]
  apply List.map_congr_left
  intro relation _
  simp

/-- The complete printed edge list is exactly the constraint-major,
fixed-label local parity relation list. -/
theorem fixedProductTypeAllEdgesProgram_checked :
    (fixedProductTypeAllEdgesProgram P language data).run code =
      (List.ofFn fun constraint : Fin code.constraints.length =>
        (data.relations (code.labelAt hwell constraint)).map
          fun relation =>
            ((code.variableAt hwell constraint relation.left).val,
             ((code.variableAt hwell constraint relation.right).val,
               relation.unequal))).flatten := by
  change (code.constraints.map
    (fixedProductTypeConstraintEdgesProgram P language data).run).flatten = _
  conv_lhs => rw [code.constraints_eq_ofFn_constraintAt]
  rw [List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext constraint
  exact fixedProductTypeConstraintEdgesProgram_checked
    P language data code hwell constraint

end SymPlGH.Bridge
