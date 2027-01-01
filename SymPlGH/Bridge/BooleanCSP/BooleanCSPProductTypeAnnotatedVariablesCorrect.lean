module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPProductTypeAnnotatedVariablesProgram

/-!
# Semantics of the source-paid annotated variable row

For every checked numeric CSP, the printed row contains the
canonical least parity-component root, the solver's base bit, and the
two semantic unary weights at each declared variable. A failed solver
has an empty bit row, so its entries totalize to false; the final
evaluator must separately return zero in that case.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Algorithm.Pfaffian

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (data : FixedLanguageProductTypeData P language)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)

/-- The complete printed variable row agrees with semantic roots,
solver bits, and unary weights in source variable-ID order. -/
theorem fixedProductTypeAnnotatedVariablesProgram_checked :
    (fixedProductTypeAnnotatedVariablesProgram
      P language data).run code =
      List.ofFn fun vertex : Fin code.variableCount =>
        (((finiteEndpointRoot
          (fixedProductTypeCutSource P language data code hwell)
          (fixedProductTypeCutTarget P language data code hwell)
            vertex).val,
          (((fixedProductTypeParitySolverProgram
            P language data).run code).getD []).getD
              vertex.val false),
         ((data.instanceFactorization P language code hwell).variableWeight
            (code.denoteWeighted language hwell) vertex 0,
          (data.instanceFactorization P language code hwell).variableWeight
            (code.denoteWeighted language hwell) vertex 1)) := by
  rw [fixedProductTypeAnnotatedVariablesProgram_run,
    fixedProductTypeRootBitRowsProgram_run,
    fixedProductTypeAllComponentRootsProgram_eq_endpointRoots
      P language data code hwell,
    fixedProductTypeSolverBitsProgram_run,
    fixedProductTypeAllVariableWeightsProgram_checked
      P language data code hwell]
  apply List.ext_getElem
  · simp
  · intro index hleft hright
    have hi : index < code.variableCount := by simpa using hleft
    simp [List.getElem_mapIdx, List.getElem_ofFn, hi]

end SymPlGH.Bridge
