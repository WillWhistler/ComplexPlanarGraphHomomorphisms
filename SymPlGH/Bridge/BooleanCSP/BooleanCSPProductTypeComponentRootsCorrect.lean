module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPProductTypeComponentRootsProgram
public import SymPlGH.Bridge.Boolean.BooleanCutComponentRootCount

/-!
# Correctness of source-paid product-type component roots

The numeric endpoint list printed from the fixed language is exactly
the endpoint table of the checked cut system. The bounded reachability
machine consequently prints its canonical least root at each source
variable, and the root-index list has exactly one frame per endpoint
component.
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

noncomputable abbrev BooleanCSPProductTypeComponentRootsCorrect.Source :=
  fixedProductTypeCutSource P language data code hwell
open BooleanCSPProductTypeComponentRootsCorrect
noncomputable abbrev BooleanCSPProductTypeComponentRootsCorrect.Target :=
  fixedProductTypeCutTarget P language data code hwell

/-- The endpoint rows used by the costed root scan are literally the
two coordinates of the checked cut source in physical edge order. -/
theorem fixedProductTypeEndpointPairsProgram_eq_numericRows :
    (fixedProductTypeEndpointPairsProgram
      P language data).run code =
      numericUndirectedEdgeRows
        (Source P language data code hwell)
        (Target P language data code hwell) := by
  rw [fixedProductTypeEndpointPairsProgram_run]
  apply List.ext_getElem
  · simp [numericUndirectedEdgeRows]
  · intro index hleft hright
    simp [numericUndirectedEdgeRows, fixedProductTypeCutSource,
      fixedProductTypeCutTarget]

/-- For every declared source variable, the physically printed root
equals the semantic least root of the endpoint cut graph. -/
theorem fixedProductTypeAllComponentRootsProgram_eq_endpointRoots :
    (fixedProductTypeAllComponentRootsProgram
      P language data).run code =
      List.ofFn fun vertex : Fin code.variableCount =>
        (finiteEndpointRoot
          (Source P language data code hwell)
          (Target P language data code hwell) vertex).val := by
  rw [fixedProductTypeAllComponentRootsProgram_run,
    fixedProductTypeEndpointPairsProgram_eq_numericRows
      P language data code hwell]
  apply List.ext_getElem
  · simp
  · intro index hleft hright
    simp only [List.getElem_map, List.getElem_range,
      List.getElem_ofFn]
    exact numericUndirectedComponentRootProgram_eq_componentRoot
      (Source P language data code hwell)
      (Target P language data code hwell)
      (List.range code.variableCount) (by simp)
      ⟨index, by simpa using hright⟩

end SymPlGH.Bridge
