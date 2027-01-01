module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPProductTypeComponentWeightsProgram
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPProductTypeBaseWeightColours
public import SymPlGH.Bridge.Boolean.BooleanCutComponentRootProduct

/-!
# Checked semantics of one printed weighted parity component

A physical least-root scan selects exactly the vertices of its
endpoint component. At each selected vertex the Boolean solver bit
orients the two unary weights, and the exact field backend adds their
component products. This matches the two semantic component choices.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Core

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (data : FixedLanguageProductTypeData P language)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)

noncomputable abbrev BooleanCSPProductTypeComponentWeightsCorrect.source :=
  fixedProductTypeCutSource P language data code hwell
open BooleanCSPProductTypeComponentWeightsCorrect
noncomputable abbrev BooleanCSPProductTypeComponentWeightsCorrect.target :=
  fixedProductTypeCutTarget P language data code hwell
noncomputable abbrev BooleanCSPProductTypeComponentWeightsCorrect.problem :=
  code.denoteWeighted language hwell
noncomputable abbrev BooleanCSPProductTypeComponentWeightsCorrect.factors :=
  data.instanceFactorization P language code hwell

/-- A selected physical least root denotes exactly its endpoint
component, including an isolated variable component. -/
private theorem rootId_eq_iff_component
    (component : EndpointComponent
      (source P language data code hwell)
      (target P language data code hwell))
    (vertex : Fin code.variableCount) :
    (endpointComponentEquivFixedRoot
      (source P language data code hwell)
      (target P language data code hwell) component).val.val =
      (finiteEndpointRoot
        (source P language data code hwell)
        (target P language data code hwell) vertex).val ↔
      endpointComponent
        (source P language data code hwell)
        (target P language data code hwell) vertex = component := by
  let root := (endpointComponentEquivFixedRoot
    (source P language data code hwell)
    (target P language data code hwell) component)
  have hroot := finiteEndpointRoot_eq_iff_component_eq
    (source P language data code hwell)
    (target P language data code hwell)
    root.val vertex root.property
  have hcomponent := endpointComponentEquivFixedRoot_component
    (source P language data code hwell)
    (target P language data code hwell) component
  change endpointComponent
      (source P language data code hwell)
      (target P language data code hwell) root.val = component
    at hcomponent
  rw [hcomponent] at hroot
  have hroot' :
      (finiteEndpointRoot
        (source P language data code hwell)
        (target P language data code hwell) vertex).val =
          root.val.val ↔
        endpointComponent
          (source P language data code hwell)
          (target P language data code hwell) vertex = component := by
    simpa only [Fin.ext_iff] using hroot
  exact (eq_comm).trans hroot'

/-- The printed two-choice component sum equals the semantic
weighted component factor for a solver-returned base bit row. -/
theorem productTypeOneComponentValueProgram_checked
    (bits : List Bool)
    (hresult : (fixedProductTypeParitySolverProgram
      P language data).run code = some bits)
    (component : EndpointComponent
      (source P language data code hwell)
      (target P language data code hwell)) :
    (productTypeOneComponentValueProgram P).run
      ((fixedProductTypeAnnotatedVariablesProgram
        P language data).run code,
       (endpointComponentEquivFixedRoot
        (source P language data code hwell)
        (target P language data code hwell) component).val.val) =
      endpointComponentWeight
        (source P language data code hwell)
        (target P language data code hwell)
        ((factors P language data code hwell).zmodVertexWeight
          (problem P language code hwell))
        (booleanColourZModEquiv (problem P language code hwell)
          (fixedProductTypeBaseAssignment code bits))
        component 0 +
      endpointComponentWeight
        (source P language data code hwell)
        (target P language data code hwell)
        ((factors P language data code hwell).zmodVertexWeight
          (problem P language code hwell))
        (booleanColourZModEquiv (problem P language code hwell)
          (fixedProductTypeBaseAssignment code bits))
        component 1 := by
  rw [productTypeOneComponentValueProgram_run,
    fixedProductTypeAnnotatedVariablesProgram_checked
      P language data code hwell]
  simp only [hresult, Option.getD_some,
    List.map_ofFn, List.prod_ofFn]
  unfold endpointComponentWeight
  congr 1
  · apply Finset.prod_congr rfl
    intro vertex _
    have hroot := rootId_eq_iff_component
      P language data code hwell component vertex
    by_cases hcomponent : endpointComponent
        (source P language data code hwell)
        (target P language data code hwell) vertex = component
    · have hnumeric := hroot.mpr hcomponent
      simp [hnumeric, hcomponent,
        fixedProductTypeBaseWeight_zero
          P language data code hwell bits vertex]
    · have hnumeric : ¬
        (endpointComponentEquivFixedRoot
          (source P language data code hwell)
          (target P language data code hwell) component).val.val =
          (finiteEndpointRoot
            (source P language data code hwell)
            (target P language data code hwell) vertex).val :=
        fun h => hcomponent (hroot.mp h)
      simp [hnumeric, hcomponent]
  · apply Finset.prod_congr rfl
    intro vertex _
    have hroot := rootId_eq_iff_component
      P language data code hwell component vertex
    by_cases hcomponent : endpointComponent
        (source P language data code hwell)
        (target P language data code hwell) vertex = component
    · have hnumeric := hroot.mpr hcomponent
      simp [hnumeric, hcomponent,
        fixedProductTypeBaseWeight_one
          P language data code hwell bits vertex]
    · have hnumeric : ¬
        (endpointComponentEquivFixedRoot
          (source P language data code hwell)
          (target P language data code hwell) component).val.val =
          (finiteEndpointRoot
            (source P language data code hwell)
            (target P language data code hwell) vertex).val :=
        fun h => hcomponent (hroot.mp h)
      simp [hnumeric, hcomponent]

end SymPlGH.Bridge
