module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPProductTypeComponentWeightsCorrect
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPProductTypeWeightedProgram

/-!
# Exact weighted Boolean product-type evaluation on checked CSP codes

The source-paid component scan is reindexed from numeric least roots
to semantic endpoint components. A successful parity solver supplies
the base assignment for the weighted two-choice formula. An
inconsistent parity system contributes zero. This works with arbitrary
fixed unary weights, including zeros, and requires no planarity.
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

noncomputable abbrev BooleanCSPProductTypeWeightedCorrect.source :=
  fixedProductTypeCutSource P language data code hwell
open BooleanCSPProductTypeWeightedCorrect
noncomputable abbrev BooleanCSPProductTypeWeightedCorrect.target :=
  fixedProductTypeCutTarget P language data code hwell
private noncomputable abbrev rhs :=
  fixedProductTypeCutRhs P language data code
noncomputable abbrev BooleanCSPProductTypeWeightedCorrect.problem :=
  code.denoteWeighted language hwell
noncomputable abbrev BooleanCSPProductTypeWeightedCorrect.factors :=
  data.instanceFactorization P language code hwell

/-- The physically printed product over least roots is the
semantic weighted product over all endpoint components. -/
theorem fixedProductTypeAllComponentValuesProgram_checked
    (bits : List Bool)
    (hresult : (fixedProductTypeParitySolverProgram
      P language data).run code = some bits) :
    (fixedProductTypeAllComponentValuesProgram
      P language data).run code =
      ∏ component : EndpointComponent
        (source P language data code hwell)
        (target P language data code hwell),
          (endpointComponentWeight
            (source P language data code hwell)
            (target P language data code hwell)
            ((factors P language data code hwell).zmodVertexWeight
              (problem P language code hwell))
            (booleanColourZModEquiv
              (problem P language code hwell)
              (fixedProductTypeBaseAssignment code bits))
              component 0 +
           endpointComponentWeight
            (source P language data code hwell)
            (target P language data code hwell)
            ((factors P language data code hwell).zmodVertexWeight
              (problem P language code hwell))
            (booleanColourZModEquiv
              (problem P language code hwell)
              (fixedProductTypeBaseAssignment code bits))
              component 1) := by
  rw [fixedProductTypeAllComponentValuesProgram_run,
    fixedProductTypeRootIndicesProgram_run,
    fixedProductTypeAllComponentRootsProgram_eq_endpointRoots
      P language data code hwell]
  rw [fixedRootIndices_prod_eq_endpointComponents
    (source P language data code hwell)
    (target P language data code hwell)]
  apply Finset.prod_congr (by ext; simp)
  intro component _
  exact productTypeOneComponentValueProgram_checked
    P language data code hwell bits hresult component

/-- Exact weighted CSP value for the source-paid full product-type
program on any checked numeric source word. -/
theorem fixedProductTypeWeightedProgram_checked :
    (fixedProductTypeWeightedProgram
      P language data).run code =
      (problem P language code hwell).partitionFunction := by
  have hcut : ∀ assignment : Fin code.variableCount → Fin 2,
      (factors P language data code hwell).Consistent
        (problem P language code hwell) assignment ↔
        endpointCutMap
          (source P language data code hwell)
          (target P language data code hwell)
          (booleanColourZModEquiv
            (problem P language code hwell) assignment) =
          rhs P language data code := by
    intro assignment
    have hcolour : booleanColourZModEquiv
        (problem P language code hwell) assignment =
          fun vertex => (ZMod.finEquiv 2) (assignment vertex) := by
      funext vertex
      rfl
    rw [hcolour]
    exact fixedProductTypeConsistent_iff_cut
      P language data code hwell assignment
  rw [fixedProductTypeWeightedProgram_run]
  cases hresult : (fixedProductTypeParitySolverProgram
      P language data).run code with
  | none =>
      simp only [Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte]
      symm
      apply (factors P language data code hwell).partitionFunction_eq_zero_of_inconsistent
        (problem P language code hwell)
      intro assignment hassignment
      have hfeasible := (fixedProductTypeParitySolverProgram_isSome_iff
        P language data code hwell).mpr ⟨assignment, hassignment⟩
      simp [hresult] at hfeasible
  | some bits =>
      simp only [Option.isSome_some, ↓reduceIte]
      have hbase := fixedProductTypeBaseAssignment_consistent
        P language data code hwell bits hresult
      have hvalue :=
        (factors P language data code hwell).partitionFunction_eq_weighted_components
          (problem P language code hwell)
          (source P language data code hwell)
          (target P language data code hwell)
          (rhs P language data code)
          hcut (fixedProductTypeBaseAssignment code bits) hbase
      rw [fixedProductTypeAllScalarsProgram_checked
        P language data code hwell,
        fixedProductTypeAllComponentValuesProgram_checked
          P language data code hwell bits hresult]
      exact hvalue.symm

end SymPlGH.Bridge
