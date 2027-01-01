module

public import SymPlGH.Problem.BooleanCSPProductTypeScalarParityValue
public import SymPlGH.Core.Boolean.BooleanParityCutWeightedComponents

/-!
# Weighted product-type values from a Boolean parity solution

The product-type CSP value is a scalar product times one two-choice
weighted sum per endpoint component. This is a semantic theorem
requiring an explicit identification of the binary parity factors
with a cut system and one base solution. It allows zero unary weights
and repeated variables.
-/

@[expose] public section

namespace SymPlGH.Problem.CSP

open scoped Classical BigOperators
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Core

variable {K E : Type*} [CommSemiring K] [Fintype E]
    (problem : WeightedInstance K 2)
    (data : ProductTypeFactorization problem)
    (source target : E → problem.Variable)
    (rhs : E → ZMod 2)

/-- Interpret a vertex's Boolean unary product at a `ZMod 2` colour. -/
noncomputable def ProductTypeFactorization.zmodVertexWeight
    (vertex : problem.Variable) (colour : ZMod 2) : K :=
  data.variableWeight problem vertex
    ((ZMod.finEquiv 2).symm colour)

/-- A supplied satisfying assignment turns the weighted parity
partition function into one two-choice sum per endpoint component. -/
theorem ProductTypeFactorization.partitionFunction_eq_weighted_components
    (hcut : ∀ assignment : problem.Variable → Fin 2,
      data.Consistent problem assignment ↔
        endpointCutMap source target
          (booleanColourZModEquiv problem assignment) = rhs)
    (base : problem.Variable → Fin 2)
    (hbase : data.Consistent problem base) :
    problem.partitionFunction =
      (∏ constraint : problem.Constraint, data.scalar constraint) *
        ∏ component : EndpointComponent source target,
          (endpointComponentWeight source target
              (data.zmodVertexWeight problem)
              (booleanColourZModEquiv problem base)
              component 0 +
            endpointComponentWeight source target
              (data.zmodVertexWeight problem)
              (booleanColourZModEquiv problem base)
              component 1) := by
  classical
  have hbaseCut : endpointCutMap source target
      (booleanColourZModEquiv problem base) = rhs :=
    (hcut base).mp hbase
  rw [data.partitionFunction_eq problem]
  congr 1
  calc
    (∑ assignment ∈ Finset.univ.filter (data.Consistent problem),
      ∏ vertex : problem.Variable,
        data.variableWeight problem vertex (assignment vertex)) =
        ∑ assignment : {assignment : problem.Variable → Fin 2 //
          data.Consistent problem assignment},
          ∏ vertex : problem.Variable,
            data.variableWeight problem vertex
              (assignment.val vertex) := by
          rw [← Finset.sum_subtype_eq_sum_filter]
          simp
    _ = ∑ colour ∈ Finset.univ.filter
          (fun colour : problem.Variable → ZMod 2 =>
            endpointCutMap source target colour = rhs),
          ∏ vertex : problem.Variable,
            data.zmodVertexWeight problem vertex
              (colour vertex) := by
          rw [← Finset.sum_subtype_eq_sum_filter]
          rw [Finset.subtype_univ]
          apply Fintype.sum_equiv
            ((booleanColourZModEquiv problem).subtypeEquiv hcut)
          intro assignment
          apply Finset.prod_congr rfl
          intro vertex _
          simp [ProductTypeFactorization.zmodVertexWeight,
            booleanColourZModEquiv]
    _ = _ := weightedEndpointCutFibre_eq_componentProduct
      source target (data.zmodVertexWeight problem)
      rhs (booleanColourZModEquiv problem base) hbaseCut

end SymPlGH.Problem.CSP
