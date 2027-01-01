module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixProductFiberMomentProgram
public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveTwoStateDegreeLeafValue

/-!
# Exact graph-product fiber recovery

Parallel-edge queries are the positive power moments of the exact
assignment products. The candidate row contains every nonzero node,
and the Lagrange program recovers its fiber counts. The
construction applies to every fixed exact graph matrix; positivity
is needed only when a later readout discards the zero fiber.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators
open SymPlGH.Statement
open SymPlGH.Core

/-- A parallel-edge graph query is the power moment of the source
graph's exact assignment products. -/
theorem graphValue_parallelEdge_eq_productMoment
    {d : ℕ} {K : Type*} [CommSemiring K]
    (M : Matrix (Fin d) (Fin d) K)
    (source : Code) (exponent : ℕ) :
    value M (fullSupportParallelEdgeCode source exponent) =
      ∑ assignment : Fin source.val.variableCount → Fin d,
        graphProductNode M source assignment ^ exponent := by
  calc
    value M (fullSupportParallelEdgeCode source exponent) =
        ∑ assignment : Fin source.val.variableCount → Fin d,
          edgeWeight M (parallelEdgeCopies
            (edgesOfCode source) exponent) assignment := by
              exact value_ofEdges_eq_list M _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro assignment _
      exact two_state_parallel_edge_weight M
        (edgesOfCode source) exponent assignment

/-- The entire candidate-scheduled query transcript has positive
moments in the physical candidate order. -/
theorem graphProductFiberMomentQueryProgram_values
    {d : ℕ} (P : Presentation d)
    (M : Matrix (Fin d) (Fin d) P.K)
    (source : Code) :
    let nodes := (graphCandidateProductsProgram P M).run source
    ((graphProductFiberMomentQueryProgram P M).run source).map
        (value M) =
      List.ofFn fun j : Fin nodes.length =>
        ∑ assignment : Fin source.val.variableCount → Fin d,
          graphProductNode M source assignment ^ (j.val + 1) := by
  let nodes := (graphCandidateProductsProgram P M).run source
  change ((graphProductFiberMomentQueryProgram P M).run source).map
      (value M) = _
  rw [graphProductFiberMomentQueryProgram_run]
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, List.length_ofFn]
  · intro index hleft hright
    simp only [List.getElem_map, List.getElem_range,
      List.getElem_ofFn]
    exact graphValue_parallelEdge_eq_productMoment M source (index + 1)

/-- The fixed-field coefficient of a product node with unit
assignment weights is the natural cardinality of that node fiber. -/
theorem graphProductMomentFiberWeight_eq_count
    {d : ℕ} (P : Presentation d)
    (M : Matrix (Fin d) (Fin d) P.K)
    (source : Code) (product : P.K) :
    momentFiberWeight (graphProductNode M source)
        (fun _ => (1 : P.K)) product =
      (crossFieldFiberCount
        (graphProductNode M source) product : P.K) := by
  classical
  simp [momentFiberWeight, crossFieldFiberCount]

/-- Exact answers to the costed positive-moment row recover the
cardinality of every nonzero product fiber. Unused candidates recover
zero, and assignments selecting a zero entry are omitted. -/
theorem graphProductFiberMomentRecovery_correct
    {d : ℕ} (P : Presentation d)
    (M : Matrix (Fin d) (Fin d) P.K)
    (source : Code) :
    let nodes := (graphCandidateProductsProgram P M).run source
    (graphProductFiberMomentRecoveryProgram P M).run
        (source,
          ((graphProductFiberMomentQueryProgram P M).run source).map
            (value M)) =
      List.ofFn fun i : Fin nodes.length =>
        (crossFieldFiberCount
          (graphProductNode M source) (nodes.get i) : P.K) := by
  let nodes := (graphCandidateProductsProgram P M).run source
  change (graphProductFiberMomentRecoveryProgram P M).run
      (source,
        ((graphProductFiberMomentQueryProgram P M).run source).map
          (value M)) = _
  rw [graphProductFiberMomentRecoveryProgram_run,
    graphProductFiberMomentQueryProgram_values]
  have hcorrect := P.positiveMomentCountRecoveryProgram_correct
    (graphProductNode M source) (fun _ => (1 : P.K)) nodes
    (graphCandidateProductsProgram_nodup P M source)
    (by
      intro assignment hnonzero
      change graphProductNode M source assignment ∈
        (graphCandidateProductsProgram P M).run source
      rw [graphCandidateProductsProgram_run]
      exact graphProductNode_mem_candidateProducts
        P M source assignment hnonzero)
    (by
      intro product hproduct
      change product ∈
        (graphCandidateProductsProgram P M).run source at hproduct
      rw [graphCandidateProductsProgram_run] at hproduct
      exact (P.mem_distinctNonzeroCandidateProducts_iff
        (matrixEntryRow M) _ product).mp hproduct |>.1)
  have hcorrect' :
      P.positiveMomentCountRecoveryProgram.run
          (nodes,
            List.ofFn fun j : Fin nodes.length =>
              ∑ assignment : Fin source.val.variableCount → Fin d,
                graphProductNode M source assignment ^ (j.val + 1)) =
        List.ofFn fun i : Fin nodes.length =>
          momentFiberWeight (graphProductNode M source)
            (fun _ => (1 : P.K)) (nodes.get i) := by
    simpa only [one_mul] using hcorrect
  change P.positiveMomentCountRecoveryProgram.run
      (nodes,
        List.ofFn fun j : Fin nodes.length =>
          ∑ assignment : Fin source.val.variableCount → Fin d,
            graphProductNode M source assignment ^ (j.val + 1)) =
    List.ofFn fun i : Fin nodes.length =>
      (crossFieldFiberCount
        (graphProductNode M source) (nodes.get i) : P.K)
  rw [hcorrect']
  apply List.ofFn_inj.mpr
  funext i
  exact graphProductMomentFiberWeight_eq_count
    P M source (nodes.get i)

end SymPlGH.Problem.GraphMatrix
