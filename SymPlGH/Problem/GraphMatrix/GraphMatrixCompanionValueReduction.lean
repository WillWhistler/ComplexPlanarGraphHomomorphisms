module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixCandidateReadoutRowProgram
public import SymPlGH.Problem.GraphMatrix.GraphMatrixProductFiberMomentCorrect
public import SymPlGH.Problem.GraphMatrix.GraphMatrixOutputSize
public import SymPlGH.Reduction.StructuredFiniteQuery
public import SymPlGH.Statement.FieldListDotProductProgram

/-!
# Companion graph values from exact product fibers

The positive-moment query row recovers exact product-fiber counts.
The first-count readout row evaluates each candidate in a second
fixed table preserving the original product relations. A costed field
dot product combines these rows into the second graph value when the
original table has no zero entry.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators
open SymPlGH.Statement
open SymPlGH.Core
open SymPlGH.Complexity.Structured

/-- Compute a second-table graph value from the original table's
oracle answers to the positive-moment graph queries. -/
noncomputable def graphCompanionValueRecoveryProgram
    {d : ℕ} (P : Presentation d)
    (M B : Matrix (Fin d) (Fin d) P.K) :
    Program (Code × List P.K) P.K
      (prodBitEncoding bitEncoding (listBitEncoding P.bitEncoding))
      P.bitEncoding := by
  let A := bitEncoding
  let V := listBitEncoding P.bitEncoding
  let source := projectFirst A V
  let readouts := (graphCandidateReadoutRowProgram P M B).comp source
  let counts := graphProductFiberMomentRecoveryProgram P M
  exact P.fieldListDotProductProgram.comp
    (counts.fanout readouts)

/-- The companion value recovery program takes the dot product of the recovered product fibre
    moments with the candidate readout row. -/
@[simp] theorem graphCompanionValueRecoveryProgram_run
    {d : ℕ} (P : Presentation d)
    (M B : Matrix (Fin d) (Fin d) P.K)
    (source : Code) (answers : List P.K) :
    (graphCompanionValueRecoveryProgram P M B).run
        (source, answers) =
      P.fieldListDotProductProgram.run
        ((graphProductFiberMomentRecoveryProgram P M).run
            (source, answers),
          (graphCandidateReadoutRowProgram P M B).run source) := by
  simp [graphCompanionValueRecoveryProgram]

/-- For distinct nodes, the dot product of fibre counts with relation readouts is the sum over the
    nodes of fibre count times readout. -/
theorem dot_of_indexed_fibers
    {d : ℕ} (P : Presentation d)
    (M B : Matrix (Fin d) (Fin d) P.K)
    (source : Code)
    (nodes : List P.K)
    (hnodup : nodes.Nodup) :
    P.fieldListDotProductProgram.run
        (List.ofFn fun i : Fin nodes.length =>
          (crossFieldFiberCount
            (graphProductNode M source) (nodes.get i) : P.K),
          nodes.map (productRelationReadout M B)) =
      ∑ product ∈ nodes.toFinset,
        (crossFieldFiberCount
          (graphProductNode M source) product : P.K) *
          productRelationReadout M B product := by
  let f : P.K → P.K := fun product =>
    (crossFieldFiberCount
      (graphProductNode M source) product : P.K) *
      productRelationReadout M B product
  rw [P.fieldListDotProductProgram_run_zip
    (hlength := by simp)]
  have hrow :
      (((List.ofFn fun i : Fin nodes.length =>
          (crossFieldFiberCount
            (graphProductNode M source) (nodes.get i) : P.K)).zip
          (nodes.map (productRelationReadout M B))).map
            (fun pair => pair.1 * pair.2)).sum =
        (nodes.map f).sum := by
    congr 1
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [f]
  rw [hrow]
  exact (List.sum_toFinset f hnodup).symm

/-- The exact companion value is recovered by the physical programs
on strictly positive original tables. -/
theorem graphCompanionValueRecoveryProgram_correct
    {d : ℕ} (P : Presentation d)
    (M B : Matrix (Fin d) (Fin d) P.K)
    (realize : P.K →+* ℝ)
    (hpositive : ∀ i j, 0 < realize (M i j))
    (hrelation : PreservesEntryProductRelations M B)
    (source : Code) :
    (graphCompanionValueRecoveryProgram P M B).run
        (source,
          ((graphProductFiberMomentQueryProgram P M).run source).map
            (value M)) =
      value B source := by
  let nodes := (graphCandidateProductsProgram P M).run source
  rw [graphCompanionValueRecoveryProgram_run,
    graphProductFiberMomentRecovery_correct,
    graphCandidateReadoutRowProgram_correct P M B hrelation source]
  change P.fieldListDotProductProgram.run
      (List.ofFn fun i : Fin nodes.length =>
        (crossFieldFiberCount
          (graphProductNode M source) (nodes.get i) : P.K),
        nodes.map (productRelationReadout M B)) = _
  rw [dot_of_indexed_fibers P M B source nodes
    (graphCandidateProductsProgram_nodup P M source)]
  simpa only [nodes, graphCandidateProductsProgram_run] using
    (graphValue_eq_candidateProductFiberReadout
      P M B realize hpositive hrelation source).symm

end SymPlGH.Problem.GraphMatrix
