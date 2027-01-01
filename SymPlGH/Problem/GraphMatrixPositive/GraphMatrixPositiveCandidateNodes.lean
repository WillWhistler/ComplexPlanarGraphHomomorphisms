module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixProductRelationFiberReadout
public import SymPlGH.Problem.GraphMatrixTwo.GraphMatrixTwoEquivAssignmentCandidates

/-!
# Source-paid candidates for graph product fibers

Each graph assignment selects one fixed matrix entry per edge
occurrence. Its nonzero product belongs to the bounded
candidate-product grid for the fixed table, with the edge count as
the exponent cap.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators
open SymPlGH.Statement
open SymPlGH.Core

/-- The ordered graph product is the finite product of the entry
positions selected by its ordered edge occurrences. -/
theorem graphProductNode_eq_edgeSelectionProduct
    {d : ℕ} {K : Type*} [CommMonoid K]
    (M : Matrix (Fin d) (Fin d) K)
    (source : Code)
    (assignment : Fin source.val.variableCount → Fin d) :
    graphProductNode M source assignment =
      ∏ index : Fin (edgesOfCode source).length,
        let edge := (edgesOfCode source)[index]
        M (assignment edge.1) (assignment edge.2) := by
  unfold graphProductNode edgeWeight
  rw [← Fin.prod_ofFn]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

/-- Every nonzero exact graph-assignment product appears in the
fixed-matrix public candidate grid at the source edge-count cap. -/
theorem graphProductNode_mem_candidateProducts
    {d : ℕ} (P : Presentation d)
    (M : Matrix (Fin d) (Fin d) P.K)
    (source : Code)
    (assignment : Fin source.val.variableCount → Fin d)
    (hnonzero : graphProductNode M source assignment ≠ 0) :
    graphProductNode M source assignment ∈
      (P.distinctNonzeroCandidateProductsProgram
        (matrixEntryRow M)).run (edgesOfCode source).length := by
  let selection : Fin (edgesOfCode source).length → Fin d × Fin d :=
    fun index =>
      let edge := (edgesOfCode source)[index]
      (assignment edge.1, assignment edge.2)
  have hnode : graphProductNode M source assignment =
      ∏ index : Fin (edgesOfCode source).length,
        M (selection index).1 (selection index).2 := by
    simpa only [selection] using
      graphProductNode_eq_edgeSelectionProduct M source assignment
  rw [hnode] at hnonzero ⊢
  exact matrixAssignmentWeight_mem_candidates P M selection hnonzero

/-- Strict positivity of a real realization makes every graph
assignment product nonzero, even for loops and repeated edges. -/
theorem graphProductNode_ne_zero_of_positive
    {d : ℕ} (P : Presentation d)
    (M : Matrix (Fin d) (Fin d) P.K)
    (realize : P.K →+* ℝ)
    (hpositive : ∀ i j, 0 < realize (M i j))
    (source : Code)
    (assignment : Fin source.val.variableCount → Fin d) :
    graphProductNode M source assignment ≠ 0 := by
  have hentry : ∀ i j, M i j ≠ 0 := by
    intro i j hzero
    have hpos := hpositive i j
    simp [hzero] at hpos
  unfold graphProductNode edgeWeight
  apply List.prod_ne_zero
  simp only [List.mem_map]
  rintro ⟨edge, _, hzero⟩
  exact hentry (assignment edge.1) (assignment edge.2) hzero

/-- All actual graph-product nodes occur in the fixed-table candidate
row computed from the source edge count. -/
theorem graphProductNodeSet_subset_candidateProducts
    {d : ℕ} (P : Presentation d)
    (M : Matrix (Fin d) (Fin d) P.K)
    (realize : P.K →+* ℝ)
    (hpositive : ∀ i j, 0 < realize (M i j))
    (source : Code) :
    crossFieldNodeSet (graphProductNode M source) ⊆
      ((P.distinctNonzeroCandidateProductsProgram
        (matrixEntryRow M)).run (edgesOfCode source).length).toFinset := by
  classical
  intro product hproduct
  obtain ⟨assignment, _, rfl⟩ := Finset.mem_image.mp hproduct
  exact List.mem_toFinset.mpr
    (graphProductNode_mem_candidateProducts P M source assignment
      (graphProductNode_ne_zero_of_positive
        P M realize hpositive source assignment))

/-- The candidate row can replace the semantic set of realized
nodes in a cross-field readout. Unused candidates have zero fiber
count. -/
theorem graphValue_eq_candidateProductFiberReadout
    {d : ℕ} {L : Type*} [CommSemiring L]
    (P : Presentation d)
    (M : Matrix (Fin d) (Fin d) P.K)
    (B : Matrix (Fin d) (Fin d) L)
    (realize : P.K →+* ℝ)
    (hpositive : ∀ i j, 0 < realize (M i j))
    (hrelation : PreservesEntryProductRelations M B)
    (source : Code) :
    value B source =
      ∑ product ∈
        ((P.distinctNonzeroCandidateProductsProgram
          (matrixEntryRow M)).run (edgesOfCode source).length).toFinset,
        (crossFieldFiberCount
          (graphProductNode M source) product : L) *
          productRelationReadout M B product := by
  classical
  rw [graphValue_eq_productRelationFiberReadout M B hrelation source]
  apply Finset.sum_subset
    (graphProductNodeSet_subset_candidateProducts
      P M realize hpositive source)
  intro product _ hnot
  have hfiber : crossFieldFiberCount
      (graphProductNode M source) product = 0 := by
    apply Finset.card_eq_zero.mpr
    ext assignment
    have hnotassignment :
        graphProductNode M source assignment ≠ product := by
      intro hassignment
      apply hnot
      exact Finset.mem_image.mpr
        ⟨assignment, Finset.mem_univ _, hassignment⟩
    simp [hnotassignment]
  simp [hfiber]

end SymPlGH.Problem.GraphMatrix
