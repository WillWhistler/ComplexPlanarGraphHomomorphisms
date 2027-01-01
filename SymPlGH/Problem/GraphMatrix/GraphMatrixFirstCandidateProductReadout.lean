module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixCountProductRelation
public import SymPlGH.Problem.GraphMatrix.GraphMatrixFirstCandidateWitnessProgram
public import SymPlGH.Problem.GraphMatrix.GraphMatrixCandidateProductsCodeProgram

/-!
# Exact readout from a first count witness

The physically computed first count row represents a candidate
product of the exact table. If another fixed table preserves the
exact table's entry-product relations, evaluating the same count row
in that table gives its well-defined product readout.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- The fixed matrix-entry row and an indexed count vector have the
same product as the indexed finite product. -/
theorem matrixCountProduct_eq_list
    {d : ℕ} {K : Type*} [CommMonoid K]
    (M : Matrix (Fin d) (Fin d) K)
    (counts : Fin (d * d) → ℕ) :
    (((matrixEntryRow M).zip (List.ofFn counts)).map
      (fun pair => pair.1 ^ pair.2)).prod =
    ∏ position : Fin (d * d),
      M (finProdFinEquiv.symm position).1
        (finProdFinEquiv.symm position).2 ^ counts position := by
  rw [← Fin.prod_ofFn]
  congr 1
  apply List.ext_getElem
  · simp [matrixEntryRow]
  · intro i hi hj
    simp [matrixEntryRow]

/-- Program to read a candidate product through a second fixed
table. The graph edge count is a unary part of the public input, and
the count witness is found by exact equality in the first table. -/
noncomputable def graphFirstCandidateProductReadoutProgram
    {d : ℕ} (P : Presentation d)
    (M B : Matrix (Fin d) (Fin d) P.K) :
    Program (Code × P.K) P.K
      (prodBitEncoding bitEncoding P.bitEncoding)
      P.bitEncoding := by
  let A := bitEncoding
  let V := P.bitEncoding
  let source := projectFirst A V
  let product := projectSecond A V
  let cap := graphEdgeCountUnaryProgram.comp source
  let counts := (P.firstCandidateCountWitnessProgram
    (matrixEntryRow M)).comp (cap.fanout product)
  exact (P.countVectorProductProgram (matrixEntryRow B)).comp
    (counts.fanout cap)

/-- The readout program reads the count vector of the first candidate product. -/
@[simp] theorem graphFirstCandidateProductReadoutProgram_run
    {d : ℕ} (P : Presentation d)
    (M B : Matrix (Fin d) (Fin d) P.K)
    (source : Code) (product : P.K) :
    (graphFirstCandidateProductReadoutProgram P M B).run
        (source, product) =
      (P.countVectorProductProgram (matrixEntryRow B)).run
        ((P.firstCandidateCountWitnessProgram
            (matrixEntryRow M)).run
              ((edgesOfCode source).length, product),
          (edgesOfCode source).length) := by
  simp [graphFirstCandidateProductReadoutProgram]

/-- On a printed candidate, the physical first-count readout equals
the factorization-independent semantic readout. -/
theorem graphFirstCandidateProductReadoutProgram_correct
    {d : ℕ} (P : Presentation d)
    (M B : Matrix (Fin d) (Fin d) P.K)
    (hrelation : PreservesEntryProductRelations M B)
    (source : Code) (product : P.K)
    (hnode : product ∈
      (graphCandidateProductsProgram P M).run source) :
    (graphFirstCandidateProductReadoutProgram P M B).run
        (source, product) =
      productRelationReadout M B product := by
  let cap := (edgesOfCode source).length
  let row := (P.firstCandidateCountWitnessProgram
    (matrixEntryRow M)).run (cap, product)
  have hnode' : product ∈
      (P.distinctNonzeroCandidateProductsProgram
        (matrixEntryRow M)).run cap := by
    simpa only [cap, graphCandidateProductsProgram_run] using hnode
  obtain ⟨hlength, hbound, hMvalue⟩ :=
    P.firstCandidateCountWitnessProgram_of_nonzero_node
      (matrixEntryRow M) cap product hnode'
  have hlength' : row.length = d * d := by
    simpa [matrixEntryRow, row] using hlength
  let counts : Fin (d * d) → ℕ := fun position =>
    row[position.val]'(by simp [hlength'])
  have hrow : List.ofFn counts = row := by
    apply List.ext_getElem
    · simp [hlength']
    · intro i hi hj
      simp [counts]
  have hMprod :
      ((matrixCountPositions counts).map
        (fun p => M p.1 p.2)).prod = product := by
    rw [matrixCountPositions_product]
    rw [← matrixCountProduct_eq_list]
    rw [hrow]
    rw [← P.countVectorProductProgram_run_of_bounded
      (matrixEntryRow M) row cap hlength hbound]
    exact hMvalue
  have hBprod :
      (P.countVectorProductProgram (matrixEntryRow B)).run
          (row, cap) =
        ((matrixCountPositions counts).map
          (fun p => B p.1 p.2)).prod := by
    have hlengthB : row.length = (matrixEntryRow B).length := by
      simp [matrixEntryRow, hlength']
    rw [P.countVectorProductProgram_run_of_bounded
      (matrixEntryRow B) row cap hlengthB hbound]
    rw [← hrow, matrixCountProduct_eq_list]
    exact (matrixCountPositions_product B counts).symm
  rw [graphFirstCandidateProductReadoutProgram_run]
  change (P.countVectorProductProgram (matrixEntryRow B)).run
      (row, cap) = _
  rw [hBprod]
  rw [← hMprod]
  exact (productRelationReadout_eq_entries M B hrelation
    (matrixCountPositions counts)).symm

end SymPlGH.Problem.GraphMatrix
