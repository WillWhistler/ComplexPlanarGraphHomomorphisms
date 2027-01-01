module

public import SymPlGH.Core.XZZExplicitTripleOrder
public import SymPlGH.Bridge.XZZPhysicalSelectedCoefficientSumProgram

/-!
# Physical XZZ rows in the explicit triple order

The row count and column list are the concrete filtered pair list from
`XZZExplicitTripleOrder`. This avoids using the noncomputable
`Fintype.equivFin` order in the paid query printer. The determinant
proof is transported from the physical cap matrix.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.XZZ
open Matrix
open scoped BigOperators

abbrev ExplicitIndex (n : ℕ) :=
  Fin (explicitDegreeThreeIndices n).length

/-- Unary exponent words in the printed filtered-pair column order. -/
def xzzExplicitExponentWords (n : ℕ) :
    ExplicitIndex n → (List Unit × List Unit) × List Unit :=
  fun column =>
    let index := explicitDegreeThreeEquiv n column
    ((List.replicate index.val.1.val (),
      List.replicate index.val.2.val ()),
      List.replicate (n - index.val.1.val - index.val.2.val) ())

/-- The same positive cap lengths as the original physical grid. -/
noncomputable def xzzExplicitCapTriple (n : ℕ) :
    ExplicitIndex n → (ℚ × ℚ) × ℚ :=
  fun row =>
    ((xzzCappedTransfer (row.val + 1) 0,
      xzzCappedTransfer (row.val + 1) 1),
      xzzCappedTransfer (row.val + 1) 2)

/-- The endpoint matrix of the explicit exponent words is the explicit physical endpoint matrix. -/
theorem xzzExplicitEndpointProgramMatrix_eq (n : ℕ) :
    xzzRationalEndpointMatrix
        (xzzExplicitExponentWords n)
        (xzzExplicitCapTriple n) =
      explicitPhysicalEndpointRatMatrix n := by
  ext row column
  simp only [xzzRationalEndpointMatrix,
    xzzExplicitExponentWords, xzzExplicitCapTriple,
    explicitPhysicalEndpointRatMatrix,
    List.length_replicate, Fin.prod_univ_succ]
  simp [explicitDegreeThreeMonomialEquiv,
    degreeThreeIndexToMonomial]
  ring

/-- The explicit endpoint matrix is invertible. -/
theorem xzzExplicitEndpointProgramMatrix_det_ne_zero (n : ℕ) :
    (xzzRationalEndpointMatrix
        (xzzExplicitExponentWords n)
        (xzzExplicitCapTriple n)).det ≠ 0 := by
  rw [xzzExplicitEndpointProgramMatrix_eq]
  exact explicitPhysicalEndpointRatMatrix_det_ne_zero n

/-- The fully specified physical two-grid answers in computable
column order. -/
noncomputable def xzzExplicitGridData
    (nCycle nCross : ℕ)
    (coefficients : Fin ((explicitDegreeThreeIndices nCycle).length *
      (explicitDegreeThreeIndices nCross).length) → ℚ) :
    ((List ((List Unit × List Unit) × List Unit) ×
        List ((ℚ × ℚ) × ℚ)) ×
      (List ((List Unit × List Unit) × List Unit) ×
        List ((ℚ × ℚ) × ℚ))) × List ℚ :=
  let matrix := xzzRationalKroneckerFlatMatrix
    (explicitPhysicalEndpointRatMatrix nCycle)
    (explicitPhysicalEndpointRatMatrix nCross)
  (((List.ofFn (xzzExplicitExponentWords nCycle),
      List.ofFn (xzzExplicitCapTriple nCycle)),
    (List.ofFn (xzzExplicitExponentWords nCross),
      List.ofFn (xzzExplicitCapTriple nCross))),
    List.ofFn (matrix *ᵥ coefficients))

private theorem selectedListSum_ofFn {n : ℕ}
    (coefficients : Fin n → ℚ) (indices : List (Fin n)) :
    ((indices.map Fin.val).map fun index =>
      (List.ofFn coefficients)[index]?.getD 0).sum =
      (indices.map coefficients).sum := by
  have hmap :
      (indices.map Fin.val).map (fun index =>
        (List.ofFn coefficients)[index]?.getD 0) =
        indices.map coefficients := by
    rw [List.map_map]
    apply List.map_congr_left
    intro index _
    simp [index.isLt]
  exact congrArg List.sum hmap

/-- The paid solver and sum readout recover exactly the source's
cycle-middle-zero/cross-zero-zero coefficient sum, once the physical
query answers are supplied in the explicit row grid. -/
theorem xzzExplicitSelectedCoefficientSumProgram_correct
    (nCycle nCross : ℕ)
    (coefficients : Fin ((explicitDegreeThreeIndices nCycle).length *
      (explicitDegreeThreeIndices nCross).length) → ℚ) :
    xzzPhysicalSelectedCoefficientSumProgram.run
      ((explicitSelectedCoefficientIndices nCycle nCross).map Fin.val,
        xzzExplicitGridData nCycle nCross coefficients) =
      ((explicitSelectedCoefficientIndices nCycle nCross).map
        coefficients).sum := by
  have hsolver := xzzRationalTwoGridInterpolationProgram_correct
    (xzzExplicitExponentWords nCycle)
    (xzzExplicitCapTriple nCycle)
    (xzzExplicitExponentWords nCross)
    (xzzExplicitCapTriple nCross)
    coefficients
    (xzzExplicitEndpointProgramMatrix_det_ne_zero nCycle)
    (xzzExplicitEndpointProgramMatrix_det_ne_zero nCross)
  simp only [xzzPhysicalSelectedCoefficientSumProgram_run]
  simp only [xzzExplicitGridData,
    xzzExplicitEndpointProgramMatrix_eq] at hsolver ⊢
  rw [hsolver]
  exact selectedListSum_ofFn coefficients
    (explicitSelectedCoefficientIndices nCycle nCross)

end SymPlGH.Bridge
