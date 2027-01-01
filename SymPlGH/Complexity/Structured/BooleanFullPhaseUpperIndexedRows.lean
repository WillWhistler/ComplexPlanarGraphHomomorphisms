module

public import SymPlGH.Complexity.Structured.BooleanAlternatingCandidateList
public import SymPlGH.Complexity.Structured.BooleanPhaseIndexedTable
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Source-paid upper-triangular phase records

The full polar matrix is a physically framed square table. Its row
frames pay for every upper-triangular position and each lookup of the
corresponding Boolean coefficient. The output uses the indexed phase
evaluator's physical pair-record encoding.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- Indexed upper-triangular polar coefficients from a physical
Boolean matrix. Missing cells of malformed matrices read as zero. -/
def booleanUpperIndexedRows (matrix : BooleanMatrix) :
    List IndexedBooleanPairRow :=
  (booleanUpperPositions matrix).map fun position =>
    (position, booleanMatrixGet matrix position)

/-- One physically retained matrix cell and its numeric position. -/
noncomputable def booleanUpperIndexedEntryProgram :
    Program (BooleanMatrix × BooleanMatrixPosition)
      IndexedBooleanPairRow
      (prodBitEncoding booleanMatrixEncoding
        booleanMatrixPositionEncoding)
      indexedBooleanPairRowEncoding := by
  let matrix := projectFirst booleanMatrixEncoding
    booleanMatrixPositionEncoding
  let position := projectSecond booleanMatrixEncoding
    booleanMatrixPositionEncoding
  let bit := booleanMatrixGetProgram.comp
    (position.fanout matrix)
  exact position.fanout bit

@[simp] theorem booleanUpperIndexedEntryProgram_run
    (matrix : BooleanMatrix) (position : BooleanMatrixPosition) :
    booleanUpperIndexedEntryProgram.run (matrix, position) =
      (position, booleanMatrixGet matrix position) := rfl

/-- Uniform standard-TM2 printer of the complete indexed upper
triangle, paid for by the input matrix's framed rows. -/
noncomputable def booleanUpperIndexedRowsProgram :
    Program BooleanMatrix (List IndexedBooleanPairRow)
      booleanMatrixEncoding
      (listBitEncoding indexedBooleanPairRowEncoding) :=
  (retainedWordRow booleanUpperIndexedEntryProgram).comp
    ((Program.identity booleanMatrixEncoding).fanout
      booleanUpperPositionsProgram)

/-- The program computes the indexed upper-triangular rows of the matrix. -/
@[simp] theorem booleanUpperIndexedRowsProgram_run
    (matrix : BooleanMatrix) :
    booleanUpperIndexedRowsProgram.run matrix =
      booleanUpperIndexedRows matrix := by
  simp [booleanUpperIndexedRowsProgram,
    booleanUpperIndexedRows]

/-- On a canonical square table, the printed physical records are
the standard finite-index upper-triangular phase records. -/
theorem booleanUpperIndexedRows_ofFn
    {n : ℕ} (matrix : Fin n → Fin n → Bool) :
    booleanUpperIndexedRows (booleanMatrixOfFn matrix) =
      upperTriangleIndexedRows matrix := by
  simp only [booleanUpperIndexedRows, booleanUpperPositions,
    upperTriangleIndexedRows, booleanMatrixOfFn,
    List.filter_flatMap, List.filter_map,
    List.map_flatMap, List.flatMap_map, List.map_map,
    List.length_ofFn,
    ← List.map_coe_finRange_eq_range,
    Function.comp_def]
  apply List.flatMap_congr
  intro i _
  apply List.map_congr_left
  intro j _
  simp [booleanMatrixGet]

end SymPlGH.Complexity.Structured
