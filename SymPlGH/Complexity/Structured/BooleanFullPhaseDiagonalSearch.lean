module

public import SymPlGH.Complexity.Structured.BooleanFullPhaseDiagonalPivot
public import SymPlGH.Complexity.Structured.BooleanAlternatingCandidateList
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Search diagonal pivots from physical matrix rows

The candidate list is generated from the framed matrix row count.
Searching it is a standard polynomial-time TM2 and distinguishes the
diagonal-one branch from the alternating branch on a represented full
polar matrix. Missing cells in malformed inputs read as zero.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- Every diagonal position supplied by the physical row frames. -/
def booleanDiagonalPositions
    (matrix : BooleanMatrix) :
    List BooleanMatrixPosition :=
  (List.range matrix.length).map (fun i => (i, i))

/-- Standard TM2 that generates exactly one diagonal request per
physically supplied row. -/
noncomputable def booleanDiagonalPositionsProgram :
    Program BooleanMatrix (List BooleanMatrixPosition)
      booleanMatrixEncoding
      (listBitEncoding booleanMatrixPositionEncoding) := by
  let N := natBitEncoding
  let duplicate : Program ℕ BooleanMatrixPosition
      N booleanMatrixPositionEncoding :=
    (Program.identity N).fanout (Program.identity N)
  exact ((mapFramedList duplicate).comp
    booleanMatrixRowIndicesProgram).transport
      booleanDiagonalPositions
      (fun matrix => by
        simp [booleanDiagonalPositions]
        intro index hindex
        rfl)

/-- The program lists the diagonal positions of the matrix. -/
@[simp] theorem booleanDiagonalPositionsProgram_run
    (matrix : BooleanMatrix) :
    booleanDiagonalPositionsProgram.run matrix =
      booleanDiagonalPositions matrix := rfl

/-- The diagonal positions are the pairs `(i, i)` with `i` below the row count. -/
theorem mem_booleanDiagonalPositions_iff
    (matrix : BooleanMatrix)
    (position : BooleanMatrixPosition) :
    position ∈ booleanDiagonalPositions matrix ↔
      ∃ i < matrix.length, position = (i, i) := by
  simp [booleanDiagonalPositions, List.mem_map]
  constructor
  · rintro ⟨i, hi, hposition⟩
    exact ⟨i, hi, hposition.symm⟩
  · rintro ⟨i, hi, hposition⟩
    exact ⟨i, hi, hposition.symm⟩

/-- An `n`-row matrix has `n` diagonal positions. -/
@[simp] theorem booleanDiagonalPositions_length
    (matrix : BooleanMatrix) :
    (booleanDiagonalPositions matrix).length =
      matrix.length := by
  simp [booleanDiagonalPositions]

/-- Search the internally generated complete diagonal order. -/
noncomputable def booleanCompleteDiagonalSearchProgram :
    Program BooleanMatrix (Option BooleanMatrixPosition)
      booleanMatrixEncoding
      (optionBitEncoding booleanMatrixPositionEncoding) :=
  booleanFirstPivotProgram.comp
    ((Program.identity booleanMatrixEncoding).fanout
      booleanDiagonalPositionsProgram)

/-- The program returns the first diagonal position with a true bit. -/
@[simp] theorem booleanCompleteDiagonalSearchProgram_run
    (matrix : BooleanMatrix) :
    booleanCompleteDiagonalSearchProgram.run matrix =
      booleanFirstPivot matrix
        (booleanDiagonalPositions matrix) := rfl

/-- Every reported pivot is a true diagonal cell in range. -/
theorem booleanCompleteDiagonalSearch_sound
    (matrix : BooleanMatrix)
    (position : BooleanMatrixPosition)
    (hresult :
      booleanCompleteDiagonalSearchProgram.run matrix =
        some position) :
    ∃ i < matrix.length,
      position = (i, i) ∧
        booleanMatrixGet matrix (i, i) = true := by
  rw [booleanCompleteDiagonalSearchProgram_run] at hresult
  obtain ⟨hmem, hbit⟩ := booleanFirstPivot_sound
    matrix (booleanDiagonalPositions matrix)
      position hresult
  obtain ⟨i, hi, hposition⟩ :=
    (mem_booleanDiagonalPositions_iff matrix position).mp hmem
  exact ⟨i, hi, hposition, by simpa [hposition] using hbit⟩

/-- No diagonal pivot means every represented diagonal cell is zero. -/
theorem booleanCompleteDiagonalSearch_none_iff
    (matrix : BooleanMatrix) :
    booleanCompleteDiagonalSearchProgram.run matrix = none ↔
      ∀ i < matrix.length,
        booleanMatrixGet matrix (i, i) = false := by
  rw [booleanCompleteDiagonalSearchProgram_run,
    booleanFirstPivot_none_iff]
  constructor
  · intro h i hi
    exact h (i, i)
      ((mem_booleanDiagonalPositions_iff matrix
        (i, i)).mpr ⟨i, hi, rfl⟩)
  · intro h position hmem
    obtain ⟨i, hi, rfl⟩ :=
      (mem_booleanDiagonalPositions_iff matrix position).mp hmem
    exact h i hi

end SymPlGH.Complexity.Structured
