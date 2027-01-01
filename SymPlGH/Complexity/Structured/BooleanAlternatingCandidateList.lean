module

public import SymPlGH.Complexity.Structured.BooleanAlternatingPivotSearch
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListCartesian
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.Natural

/-!
# Generate the complete upper-triangular pivot order from physical rows

The matrix's outer framed list supplies the dimension. Its enumerated
row positions are cartesian-squared, then the checked natural comparison
machine retains precisely `i < j`. This is a uniform variable-size
construction: no fixed-size finite lookup table or unencoded natural
dimension pays for the quadratic candidate count.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- Zero-based indices of the physically supplied matrix rows. -/
noncomputable def booleanMatrixRowIndicesProgram :
    Program BooleanMatrix (List ℕ)
      booleanMatrixEncoding
      (listBitEncoding natBitEncoding) :=
  (mapFramedList
    (projectFirst natBitEncoding
      (listBitEncoding boolBitEncoding))).comp
    (enumerateFramedList
      (listBitEncoding boolBitEncoding))

/-- The row-index program returns the list `0, …, n - 1` of row positions of an `n`-row matrix. -/
@[simp] theorem booleanMatrixRowIndicesProgram_run
    (matrix : BooleanMatrix) :
    booleanMatrixRowIndicesProgram.run matrix =
      List.range matrix.length := by
  simp [booleanMatrixRowIndicesProgram,
    List.mapIdx_eq_ofFn]
  apply List.ext_getElem
  · simp
  · intro index hleft hright
    simp

/-- The complete physical upper-triangular candidate order. -/
def booleanUpperPositions (matrix : BooleanMatrix) :
    List BooleanMatrixPosition :=
  ((List.range matrix.length).flatMap fun i =>
    (List.range matrix.length).map fun j => (i, j)).filter
      (fun position => position.1 < position.2)

/-- Uniform standard-TM2 construction of all `i < j` positions from
the actual framed row count. -/
noncomputable def booleanUpperPositionsProgram :
    Program BooleanMatrix (List BooleanMatrixPosition)
      booleanMatrixEncoding
      (listBitEncoding booleanMatrixPositionEncoding) := by
  let indices := booleanMatrixRowIndicesProgram
  let allPairs := (cartesianFramedList
    natBitEncoding natBitEncoding).comp
      (indices.fanout indices)
  exact ((filterFramedList lessThan).comp allPairs).transport
    booleanUpperPositions
    (fun matrix => by
      have hpred : lessThan.run =
          (fun position : ℕ × ℕ =>
            decide (position.1 < position.2)) := by
        funext position
        exact lessThan_run position.1 position.2
      simp [booleanUpperPositions, allPairs,
        indices, List.flatMap_def, hpred])

/-- The program lists the upper-triangular positions of the matrix. -/
@[simp] theorem booleanUpperPositionsProgram_run
    (matrix : BooleanMatrix) :
    booleanUpperPositionsProgram.run matrix =
      booleanUpperPositions matrix := rfl

/-- Every generated candidate is a valid upper-triangular position
in the physically supplied row count. -/
theorem mem_booleanUpperPositions_iff
    (matrix : BooleanMatrix)
    (position : BooleanMatrixPosition) :
    position ∈ booleanUpperPositions matrix ↔
      position.1 < matrix.length ∧
        position.2 < matrix.length ∧
          position.1 < position.2 := by
  rcases position with ⟨i, j⟩
  simp [booleanUpperPositions, List.mem_flatMap,
    List.mem_map, and_assoc]

/-- The physical row count itself is bounded by the matrix input's
framing length. -/
theorem booleanMatrixRowCount_le_inputSize
    (matrix : BooleanMatrix) :
    matrix.length ≤ booleanMatrixEncoding.size matrix :=
  length_le_listBitEncodingSize
    (listBitEncoding boolBitEncoding) matrix

/-- Search the internally generated complete candidate order. -/
noncomputable def booleanCompletePivotSearchProgram :
    Program BooleanMatrix (Option BooleanMatrixPosition)
      booleanMatrixEncoding
      (optionBitEncoding booleanMatrixPositionEncoding) :=
  booleanFirstPivotProgram.comp
    ((Program.identity booleanMatrixEncoding).fanout
      booleanUpperPositionsProgram)

/-- The complete pivot search returns the first pivot of the matrix among its upper-triangular
    positions. -/
@[simp] theorem booleanCompletePivotSearchProgram_run
    (matrix : BooleanMatrix) :
    booleanCompletePivotSearchProgram.run matrix =
      booleanFirstPivot matrix
        (booleanUpperPositions matrix) := rfl

/-- Every reported complete-search pivot is inside the physical
matrix's upper triangle and has value one. -/
theorem booleanCompletePivotSearch_sound
    (matrix : BooleanMatrix)
    (pivot : BooleanMatrixPosition)
    (hresult :
      booleanCompletePivotSearchProgram.run matrix =
        some pivot) :
    pivot.1 < matrix.length ∧
      pivot.2 < matrix.length ∧
        pivot.1 < pivot.2 ∧
          booleanMatrixGet matrix pivot = true := by
  rw [booleanCompletePivotSearchProgram_run] at hresult
  obtain ⟨hmem, hbit⟩ :=
    booleanFirstPivot_sound matrix
      (booleanUpperPositions matrix) pivot hresult
  have hvalid :=
    (mem_booleanUpperPositions_iff matrix pivot).mp hmem
  exact ⟨hvalid.1, hvalid.2.1,
    hvalid.2.2, hbit⟩

/-- The complete search finds a pivot whenever an upper-triangular
entry of the supplied physical matrix is one. -/
theorem booleanCompletePivotSearch_exists
    (matrix : BooleanMatrix)
    (i j : ℕ)
    (hi : i < matrix.length)
    (hj : j < matrix.length)
    (hij : i < j)
    (hbit : booleanMatrixGet matrix (i, j) = true) :
    ∃ pivot,
      booleanCompletePivotSearchProgram.run matrix =
        some pivot := by
  rw [booleanCompletePivotSearchProgram_run]
  apply booleanFirstPivot_exists_of_true
  exact ⟨(i, j),
    (mem_booleanUpperPositions_iff matrix (i, j)).mpr
      ⟨hi, hj, hij⟩, hbit⟩

end SymPlGH.Complexity.Structured
