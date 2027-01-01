module

public import SymPlGH.Complexity.Structured.BooleanAlternatingPivot
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.Option
public import SymPlGH.Complexity.Structured.Constant

/-!
# Search a physical list of Boolean pivot candidates

The matrix and the candidate position list are both physically
supplied. The program reads the matrix bit at each candidate, scans
for the first true bit, and returns the corresponding position or
`none`. A caller can supply all off-diagonal upper-triangular
positions. This module does not generate that list from a bare binary
dimension, and it does not recursively eliminate the matrix.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- Physical matrix and candidate-position input encoding. -/
abbrev booleanPivotSearchInputEncoding :
    BitEncoding (BooleanMatrix × List BooleanMatrixPosition) :=
  prodBitEncoding booleanMatrixEncoding
    (listBitEncoding booleanMatrixPositionEncoding)

/-- Read the Boolean matrix bit at every physically listed candidate. -/
noncomputable def booleanPivotCandidateBitsProgram :
    Program (BooleanMatrix × List BooleanMatrixPosition)
      (List Bool)
      booleanPivotSearchInputEncoding
      (listBitEncoding boolBitEncoding) :=
  retainedWordRow
    (booleanMatrixGetProgram.comp
      (swapProduct booleanMatrixEncoding
        booleanMatrixPositionEncoding))

/-- The program reads the matrix bit at every candidate position. -/
@[simp] theorem booleanPivotCandidateBitsProgram_run
    (matrix : BooleanMatrix)
    (positions : List BooleanMatrixPosition) :
    booleanPivotCandidateBitsProgram.run (matrix, positions) =
      positions.map (booleanMatrixGet matrix) := rfl

/-- The semantic first-true pivot search, total on all physical inputs. -/
def booleanFirstPivot
    (matrix : BooleanMatrix)
    (positions : List BooleanMatrixPosition) :
    Option BooleanMatrixPosition :=
  positions[(positions.map
    (booleanMatrixGet matrix)).idxOf true]?

/-- Standard-TM2 first-true search followed by a physically framed
position selection. -/
noncomputable def booleanFirstPivotProgram :
    Program (BooleanMatrix × List BooleanMatrixPosition)
      (Option BooleanMatrixPosition)
      booleanPivotSearchInputEncoding
      (optionBitEncoding booleanMatrixPositionEncoding) := by
  let M := booleanMatrixEncoding
  let P := booleanMatrixPositionEncoding
  let L := listBitEncoding P
  let I := booleanPivotSearchInputEncoding
  let positions : Program
      (BooleanMatrix × List BooleanMatrixPosition)
      (List BooleanMatrixPosition) I L :=
    projectSecond M L
  let trueBit : Program
      (BooleanMatrix × List BooleanMatrixPosition)
      Bool I boolBitEncoding :=
    constant I boolBitEncoding true
  let firstIndex :=
    (firstIndexFramedList boolBitEncoding).comp
      (trueBit.fanout booleanPivotCandidateBitsProgram)
  exact ((selectOptionalFramedList P).comp
    (firstIndex.fanout positions)).transport
      (fun input => booleanFirstPivot input.1 input.2)
      (fun _ => rfl)

/-- The program returns the first candidate position with a true matrix bit. -/
@[simp] theorem booleanFirstPivotProgram_run
    (matrix : BooleanMatrix)
    (positions : List BooleanMatrixPosition) :
    booleanFirstPivotProgram.run (matrix, positions) =
      booleanFirstPivot matrix positions := rfl

/-- A returned pivot is one of the physically supplied candidates and
its current matrix entry is true. -/
theorem booleanFirstPivot_sound
    (matrix : BooleanMatrix)
    (positions : List BooleanMatrixPosition)
    (pivot : BooleanMatrixPosition)
    (hresult :
      booleanFirstPivot matrix positions = some pivot) :
    pivot ∈ positions ∧
      booleanMatrixGet matrix pivot = true := by
  let bits := positions.map (booleanMatrixGet matrix)
  have hmem : true ∈ bits := by
    by_contra hnot
    have hindex : bits.idxOf true = bits.length :=
      List.idxOf_of_notMem hnot
    have hnone : booleanFirstPivot matrix positions = none := by
      have hlen : bits.length = positions.length := by
        simp [bits]
      unfold booleanFirstPivot
      change positions[bits.idxOf true]? = none
      rw [hindex, hlen]
      exact List.getElem?_length positions
    simp [hnone] at hresult
  have hselected := List.getElem?_idxOf hmem
  rw [List.getElem?_map] at hselected
  have hpivot :
      positions[bits.idxOf true]? = some pivot := by
    simpa [booleanFirstPivot, bits] using hresult
  rw [hpivot] at hselected
  constructor
  · exact List.mem_of_getElem? hpivot
  · simpa using hselected.symm

/-- If a physically supplied candidate has value one, the search
returns some certified pivot. -/
theorem booleanFirstPivot_exists_of_true
    (matrix : BooleanMatrix)
    (positions : List BooleanMatrixPosition)
    (hexists : ∃ position ∈ positions,
      booleanMatrixGet matrix position = true) :
    ∃ pivot, booleanFirstPivot matrix positions = some pivot := by
  obtain ⟨position, hposition, htrue⟩ := hexists
  let bits := positions.map (booleanMatrixGet matrix)
  have hmem : true ∈ bits :=
    List.mem_map.mpr ⟨position, hposition, htrue⟩
  have hindex : bits.idxOf true < positions.length := by
    simpa [bits] using List.idxOf_lt_length_of_mem hmem
  refine ⟨positions[bits.idxOf true], ?_⟩
  unfold booleanFirstPivot
  change positions[bits.idxOf true]? = _
  exact List.getElem?_eq_getElem hindex

/-- Failure means every physically supplied candidate is zero. -/
theorem booleanFirstPivot_none_iff
    (matrix : BooleanMatrix)
    (positions : List BooleanMatrixPosition) :
    booleanFirstPivot matrix positions = none ↔
      ∀ position ∈ positions,
        booleanMatrixGet matrix position = false := by
  constructor
  · intro hnone position hposition
    cases hbit : booleanMatrixGet matrix position with
    | false => rfl
    | true =>
        obtain ⟨pivot, hpivot⟩ :=
          booleanFirstPivot_exists_of_true matrix
            positions ⟨position, hposition, hbit⟩
        simp [hnone] at hpivot
  · intro hall
    have hnot : true ∉
        positions.map (booleanMatrixGet matrix) := by
      intro hmem
      obtain ⟨position, hposition, htrue⟩ :=
        List.mem_map.mp hmem
      simp [hall position hposition] at htrue
    have hindex := List.idxOf_of_notMem hnot
    unfold booleanFirstPivot
    rw [hindex]
    simp

end SymPlGH.Complexity.Structured
