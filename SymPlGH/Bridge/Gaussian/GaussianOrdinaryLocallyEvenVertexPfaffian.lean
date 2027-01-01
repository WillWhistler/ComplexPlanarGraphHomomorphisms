module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryLocallyEvenBlockFamily
public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryVertexPfaffian
public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryRowCoefficientBlock

/-!
# Locally even vertex Pfaffians and exact row coefficients

The scalar-free block at every actual vertex is the occupied
bordered-chart Pfaffian. This remains true when the chart scalar or
its occupied Pfaffian vanishes. The official row value is its chart
scalar times that same block Pfaffian.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Core.Gaussian
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Problem.Matching

variable {P : Presentation 2}

/-- Under a locally even assignment, the block of the `index`-th left row has Pfaffian equal to
    that of the row chart's bordered quadratic restricted to its occupied ports. -/
theorem ordinaryLocallyEvenBlockFamily_left_pfaffian
    (tables : OrdinaryBorderedMatchgatePalette P)
    (signing : OrdinaryCostedWireSigning P)
    (input : PlaneInput P)
    (assignment : Fin input.val.edgeCount → Fin 2)
    (heven : OrdinaryLocallyEven tables input assignment)
    (index : ℕ) (hindex : index < input.val.left.length) :
    let row := input.val.left[index]
    let hvalid := input.property.1.1 row
      (List.getElem_mem hindex)
    let chart := tables.left ⟨row.label, hvalid.1⟩
    let occupied := occupiedBooleanPorts
      (ordinaryRowLocalAssignment row hvalid.2 assignment)
    let blocks := ordinaryLocallyEvenBlockFamily
      tables signing input assignment heven
    pfaffian (blocks[index]'(by
      rw [ordinaryLocallyEvenBlockFamily_length]
      omega)).matrix =
      pfaffian (borderedOccupiedQuadratic
        chart.quadratic chart.linear occupied) := by
  intro row hvalid chart occupied blocks
  let words := ordinaryFilteredPlacedModeBlocks
    tables input.val assignment
  let wordIndex : Fin words.length :=
    ⟨index, by
      rw [ordinaryFilteredPlacedModeBlocks_length]
      omega⟩
  let blockIndex : Fin blocks.length :=
    ⟨index, by
      rw [ordinaryLocallyEvenBlockFamily_length]
      omega⟩
  have hrel := ordinaryFilteredEvenBlockFamilyOfEven_blockRelation
    tables signing input assignment
      (ordinaryLocallyEven_filteredBlocks
        tables input assignment heven)
  obtain ⟨hwordEven, hblock⟩ :=
    hrel.get wordIndex.isLt blockIndex.isLt
  let selected :=
    (rawCodeOrdinaryNumericPlacedBlocks tables input.val)[index]'(by
        rw [rawCodeOrdinaryNumericPlacedBlocks_length]
        omega)
  let word := selected.indices.filter
    (ordinaryKeepNumericMode assignment)
  have hword : words.get wordIndex = word := by
    simp [words, wordIndex, selected, word,
      ordinaryFilteredPlacedModeBlocks,
      List.get_eq_getElem, List.getElem_map]
  have hevenWord : word.length % 2 = 0 := by
    change (words.get wordIndex).length % 2 = 0 at hwordEven
    rw [hword] at hwordEven
    exact hwordEven
  have hblock' :
      blocks.get blockIndex =
        ordinaryNumericWordEvenBlock word hevenWord
          ((planeInputOrdinarySignedSparseDataProgram
            tables signing).run input).2.1
          (by
            obtain ⟨_, _, hlocal, _⟩ :=
              planeInputOrdinarySignedSparseDataProgram_certified
                tables signing input
            exact hlocal) := by
    change blocks.get blockIndex =
      ordinaryNumericWordEvenBlock (words.get wordIndex)
        hwordEven _ _ at hblock
    simpa only [hword] using hblock
  change pfaffian (blocks.get blockIndex).matrix = _
  rw [hblock']
  exact ordinaryActualLeftVertex_pfaffian
    tables signing input assignment index hindex hevenWord

/-- Under a locally even assignment, the block of the `index`-th right row has Pfaffian equal to
    that of the row chart's bordered quadratic restricted to its occupied ports. -/
theorem ordinaryLocallyEvenBlockFamily_right_pfaffian
    (tables : OrdinaryBorderedMatchgatePalette P)
    (signing : OrdinaryCostedWireSigning P)
    (input : PlaneInput P)
    (assignment : Fin input.val.edgeCount → Fin 2)
    (heven : OrdinaryLocallyEven tables input assignment)
    (index : ℕ) (hindex : index < input.val.right.length) :
    let row := input.val.right[index]
    let hvalid := input.property.1.2.1 row
      (List.getElem_mem hindex)
    let chart := tables.right ⟨row.label, hvalid.1⟩
    let occupied := occupiedBooleanPorts
      (ordinaryRowLocalAssignment row hvalid.2 assignment)
    let blocks := ordinaryLocallyEvenBlockFamily
      tables signing input assignment heven
    pfaffian (blocks[input.val.left.length + index]'(by
      rw [ordinaryLocallyEvenBlockFamily_length]
      omega)).matrix =
      pfaffian (borderedOccupiedQuadratic
        chart.quadratic chart.linear occupied) := by
  intro row hvalid chart occupied blocks
  let words := ordinaryFilteredPlacedModeBlocks
    tables input.val assignment
  let wordIndex : Fin words.length :=
    ⟨input.val.left.length + index, by
      rw [ordinaryFilteredPlacedModeBlocks_length]
      omega⟩
  let blockIndex : Fin blocks.length :=
    ⟨input.val.left.length + index, by
      rw [ordinaryLocallyEvenBlockFamily_length]
      omega⟩
  have hrel := ordinaryFilteredEvenBlockFamilyOfEven_blockRelation
    tables signing input assignment
      (ordinaryLocallyEven_filteredBlocks
        tables input assignment heven)
  obtain ⟨hwordEven, hblock⟩ :=
    hrel.get wordIndex.isLt blockIndex.isLt
  let selected :=
    (rawCodeOrdinaryNumericPlacedBlocks tables input.val)[input.val.left.length + index]'(by
        rw [rawCodeOrdinaryNumericPlacedBlocks_length]
        omega)
  let word := selected.indices.filter
    (ordinaryKeepNumericMode assignment)
  have hword : words.get wordIndex = word := by
    simp [words, wordIndex, selected, word,
      ordinaryFilteredPlacedModeBlocks,
      List.get_eq_getElem, List.getElem_map]
  have hevenWord : word.length % 2 = 0 := by
    change (words.get wordIndex).length % 2 = 0 at hwordEven
    rw [hword] at hwordEven
    exact hwordEven
  have hblock' :
      blocks.get blockIndex =
        ordinaryNumericWordEvenBlock word hevenWord
          ((planeInputOrdinarySignedSparseDataProgram
            tables signing).run input).2.1
          (by
            obtain ⟨_, _, hlocal, _⟩ :=
              planeInputOrdinarySignedSparseDataProgram_certified
                tables signing input
            exact hlocal) := by
    change blocks.get blockIndex =
      ordinaryNumericWordEvenBlock (words.get wordIndex)
        hwordEven _ _ at hblock
    simpa only [hword] using hblock
  change pfaffian (blocks.get blockIndex).matrix = _
  rw [hblock']
  exact ordinaryActualRightVertex_pfaffian
    tables signing input assignment index hindex hevenWord

/-- Every locally even left row value is its chart scalar times the
actual block Pfaffian, including zero coefficients. -/
theorem ordinaryLocallyEvenLeftRow_value_eq_vertexPfaffian
    (tables : OrdinaryBorderedMatchgatePalette P)
    (signing : OrdinaryCostedWireSigning P)
    (input : PlaneInput P)
    (assignment : Fin input.val.edgeCount → Fin 2)
    (heven : OrdinaryLocallyEven tables input assignment)
    (index : ℕ) (hindex : index < input.val.left.length) :
    let row := input.val.left[index]
    let hvalid := input.property.1.1 row
      (List.getElem_mem hindex)
    let chart := tables.left ⟨row.label, hvalid.1⟩
    let blocks := ordinaryLocallyEvenBlockFamily
      tables signing input assignment heven
    rowValue P.palette.left assignment row =
      chart.scalar *
        pfaffian (blocks[index]'(by
          rw [ordinaryLocallyEvenBlockFamily_length]
          omega)).matrix := by
  intro row hvalid chart blocks
  let selected : Fin
      (rawCodeOrdinaryNumericPlacedBlocks tables input.val).length :=
    ⟨index, by rw [rawCodeOrdinaryNumericPlacedBlocks_length]; omega⟩
  have hwordEven := heven selected
  have hlength := ordinaryActualLeftVertex_wordLength
    tables input assignment index hindex
  dsimp only at hlength
  have hchartEven :
      ((occupiedBooleanPorts
        (ordinaryRowLocalAssignment row hvalid.2 assignment)).card +
          chart.auxiliaryCount) % 2 = 0 := by
    rw [← hlength]
    exact hwordEven
  have hrow := ordinaryEvenRow_value_eq_scalar_mul_occupiedPfaffian
    P.palette.left tables.left row hvalid assignment hchartEven
  dsimp only at hrow
  have hblock := ordinaryLocallyEvenBlockFamily_left_pfaffian
    tables signing input assignment heven index hindex
  dsimp only at hblock
  rw [hblock]
  exact hrow

/-- The corresponding right-shore identity has the same zero-case
coverage and source-paid auxiliary placement. -/
theorem ordinaryLocallyEvenRightRow_value_eq_vertexPfaffian
    (tables : OrdinaryBorderedMatchgatePalette P)
    (signing : OrdinaryCostedWireSigning P)
    (input : PlaneInput P)
    (assignment : Fin input.val.edgeCount → Fin 2)
    (heven : OrdinaryLocallyEven tables input assignment)
    (index : ℕ) (hindex : index < input.val.right.length) :
    let row := input.val.right[index]
    let hvalid := input.property.1.2.1 row
      (List.getElem_mem hindex)
    let chart := tables.right ⟨row.label, hvalid.1⟩
    let blocks := ordinaryLocallyEvenBlockFamily
      tables signing input assignment heven
    rowValue P.palette.right assignment row =
      chart.scalar *
        pfaffian (blocks[input.val.left.length + index]'(by
          rw [ordinaryLocallyEvenBlockFamily_length]
          omega)).matrix := by
  intro row hvalid chart blocks
  let selected : Fin
      (rawCodeOrdinaryNumericPlacedBlocks tables input.val).length :=
    ⟨input.val.left.length + index, by
      rw [rawCodeOrdinaryNumericPlacedBlocks_length]
      omega⟩
  have hwordEven := heven selected
  have hlength := ordinaryActualRightVertex_wordLength
    tables input assignment index hindex
  dsimp only at hlength
  have hchartEven :
      ((occupiedBooleanPorts
        (ordinaryRowLocalAssignment row hvalid.2 assignment)).card +
          chart.auxiliaryCount) % 2 = 0 := by
    rw [← hlength]
    exact hwordEven
  have hrow := ordinaryEvenRow_value_eq_scalar_mul_occupiedPfaffian
    P.palette.right tables.right row hvalid assignment hchartEven
  dsimp only at hrow
  have hblock := ordinaryLocallyEvenBlockFamily_right_pfaffian
    tables signing input assignment heven index hindex
  dsimp only at hblock
  rw [hblock]
  exact hrow

end SymPlGH.Bridge.Gaussian
