module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryActualVertexChartCell
public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryFilteredEvenBlockFamily

/-!
# From occupied numeric cells to a chart Pfaffian

This is the finite-dimensional algebra step after the official
compiler's per-vertex cell and selected-word length equalities. It
uses no invertibility, rank, or nonzero scalar assumption.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Core.Gaussian
open SymPlGH.Problem.Matching
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Algorithm.Pfaffian.Gaussian

private theorem pfaffian_finCast_vertex
    {K : Type} [Field K] {n m : ℕ}
    (h : n = m) (matrix : Matrix (Fin m) (Fin m) K) :
    pfaffian (fun i j : Fin n =>
      matrix (Fin.cast h i) (Fin.cast h j)) =
      pfaffian matrix := by
  cases h
  rfl

/-- A numeric even block whose occupied cells and length agree with
one bordered chart has exactly that chart's scalar-free Pfaffian.
This includes empty, singular, and zero-valued blocks. -/
theorem ordinaryNumericWordEvenBlock_pfaffian_of_chartCells
    {P : SymPlGH.Statement.Presentation 2}
    (word : List ℕ)
    (heven : word.length % 2 = 0)
    (records : List (NumericWeightedEdge P.K))
    (hoff : EdgeListOffDiagonal records)
    {n r : ℕ}
    (quadratic : Matrix (Fin n) (Fin n) P.K)
    (linear : Fin n → Fin r → P.K)
    (occupied : Finset (Fin n))
    (hsize : word.length = occupied.card + r)
    (hcell : ∀ i j : Fin (occupied.card + r),
      numericSkewCell
        ((word[i.val]?.getD 0),
         (word[j.val]?.getD 0)) records =
        borderedOccupiedQuadratic quadratic linear
          occupied i j) :
    pfaffian (ordinaryNumericWordEvenBlock
      word heven records hoff).matrix =
      pfaffian (borderedOccupiedQuadratic
        quadratic linear occupied) := by
  let numericMatrix : Matrix (Fin word.length)
      (Fin word.length) P.K :=
    fun i j => numericSkewCell
      (word.get i, word.get j) records
  let chartMatrix :=
    borderedOccupiedQuadratic quadratic linear occupied
  have hevenSize : 2 * (word.length / 2) = word.length := by
    omega
  have hnumeric :
      pfaffian (ordinaryNumericWordEvenBlock
        word heven records hoff).matrix =
        pfaffian numericMatrix := by
    change pfaffian (fun i j : Fin (2 * (word.length / 2)) =>
      numericMatrix (Fin.cast hevenSize i)
        (Fin.cast hevenSize j)) = _
    exact pfaffian_finCast_vertex hevenSize numericMatrix
  have hentry : numericMatrix =
      (fun i j : Fin word.length =>
        chartMatrix (Fin.cast hsize i)
          (Fin.cast hsize j)) := by
    funext i j
    have hi := i.isLt
    have hj := j.isLt
    have h := hcell (Fin.cast hsize i)
      (Fin.cast hsize j)
    simpa only [numericMatrix, chartMatrix,
      Fin.val_cast, List.get_eq_getElem,
      List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hj,
      Option.getD_some] using h
  calc
    pfaffian (ordinaryNumericWordEvenBlock
      word heven records hoff).matrix =
        pfaffian numericMatrix := hnumeric
    _ = pfaffian (fun i j : Fin word.length =>
          chartMatrix (Fin.cast hsize i)
            (Fin.cast hsize j)) := by rw [hentry]
    _ = pfaffian chartMatrix :=
      pfaffian_finCast_vertex hsize chartMatrix

/-- At every left public vertex, the numeric even block read from
the official signed packet has the supplied chart's scalar-free
occupied Pfaffian. The evenness proof is the only local premise. -/
theorem ordinaryActualLeftVertex_pfaffian
    {P : SymPlGH.Statement.Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (signing : OrdinaryCostedWireSigning P)
    (input : SymPlGH.Statement.PlaneInput P)
    (assignment : Fin input.val.edgeCount → Fin 2)
    (index : ℕ) (hindex : index < input.val.left.length) :
    let row := input.val.left[index]
    let hvalid := input.property.1.1 row
      (List.getElem_mem hindex)
    let chart := tables.left ⟨row.label, hvalid.1⟩
    let occupied := occupiedBooleanPorts
      (ordinaryRowLocalAssignment row hvalid.2 assignment)
    let selected :=
      (rawCodeOrdinaryNumericPlacedBlocks
        tables input.val)[index]'(by
          rw [rawCodeOrdinaryNumericPlacedBlocks_length]
          omega)
    let word := selected.indices.filter
      (ordinaryKeepNumericMode assignment)
    let records :=
      ((planeInputOrdinarySignedSparseDataProgram
        tables signing).run input).2.1
    let hoff : EdgeListOffDiagonal records := by
      obtain ⟨_, _, hlocal, _⟩ :=
        planeInputOrdinarySignedSparseDataProgram_certified
          tables signing input
      exact hlocal
    ∀ heven : word.length % 2 = 0,
      pfaffian (ordinaryNumericWordEvenBlock
        word heven records hoff).matrix =
      pfaffian (borderedOccupiedQuadratic
        chart.quadratic chart.linear occupied) := by
  intro row hvalid chart occupied selected word records hoff heven
  have hsize : word.length =
      occupied.card + chart.auxiliaryCount :=
    ordinaryActualLeftVertex_wordLength
      tables input assignment index hindex
  have hcell (i j : Fin
      (occupied.card + chart.auxiliaryCount)) :
      numericSkewCell
        ((word[i.val]?.getD 0),
         (word[j.val]?.getD 0)) records =
        borderedOccupiedQuadratic chart.quadratic
          chart.linear occupied i j :=
    ordinaryActualLeftVertex_chartCell
      tables signing input assignment index hindex i j
  exact ordinaryNumericWordEvenBlock_pfaffian_of_chartCells
    word heven records hoff chart.quadratic chart.linear
      occupied hsize hcell

/-- The same exact Pfaffian equality holds for each right public
vertex, with its source-paid auxiliary offset. -/
theorem ordinaryActualRightVertex_pfaffian
    {P : SymPlGH.Statement.Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (signing : OrdinaryCostedWireSigning P)
    (input : SymPlGH.Statement.PlaneInput P)
    (assignment : Fin input.val.edgeCount → Fin 2)
    (index : ℕ) (hindex : index < input.val.right.length) :
    let row := input.val.right[index]
    let hvalid := input.property.1.2.1 row
      (List.getElem_mem hindex)
    let chart := tables.right ⟨row.label, hvalid.1⟩
    let occupied := occupiedBooleanPorts
      (ordinaryRowLocalAssignment row hvalid.2 assignment)
    let selected :=
      (rawCodeOrdinaryNumericPlacedBlocks
        tables input.val)[input.val.left.length + index]'(by
          rw [rawCodeOrdinaryNumericPlacedBlocks_length]
          omega)
    let word := selected.indices.filter
      (ordinaryKeepNumericMode assignment)
    let records :=
      ((planeInputOrdinarySignedSparseDataProgram
        tables signing).run input).2.1
    let hoff : EdgeListOffDiagonal records := by
      obtain ⟨_, _, hlocal, _⟩ :=
        planeInputOrdinarySignedSparseDataProgram_certified
          tables signing input
      exact hlocal
    ∀ heven : word.length % 2 = 0,
      pfaffian (ordinaryNumericWordEvenBlock
        word heven records hoff).matrix =
      pfaffian (borderedOccupiedQuadratic
        chart.quadratic chart.linear occupied) := by
  intro row hvalid chart occupied selected word records hoff heven
  have hsize : word.length =
      occupied.card + chart.auxiliaryCount :=
    ordinaryActualRightVertex_wordLength
      tables input assignment index hindex
  have hcell (i j : Fin
      (occupied.card + chart.auxiliaryCount)) :
      numericSkewCell
        ((word[i.val]?.getD 0),
         (word[j.val]?.getD 0)) records =
        borderedOccupiedQuadratic chart.quadratic
          chart.linear occupied i j :=
    ordinaryActualRightVertex_chartCell
      tables signing input assignment index hindex i j
  exact ordinaryNumericWordEvenBlock_pfaffian_of_chartCells
    word heven records hoff chart.quadratic chart.linear
      occupied hsize hcell

end SymPlGH.Bridge.Gaussian
