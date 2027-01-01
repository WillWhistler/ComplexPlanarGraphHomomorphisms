module

public import SymPlGH.Problem.GraphMatrixPinned.GraphMatrixPinnedEncodedValue
public import SymPlGH.Problem.GraphMatrixTwo.GraphMatrixTwoEquivWeightFiberMoments
public import SymPlGH.Problem.GraphMatrixTwo.GraphMatrixTwoEquivUniformPairCodeProgram
public import SymPlGH.Complexity.Structured.NaturalMultiplication
public import SymPlGH.Complexity.Structured.UnaryConversion
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Costed anchor positions for pinned positive moments

With `t+1` consecutive copies of each source variable, the first copy
of source vertex `v` has numeric index `v*(t+1)`. Each physical pin and
diagonal mark is sent to that anchor position, preserving the order and
multiplicity of both input rows.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity.Structured

abbrev GraphMatrixPinnedUniformAnchorProgram.N := natBitEncoding
open GraphMatrixPinnedUniformAnchorProgram
abbrev GraphMatrixPinnedUniformAnchorProgram.U := unaryNatBitEncoding
abbrev GraphMatrixPinnedUniformAnchorProgram.Pin := rawPinWordBitEncoding

/-- Binary anchor index from an input-paid unary copy exponent and a
binary source vertex index. -/
noncomputable def pinnedUniformAnchorIndexProgram :
    Program (ℕ × ℕ) ℕ (prodBitEncoding U N) N := by
  let exponent := projectFirst U N
  let vertex := projectSecond U N
  let copies := successor.comp (unaryToBinary.comp exponent)
  exact multiplication.comp (vertex.fanout copies)

/-- The anchor of a vertex is `vertex * (t + 1)`. -/
@[simp] theorem pinnedUniformAnchorIndexProgram_run
    (t vertex : ℕ) :
    pinnedUniformAnchorIndexProgram.run (t, vertex) =
      vertex * (t + 1) := by
  simp [pinnedUniformAnchorIndexProgram]

/-- Keep both label coordinates of a pin while moving its variable
index to the first copy. -/
noncomputable def pinnedUniformAnchorPinProgram :
    Program (ℕ × RawPinWord) RawPinWord
      (prodBitEncoding U Pin) Pin := by
  let exponent := projectFirst U Pin
  let pin := projectSecond U Pin
  let vertex := (projectFirst N (prodBitEncoding N N)).comp pin
  let labels := (projectSecond N (prodBitEncoding N N)).comp pin
  exact (pinnedUniformAnchorIndexProgram.comp
    (exponent.fanout vertex)).fanout labels

/-- The pin program moves a pin to the anchor of its vertex. -/
@[simp] theorem pinnedUniformAnchorPinProgram_run
    (t vertex row column : ℕ) :
    pinnedUniformAnchorPinProgram.run
        (t, (vertex, (row, column))) =
      (vertex * (t + 1), (row, column)) := by
  simp [pinnedUniformAnchorPinProgram, Pin,
    rawPinWordBitEncoding]

/-- Every source pin remains one pin on the corresponding anchor
copy, including repeated and conflicting entries. -/
noncomputable def pinnedUniformAnchorPinsProgram :
    Program (ℕ × List RawPinWord) (List RawPinWord)
      (prodBitEncoding U (listBitEncoding Pin))
      (listBitEncoding Pin) :=
  retainedWordRow pinnedUniformAnchorPinProgram

/-- The pins program moves every pin to the anchor of its vertex. -/
@[simp] theorem pinnedUniformAnchorPinsProgram_run
    (t : ℕ) (pins : List RawPinWord) :
    pinnedUniformAnchorPinsProgram.run (t, pins) =
      pins.map fun pin =>
        (pin.1 * (t + 1), pin.2) := by
  rw [pinnedUniformAnchorPinsProgram, retainedWordRow_run]
  apply List.map_congr_left
  intro pin _
  rcases pin with ⟨vertex, row, column⟩
  exact pinnedUniformAnchorPinProgram_run t vertex row column

/-- Every diagonal mark remains one mark on the corresponding anchor
copy, including duplicates. -/
noncomputable def pinnedUniformAnchorDiagonalProgram :
    Program (ℕ × List ℕ) (List ℕ)
      (prodBitEncoding U (listBitEncoding N))
      (listBitEncoding N) :=
  retainedWordRow pinnedUniformAnchorIndexProgram

/-- The diagonal program moves every diagonal vertex to its anchor. -/
@[simp] theorem pinnedUniformAnchorDiagonalProgram_run
    (t : ℕ) (diagonal : List ℕ) :
    pinnedUniformAnchorDiagonalProgram.run (t, diagonal) =
      diagonal.map fun vertex => vertex * (t + 1) := by
  rw [pinnedUniformAnchorDiagonalProgram, retainedWordRow_run]
  simp

end SymPlGH.Problem.GraphMatrix
