module

public import SymPlGH.Bridge.SelectedPivotBlockPacketProgram
public import SymPlGH.Bridge.Finite.FinitePivotOrderCompletion
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Matrix.Block
public import SymPlGH.Complexity.Structured.FramedListFirstIndex

/-!
# Costed numeric positions of compact pivot coordinates

The canonical bounded-feature order is physically a framed list of
binary exponent rows. A retained-order first-occurrence scanner
converts supplied pivot rows into binary numeric positions. The
decoded typed order uses precisely the same physical rows, so these
positions certify the pivot-position premise of the selected packet.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Statement

/-- One standard-TM2 scan per supplied pivot row. The pivot row and
coordinate order are framed, and the program is total if a pivot row
is absent (the scanner then returns the order length). -/
noncomputable def compactPivotPositionProgram :
    Program (List (List ℕ) × List (List ℕ)) (List ℕ)
      (prodBitEncoding
        (listBitEncoding (listBitEncoding natBitEncoding))
        (listBitEncoding (listBitEncoding natBitEncoding)))
      (listBitEncoding natBitEncoding) := by
  let E := listBitEncoding natBitEncoding
  let O := listBitEncoding E
  exact retainedWordRow
    ((firstIndexFramedList E).comp (swapProduct O E))

/-- The pivot position program finds the position of each pivot in the order. -/
@[simp] theorem compactPivotPositionProgram_run
    (order pivots : List (List ℕ)) :
    compactPivotPositionProgram.run (order, pivots) =
      pivots.map order.idxOf := by
  simp [compactPivotPositionProgram]

/-- The unary degree produces the complete canonical coordinate
order internally before the supplied raw pivot rows are scanned. -/
noncomputable def canonicalCompactPivotPositionProgram
    {C : Type} [Fintype C] [DecidableEq C] :
    Program (ℕ × List (List ℕ)) (List ℕ)
      (prodBitEncoding unaryNatBitEncoding
        (listBitEncoding (listBitEncoding natBitEncoding)))
      (listBitEncoding natBitEncoding) := by
  let U := unaryNatBitEncoding
  let O := listBitEncoding (listBitEncoding natBitEncoding)
  let degree := projectFirst U O
  let pivots := projectSecond U O
  let order := (boundedFeatureCoordinateOrderProgram
    (C := C)).comp degree
  exact compactPivotPositionProgram.comp (order.fanout pivots)

/-- The canonical pivot position program finds the position of each pivot in the bounded feature
    order. -/
@[simp] theorem canonicalCompactPivotPositionProgram_run
    {C : Type} [Fintype C] [DecidableEq C]
    (n : ℕ) (pivots : List (List ℕ)) :
    (canonicalCompactPivotPositionProgram (C := C)).run
        (n, pivots) =
      pivots.map
        ((boundedFeatureCoordinateOrderProgram (C := C)).run n).idxOf := by
  simp [canonicalCompactPivotPositionProgram]

end SymPlGH.Bridge
