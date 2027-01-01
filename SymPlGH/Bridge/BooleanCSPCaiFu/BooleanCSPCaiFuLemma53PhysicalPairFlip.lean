module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualDSquaredAdjacentJoin

@[expose] public section

attribute [local simp] Function.swap

/-!
# The first physical four-port flip in Cai–Fu Section 5.3

The actual D-squared block flips the final adjacent pair of a right
four-port tensor. Its exposed pair remains on the left shore; this
module records that physical type and the exact matrix effect rather
than asserting an unavailable all-right boundary.
-/

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu

variable {K : Type} [Field K] {palette : Palette K 2}

/-- Exact four-bit tensor of the last-pair physical flip. -/
def caiFuFourLastPairFlippedTable
    (scalar : K) (table : (Fin 4 → Fin 2) → K)
    (bits : Fin 4 → Fin 2) : K :=
  scalar * table ![bits 0, bits 1,
    caiFuPairFlipBit (bits 2), caiFuPairFlipBit (bits 3)]

/-- The outer block of the even four-port signature matrix in
`M_{x1 x2,x4 x3}` orientation. -/
def caiFuFourOuterBlock (table : (Fin 4 → Fin 2) → K) :
    Matrix (Fin 2) (Fin 2) K :=
  ![![table ![0,0,0,0], table ![0,0,1,1]],
    ![table ![1,1,0,0], table ![1,1,1,1]]]

/-- The corresponding inner block in the same column order. -/
def caiFuFourInnerBlock (table : (Fin 4 → Fin 2) → K) :
    Matrix (Fin 2) (Fin 2) K :=
  ![![table ![0,1,1,0], table ![0,1,0,1]],
    ![table ![1,0,1,0], table ![1,0,0,1]]]

/-- The source's outer two-by-two determinant in the paper's
`M_{x1 x2,x4 x3}` orientation. -/
def caiFuFourOuterDet (table : (Fin 4 → Fin 2) → K) : K :=
  table ![0,0,0,0] * table ![1,1,1,1] -
    table ![0,0,1,1] * table ![1,1,0,0]

/-- The source's inner two-by-two determinant in the same ordered
matrix convention. -/
def caiFuFourInnerDet (table : (Fin 4 → Fin 2) → K) : K :=
  table ![0,1,1,0] * table ![1,0,0,1] -
    table ![0,1,0,1] * table ![1,0,1,0]

/-- The exact middle-pair flip of Lemma 5.3, in source port
order `x1,x2,x3,x4`. -/
def caiFuFourMiddlePairFlippedTable
    (scalar : K) (table : (Fin 4 → Fin 2) → K)
    (bits : Fin 4 → Fin 2) : K :=
  scalar * table ![bits 0, caiFuPairFlipBit (bits 1),
    caiFuPairFlipBit (bits 2), bits 3]

/-- Flipping the middle pair moves the inner matrix to the outer
matrix, with the same ordered columns as the paper. -/
theorem caiFuFourMiddlePair_outerDet
    (scalar : K) (table : (Fin 4 → Fin 2) → K) :
    caiFuFourOuterDet (caiFuFourMiddlePairFlippedTable scalar table) =
      scalar ^ 2 * caiFuFourInnerDet table := by
  simp [caiFuFourOuterDet, caiFuFourInnerDet,
    caiFuFourMiddlePairFlippedTable, caiFuPairFlipBit]
  ring

/-- The original outer matrix becomes the middle-flipped inner
matrix, again without a hidden transpose. -/
theorem caiFuFourMiddlePair_innerDet
    (scalar : K) (table : (Fin 4 → Fin 2) → K) :
    caiFuFourInnerDet (caiFuFourMiddlePairFlippedTable scalar table) =
      scalar ^ 2 * caiFuFourOuterDet table := by
  simp [caiFuFourOuterDet, caiFuFourInnerDet,
    caiFuFourMiddlePairFlippedTable, caiFuPairFlipBit]
  ring

/-- The paper's inner/outer exchange reverses the matchgate
determinant defect while charging one squared scalar. -/
theorem caiFuFourMiddlePair_detDefect
    (scalar : K) (table : (Fin 4 → Fin 2) → K) :
    caiFuFourOuterDet (caiFuFourMiddlePairFlippedTable scalar table) -
      caiFuFourInnerDet (caiFuFourMiddlePairFlippedTable scalar table) =
      -(scalar ^ 2) *
        (caiFuFourOuterDet table - caiFuFourInnerDet table) := by
  rw [caiFuFourMiddlePair_outerDet,
    caiFuFourMiddlePair_innerDet]
  ring

end SymPlGH.Bridge
