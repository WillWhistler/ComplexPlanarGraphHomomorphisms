module

public import SymPlGH.Core.Boolean.BooleanFullPhasePivot
public import SymPlGH.Complexity.Structured.BooleanFullPhasePivotCorrect

/-!
# Costed odd-phase cross-coupling certificate

When a pivot unary coefficient is odd, its coordinate change couples
the pivot variable to residual variables. The two bits produced here
record those couplings explicitly. This prevents a recursive evaluator
from treating the pivot pair as independent when it is not.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Core
open LinearMap (BilinForm)

/-- The two pivot-to-residual cross bits for one basis index. -/
def booleanFullPivotCross
    (context : BooleanFullPhasePivotContext)
    (index : ℕ) : Bool × Bool :=
  let pivot := context.1.1
  let matrix := context.1.2
  let phases := context.2
  (pivotFirstCross
      (oddPhaseBit (booleanPhaseGet phases pivot.1))
      (booleanMatrixGet matrix (index, pivot.2)),
    pivotSecondCross
      (oddPhaseBit (booleanPhaseGet phases pivot.2))
      (booleanMatrixGet matrix (index, pivot.1)))

/-- Four source-paid lookups and one fixed Boolean map compute a
cross-coupling certificate. -/
noncomputable def booleanFullPivotCrossProgram :
    Program (BooleanFullPhasePivotContext × ℕ) (Bool × Bool)
      (prodBitEncoding
        booleanFullPhasePivotContextEncoding natBitEncoding)
      (prodBitEncoding boolBitEncoding boolBitEncoding) := by
  let N := natBitEncoding
  let P := booleanMatrixPositionEncoding
  let M := booleanMatrixEncoding
  let L := listBitEncoding phase4BitEncoding
  let C := booleanPivotContextEncoding
  let D := booleanFullPhasePivotContextEncoding
  let I := prodBitEncoding D N
  let context : Program (BooleanFullPhasePivotContext × ℕ)
      BooleanFullPhasePivotContext I D := projectFirst D N
  let index : Program (BooleanFullPhasePivotContext × ℕ)
      ℕ I N := projectSecond D N
  let matrixContext := (projectFirst C L).comp context
  let phases := (projectSecond C L).comp context
  let pivot := (projectFirst P M).comp matrixContext
  let matrix := (projectSecond P M).comp matrixContext
  let p := (projectFirst N N).comp pivot
  let q := (projectSecond N N).comp pivot
  let matrixLookup (column : Program
      (BooleanFullPhasePivotContext × ℕ) ℕ I N) :
      Program (BooleanFullPhasePivotContext × ℕ)
        Bool I boolBitEncoding :=
    booleanMatrixGetProgram.comp
      ((index.fanout column).fanout matrix)
  let oddLookup (atIndex : Program
      (BooleanFullPhasePivotContext × ℕ) ℕ I N) :
      Program (BooleanFullPhasePivotContext × ℕ)
        Bool I boolBitEncoding :=
    oddPhaseBitProgram.comp
      ((selectFramedListGetD phase4BitEncoding 0).comp
        (atIndex.fanout phases))
  let oddp := oddLookup p
  let oddq := oddLookup q
  let aiq := matrixLookup q
  let aip := matrixLookup p
  let B := boolBitEncoding
  let BB := prodBitEncoding B B
  let BBBB := prodBitEncoding BB BB
  let calculate : Program
      ((Bool × Bool) × (Bool × Bool))
      (Bool × Bool) BBBB BB :=
    ofFiniteDomain BBBB BB
      (fun bits =>
        (pivotFirstCross bits.1.1 bits.2.1,
          pivotSecondCross bits.1.2 bits.2.2))
  exact (calculate.comp
    ((oddp.fanout oddq).fanout
      (aiq.fanout aip))).transport
        (fun input => booleanFullPivotCross input.1 input.2)
        (fun _ => rfl)

/-- The program computes the cross-coupling bits at the index. -/
@[simp] theorem booleanFullPivotCrossProgram_run
    (context : BooleanFullPhasePivotContext)
    (index : ℕ) :
    booleanFullPivotCrossProgram.run (context, index) =
      booleanFullPivotCross context index := rfl

/-- One cross-coupling pair per physically supplied basis index. -/
noncomputable def booleanFullPivotCrossesProgram :
    Program
      (BooleanFullPhasePivotContext × List ℕ)
      (List (Bool × Bool))
      (prodBitEncoding
        booleanFullPhasePivotContextEncoding
        (listBitEncoding natBitEncoding))
      (listBitEncoding
        (prodBitEncoding boolBitEncoding boolBitEncoding)) :=
  retainedWordRow booleanFullPivotCrossProgram

/-- The program computes the cross-coupling bits at all requested indices. -/
@[simp] theorem booleanFullPivotCrossesProgram_run
    (context : BooleanFullPhasePivotContext)
    (indices : List ℕ) :
    booleanFullPivotCrossesProgram.run (context, indices) =
      indices.map (booleanFullPivotCross context) := rfl

end SymPlGH.Complexity.Structured
