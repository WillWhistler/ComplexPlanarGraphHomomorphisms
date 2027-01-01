module

public import SymPlGH.Core.Boolean.BooleanFullPhasePivot
public import SymPlGH.Complexity.Structured.BooleanAlternatingPivot
public import SymPlGH.Complexity.Structured.BooleanPhaseTable
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.Finite

/-!
# Costed full mod-four coefficients for one Boolean pivot

The input carries a physical Boolean matrix, one indexed pivot, and
an aligned physical list of four-state unary phase coefficients.
One requested residual basis index produces its updated unary tag.
One requested residual pair produces its full Boolean pair bit,
including the extra terms induced by odd pivot coefficients. Each
lookup reads a physically supplied matrix row or phase-list entry;
out-of-range entries default to zero. Framed request lists lift both
one-entry programs to uniform standard polynomial-time TM2s.

The local formulas are for residual indices distinct from the pivots.
The programs are total for all natural indices; their mathematical
interpretation is guarded by those index hypotheses.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Core

/-- The context of a full-phase pivot: a pivot context and the phase tags. -/
abbrev BooleanFullPhasePivotContext :=
  BooleanPivotContext × List (Fin 4)

/-- The bit encoding of `BooleanFullPhasePivotContext`. -/
abbrev booleanFullPhasePivotContextEncoding :
    BitEncoding BooleanFullPhasePivotContext :=
  prodBitEncoding booleanPivotContextEncoding
    (listBitEncoding phase4BitEncoding)

/-- A missing mod-four phase coefficient reads as zero. -/
def booleanPhaseGet
    (phases : List (Fin 4)) (index : ℕ) : Fin 4 :=
  phases[index]?.getD 0

/-- The odd bit of an exact four-state phase tag is a fixed finite
lookup in the bit model. -/
noncomputable def oddPhaseBitProgram :
    Program (Fin 4) Bool
      phase4BitEncoding boolBitEncoding :=
  ofFiniteDomain phase4BitEncoding boolBitEncoding
    oddPhaseBit

/-- Total one-index mod-four unary update. -/
def booleanFullPivotUnary
    (context : BooleanFullPhasePivotContext)
    (index : ℕ) : Fin 4 :=
  let pivot := context.1.1
  let matrix := context.1.2
  let phases := context.2
  pivotUnaryPhase
    (booleanPhaseGet phases index)
    (booleanPhaseGet phases pivot.1)
    (booleanPhaseGet phases pivot.2)
    (booleanMatrixGet matrix (index, pivot.2))
    (booleanMatrixGet matrix (index, pivot.1))

/-- Two matrix reads and three phase-list reads, followed by a fixed
finite lookup, produce one updated unary tag. -/
noncomputable def booleanFullPivotUnaryProgram :
    Program (BooleanFullPhasePivotContext × ℕ) (Fin 4)
      (prodBitEncoding
        booleanFullPhasePivotContextEncoding natBitEncoding)
      phase4BitEncoding := by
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
  let lookupMatrix (column : Program
      (BooleanFullPhasePivotContext × ℕ) ℕ I N) :
      Program (BooleanFullPhasePivotContext × ℕ)
        Bool I boolBitEncoding :=
    booleanMatrixGetProgram.comp
      ((index.fanout column).fanout matrix)
  let lookupPhase (atIndex : Program
      (BooleanFullPhasePivotContext × ℕ) ℕ I N) :
      Program (BooleanFullPhasePivotContext × ℕ)
        (Fin 4) I phase4BitEncoding :=
    (selectFramedListGetD phase4BitEncoding 0).comp
      (atIndex.fanout phases)
  let ai := lookupPhase index
  let ap := lookupPhase p
  let aq := lookupPhase q
  let aiq := lookupMatrix q
  let aip := lookupMatrix p
  let F := phase4BitEncoding
  let B := boolBitEncoding
  let FF := prodBitEncoding F F
  let BB := prodBitEncoding B B
  let triple := prodBitEncoding FF (prodBitEncoding F BB)
  let calculate : Program
      ((Fin 4 × Fin 4) × (Fin 4 × (Bool × Bool)))
      (Fin 4) triple F :=
    ofFiniteDomain triple F
      (fun bits => pivotUnaryPhase
        bits.1.1 bits.1.2 bits.2.1
        bits.2.2.1 bits.2.2.2)
  exact (calculate.comp
    ((ai.fanout ap).fanout
      (aq.fanout (aiq.fanout aip)))).transport
        (fun input => booleanFullPivotUnary input.1 input.2)
        (fun _ => rfl)

/-- The program computes the updated unary tag at the index after a pair pivot. -/
@[simp] theorem booleanFullPivotUnaryProgram_run
    (context : BooleanFullPhasePivotContext)
    (index : ℕ) :
    booleanFullPivotUnaryProgram.run (context, index) =
      booleanFullPivotUnary context index := rfl

/-- Lift the unary update over a physical list of basis indices. -/
noncomputable def booleanFullPivotUnariesProgram :
    Program
      (BooleanFullPhasePivotContext × List ℕ)
      (List (Fin 4))
      (prodBitEncoding
        booleanFullPhasePivotContextEncoding
        (listBitEncoding natBitEncoding))
      (listBitEncoding phase4BitEncoding) :=
  retainedWordRow booleanFullPivotUnaryProgram

/-- The program computes the updated unary tags at all requested indices. -/
@[simp] theorem booleanFullPivotUnariesProgram_run
    (context : BooleanFullPhasePivotContext)
    (indices : List ℕ) :
    booleanFullPivotUnariesProgram.run (context, indices) =
      indices.map (booleanFullPivotUnary context) := rfl

/-- Total one-pair update including odd-pivot cross terms. -/
def booleanFullPivotPair
    (context : BooleanFullPhasePivotContext)
    (position : BooleanMatrixPosition) : Bool :=
  let pivot := context.1.1
  let matrix := context.1.2
  let phases := context.2
  let i := position.1
  let j := position.2
  pivotFullPair
    (booleanMatrixGet matrix (i, j))
    (booleanMatrixGet matrix (i, pivot.2))
    (booleanMatrixGet matrix (pivot.1, j))
    (booleanMatrixGet matrix (i, pivot.1))
    (booleanMatrixGet matrix (pivot.2, j))
    (oddPhaseBit (booleanPhaseGet phases pivot.1))
    (oddPhaseBit (booleanPhaseGet phases pivot.2))

/-- Five matrix reads and two phase-list reads implement the full
residual pair update under standard physical bit encodings. -/
noncomputable def booleanFullPivotPairProgram :
    Program
      (BooleanFullPhasePivotContext × BooleanMatrixPosition)
      Bool
      (prodBitEncoding booleanFullPhasePivotContextEncoding
        booleanMatrixPositionEncoding)
      boolBitEncoding := by
  let N := natBitEncoding
  let P := booleanMatrixPositionEncoding
  let M := booleanMatrixEncoding
  let L := listBitEncoding phase4BitEncoding
  let C := booleanPivotContextEncoding
  let D := booleanFullPhasePivotContextEncoding
  let I := prodBitEncoding D P
  let context : Program
      (BooleanFullPhasePivotContext × BooleanMatrixPosition)
      BooleanFullPhasePivotContext I D := projectFirst D P
  let position : Program
      (BooleanFullPhasePivotContext × BooleanMatrixPosition)
      BooleanMatrixPosition I P := projectSecond D P
  let matrixContext := (projectFirst C L).comp context
  let phases := (projectSecond C L).comp context
  let pivot := (projectFirst P M).comp matrixContext
  let matrix := (projectSecond P M).comp matrixContext
  let i := (projectFirst N N).comp position
  let j := (projectSecond N N).comp position
  let p := (projectFirst N N).comp pivot
  let q := (projectSecond N N).comp pivot
  let lookupMatrix (row col : Program
      (BooleanFullPhasePivotContext × BooleanMatrixPosition)
        ℕ I N) :
      Program
        (BooleanFullPhasePivotContext × BooleanMatrixPosition)
        Bool I boolBitEncoding :=
    booleanMatrixGetProgram.comp
      ((row.fanout col).fanout matrix)
  let lookupOdd (atIndex : Program
      (BooleanFullPhasePivotContext × BooleanMatrixPosition)
        ℕ I N) :
      Program
        (BooleanFullPhasePivotContext × BooleanMatrixPosition)
        Bool I boolBitEncoding :=
    oddPhaseBitProgram.comp
      ((selectFramedListGetD phase4BitEncoding 0).comp
        (atIndex.fanout phases))
  let bij := lookupMatrix i j
  let aiq := lookupMatrix i q
  let apj := lookupMatrix p j
  let aip := lookupMatrix i p
  let aqj := lookupMatrix q j
  let oddp := lookupOdd p
  let oddq := lookupOdd q
  let B := boolBitEncoding
  let BB := prodBitEncoding B B
  let BBB := prodBitEncoding BB B
  let BBBB := prodBitEncoding BBB B
  let BBBBB := prodBitEncoding BBBB B
  let BBBBBB := prodBitEncoding BBBBB B
  let seven := prodBitEncoding BBBBBB B
  let calculate : Program
      ((((((Bool × Bool) × Bool) × Bool) × Bool) × Bool) × Bool)
      Bool seven B :=
    ofFiniteDomain seven B
      (fun bits => pivotFullPair
        bits.1.1.1.1.1.1 bits.1.1.1.1.1.2
        bits.1.1.1.1.2 bits.1.1.1.2
        bits.1.1.2 bits.1.2 bits.2)
  exact (calculate.comp
    (((((bij.fanout aiq).fanout apj).fanout aip).fanout
      aqj).fanout oddp |>.fanout oddq)).transport
        (fun input => booleanFullPivotPair input.1 input.2)
        (fun _ => rfl)

/-- The program computes the updated polar cell at the position after a pair pivot. -/
@[simp] theorem booleanFullPivotPairProgram_run
    (context : BooleanFullPhasePivotContext)
    (position : BooleanMatrixPosition) :
    booleanFullPivotPairProgram.run (context, position) =
      booleanFullPivotPair context position := rfl

/-- Lift the full pair update over physically framed requests. -/
noncomputable def booleanFullPivotPairsProgram :
    Program
      (BooleanFullPhasePivotContext ×
        List BooleanMatrixPosition)
      (List Bool)
      (prodBitEncoding
        booleanFullPhasePivotContextEncoding
        (listBitEncoding booleanMatrixPositionEncoding))
      (listBitEncoding boolBitEncoding) :=
  retainedWordRow booleanFullPivotPairProgram

/-- The program computes the updated polar cells at all requested positions. -/
@[simp] theorem booleanFullPivotPairsProgram_run
    (context : BooleanFullPhasePivotContext)
    (positions : List BooleanMatrixPosition) :
    booleanFullPivotPairsProgram.run (context, positions) =
      positions.map (booleanFullPivotPair context) := rfl

end SymPlGH.Complexity.Structured
