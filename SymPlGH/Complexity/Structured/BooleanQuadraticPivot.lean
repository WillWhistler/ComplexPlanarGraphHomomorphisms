module

public import SymPlGH.Complexity.Structured.BooleanAlternatingPivot

/-!
# Costed basis and quadratic coefficients for one Boolean pivot

The matrix and an aligned, physically framed list of quadratic basis
values are supplied. For each physically requested basis index `i`,
the machine prints the two basis-change coefficients
`(B(eᵢ,e_q), B(eᵢ,e_p))` and the quadratic value of the residual vector
`eᵢ + B(eᵢ,e_q)e_p + B(eᵢ,e_p)e_q`. It reads the matrix twice and the
phase list three times, then uses a fixed five-bit operation. Missing
indices read as false. This is one pivot, without pivot search or
iteration.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Core
open LinearMap (BilinForm)

/-- Pivot, matrix, and aligned basis-quadratic bits. -/
abbrev BooleanQuadraticPivotContext :=
  BooleanPivotContext × List Bool

/-- The bit encoding of `BooleanQuadraticPivotContext`. -/
abbrev booleanQuadraticPivotContextEncoding :
    BitEncoding BooleanQuadraticPivotContext :=
  prodBitEncoding booleanPivotContextEncoding
    (listBitEncoding boolBitEncoding)

/-- Two basis-change bits and one updated quadratic bit. -/
abbrev BooleanPivotBasisPhase := (Bool × Bool) × Bool

/-- The bit encoding of `BooleanPivotBasisPhase`. -/
abbrev booleanPivotBasisPhaseEncoding :
    BitEncoding BooleanPivotBasisPhase :=
  prodBitEncoding
    (prodBitEncoding boolBitEncoding boolBitEncoding)
    boolBitEncoding

/-- Exact basis and phase data for one requested original basis index. -/
def booleanPivotBasisPhase
    (context : BooleanQuadraticPivotContext)
    (index : ℕ) : BooleanPivotBasisPhase :=
  let pivot := context.1.1
  let matrix := context.1.2
  let phase := context.2
  let aiq := booleanMatrixGet matrix (index, pivot.2)
  let aip := booleanMatrixGet matrix (index, pivot.1)
  let qi := phase[index]?.getD false
  let qp := phase[pivot.1]?.getD false
  let qq := phase[pivot.2]?.getD false
  ((aiq, aip),
    booleanPivotQuadratic qi qp qq aiq aip)

/-- Five source-paid lookups followed by a fixed finite Boolean
operation implement one basis/phase coefficient record. -/
noncomputable def booleanPivotBasisPhaseProgram :
    Program (BooleanQuadraticPivotContext × ℕ)
      BooleanPivotBasisPhase
      (prodBitEncoding
        booleanQuadraticPivotContextEncoding natBitEncoding)
      booleanPivotBasisPhaseEncoding := by
  let N := natBitEncoding
  let P := booleanMatrixPositionEncoding
  let M := booleanMatrixEncoding
  let Q := listBitEncoding boolBitEncoding
  let C := booleanPivotContextEncoding
  let D := booleanQuadraticPivotContextEncoding
  let I := prodBitEncoding D N
  let context : Program (BooleanQuadraticPivotContext × ℕ)
      BooleanQuadraticPivotContext I D := projectFirst D N
  let index : Program (BooleanQuadraticPivotContext × ℕ)
      ℕ I N := projectSecond D N
  let matrixContext := (projectFirst C Q).comp context
  let phases := (projectSecond C Q).comp context
  let pivot := (projectFirst P M).comp matrixContext
  let matrix := (projectSecond P M).comp matrixContext
  let p := (projectFirst N N).comp pivot
  let q := (projectSecond N N).comp pivot
  let matrixLookup (column : Program
      (BooleanQuadraticPivotContext × ℕ) ℕ I N) :
      Program (BooleanQuadraticPivotContext × ℕ)
        Bool I boolBitEncoding :=
    booleanMatrixGetProgram.comp
      ((index.fanout column).fanout matrix)
  let phaseLookup (atIndex : Program
      (BooleanQuadraticPivotContext × ℕ) ℕ I N) :
      Program (BooleanQuadraticPivotContext × ℕ)
        Bool I boolBitEncoding :=
    (selectFramedListGetD boolBitEncoding false).comp
      (atIndex.fanout phases)
  let aiq := matrixLookup q
  let aip := matrixLookup p
  let qi := phaseLookup index
  let qp := phaseLookup p
  let qq := phaseLookup q
  let B := boolBitEncoding
  let BB := prodBitEncoding B B
  let BBB := prodBitEncoding B BB
  let five := prodBitEncoding BB BBB
  let calculate : Program
      ((Bool × Bool) × (Bool × (Bool × Bool)))
      BooleanPivotBasisPhase
      five booleanPivotBasisPhaseEncoding :=
    ofFiniteDomain five booleanPivotBasisPhaseEncoding
      (fun bits =>
        ((bits.2.2.1, bits.2.2.2),
          booleanPivotQuadratic
            bits.1.1 bits.1.2 bits.2.1
            bits.2.2.1 bits.2.2.2))
  exact (calculate.comp
    ((qi.fanout qp).fanout
      (qq.fanout (aiq.fanout aip)))).transport
        (fun input =>
          booleanPivotBasisPhase input.1 input.2)
        (fun _ => rfl)

/-- The program computes the updated basis phase at the index after a pivot. -/
@[simp] theorem booleanPivotBasisPhaseProgram_run
    (context : BooleanQuadraticPivotContext)
    (index : ℕ) :
    booleanPivotBasisPhaseProgram.run (context, index) =
      booleanPivotBasisPhase context index := rfl

/-- Construct one basis/phase record per physically requested index. -/
noncomputable def booleanPivotBasisPhasesProgram :
    Program
      (BooleanQuadraticPivotContext × List ℕ)
      (List BooleanPivotBasisPhase)
      (prodBitEncoding
        booleanQuadraticPivotContextEncoding
        (listBitEncoding natBitEncoding))
      (listBitEncoding booleanPivotBasisPhaseEncoding) :=
  retainedWordRow booleanPivotBasisPhaseProgram

/-- The program computes the updated basis phases at all requested indices. -/
@[simp] theorem booleanPivotBasisPhasesProgram_run
    (context : BooleanQuadraticPivotContext)
    (indices : List ℕ) :
    booleanPivotBasisPhasesProgram.run (context, indices) =
      indices.map (booleanPivotBasisPhase context) := rfl

/-- The basis phase list has one entry per requested index. -/
@[simp] theorem booleanPivotBasisPhasesProgram_length
    (context : BooleanQuadraticPivotContext)
    (indices : List ℕ) :
    (booleanPivotBasisPhasesProgram.run
      (context, indices)).length = indices.length := by
  simp

end SymPlGH.Complexity.Structured
