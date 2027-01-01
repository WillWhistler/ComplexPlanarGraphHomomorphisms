module

public import SymPlGH.Core.Boolean.BooleanModFourQuadraticPolar
public import SymPlGH.Core.Boolean.BooleanAlternatingMatrixPivot
public import SymPlGH.Complexity.Structured.BooleanFullPhasePivotCorrect

/-!
# Physical one-variable pivot for the full mod-four polar matrix

The matrix now stores the entire polar form of the mod-four phase.
A diagonal-one entry permits an independent one-variable pivot. The
unary output retains the necessary even correction, and the matrix
output is the exact residual polar entry. This module supplies local
programs; pivot search and iteration are separate.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Core
open LinearMap (BilinForm)

/-- The context of a diagonal pivot: an index, a matrix and the phase tags. -/
abbrev BooleanFullDiagonalContext :=
  (ℕ × BooleanMatrix) × List (Fin 4)

/-- The bit encoding of `BooleanFullDiagonalContext`. -/
abbrev booleanFullDiagonalContextEncoding :
    BitEncoding BooleanFullDiagonalContext :=
  prodBitEncoding
    (prodBitEncoding natBitEncoding booleanMatrixEncoding)
    (listBitEncoding phase4BitEncoding)

/-- Updated unary phase at one residual basis index. -/
def booleanFullDiagonalUnary
    (context : BooleanFullDiagonalContext)
    (index : ℕ) : Fin 4 :=
  let pivot := context.1.1
  let matrix := context.1.2
  let phases := context.2
  let bit := booleanMatrixGet matrix (index, pivot)
  phaseFin4
    ((booleanPhaseGet phases index).val +
      boolToZ4 bit *
        (booleanPhaseGet phases pivot).val +
          2 * boolToZ4 bit)

/-- Updated full polar entry for one residual pair. -/
def booleanFullDiagonalCell
    (context : BooleanFullDiagonalContext)
    (position : BooleanMatrixPosition) : Bool :=
  let pivot := context.1.1
  let matrix := context.1.2
  (booleanMatrixGet matrix position).xor
    (booleanMatrixGet matrix (position.1, pivot) &&
      booleanMatrixGet matrix (pivot, position.2))

/-- Three source-paid lookups and a fixed finite calculation update
one residual unary tag. -/
noncomputable def booleanFullDiagonalUnaryProgram :
    Program (BooleanFullDiagonalContext × ℕ) (Fin 4)
      (prodBitEncoding
        booleanFullDiagonalContextEncoding natBitEncoding)
      phase4BitEncoding := by
  let N := natBitEncoding
  let M := booleanMatrixEncoding
  let F := listBitEncoding phase4BitEncoding
  let A := prodBitEncoding N M
  let D := booleanFullDiagonalContextEncoding
  let I := prodBitEncoding D N
  let context : Program (BooleanFullDiagonalContext × ℕ)
      BooleanFullDiagonalContext I D := projectFirst D N
  let index : Program (BooleanFullDiagonalContext × ℕ)
      ℕ I N := projectSecond D N
  let source := (projectFirst A F).comp context
  let phases := (projectSecond A F).comp context
  let pivot := (projectFirst N M).comp source
  let matrix := (projectSecond N M).comp source
  let bit := booleanMatrixGetProgram.comp
    ((index.fanout pivot).fanout matrix)
  let phaseAt (atIndex : Program
      (BooleanFullDiagonalContext × ℕ) ℕ I N) :
      Program (BooleanFullDiagonalContext × ℕ)
        (Fin 4) I phase4BitEncoding :=
    (selectFramedListGetD phase4BitEncoding 0).comp
      (atIndex.fanout phases)
  let ai := phaseAt index
  let ap := phaseAt pivot
  let T := phase4BitEncoding
  let B := boolBitEncoding
  let TT := prodBitEncoding T T
  let E := prodBitEncoding TT B
  let calculate : Program
      ((Fin 4 × Fin 4) × Bool) (Fin 4) E T :=
    ofFiniteDomain E T (fun data =>
      phaseFin4
        ((data.1.1.val : ZMod 4) +
          boolToZ4 data.2 *
            (data.1.2.val : ZMod 4) +
              2 * boolToZ4 data.2))
  exact (calculate.comp ((ai.fanout ap).fanout bit)).transport
    (fun input => booleanFullDiagonalUnary input.1 input.2)
    (fun _ => rfl)

/-- The program computes the updated unary tag at the index after a diagonal pivot. -/
@[simp] theorem booleanFullDiagonalUnaryProgram_run
    (context : BooleanFullDiagonalContext)
    (index : ℕ) :
    booleanFullDiagonalUnaryProgram.run (context, index) =
      booleanFullDiagonalUnary context index := rfl

/-- Three physical matrix lookups and a fixed Boolean map update
one residual polar entry. -/
noncomputable def booleanFullDiagonalCellProgram :
    Program
      (BooleanFullDiagonalContext × BooleanMatrixPosition)
      Bool
      (prodBitEncoding booleanFullDiagonalContextEncoding
        booleanMatrixPositionEncoding)
      boolBitEncoding := by
  let N := natBitEncoding
  let P := booleanMatrixPositionEncoding
  let M := booleanMatrixEncoding
  let F := listBitEncoding phase4BitEncoding
  let A := prodBitEncoding N M
  let D := booleanFullDiagonalContextEncoding
  let I := prodBitEncoding D P
  let context : Program
      (BooleanFullDiagonalContext × BooleanMatrixPosition)
      BooleanFullDiagonalContext I D := projectFirst D P
  let position : Program
      (BooleanFullDiagonalContext × BooleanMatrixPosition)
      BooleanMatrixPosition I P := projectSecond D P
  let source := (projectFirst A F).comp context
  let pivot := (projectFirst N M).comp source
  let matrix := (projectSecond N M).comp source
  let i := (projectFirst N N).comp position
  let j := (projectSecond N N).comp position
  let lookup (request : Program
      (BooleanFullDiagonalContext × BooleanMatrixPosition)
        BooleanMatrixPosition I P) :
      Program
        (BooleanFullDiagonalContext × BooleanMatrixPosition)
        Bool I boolBitEncoding :=
    booleanMatrixGetProgram.comp (request.fanout matrix)
  let bij := lookup position
  let bip := lookup (i.fanout pivot)
  let bpj := lookup (pivot.fanout j)
  let B := boolBitEncoding
  let E := prodBitEncoding (prodBitEncoding B B) B
  let calculate : Program ((Bool × Bool) × Bool) Bool E B :=
    ofFiniteDomain E B (fun data =>
      data.1.1.xor (data.1.2 && data.2))
  exact (calculate.comp ((bij.fanout bip).fanout bpj)).transport
    (fun input => booleanFullDiagonalCell input.1 input.2)
    (fun _ => rfl)

/-- The program computes the updated polar cell at the position after a diagonal pivot. -/
@[simp] theorem booleanFullDiagonalCellProgram_run
    (context : BooleanFullDiagonalContext)
    (position : BooleanMatrixPosition) :
    booleanFullDiagonalCellProgram.run (context, position) =
      booleanFullDiagonalCell context position := rfl

/-- Physically framed requests lift the local unary program. -/
noncomputable def booleanFullDiagonalUnariesProgram :
    Program
      (BooleanFullDiagonalContext × List ℕ)
      (List (Fin 4))
      (prodBitEncoding
        booleanFullDiagonalContextEncoding
        (listBitEncoding natBitEncoding))
      (listBitEncoding phase4BitEncoding) :=
  retainedWordRow booleanFullDiagonalUnaryProgram

/-- The program computes the updated unary tags at all requested indices. -/
@[simp] theorem booleanFullDiagonalUnariesProgram_run
    (context : BooleanFullDiagonalContext)
    (indices : List ℕ) :
    booleanFullDiagonalUnariesProgram.run
      (context, indices) =
        indices.map (booleanFullDiagonalUnary context) := rfl

/-- Physically framed pair requests lift the local cell program. -/
noncomputable def booleanFullDiagonalCellsProgram :
    Program
      (BooleanFullDiagonalContext × List BooleanMatrixPosition)
      (List Bool)
      (prodBitEncoding
        booleanFullDiagonalContextEncoding
        (listBitEncoding booleanMatrixPositionEncoding))
      (listBitEncoding boolBitEncoding) :=
  retainedWordRow booleanFullDiagonalCellProgram

/-- The program computes the updated polar cells at all requested positions. -/
@[simp] theorem booleanFullDiagonalCellsProgram_run
    (context : BooleanFullDiagonalContext)
    (positions : List BooleanMatrixPosition) :
    booleanFullDiagonalCellsProgram.run
      (context, positions) =
        positions.map (booleanFullDiagonalCell context) := rfl

/-- Exact unary output on a physically supplied square table. -/
theorem booleanFullDiagonalUnary_ofFn {n : ℕ}
    (matrix : Fin n → Fin n → Bool)
    (phases : Fin n → Fin 4)
    (p i : Fin n) :
    booleanFullDiagonalUnary
      ((p.val, booleanMatrixOfFn matrix),
        List.ofFn phases) i.val =
      phaseFin4
        ((phases i).val +
          boolToZ4 (matrix i p) *
            (phases p).val +
              2 * boolToZ4 (matrix i p)) := by
  simp [booleanFullDiagonalUnary,
    booleanPhaseGet_ofFn, booleanMatrixGet_ofFn]

/-- Exact full polar entry on a physically supplied square table. -/
theorem booleanFullDiagonalCell_ofFn {n : ℕ}
    (matrix : Fin n → Fin n → Bool)
    (phases : Fin n → Fin 4)
    (p i j : Fin n) :
    booleanFullDiagonalCell
      ((p.val, booleanMatrixOfFn matrix),
        List.ofFn phases) (i.val, j.val) =
      (matrix i j).xor
        ((matrix i p) && (matrix p j)) := by
  simp [booleanFullDiagonalCell,
    booleanMatrixGet_ofFn]

private theorem boolToZ4_eq_z4OfF2
    (bit : Bool) :
    boolToZ4 bit = z4OfF2 (boolToF2 bit) := by
  cases bit <;> rfl

/-- The physical unary update is the phase on the actual residual
basis vector under the explicit input representation. -/
theorem booleanFullDiagonalUnary_sound
    {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V]
    {n : ℕ}
    (C : BilinForm (ZMod 2) V)
    (Q : BooleanModFourQuadratic C)
    (basis : Fin n → V)
    (matrix : Fin n → Fin n → Bool)
    (phases : Fin n → Fin 4)
    (hMatrix : ∀ i j,
      boolToF2 (matrix i j) = C (basis i) (basis j))
    (hPhases : ∀ i,
      ((phases i).val : ZMod 4) = Q (basis i))
    (p i : Fin n) :
    ((booleanFullDiagonalUnary
      ((p.val, booleanMatrixOfFn matrix),
        List.ofFn phases) i.val).val : ZMod 4) =
      Q (diagonalPivotRemainder C
        (basis p) (basis i)) := by
  rw [booleanFullDiagonalUnary_ofFn,
    phaseFin4_cast]
  rw [hPhases i, hPhases p,
    boolToZ4_eq_z4OfF2,
    hMatrix i p]
  simpa [evenLift] using
    (Q.diagonal_remainder_unary
      (basis p) (basis i)).symm

/-- The physical cell update is the full polar form on two actual
residual basis vectors. -/
theorem booleanFullDiagonalCell_sound
    {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V]
    {n : ℕ}
    (C : BilinForm (ZMod 2) V)
    (Q : BooleanModFourQuadratic C)
    (basis : Fin n → V)
    (matrix : Fin n → Fin n → Bool)
    (phases : Fin n → Fin 4)
    (hMatrix : ∀ i j,
      boolToF2 (matrix i j) = C (basis i) (basis j))
    (p i j : Fin n)
    (hpivot : C (basis p) (basis p) = 1) :
    boolToF2
      (booleanFullDiagonalCell
        ((p.val, booleanMatrixOfFn matrix),
          List.ofFn phases) (i.val, j.val)) =
      C (diagonalPivotRemainder C
          (basis p) (basis i))
        (diagonalPivotRemainder C
          (basis p) (basis j)) := by
  rw [booleanFullDiagonalCell_ofFn]
  simp only [boolToF2_xor, boolToF2_and,
    hMatrix]
  rw [Q.polar_symmetric (basis p) (basis j)]
  exact (diagonalPivotRemainder_pairing C
    (basis p) (basis i) (basis j)
      hpivot (Q.polar_symmetric
        (basis p) (basis j))).symm

end SymPlGH.Complexity.Structured
