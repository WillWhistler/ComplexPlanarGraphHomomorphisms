module

public import SymPlGH.Bridge.BoundedRowCoefficientProgram
public import SymPlGH.Complexity.Structured.BoundedExponentMarkerBlocks
public import SymPlGH.Complexity.Structured.UnaryRange

/-!
# Binary bounded-exponent coordinates to a fixed-field row coefficient

The public input for one row coefficient is a framed row of binary
exponents and a unary-encoded total degree. The marker writer caps each
coordinate by that source-paid degree, and the physical-marker
coefficient machine computes the exact fixed-field result. On a valid
bounded exponent table the cap is inactive.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Statement

/-- Binary-coordinate row of a bounded exponent in the fixed finite
coordinate order used by the matrix action. -/
noncomputable def boundedExponentBinaryCoordinates
    {X : Type} [Fintype X] (power : ℕ)
    (s : BoundedMonomialExponent X power) : List ℕ :=
  List.ofFn fun i : Fin (Fintype.card X) =>
    (s.1 ((Fintype.equivFin X).symm i)).val

/-- The binary coordinates of a bounded exponent have one entry per variable. -/
theorem boundedExponentBinaryCoordinates_length
    {X : Type} [Fintype X] (power : ℕ)
    (s : BoundedMonomialExponent X power) :
    (boundedExponentBinaryCoordinates power s).length =
      Fintype.card X := by
  simp [boundedExponentBinaryCoordinates]

/-- The source-paid marker writer prints exactly the canonical blocks
for every valid bounded exponent table. -/
theorem boundedExponentBinaryMarkerBlocks_run
    {X : Type} [Fintype X] (power : ℕ)
    (s : BoundedMonomialExponent X power) :
    boundedExponentMarkerBlocksProgram.run
        (boundedExponentBinaryCoordinates power s, power) =
      boundedExponentMarkerBlocks power s := by
  rw [boundedExponentMarkerBlocksProgram_run,
    boundedExponentBinaryCoordinates,
    boundedExponentMarkerBlocks]
  simp only [List.map_ofFn]
  congr 1
  funext i
  have hbound :
      (s.1 ((Fintype.equivFin X).symm i)).val ≤ power :=
    Nat.le_of_lt_succ (s.1 ((Fintype.equivFin X).symm i)).isLt
  simp [Nat.min_eq_left hbound]

/-- Standard TM2 producer for one fixed-matrix row-power coefficient.
The matrix row and presentation are compiled constants; the changing
exponent table is binary and the total degree is unary. -/
noncomputable def boundedMatrixRowPowerBinaryProgram
    {d : ℕ} (P : Presentation d)
    {X : Type} [Fintype X] [DecidableEq X]
    (G : Matrix X X P.K) (row : X) :
    Program (List ℕ × ℕ) P.K
      (prodBitEncoding (listBitEncoding natBitEncoding)
        unaryNatBitEncoding)
      P.bitEncoding := by
  let N := listBitEncoding natBitEncoding
  let U := unaryNatBitEncoding
  let degree := (projectSecond N U)
  let markers := unaryMarkers.comp degree
  let blocks := boundedExponentMarkerBlocksProgram
  exact (markerRowPowerCoefficientProgram P
    (boundedMatrixRowValues P G row)).comp
      (markers.fanout blocks)

/-- On a valid bounded exponent, the binary-coordinate standard TM2
returns the exact direct coefficient of the fixed matrix row power. -/
theorem boundedMatrixRowPowerBinaryProgram_run
    {d : ℕ} (P : Presentation d)
    {X : Type} [Fintype X] [DecidableEq X]
    (G : Matrix X X P.K) (row : X)
    (power : ℕ) (s : BoundedMonomialExponent X power) :
    (boundedMatrixRowPowerBinaryProgram P G row).run
        (boundedExponentBinaryCoordinates power s, power) =
      directMatrixRowPowerTable G row power s := by
  change (markerRowPowerCoefficientProgram P
      (boundedMatrixRowValues P G row)).run
        (List.replicate power (),
          boundedExponentMarkerBlocksProgram.run
            (boundedExponentBinaryCoordinates power s, power)) = _
  rw [boundedExponentBinaryMarkerBlocks_run]
  exact boundedMatrixRowPowerCoefficient_run P G row power s

end SymPlGH.Bridge
