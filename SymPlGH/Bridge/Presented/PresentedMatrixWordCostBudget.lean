module

public import SymPlGH.Core.PositiveMatrixWordCoordinateHeight
public import SymPlGH.Statement.CoordinateWeightHeightSize

/-!
# A public-entry budget for a finite presented-field matrix palette

The matrix-word coordinate theorem stores one finite-palette bit-cost
constant. This module bounds that constant by the number of displayed
matrix entries and their encoded size. The number-field presentation
is fixed. This prepares the varying-degree action palette for a
source-paid bound from its printed table.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement

/-- Explicit budget for the matrix-word cost of a finite family of
matrices, from a uniform bit bound on all of its displayed entries. -/
noncomputable def presentedMatrixWordCostBudget
    {d : ℕ} (P : Presentation d)
    (matrixCount dimension entryBits : ℕ) : ℕ :=
  let weightCount := matrixCount * dimension ^ 2
  let coefficientBits :=
    2 + Nat.size (P.coordinateHeight
      (P.coordinates (1 : P.K))) +
      P.dimension * (P.dimension *
        (entryBits + 2 + Nat.size P.matrixBasisHeight +
          Nat.size P.structureHeight + 5) + 4)
  let heightCount := 1 + weightCount * P.dimension ^ 2 +
    P.dimension
  let denominatorBits := 1 + heightCount * coefficientBits
  let numeratorBits := 3 + (heightCount + 1) * coefficientBits
  let factorBits := Nat.size dimension + Nat.size P.dimension +
    numeratorBits + 2
  2 * (P.dimension *
    (3 * (denominatorBits + numeratorBits + factorBits + 3) + 4) + 1)

/-- The abstract matrix-word bit-cost constant is polynomially
bounded in matrix count, dimension, and one encoded-entry bound. -/
theorem presentedMatrixWordCost_le
    {d : ℕ} (P : Presentation d)
    {I A : Type} [Fintype I] [Fintype A]
    (matrices : A → Matrix I I P.K)
    (entryBits : ℕ)
    (hentries : ∀ a i j,
      P.bitEncoding.size (matrices a i j) ≤ entryBits) :
    P.matrixWordEntryBitCost matrices ≤
      presentedMatrixWordCostBudget P
        (Fintype.card A) (Fintype.card I) entryBits := by
  classical
  let weights := P.matrixWordWeights matrices
  let coordinateBound := weights.sup
    (fun x => P.coordinateHeight (P.coordinates x))
  let T := 2 + Nat.size (P.coordinateHeight
    (P.coordinates (1 : P.K))) +
      P.dimension * (P.dimension *
        (entryBits + 2 + Nat.size P.matrixBasisHeight +
          Nat.size P.structureHeight + 5) + 4)
  let W := Fintype.card A * (Fintype.card I) ^ 2
  let H := 1 + W * P.dimension ^ 2 + P.dimension
  let D := 1 + H * T
  let B := 3 + (H + 1) * T
  let C := Nat.size (Fintype.card I) +
    Nat.size P.dimension + B + 2
  have hweightsCard : weights.card ≤ W := by
    unfold weights Presentation.matrixWordWeights
    have h := Finset.card_image_le
      (s := (Finset.univ : Finset (A × I × I)))
      (f := fun entry : A × I × I =>
        matrices entry.1 entry.2.1 entry.2.2)
    simpa [W, pow_two, mul_assoc] using h
  have hweights : ∀ x ∈ weights,
      P.bitEncoding.size x ≤ entryBits := by
    intro x hx
    obtain ⟨⟨a, i, j⟩, _, rfl⟩ := Finset.mem_image.mp hx
    exact hentries a i j
  have hcoordinateSize : Nat.size coordinateBound ≤
      entryBits + 2 := by
    apply size_finset_sup_le
    intro x hx
    exact (P.coordinateHeight_size_le_fieldSize x).trans
      (Nat.add_le_add_right (hweights x hx) 2)
  have hT : Nat.size (P.weightCoefficientHeight
      coordinateBound) ≤ T := by
    exact P.weightCoefficientHeight_size_le
      coordinateBound (entryBits + 2) hcoordinateSize
  have hcoord : ∀ x ∈ weights,
      P.coordinateHeight (P.coordinates x) ≤ coordinateBound := by
    intro x hx
    exact Finset.le_sup
      (f := fun x => P.coordinateHeight (P.coordinates x)) hx
  have hden0 := P.heightValues_denominator_size_le
    weights coordinateBound hcoord
  have hnum0 := P.heightValues_numeratorBound_size_le
    weights coordinateBound hcoord
  have hH : 1 + weights.card * P.dimension ^ 2 +
      P.dimension ≤ H := by
    dsimp [H, W] at *
    exact Nat.add_le_add_right
      (Nat.add_le_add_left
        (Nat.mul_le_mul_right (P.dimension ^ 2) hweightsCard) 1)
      P.dimension
  have hden : Nat.size
      (commonDenominator (P.heightValues weights)) ≤ D := by
    have hmul := Nat.mul_le_mul hH hT
    calc
      _ ≤ 1 + (1 + weights.card * P.dimension ^ 2 +
          P.dimension) *
          Nat.size (P.weightCoefficientHeight coordinateBound) :=
        hden0
      _ ≤ D := Nat.add_le_add_left hmul 1
  have hnum : Nat.size
      (commonNumeratorBound (P.heightValues weights)) ≤ B := by
    have hmul := Nat.mul_le_mul
      (Nat.add_le_add_right hH 1) hT
    calc
      _ ≤ 3 + ((1 + weights.card * P.dimension ^ 2 +
          P.dimension) + 1) *
          Nat.size (P.weightCoefficientHeight coordinateBound) :=
        hnum0
      _ ≤ B := Nat.add_le_add_left hmul 3
  have hfactor : Nat.size
      (P.matrixWordNumeratorFactor matrices) ≤ C := by
    have hmul1 := natBitEncoding_size_mul_le
      (Fintype.card I) P.dimension
    have hmul2 := natBitEncoding_size_mul_le
      (Fintype.card I * P.dimension)
      (commonNumeratorBound (P.heightValues weights))
    simp only [natBitEncoding_size_eq_natSize] at hmul1 hmul2
    change Nat.size (Fintype.card I * P.dimension *
      commonNumeratorBound (P.heightValues weights)) ≤ C
    dsimp [C]
    omega
  unfold Presentation.matrixWordEntryBitCost
    presentedMatrixWordCostBudget
  dsimp [weights, W, H, T, D, B, C] at *
  gcongr

end SymPlGH.Bridge
