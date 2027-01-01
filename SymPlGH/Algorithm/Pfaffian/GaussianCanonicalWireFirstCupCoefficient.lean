module

public import SymPlGH.Algorithm.Pfaffian.GaussianCanonicalWireMaskTail

/-!
# Coefficientwise canonical-cup deletion

The first-cup slice, the exact tail-mask bijection, and uniqueness of
squarefree cup polynomials imply a coefficientwise recurrence. For
every tail mask, selecting the first cup in the original matrix has
the same intrinsic coefficient as that tail mask in the local matrix
with its first two modes deleted. This recurrence has no extra sign.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian.Gaussian

open SymPlGH.Algorithm.Pfaffian
open Finset
open scoped Classical

/-- Deleting a selected first cup preserves every remaining intrinsic
mask coefficient. The tail matrix keeps the original increasing mode
order after the first two modes. -/
theorem canonicalLocalMatchingIntrinsicCoefficient_firstCup
    {K : Type} [Field K] [CharZero K]
    {m : ℕ}
    (matrix : Matrix
      (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (hskew : ∀ i j, matrix j i = -matrix i j)
    (tailMask : Finset (Fin m)) :
    canonicalLocalMatchingIntrinsicCoefficient
        (skewMatrixEdges matrix)
        (firstCupMask tailMask) =
      canonicalLocalMatchingIntrinsicCoefficient
        (skewMatrixEdges
          (fun i j : Fin (2 * m) =>
            matrix i.succ.succ j.succ.succ))
        tailMask := by
  let tailMatrix : Matrix (Fin (2 * m)) (Fin (2 * m)) K :=
    fun i j => matrix i.succ.succ j.succ.succ
  have htailSkew : ∀ i j,
      tailMatrix j i = -tailMatrix i j := by
    intro i j
    exact hskew _ _
  let firstCoefficient : Finset (Fin m) → K :=
    fun mask => canonicalLocalMatchingIntrinsicCoefficient
      (skewMatrixEdges matrix) (firstCupMask mask)
  let tailCoefficient : Finset (Fin m) → K :=
    fun mask => canonicalLocalMatchingIntrinsicCoefficient
      (skewMatrixEdges tailMatrix) mask
  have hpolynomial (tailWeight : Fin m → K) :
      (∑ mask : Finset (Fin m),
        wireMaskMonomial tailWeight mask *
          firstCoefficient mask) =
      ∑ mask : Finset (Fin m),
        wireMaskMonomial tailWeight mask *
          tailCoefficient mask := by
    have hslice :=
      canonicalLocalMatchingIntrinsicCoefficient_firstCupSlice
        matrix hskew tailWeight
    rw [sum_firstCupMask] at hslice
    simp_rw [firstCupMask_erased_product] at hslice
    have htail :=
      pfaffian_skewMatrix_add_canonicalWire_eq_intrinsicCoefficientSum
        tailMatrix htailSkew tailWeight
    change (∑ mask : Finset (Fin m),
      (∏ pair ∈ mask, tailWeight pair) *
        canonicalLocalMatchingIntrinsicCoefficient
          (skewMatrixEdges matrix)
          (firstCupMask mask)) =
      pfaffian (tailMatrix +
        canonicalWireMatrix m tailWeight) at hslice
    change pfaffian (tailMatrix +
        canonicalWireMatrix m tailWeight) =
      ∑ mask : Finset (Fin m),
        (∏ pair ∈ mask, tailWeight pair) *
          canonicalLocalMatchingIntrinsicCoefficient
            (skewMatrixEdges tailMatrix) mask at htail
    exact hslice.trans htail
  have hcoeff := wireMaskCoefficients_unique
    firstCoefficient tailCoefficient hpolynomial tailMask
  exact hcoeff

end SymPlGH.Algorithm.Pfaffian.Gaussian
