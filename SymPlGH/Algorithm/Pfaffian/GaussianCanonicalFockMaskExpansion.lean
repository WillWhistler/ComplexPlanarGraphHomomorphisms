module

public import SymPlGH.Algorithm.Pfaffian.GaussianOrderedMaskFockPrincipal
public import SymPlGH.Algorithm.Pfaffian.GaussianSkewMatrixEdgeFamily

/-!
# Canonical cup expansion in Fock principal coefficients

The arbitrary-skew-matrix matching expansion and the coefficientwise
principal-minor theorem combine to give a direct mask sum. This is the
finite Pfaffian identity used in the global Gaussian contraction; its
local matrix and the placement of actual vertex charts are supplied.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian.Gaussian

open SymPlGH.Algorithm.Pfaffian
open scoped Classical

/-- Physical modes whose canonical wire cup was not selected. -/
def canonicalFockModesOutsideMask {m : ℕ}
    (mask : Finset (Fin m)) : Finset (Fin (2 * m)) :=
  Finset.univ.filter fun mode => canonicalPairIndex mode ∉ mask

private theorem intrinsicCoefficient_eq_fockPrincipal_aux
    {K : Type} [Field K] [CharZero K]
    {m remaining selected : ℕ}
    (hsum : remaining + selected = m)
    (matrix : Matrix (Fin (2 * m)) (Fin (2 * m)) K)
    (hskew : ∀ i j, matrix j i = -matrix i j)
    (mask : Finset (Fin m))
    (hselected : mask.card = selected) :
    canonicalLocalMatchingIntrinsicCoefficient
        (skewMatrixEdges matrix) mask =
      pfaffian (SymPlGH.Core.Gaussian.occupiedQuadratic
        matrix (canonicalFockModesOutsideMask mask)) := by
  subst m
  exact canonicalLocalMatchingIntrinsicCoefficient_fockPrincipal_of_card
    matrix hskew mask hselected

private theorem intrinsicCoefficient_eq_fockPrincipal
    {K : Type} [Field K] [CharZero K]
    {m : ℕ}
    (matrix : Matrix (Fin (2 * m)) (Fin (2 * m)) K)
    (hskew : ∀ i j, matrix j i = -matrix i j)
    (mask : Finset (Fin m)) :
    canonicalLocalMatchingIntrinsicCoefficient
        (skewMatrixEdges matrix) mask =
      pfaffian (SymPlGH.Core.Gaussian.occupiedQuadratic
        matrix (canonicalFockModesOutsideMask mask)) := by
  have hle : mask.card ≤ m := by
    calc
      mask.card ≤ (Finset.univ : Finset (Fin m)).card :=
        Finset.card_le_card (Finset.subset_univ mask)
      _ = m := by simp
  exact intrinsicCoefficient_eq_fockPrincipal_aux
    (remaining := m - mask.card) (selected := mask.card)
    (Nat.sub_add_cancel hle) matrix hskew mask rfl

/-- The Pfaffian of a local skew form plus canonical wire cups is the
sum over selected cup masks of their wire weights times the Fock
principal coefficient on the complementary physical modes. -/
theorem pfaffian_add_canonicalWire_eq_fockPrincipalSum
    {K : Type} [Field K] [CharZero K]
    {m : ℕ}
    (matrix : Matrix (Fin (2 * m)) (Fin (2 * m)) K)
    (hskew : ∀ i j, matrix j i = -matrix i j)
    (weight : Fin m → K) :
    pfaffian (matrix + canonicalWireMatrix m weight) =
      ∑ mask : Finset (Fin m),
        (∏ pair ∈ mask, weight pair) *
          pfaffian (SymPlGH.Core.Gaussian.occupiedQuadratic
            matrix (canonicalFockModesOutsideMask mask)) := by
  rw [pfaffian_skewMatrix_add_canonicalWire_eq_intrinsicCoefficientSum
    matrix hskew weight]
  apply Finset.sum_congr rfl
  intro mask _
  rw [intrinsicCoefficient_eq_fockPrincipal matrix hskew mask]

end SymPlGH.Algorithm.Pfaffian.Gaussian
