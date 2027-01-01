module

public import SymPlGH.Algorithm.Pfaffian.GaussianCanonicalWirePairPermutation
public import SymPlGH.Algorithm.Pfaffian.GaussianSkewMatrixEdgeFamily

/-!
# Intrinsic coefficients for one selected canonical wire cup

The mask expansion and the physical pair-entry recurrence compute the
constant and singleton cup coefficients. The singleton coefficient is
the local Pfaffian after moving that whole pair to the front and
deleting it. Whole-pair movement has sign one; this theorem therefore
keeps its mode order explicit without an unproved Fock-order claim.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian.Gaussian

open SymPlGH.Algorithm.Pfaffian
open Finset
open scoped Classical

/-- A unit weight on one cup and zero on every other cup. -/
def isolatedWireWeight
    {K : Type} [Zero K] [One K] {m : ℕ}
    (selectedPair : Fin m) : Fin m → K :=
  fun pair => if pair = selectedPair then 1 else 0

/-- The isolated wire weight is one at the selected pair. -/
@[simp] theorem isolatedWireWeight_self
    {K : Type} [Zero K] [One K] {m : ℕ}
    (selectedPair : Fin m) :
    isolatedWireWeight (K := K) selectedPair selectedPair = 1 := by
  simp [isolatedWireWeight]

/-- With every cup weight zero, only the empty mask survives. -/
theorem sum_zeroWireWeight_coefficients
    {K : Type} [Field K] {m : ℕ}
    (coefficient : Finset (Fin m) → K) :
    (∑ mask : Finset (Fin m),
      (∏ _pair ∈ mask, (0 : K)) * coefficient mask) =
      coefficient ∅ := by
  have hsingle : ∀ mask : Finset (Fin m),
      mask ≠ ∅ →
      (∏ _pair ∈ mask, (0 : K)) * coefficient mask = 0 := by
    intro mask hnonempty
    obtain ⟨pair, hpair⟩ := Finset.nonempty_iff_ne_empty.mpr hnonempty
    rw [Finset.prod_eq_zero hpair (by rfl)]
    simp
  simpa using Fintype.sum_eq_single (∅ : Finset (Fin m))
    (f := fun mask =>
      (∏ pair ∈ mask, (0 : K)) * coefficient mask)
    (by
      intro mask hne
      exact hsingle mask hne)

/-- The empty intrinsic coefficient is the local Pfaffian. -/
theorem canonicalLocalMatchingIntrinsicCoefficient_empty_eq_pfaffian
    {K : Type} [Field K] [CharZero K]
    {m : ℕ}
    (matrix : Matrix (Fin (2 * m)) (Fin (2 * m)) K)
    (hskew : ∀ i j, matrix j i = -matrix i j) :
    canonicalLocalMatchingIntrinsicCoefficient
      (skewMatrixEdges matrix) ∅ = pfaffian matrix := by
  have hmatrix :
      canonicalWireMatrix m (fun _ => (0 : K)) = 0 := by
    ext i j
    simp [canonicalWireMatrix]
  have hsum :=
    pfaffian_skewMatrix_add_canonicalWire_eq_intrinsicCoefficientSum
      matrix hskew (fun _ => (0 : K))
  rw [hmatrix, add_zero,
    sum_zeroWireWeight_coefficients] at hsum
  exact hsum.symm

end SymPlGH.Algorithm.Pfaffian.Gaussian
