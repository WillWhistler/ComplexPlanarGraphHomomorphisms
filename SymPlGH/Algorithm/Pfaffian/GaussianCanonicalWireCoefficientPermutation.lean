module

public import SymPlGH.Algorithm.Pfaffian.GaussianCanonicalWireFirstCupCoefficient

/-!
# Equivariance of intrinsic cup-mask coefficients

Whole-pair permutations have Pfaffian sign one. Reindexing their
independent cup weights and using uniqueness of squarefree mask
coefficients proves that the intrinsic coefficient transforms by the
same permutation of the mask. This avoids a separate labelled-edge
matching-sign argument for the canonical pair reordering.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian.Gaussian

open SymPlGH.Algorithm.Pfaffian
open Finset
open scoped Classical

/-- Permuting the pairs in both the weights and the mask does not change the wire mask monomial. -/
theorem wireMaskMonomial_pairSlotPerm
    {K : Type} [Field K] {m : ℕ}
    (weight : Fin m → K)
    (slotPerm : Equiv.Perm (Fin m))
    (mask : Finset (Fin m)) :
    wireMaskMonomial
        (fun pair => weight (slotPerm.symm pair))
        (slotPerm.finsetCongr mask) =
      wireMaskMonomial weight mask := by
  simp [wireMaskMonomial, Equiv.finsetCongr_apply,
    Finset.prod_map]

/-- Intrinsic mask coefficients respect an even permutation of whole
canonical mode pairs. The matrix and mask are relabelled together. -/
theorem canonicalLocalMatchingIntrinsicCoefficient_pairSlotPerm
    {K : Type} [Field K] [CharZero K]
    {m : ℕ}
    (matrix : Matrix (Fin (2 * m)) (Fin (2 * m)) K)
    (hskew : ∀ i j, matrix j i = -matrix i j)
    (slotPerm : Equiv.Perm (Fin m))
    (mask : Finset (Fin m)) :
    canonicalLocalMatchingIntrinsicCoefficient
        (skewMatrixEdges matrix)
        (slotPerm.finsetCongr mask) =
      canonicalLocalMatchingIntrinsicCoefficient
        (skewMatrixEdges
          (fun i j : Fin (2 * m) =>
            matrix (pairSlotPerm slotPerm i)
              (pairSlotPerm slotPerm j)))
        mask := by
  let reordered : Matrix (Fin (2 * m)) (Fin (2 * m)) K :=
    fun i j => matrix (pairSlotPerm slotPerm i)
      (pairSlotPerm slotPerm j)
  have hreordered : ∀ i j,
      reordered j i = -reordered i j := by
    intro i j
    exact hskew _ _
  let firstCoefficient : Finset (Fin m) → K :=
    fun choice => canonicalLocalMatchingIntrinsicCoefficient
      (skewMatrixEdges matrix)
      (slotPerm.finsetCongr choice)
  let secondCoefficient : Finset (Fin m) → K :=
    canonicalLocalMatchingIntrinsicCoefficient
      (skewMatrixEdges reordered)
  have hpolynomial (weight : Fin m → K) :
      (∑ choice : Finset (Fin m),
        wireMaskMonomial weight choice *
          firstCoefficient choice) =
      ∑ choice : Finset (Fin m),
        wireMaskMonomial weight choice *
          secondCoefficient choice := by
    let oldWeight : Fin m → K :=
      fun pair => weight (slotPerm.symm pair)
    have hold :=
      pfaffian_skewMatrix_add_canonicalWire_eq_intrinsicCoefficientSum
        matrix hskew oldWeight
    have hnew :=
      pfaffian_skewMatrix_add_canonicalWire_eq_intrinsicCoefficientSum
        reordered hreordered weight
    have hpf :
        pfaffian
          (matrix + canonicalWireMatrix m oldWeight) =
        pfaffian
          (reordered + canonicalWireMatrix m weight) := by
      have h := pfaffian_add_canonicalWire_pairSlotPerm
        matrix oldWeight slotPerm
      calc
        _ = pfaffian
              (fun i j : Fin (2 * m) =>
                matrix (pairSlotPerm slotPerm i)
                  (pairSlotPerm slotPerm j) +
                canonicalWireMatrix m weight i j) := by
              simpa only [oldWeight,
                Equiv.symm_apply_apply] using h
        _ = pfaffian
              (reordered + canonicalWireMatrix m weight) := rfl
    have hreindex := Fintype.sum_equiv
      (slotPerm.finsetCongr)
      (fun choice : Finset (Fin m) =>
        wireMaskMonomial weight choice *
          firstCoefficient choice)
      (fun choice : Finset (Fin m) =>
        wireMaskMonomial oldWeight choice *
          canonicalLocalMatchingIntrinsicCoefficient
            (skewMatrixEdges matrix) choice)
      (fun choice => by
        rw [wireMaskMonomial_pairSlotPerm])
    change pfaffian
        (matrix + canonicalWireMatrix m oldWeight) =
      ∑ choice : Finset (Fin m),
        wireMaskMonomial oldWeight choice *
          canonicalLocalMatchingIntrinsicCoefficient
            (skewMatrixEdges matrix) choice at hold
    change pfaffian
        (reordered + canonicalWireMatrix m weight) =
      ∑ choice : Finset (Fin m),
        wireMaskMonomial weight choice *
          secondCoefficient choice at hnew
    exact hreindex.trans (hold.symm.trans (hpf.trans hnew))
  exact wireMaskCoefficients_unique
    firstCoefficient secondCoefficient hpolynomial mask

end SymPlGH.Algorithm.Pfaffian.Gaussian
