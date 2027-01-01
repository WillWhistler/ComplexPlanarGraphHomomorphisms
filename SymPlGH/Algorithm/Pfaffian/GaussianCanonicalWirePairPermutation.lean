module

public import SymPlGH.Algorithm.Pfaffian.GaussianCanonicalWireFirstPair

/-!
# Permuting canonical cup pairs without a Pfaffian sign

Reordering whole adjacent mode pairs preserves the parity of the
physical mode permutation. The cup matrix reindexes by the same
pair permutation, and the Pfaffian of a local matrix plus cups is
unchanged. This lets the first-pair recurrence be applied at any
specified canonical cup while keeping its mode-order phase explicit.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian.Gaussian

open SymPlGH.Algorithm.Pfaffian
open scoped Classical

/-- Permuting the pair slots permutes the canonical pair indices. -/
theorem canonicalPairIndex_pairSlotPerm
    {m : ℕ}
    (slotPerm : Equiv.Perm (Fin m))
    (mode : Fin (2 * m)) :
    canonicalPairIndex (pairSlotPerm slotPerm mode) =
      slotPerm (canonicalPairIndex mode) := by
  rcases mode_eq_canonicalPair_endpoint mode with hfirst | hsecond
  · rw [hfirst, pairSlotPerm_first,
      canonicalPairIndex_blockFirst,
      canonicalPairIndex_blockFirst]
  · rw [hsecond, pairSlotPerm_second,
      canonicalPairIndex_blockSecond,
      canonicalPairIndex_blockSecond]

/-- Permuting the pair slots preserves the parity of each mode. -/
theorem pairSlotPerm_preserves_modeParity
    {m : ℕ}
    (slotPerm : Equiv.Perm (Fin m))
    (mode : Fin (2 * m)) :
    (pairSlotPerm slotPerm mode).val % 2 =
      mode.val % 2 := by
  rcases mode_eq_canonicalPair_endpoint mode with hfirst | hsecond
  · rw [hfirst, pairSlotPerm_first]
    simp [blockFirst]
  · rw [hsecond, pairSlotPerm_second]
    simp [blockSecond]

/-- Relabelling whole canonical mode pairs permutes only the
corresponding cup weights. -/
theorem canonicalWireMatrix_pairSlotPerm
    {K : Type} [Field K]
    (m : ℕ) (weight : Fin m → K)
    (slotPerm : Equiv.Perm (Fin m)) :
    (fun i j : Fin (2 * m) =>
      canonicalWireMatrix m weight
        (pairSlotPerm slotPerm i)
        (pairSlotPerm slotPerm j)) =
      canonicalWireMatrix m
        (fun pair => weight (slotPerm pair)) := by
  funext i j
  simp only [canonicalWireMatrix,
    canonicalPairIndex_pairSlotPerm,
    pairSlotPerm_preserves_modeParity]
  by_cases hpair : canonicalPairIndex i = canonicalPairIndex j
  · rw [ite_eq_left hpair,
      ite_eq_left (congrArg slotPerm hpair)]
  · rw [ite_eq_right hpair,
      ite_eq_right (fun h => hpair (slotPerm.injective h))]

/-- A whole-pair mode permutation carries no Pfaffian sign. -/
theorem pfaffian_add_canonicalWire_pairSlotPerm
    {K : Type} [Field K]
    {m : ℕ}
    (matrix : Matrix (Fin (2 * m)) (Fin (2 * m)) K)
    (weight : Fin m → K)
    (slotPerm : Equiv.Perm (Fin m)) :
    pfaffian (matrix + canonicalWireMatrix m weight) =
      pfaffian
        (fun i j : Fin (2 * m) =>
          matrix (pairSlotPerm slotPerm i)
            (pairSlotPerm slotPerm j) +
          canonicalWireMatrix m
            (fun pair => weight (slotPerm pair)) i j) := by
  have h := reindex
    (matrix + canonicalWireMatrix m weight)
    (pairSlotPerm slotPerm)
  have hfactor :
      ((Equiv.Perm.sign
        (pairSlotPerm slotPerm) : ℤ) : K) = 1 := by
    rw [pairSlotPerm_sign]
    simp
  have hmatrix :
      (fun i j : Fin (2 * m) =>
        (matrix + canonicalWireMatrix m weight)
          (pairSlotPerm slotPerm i)
          (pairSlotPerm slotPerm j)) =
      (fun i j : Fin (2 * m) =>
        matrix (pairSlotPerm slotPerm i)
          (pairSlotPerm slotPerm j) +
        canonicalWireMatrix m
          (fun pair => weight (slotPerm pair)) i j) := by
    funext i j
    rw [Matrix.add_apply]
    have hcup := congrFun (congrFun
      (canonicalWireMatrix_pairSlotPerm
        m weight slotPerm) i) j
    rw [hcup]
  calc
    pfaffian (matrix + canonicalWireMatrix m weight) =
        ((Equiv.Perm.sign
          (pairSlotPerm slotPerm) : ℤ) : K) *
          pfaffian (matrix + canonicalWireMatrix m weight) := by
            rw [hfactor]
            simp
    _ = pfaffian (fun i j : Fin (2 * m) =>
          (matrix + canonicalWireMatrix m weight)
            (pairSlotPerm slotPerm i)
            (pairSlotPerm slotPerm j)) := h.symm
    _ = _ := by rw [hmatrix]

end SymPlGH.Algorithm.Pfaffian.Gaussian
