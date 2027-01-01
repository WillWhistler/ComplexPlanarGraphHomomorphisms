module

public import SymPlGH.Algorithm.Pfaffian.GaussianOrderedMaskPairPermutation

/-!
# The local principal Pfaffian for an arbitrary canonical cup mask

The ordered slot permutation sends an arbitrary selected mask to the
initial block. On the remaining block it lists original pair slots in
increasing order. The intrinsic coefficient is therefore the
Pfaffian of the local matrix restricted to the unselected mode pairs
in that order. The Fock occupation-mask comparison remains separate.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian.Gaussian

open SymPlGH.Algorithm.Pfaffian
open Finset
open scoped Classical

/-- The physical mode belonging to a remaining pair slot, preserving
its first/second endpoint bit. -/
def orderedMaskComplementMode
    {remaining selected : ℕ}
    (mask : Finset (Fin (remaining + selected)))
    (hremaining : (Finset.univ \ mask).card = remaining)
    (mode : Fin (2 * remaining)) :
    Fin (2 * (remaining + selected)) :=
  ⟨2 * ((Finset.univ \ mask).orderEmbOfFin
      hremaining (canonicalPairIndex mode)).val +
      mode.val % 2, by omega⟩

/-- The ordered mask complement sends the first mode of a pair to the first mode of the
    corresponding pair outside the mask, taken in increasing order. -/
theorem orderedMaskComplementMode_first
    {remaining selected : ℕ}
    (mask : Finset (Fin (remaining + selected)))
    (hremaining : (Finset.univ \ mask).card = remaining)
    (pair : Fin remaining) :
    orderedMaskComplementMode mask hremaining
        (blockFirst pair) =
      blockFirst ((Finset.univ \ mask).orderEmbOfFin
        hremaining pair) := by
  apply Fin.ext
  simp [orderedMaskComplementMode, blockFirst,
    canonicalPairIndex]

/-- The ordered mask complement sends the second mode of a pair to the second mode of the
    corresponding pair outside the mask, taken in increasing order. -/
theorem orderedMaskComplementMode_second
    {remaining selected : ℕ}
    (mask : Finset (Fin (remaining + selected)))
    (hremaining : (Finset.univ \ mask).card = remaining)
    (pair : Fin remaining) :
    orderedMaskComplementMode mask hremaining
        (blockSecond pair) =
      blockSecond ((Finset.univ \ mask).orderEmbOfFin
        hremaining pair) := by
  apply Fin.ext
  simp only [orderedMaskComplementMode]
  rw [canonicalPairIndex_blockSecond]
  simp [blockSecond]

/-- Dropping the initial modes sends the first mode of pair `p` to the first mode of pair `selected
    + p`. -/
theorem dropInitialModes_blockFirst
    (remaining selected : ℕ) (pair : Fin remaining) :
    dropInitialModes remaining selected (blockFirst pair) =
      blockFirst
        (⟨selected + pair.val, by omega⟩ :
          Fin (remaining + selected)) := by
  apply Fin.ext
  simp [dropInitialModes, blockFirst]
  omega

/-- Dropping the initial modes sends the second mode of pair `p` to the second mode of pair
    `selected + p`. -/
theorem dropInitialModes_blockSecond
    (remaining selected : ℕ) (pair : Fin remaining) :
    dropInitialModes remaining selected (blockSecond pair) =
      blockSecond
        (⟨selected + pair.val, by omega⟩ :
          Fin (remaining + selected)) := by
  apply Fin.ext
  simp [dropInitialModes, blockSecond]
  omega

/-- The tail of the ordered whole-pair permutation is the physical
increasing-order complement-mode inclusion. -/
theorem pairSlotPerm_orderedMask_tail
    {remaining selected : ℕ}
    (mask : Finset (Fin (remaining + selected)))
    (hselected : mask.card = selected)
    (hremaining : (Finset.univ \ mask).card = remaining)
    (mode : Fin (2 * remaining)) :
    pairSlotPerm
        (orderedMaskPairPerm mask hselected hremaining)
        (dropInitialModes remaining selected mode) =
      orderedMaskComplementMode mask hremaining mode := by
  rcases mode_eq_canonicalPair_endpoint mode with hfirst | hsecond
  · rw [hfirst, dropInitialModes_blockFirst,
      pairSlotPerm_first,
      orderedMaskPairPerm_tail,
      orderedMaskComplementMode_first]
  · rw [hsecond, dropInitialModes_blockSecond,
      pairSlotPerm_second,
      orderedMaskPairPerm_tail,
      orderedMaskComplementMode_second]

/-- For an arbitrary mask, the intrinsic local-matching coefficient
is exactly the Pfaffian of its unselected pair-mode principal matrix.
The complement pairs are enumerated in their original increasing
order, so no hidden whole-pair phase occurs. -/
theorem canonicalLocalMatchingIntrinsicCoefficient_orderedPrincipal
    {K : Type} [Field K] [CharZero K]
    {remaining selected : ℕ}
    (matrix : Matrix
      (Fin (2 * (remaining + selected)))
      (Fin (2 * (remaining + selected))) K)
    (hskew : ∀ i j, matrix j i = -matrix i j)
    (mask : Finset (Fin (remaining + selected)))
    (hselected : mask.card = selected)
    (hremaining : (Finset.univ \ mask).card = remaining) :
    canonicalLocalMatchingIntrinsicCoefficient
        (skewMatrixEdges matrix) mask =
      pfaffian (fun i j : Fin (2 * remaining) =>
        matrix
          (orderedMaskComplementMode mask hremaining i)
          (orderedMaskComplementMode mask hremaining j)) := by
  let slotPerm := orderedMaskPairPerm mask hselected hremaining
  let reordered : Matrix
      (Fin (2 * (remaining + selected)))
      (Fin (2 * (remaining + selected))) K :=
    fun i j => matrix
      (pairSlotPerm slotPerm i)
      (pairSlotPerm slotPerm j)
  have hreordered : ∀ i j,
      reordered j i = -reordered i j := by
    intro i j
    exact hskew _ _
  have hmask := orderedMaskPairPerm_initialCupMask
    mask hselected hremaining
  have hcoeff :=
    canonicalLocalMatchingIntrinsicCoefficient_pairSlotPerm
      matrix hskew slotPerm
      (initialCupMask remaining selected)
  rw [hmask] at hcoeff
  have hprincipal :=
    canonicalLocalMatchingIntrinsicCoefficient_initialCupMask
      remaining selected reordered hreordered
  calc
    _ = canonicalLocalMatchingIntrinsicCoefficient
          (skewMatrixEdges reordered)
          (initialCupMask remaining selected) := hcoeff
    _ = pfaffian (fun i j : Fin (2 * remaining) =>
          reordered
            (dropInitialModes remaining selected i)
            (dropInitialModes remaining selected j)) := hprincipal
    _ = _ := by
      congr 1
      ext i j
      simp only [reordered]
      rw [pairSlotPerm_orderedMask_tail mask hselected
        hremaining i,
        pairSlotPerm_orderedMask_tail mask hselected
          hremaining j]

end SymPlGH.Algorithm.Pfaffian.Gaussian
