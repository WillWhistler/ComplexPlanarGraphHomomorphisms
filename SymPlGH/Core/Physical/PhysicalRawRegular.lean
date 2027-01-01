module

public import SymPlGH.Core.Physical.PhysicalRawMerges
public import SymPlGH.Core.Physical.PhysicalSpectatorCrossing
public import SymPlGH.Core.Physical.PhysicalLocalizedPatterns

/-!
# The regular projection of the old wires passes the raw merges (Sections 13 and 15)

Section 13 (the equality tests of the slots and the projection onto the distinct tuples, by
inclusion-exclusion in the symmetric coordinates; opened points: the merges copy slots into new wires),
Section 15 (reorderings, products and merges of the full powers are actual, the projection commutes
with them in the orbit sense).

The raw merges copy slots by the coherent exchanges and the COPY of the last wire alone, the old wires kept at the start
of the cable:

* `rawSlotCopy_pairTest`, `rawTwoSlotCopy_pairTest`, `rawPairStep_pairTest_old`, `rawPairMerges_pairTest`: **the
  pair tests of two old wires pass the raw copies of slots**, beside any spectators, and the raw merges;
* `rawPairMerges_regular`: **the regular projection of the old wires passes the raw merges**, `(O ⊗ 1) RM = RM O`
  (the regular projection is the distinct-tuple projection of the pair tests).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Equiv Matrix
open scoped Classical Kronecker

variable {C : Type*} [Fintype C] [DecidableEq C] {n : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ)
  (square : R * R = 1) (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R)

include self fix natural in
/-- **The pair tests of the old wires pass the raw copy of a slot.** -/
theorem rawSlotCopy_pairTest (i₀ i j : Fin (n + 2)) :
    physicalCopyPairTest (n := n + 1) R square braid (Fin.castSucc i) (Fin.castSucc j) *
        rawSlotCopy (n := n) R square braid i₀ =
      rawSlotCopy (n := n) R square braid i₀ * physicalCopyPairTest (n := n) R square braid i j := by
  have h := pairTest_intertwine_exchange R square braid self fix
    (copyLastWireMatrix (C := C) (K := ℂ) (n := n + 1)) Fin.castSucc
    (physicalCopyPairTest_copyLast R square braid self fix natural (n := n))
    (Perm.viaEmbeddingHom (Fin.castSuccEmb : Fin (n + 2) ↪ Fin (n + 3)) (swap (Fin.last (n + 1)) i₀))
    (swap (Fin.last (n + 1)) i₀)⁻¹ i j
  have pos (x : Fin (n + 2)) :
      Perm.viaEmbeddingHom (Fin.castSuccEmb : Fin (n + 2) ↪ Fin (n + 3)) (swap (Fin.last (n + 1)) i₀)
        (Fin.castSucc ((swap (Fin.last (n + 1)) i₀)⁻¹ x)) = Fin.castSucc x :=
    (Perm.viaEmbedding_apply _ _ _).trans (congrArg Fin.castSucc (Equiv.apply_symm_apply _ x))
  rw [pos, pos] at h
  unfold rawSlotCopy
  rw [physicalExchangeRepresentation_conjTranspose R square braid self]
  exact h

include self fix natural in
/-- A pair test of the wires before the last is the pair test beside the last wire. -/
theorem pairTest_castSucc_eq_append {m : ℕ} (x y : Fin (m + 2)) :
    physicalCopyPairTest (n := m + 1) R square braid (Fin.castSucc x) (Fin.castSucc y) =
      appendWireMatrix (physicalCopyPairTest (n := m) R square braid x y) := by
  rw [appendWireMatrix_eq_localize,
    physicalCopyPairTest_localize R square braid self fix natural Fin.castSuccEmb (fun _ => rfl)]
  rfl

include self fix natural in
/-- **The pair tests of the old wires pass the raw copy of two slots.** -/
theorem rawTwoSlotCopy_pairTest (a b i j : Fin (n + 2)) :
    physicalCopyPairTest (n := n + 2) R square braid (Fin.castSucc (Fin.castSucc i))
        (Fin.castSucc (Fin.castSucc j)) * rawTwoSlotCopy (n := n) R square braid a b =
      rawTwoSlotCopy (n := n) R square braid a b * physicalCopyPairTest (n := n) R square braid i j := by
  unfold rawTwoSlotCopy
  rw [← Matrix.mul_assoc, pairTest_castSucc_eq_append R square braid self fix natural, ← appendWireMatrix_mul,
    rawSlotCopy_pairTest R square braid self fix natural, appendWireMatrix_mul, Matrix.mul_assoc,
    ← pairTest_castSucc_eq_append R square braid self fix natural, rawSlotCopy_pairTest R square braid self fix natural,
    Matrix.mul_assoc]

include self fix natural in
/-- **The pair tests of the old wires pass the raw copy of two slots beside spectators.** -/
theorem rawPairStep_pairTest_old (w : ℕ) (a b i j : Fin (n + 2)) :
    physicalCopyPairTest (n := n + w + 2) R square braid (Fin.castLE (by omega) i) (Fin.castLE (by omega) j) *
        rawPairStep (n := n) R square braid w a b =
      rawPairStep (n := n) R square braid w a b *
        physicalCopyPairTest (n := n + w) R square braid (Fin.castLE (by omega) i) (Fin.castLE (by omega) j) := by
  have e4 : physicalCopyPairTest (n := n + w + 2) R square braid (Fin.castLE (by omega) i)
      (Fin.castLE (by omega) j) =
      withSpectators w (by omega : n + 4 + w = n + w + 4) (by omega : n + 4 + w = n + w + 4)
        (physicalCopyPairTest (n := n + 2) R square braid (Fin.castSucc (Fin.castSucc i))
          (Fin.castSucc (Fin.castSucc j))) := by
    rw [← localizeMatrix_castLE_eq w (by omega : n + 4 + w = n + w + 4),
      physicalCopyPairTest_localize R square braid self fix natural _ (castLEEmb_consecutive _)]
    rfl
  have e2 : physicalCopyPairTest (n := n + w) R square braid (Fin.castLE (by omega) i) (Fin.castLE (by omega) j) =
      withSpectators w (by omega : n + 2 + w = n + w + 2) (by omega : n + 2 + w = n + w + 2)
        (physicalCopyPairTest (n := n) R square braid i j) := by
    rw [← localizeMatrix_castLE_eq w (by omega : n + 2 + w = n + w + 2),
      physicalCopyPairTest_localize R square braid self fix natural _ (castLEEmb_consecutive _)]
    rfl
  rw [e4, e2, rawPairStep, withSpectators_mul, withSpectators_mul,
    rawTwoSlotCopy_pairTest R square braid self fix natural]

include self fix natural in
/-- **The pair tests of the old wires pass the raw merges.** -/
theorem rawPairMerges_pairTest : ∀ (p : ℕ) (c : Fin p → Fin (n + 2) × Fin (n + 2)) (i j : Fin (n + 2)),
    physicalCopyPairTest (n := n + 2 * p) R square braid (Fin.castLE (by omega) i) (Fin.castLE (by omega) j) *
        rawPairMerges (n := n) R square braid p c =
      rawPairMerges (n := n) R square braid p c * physicalCopyPairTest (n := n) R square braid i j
  | 0, c, i, j => by
    rw [rawPairMerges, Matrix.mul_one, Matrix.one_mul]
    rfl
  | p + 1, c, i, j => by
    have h : physicalCopyPairTest (n := n + 2 * (p + 1)) R square braid (Fin.castLE (by omega) i)
          (Fin.castLE (by omega) j) * rawPairStep (n := n) R square braid (2 * p) (c 0).1 (c 0).2 =
        rawPairStep (n := n) R square braid (2 * p) (c 0).1 (c 0).2 *
          physicalCopyPairTest (n := n + 2 * p) R square braid (Fin.castLE (by omega) i) (Fin.castLE (by omega) j) :=
      rawPairStep_pairTest_old R square braid self fix natural (2 * p) (c 0).1 (c 0).2 i j
    rw [rawPairMerges, ← Matrix.mul_assoc, h, Matrix.mul_assoc,
      rawPairMerges_pairTest p (fun j => c j.succ) i j, Matrix.mul_assoc]

include self fix natural in
/-- **The regular projection of the old wires passes the raw merges**: `(O ⊗ 1) RM = RM O`. -/
theorem rawPairMerges_regular (p : ℕ) (c : Fin p → Fin (n + 2) × Fin (n + 2)) :
    localizeMatrix (Fin.castLEEmb (by omega : n + 2 ≤ n + 2 * p + 2))
        (Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)) *
      rawPairMerges (n := n) R square braid p c =
    rawPairMerges (n := n) R square braid p c *
      Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural) := by
  let S := physicalEqualityAlgebra (n := n) R square braid
  let _ : CommRing S := physicalEqualityAlgebraCommRing R square braid self fix natural
  let pairs (i j : Fin (n + 2)) : S := equalityElement R square braid i j
  let L := (localizeMatrix (C := C) (K := ℂ) (Fin.castLEEmb (by omega : n + 2 ≤ n + 2 * p + 2))).comp
    S.val.toRingHom
  change L (distinctTupleProjection pairs) * _ = _ * S.val (distinctTupleProjection pairs)
  refine distinctTupleProjection_intertwine pairs pairs L S.val.toRingHom _ ?_
  intro i j
  change localizeMatrix _ (physicalCopyPairTest R square braid i j) * _ =
    _ * physicalCopyPairTest R square braid i j
  rw [physicalCopyPairTest_localize R square braid self fix natural _ (castLEEmb_consecutive _)]
  exact rawPairMerges_pairTest R square braid self fix natural p c i j

end SymPlGH.CopyPartition
