module

public import SymPlGH.Core.Physical.PhysicalCableCopyPairIntertwining
public import SymPlGH.Core.SupportedPhysicalRegularProduct
public import SymPlGH.Core.RegularProjectionIntertwine

/-!
# Support of the physical regular product

Equality of an original tuple is read on the first block of its
grouped COPY. The product of complementary pair tests therefore
intertwines the distinct-tuple projection with its placement.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Equiv Matrix
open scoped Classical Kronecker

variable {C : Type*} [Fintype C] [DecidableEq C] {n : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R)

local notation "q" => (n + 2)
local notation "H" => (Fin (n + 2) → C)
local notation "W" => (Fin ((n + 2) + (n + 2)) → C)
local notation "ρ" => physicalExchangeRepresentation (n := (n + 2) + (n + 1)) R square braid
local notation "E" => physicalCopyPairTest (n := (n + 2) + n) R square braid
local notation "F" => physicalCopyPairTest (n := n) R square braid
local notation "σ" => Core.cableCopyOutputShuffle (n + 2)
local notation "ι" => (Fin.castAddEmb (n + 2) : Fin (n + 2) ↪ Fin ((n + 2) + (n + 2)))
local notation "D" => interleavedCableCopy (C := C) (n + 2)
local notation "G" => groupedPhysicalCableCopy (n := n) R square braid

include self fix natural in
/-- **A physical pair test of the input is read on the first block of the grouped COPY.** -/
theorem groupedPhysicalCableCopy_pairTest_intertwine (i j : Fin q) :
    localizeMatrix ι (F i j) * G = G * F i j := by
  let action : Perm (Fin (q + q)) →* Matrix W W ℂ := ρ
  let s := σ⁻¹
  have groupedPosition (k : Fin q) : σ (ι k) = pairedCablePort k 0 := by
    apply Fin.ext
    simp [Core.cableCopyOutputShuffle, Core.groupedToInterleavedIndex, k.isLt, pairedCablePort]
  have newPlace (k : Fin q) : s (pairedCablePort k 0) = ι k := by
    rw [← groupedPosition, show s = Equiv.symm σ from rfl, Equiv.symm_apply_apply]
  have move := physicalCopyPairTest_covariant R square braid self fix s
    (pairedCablePort i 0) (pairedCablePort j 0)
  rw [newPlace, newPlace] at move
  have through : E (ι i) (ι j) * action s = action s * E (pairedCablePort i 0) (pairedCablePort j 0) := by
    rw [← move, conjugateByPermutation, Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.mul_one]
  rw [physicalCopyPairTest_localize R square braid self fix natural ι (by intro k; rfl)]
  change E (ι i) (ι j) * (action s * D) = (action s * D) * F i j
  rw [← Matrix.mul_assoc, through, Matrix.mul_assoc,
    interleavedCableCopy_pairTest_intertwine R square braid self fix natural, ← Matrix.mul_assoc]

local notation "P" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)

/-- The first block of the grouped COPY reads the regular support
of its input. -/
theorem groupedPhysicalCableCopy_regularSupport :
    localizeMatrix ι P * G = G * P := by
  let S := physicalEqualityAlgebra (n := n) R square braid
  let _ : CommRing S := physicalEqualityAlgebraCommRing R square braid self fix natural
  let pairs (i j : Fin q) : S := equalityElement R square braid i j
  let L := (localizeMatrix (C := C) (K := ℂ) ι).comp S.val.toRingHom
  change L (distinctTupleProjection pairs) * G = G * S.val (distinctTupleProjection pairs)
  refine distinctTupleProjection_intertwine pairs pairs L S.val.toRingHom G ?_
  intro i j
  exact groupedPhysicalCableCopy_pairTest_intertwine R square braid self fix natural i j

local notation "I" => (1 : Matrix H H ℂ)
local notation "B" => physicalCableCopy (n := n) R square braid

/-- The physical coproduct intertwines the regular projection
with its placement on the first block. -/
theorem physicalCableCopy_regularSupport : (P ⊗ₖ I) * B = B * P := by
  let e : H × H ≃ W := Fin.appendEquiv q q
  have read := congrArg (fun M : Matrix W H ℂ => M.submatrix e id)
    (groupedPhysicalCableCopy_regularSupport R square braid self fix natural)
  have after : (G * P).submatrix e id = Matrix.submatrix G e id * P := by
    simpa only [Equiv.coe_refl, Matrix.submatrix_id_id] using
      (Matrix.submatrix_mul_equiv G P e (Equiv.refl H) id).symm
  rw [← Matrix.submatrix_mul_equiv (localizeMatrix ι P) G e e id, after] at read
  simpa only [e, localizeMatrix_castAdd_submatrix_append, physicalCableCopy] using read

include self fix natural in
/-- **The physical coproduct intertwines a physical pair test with its placement on the first block.** -/
theorem physicalCableCopy_pairTest (i j : Fin q) : (F i j ⊗ₖ I) * B = B * F i j := by
  let e : H × H ≃ W := Fin.appendEquiv q q
  have read := congrArg (fun M : Matrix W H ℂ => M.submatrix e id)
    (groupedPhysicalCableCopy_pairTest_intertwine R square braid self fix natural i j)
  have after : (G * F i j).submatrix e id = Matrix.submatrix G e id * F i j := by
    simpa only [Equiv.coe_refl, Matrix.submatrix_id_id] using
      (Matrix.submatrix_mul_equiv G (F i j) e (Equiv.refl H) id).symm
  rw [← Matrix.submatrix_mul_equiv (localizeMatrix ι (F i j)) G e e id, after] at read
  simpa only [e, localizeMatrix_castAdd_submatrix_append, physicalCableCopy] using read

/-- Both inputs of the regular product lie in the supported
tensor square. -/
theorem physicalRegularProduct_supported :
    physicalRegularProduct (n := n) R square braid self fix natural * (P ⊗ₖ P) =
      physicalRegularProduct (n := n) R square braid self fix natural :=
  physicalRegularProduct_tensorSupport R square braid self fix natural
    (physicalCableCopy_regularSupport R square braid self fix natural)

end SymPlGH.CopyPartition
