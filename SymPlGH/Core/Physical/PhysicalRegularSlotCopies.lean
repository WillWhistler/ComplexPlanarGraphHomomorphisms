module

public import SymPlGH.Core.Physical.PhysicalRegularCopyLast
public import SymPlGH.Core.RegularProjectionIntertwine

/-!
# Supported COPY into the physical regular tuple

The COPY inclusion for the final slot intertwines every equality
test of the old tuple. Its restriction to the regular projection is
a partial isometry with the matching extra-wire range projection.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Equiv Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C] {n : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ)
  (square : R * R = 1) (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R)

local notation "D" => copyLastWireMatrix (C := C) (K := ℂ) (n := n + 1)
local notation "O" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)
local notation "O₊" => regularExtendedBaseProjection (n := n) R square braid self fix natural
local notation "F" => regularExtendedSlotProjection (n := n) R square braid self fix natural
local notation "f" => (Fin.castSuccEmb : Fin (n + 2) ↪ Fin (n + 3))
local notation "ρ" => physicalExchangeRepresentation (n := n + 1) R square braid

/-- The regular projection, placed on the old ports, intertwines
the COPY inclusion at the last old port. -/
theorem regularExtendedBaseProjection_copyLast : O₊ * D = D * O := by
  let S := physicalEqualityAlgebra (n := n) R square braid
  let _ : CommRing S := physicalEqualityAlgebraCommRing R square braid self fix natural
  let e (i j : Fin (n + 2)) : S := equalityElement R square braid i j
  let L := (localizeMatrix (C := C) (K := ℂ) f).comp S.val.toRingHom
  change L (distinctTupleProjection e) * D = D * S.val (distinctTupleProjection e)
  refine distinctTupleProjection_intertwine e e L S.val.toRingHom D ?_
  intro i j
  change localizeMatrix f (physicalCopyPairTest R square braid i j) * D =
    D * physicalCopyPairTest R square braid i j
  rw [physicalCopyPairTest_localize R square braid self fix natural f (by intro i; rfl)]
  exact physicalCopyPairTest_copyLast R square braid self fix natural i j

/-- Relabelling the old ports preserves the regular projector. -/
theorem physicalDistinctTupleProjection_commute (σ : Perm (Fin (n + 2))) :
    ρ σ * O = O * ρ σ := by
  let S := physicalEqualityAlgebra (n := n) R square braid
  let _ : CommRing S := physicalEqualityAlgebraCommRing R square braid self fix natural
  let e (i j : Fin (n + 2)) : S := equalityElement R square braid i j
  have agree (i j : Fin (n + 2)) : S.val (e (σ i) (σ j)) * ρ σ = ρ σ * S.val (e i j) := by
    change physicalCopyPairTest R square braid (σ i) (σ j) * ρ σ =
      ρ σ * physicalCopyPairTest R square braid i j
    rw [← physicalCopyPairTest_covariant R square braid self fix σ i j,
      conjugateByPermutation, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
  have read := distinctTupleProjection_intertwine (fun i j => e (σ i) (σ j)) e
    S.val.toRingHom S.val.toRingHom (ρ σ) agree
  rw [distinctTupleProjection_reindex] at read
  exact read.symm

/-- COPY at the final slot, restricted to the regular summand. -/
def physicalRegularLastSlotCopy :
    Matrix (Fin (n + 3) → C) (Fin (n + 2) → C) ℂ := D * O

local notation "U" => physicalRegularLastSlotCopy (n := n) R square braid self fix natural

/-- The last-slot inclusion has the regular projection as initial
projection and the corresponding equality summand as range. -/
theorem physicalRegularLastSlotCopy_projections :
    Uᴴ * U = O ∧ U * O = U ∧ U * Uᴴ = F (Fin.last (n + 1)) := by
  have squareO : O * O = O :=
    congrArg Subtype.val (physicalDistinctTupleProjection_idempotent (n := n) R square braid self fix natural)
  have adjO : Oᴴ = O := physicalDistinctTupleProjection_adjoint R square braid self fix natural
  have eqPair : D * Dᴴ =
      physicalCopyPairTest R square braid (Fin.last (n + 1)).castSucc (Fin.last (n + 2)) := by
    rw [copyLastWireMatrix_mul_adjoint,
      physicalCopyPairTest_consecutive R square braid self fix natural (by rfl : _ + 1 = _)]
  unfold physicalRegularLastSlotCopy
  rw [Matrix.conjTranspose_mul, adjO]
  refine ⟨?_, ?_, ?_⟩
  · calc
      (O * Dᴴ) * (D * O) = O * ((Dᴴ * D) * O) := by simp only [Matrix.mul_assoc]
      _ = O := by rw [copyLastWireMatrix_adjoint_mul, Matrix.one_mul, squareO]
  · rw [Matrix.mul_assoc, squareO]
  · calc
      (D * O) * (O * Dᴴ) = (D * (O * O)) * Dᴴ := by simp only [Matrix.mul_assoc]
      _ = O₊ * (D * Dᴴ) := by
        rw [squareO, ← regularExtendedBaseProjection_copyLast R square braid self fix natural,
          Matrix.mul_assoc]
      _ = F (Fin.last (n + 1)) := by rw [eqPair, regularExtendedSlotProjection]

end SymPlGH.CopyPartition
