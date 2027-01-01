module

public import SymPlGH.Core.Physical.PhysicalPatternCoproduct
public import SymPlGH.Core.Physical.PhysicalLocalizedPatterns

/-!
# Equality patterns over the regular projection of an initial block are central (Sections 13 and 15)

Section 13: for a pattern, `o : 1 → A` denotes its indicator. Its multiplication is a central
orthogonal projection even in the original algebra; Section 15 (the copies of the regular algebra
indexed by the position pairs).

On a cable of `N + 2` wires whose first `n + 2` wires carry a regular projection `O` (localized as `Ō`), with
further wires beside them:

* `physicalCableCopy_localizedRegular_left`, `_right`: `Ō` passes the physical coproduct onto either block (it is
  the distinct-tuple projection of the old wires);
* the equality pattern `localizedPattern a b x y` passes the coproduct onto either block (`localizedPattern_left`,
  `_right`), and so the physical product multiplies by it on either factor as after the product
  (`localizedPattern_central_left`, `_right`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Equiv Matrix
open scoped Classical Kronecker

variable {C : Type*} [Fintype C] [DecidableEq C] {n N : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ)
  (square : R * R = 1) (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R) (h : n + 2 ≤ N + 2)

local notation "Ō" => localizeMatrix (Fin.castLEEmb h) (Subtype.val
  (physicalDistinctTupleProjection (n := n) R square braid self fix natural))
local notation "E₂" => physicalCopyPairTest (n := n) R square braid
local notation "B" => physicalCableCopy (n := N) R square braid
local notation "I" => (1 : Matrix (Fin (N + 2) → C) (Fin (N + 2) → C) ℂ)

include self fix natural in
/-- **The localized regular projection passes the physical coproduct onto the first block.** -/
theorem physicalCableCopy_localizedRegular_left : (Ō ⊗ₖ I) * B = B * Ō := by
  let S := physicalEqualityAlgebra (n := n) R square braid
  let _ : CommRing S := physicalEqualityAlgebraCommRing R square braid self fix natural
  let e (i j : Fin (n + 2)) : S := equalityElement R square braid i j
  let L := (localizeMatrix (C := C) (K := ℂ) (Fin.castLEEmb h)).comp S.val.toRingHom
  change (onFirstBlock _) (L (distinctTupleProjection e)) * B = B * L (distinctTupleProjection e)
  refine distinctTupleProjection_intertwine e e ((onFirstBlock _).comp L) L B ?_
  intro i j
  change (localizeMatrix (Fin.castLEEmb h) (E₂ i j) ⊗ₖ I) * B = B * localizeMatrix (Fin.castLEEmb h) (E₂ i j)
  rw [physicalCopyPairTest_localize R square braid self fix natural (Fin.castLEEmb h) (castLEEmb_consecutive h)]
  exact physicalCableCopy_pairTest (n := N) R square braid self fix natural _ _

end SymPlGH.CopyPartition
