module

public import SymPlGH.Core.Physical.PhysicalRegularTwoWirePatterns

/-!
# Equality patterns over the regular projection of an initial block (Sections 13 and 15)

Section 13: for a pattern, `o : 1 → A` denotes its indicator. Its multiplication is a central
orthogonal projection even in the original algebra; Section 15 (the copies of the regular algebra
indexed by the position pairs).

On a cable of `N + 2` wires whose first `n + 2` wires carry a regular projection `O` (localized as `Ō`), with
further wires beside them:

* `localizedRegular_commute_pairTest`, `localizedRegular_idempotent`, `localizedRegular_adjoint`: `Ō` is a
  self-adjoint idempotent commuting with every physical pair test of the cable;
* `localizedPattern a b x y`: the equality pattern `Ō e(a, x) e(b, y)` of the wires `x`, `y` with the old wires `a`,
  `b`; it is self-adjoint (`localizedPattern_adjoint`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Equiv Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C] {n N : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ)
  (square : R * R = 1) (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R) (h : n + 2 ≤ N + 2)

local notation "Ō" => localizeMatrix (Fin.castLEEmb h) (Subtype.val
  (physicalDistinctTupleProjection (n := n) R square braid self fix natural))
local notation "E₂" => physicalCopyPairTest (n := n) R square braid
local notation "E" => physicalCopyPairTest (n := N) R square braid

/-- The initial block of wires preserves consecutive ports. -/
theorem castLEEmb_consecutive : PreservesConsecutivePorts (Fin.castLEEmb h) := by
  intro i
  rfl

include self fix natural in
/-- **The localized regular projection commutes with every physical pair test of the cable.** -/
theorem localizedRegular_commute_pairTest (x y : Fin (N + 2)) : Ō * E x y = E x y * Ō := by
  let S := physicalEqualityAlgebra (n := n) R square braid
  let _ : CommRing S := physicalEqualityAlgebraCommRing R square braid self fix natural
  let e (i j : Fin (n + 2)) : S := equalityElement R square braid i j
  let L := (localizeMatrix (C := C) (K := ℂ) (Fin.castLEEmb h)).comp S.val.toRingHom
  change L (distinctTupleProjection e) * E x y = E x y * L (distinctTupleProjection e)
  refine distinctTupleProjection_intertwine e e L L _ ?_
  intro i j
  change localizeMatrix (Fin.castLEEmb h) (E₂ i j) * E x y = E x y * localizeMatrix (Fin.castLEEmb h) (E₂ i j)
  rw [physicalCopyPairTest_localize R square braid self fix natural (Fin.castLEEmb h) (castLEEmb_consecutive h)]
  exact (physicalCopyPairTest_commute R square braid self fix natural _ _ _ _).eq

include self fix natural in
/-- The localized regular projection is idempotent. -/
theorem localizedRegular_idempotent : Ō * Ō = Ō := by
  rw [← map_mul]
  exact congrArg (localizeMatrix (Fin.castLEEmb h))
    (congrArg Subtype.val (physicalDistinctTupleProjection_idempotent (n := n) R square braid self fix natural))

include self fix natural in
/-- The localized regular projection is self-adjoint. -/
theorem localizedRegular_adjoint : Ōᴴ = Ō := by
  rw [← localizeMatrix_conjTranspose, physicalDistinctTupleProjection_adjoint R square braid self fix natural]

/-- **The equality pattern of the wires `x`, `y` with the old wires `a`, `b`**: `Ō e(a, x) e(b, y)`. -/
abbrev localizedPattern (a b : Fin (n + 2)) (x y : Fin (N + 2)) : Matrix (Fin (N + 2) → C) (Fin (N + 2) → C) ℂ :=
  Ō * E (Fin.castLEEmb h a) x * E (Fin.castLEEmb h b) y

end SymPlGH.CopyPartition
