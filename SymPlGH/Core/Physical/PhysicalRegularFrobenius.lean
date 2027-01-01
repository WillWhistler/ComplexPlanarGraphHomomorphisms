module

public import SymPlGH.Core.Physical.PhysicalTripleCopyRange
public import SymPlGH.Core.Physical.PhysicalCableUnit
public import SymPlGH.Core.Physical.PhysicalRegularProductSupport

/-!
# Frobenius equations for the physical regular product

The products of single-wire COPY generators and their adjoints
satisfy the cable Frobenius equations under coherent exchange.
The equality tests defining the regular summand absorb through
either input, so those equations restrict to the regular product.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix

variable {C : Type*} [Fintype C] [DecidableEq C] {n : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R) (flip : SatisfiesCopyUnitFlip R)

local notation "H" => (Fin (n + 2) → C)
local notation "D" => physicalCableCopy (n := n) R square braid
local notation "P" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)

include self fix natural flip in
/-- The grouped physical cable product with its COPY unit is
special dagger Frobenius. -/
theorem physicalCableProduct_specialDaggerFrobenius :
    SpecialDaggerFrobeniusMatrix Dᴴ (physicalCableUnit (C := C) (n + 2)) (1 : Matrix H H ℂ) :=
  specialDaggerFrobeniusMatrix_of_copyRanges D _
    (physicalCableCopy_adjoint_mul R square braid self)
    (physicalCableCopy_left_unit R square braid self flip)
    (physicalCableCopy_right_unit R square braid self flip)
    (physicalCableCopy_ranges_commute R square braid self fix natural)
    (physicalCableCopy_ranges_trace R square braid self fix natural)

include flip in
/-- The multiplication and unit on the regular summand obey the
special dagger Frobenius equations with the regular projector
as their identity operator. -/
theorem physicalRegularProduct_specialDaggerFrobenius :
    SpecialDaggerFrobeniusMatrix
      (physicalRegularProduct (n := n) R square braid self fix natural)
      (physicalRegularProductUnit (n := n) R square braid self fix natural) P :=
  physicalRegularProduct_frobenius R square braid self fix natural
    (physicalCableCopy_regularSupport R square braid self fix natural)
    (physicalCableProduct_specialDaggerFrobenius R square braid self fix natural flip)

end SymPlGH.CopyPartition
