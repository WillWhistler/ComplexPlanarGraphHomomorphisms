module

public import SymPlGH.Core.Physical.PhysicalRegularSlotPassage
public import SymPlGH.Core.OrderedCablePassageUnitarity

/-!
# The regular unit in empty-cable coordinates

Reindex the zero-width cable by a single scalar index.
Then the ordered unit law is precisely the empty-carrier
passage law for the physical regular unit.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical

variable {C Y : Type*} [Fintype C] [DecidableEq C] [Fintype Y] [DecidableEq Y]

omit [Fintype C] [DecidableEq C] in
private theorem orderedCablePassage_empty (c : Matrix (Y × C) (C × Y) ℂ) :
    reindexMatrixPassage (Equiv.ofUnique Unit (Fin 0 → C)) (orderedCablePassage c 0) =
      unitCarrierPassage := by
  rw [orderedCablePassage_zero_eq, reindexMatrixPassage_trans]
  have cancel : (Equiv.ofUnique Unit (Fin 0 → C)).trans (Equiv.ofUnique (Fin 0 → C) Unit) =
      Equiv.refl Unit := Equiv.ext (fun _ => Subsingleton.elim _ _)
  rw [cancel, reindexMatrixPassage_refl]


variable {n : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R)

local notation "q" => (n + 2)
local notation "H" => (Fin (n + 2) → C)
local notation "P" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)
local notation "e" => physicalRegularProductUnit (n := n) R square braid self fix natural

/-- The ordered one-wire unit law implies naturality of the
actual supported regular unit. -/
theorem physicalRegularProductUnit_passNatural_of_ordered
    (c : Matrix (Y × C) (C × Y) ℂ)
    (unit : MatrixPassNatural (orderedCablePassage c 0) (orderedCablePassage c 1)
      (cableUnitMatrix (C := C) 1))
    (support : MatrixPassNatural (orderedCablePassage c q) (orderedCablePassage c q) P) :
    MatrixPassNatural unitCarrierPassage (orderedCablePassage c q) e := by
  have read := (physicalRegularProductUnit_orderedPassNatural R square braid self fix natural c unit support).reindex
    (Equiv.ofUnique Unit (Fin 0 → C)) (Equiv.refl H)
  rw [orderedCablePassage_empty, reindexMatrixPassage_refl] at read
  exact read

end SymPlGH.CopyPartition
