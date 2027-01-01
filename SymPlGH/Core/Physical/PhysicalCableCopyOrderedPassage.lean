module

public import SymPlGH.Core.InterleavedCopyOrderedPassage
public import SymPlGH.Core.Physical.PhysicalRegularPassage
public import SymPlGH.Core.Physical.PhysicalRegularProductPassage

/-!
# Ordered passage through the physical regular product

The independent COPY of all slots is natural, and the physical
grouping permutation is natural by the consecutive exchange
laws. Restricting the resulting product gives the regular
passage equation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical

variable {U V W Y : Type*}

/-- Consecutive changes of the cable indices compose. -/
theorem reindexMatrixPassage_trans (e : U ≃ V) (f : V ≃ W)
    (P : Matrix (Y × W) (W × Y) ℂ) :
    reindexMatrixPassage e (reindexMatrixPassage f P) =
      reindexMatrixPassage (e.trans f) P :=
  rfl

/-- Reindexing a passage along the identity leaves it unchanged. -/
@[simp] theorem reindexMatrixPassage_refl (P : Matrix (Y × U) (U × Y) ℂ) :
    reindexMatrixPassage (Equiv.refl U) P = P :=
  rfl

variable {C : Type*} [Fintype C] [DecidableEq C] [Fintype Y] [DecidableEq Y] {n : ℕ}

omit [Fintype C] [DecidableEq C] in
/-- The ordered passage through `a + b` letters, split at `a`, is the successive passage through
    `a` letters and then `b` letters. -/
theorem reindexMatrixPassage_ordered_append (c : Matrix (Y × C) (C × Y) ℂ) (a b : ℕ) :
    reindexMatrixPassage (Fin.appendEquiv a b) (orderedCablePassage c (a + b)) =
      successiveCablePassage (orderedCablePassage c a) (orderedCablePassage c b) := by
  rw [orderedCablePassage_append, reindexMatrixPassage_trans, Equiv.self_trans_symm, reindexMatrixPassage_refl]

variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R)

local notation "q" => (n + 2)
local notation "H" => (Fin (n + 2) → C)
local notation "D" => physicalCableCopy (n := n) R square braid

/-- The grouped physical cable coproduct is natural for the
ordered one- and two-cable passages. -/
theorem physicalCableCopy_orderedPassNatural
    (c : Matrix (Y × C) (C × Y) ℂ)
    (copy : MatrixPassNatural (orderedCablePassage c 1) (orderedCablePassage c 2)
      (interleavedCableCopy (C := C) 1))
    (exchange : ∀ i : Fin (q + (n + 1)),
      MatrixPassNatural (orderedCablePassage c (q + q)) (orderedCablePassage c (q + q)) (placedExchange R i)) :
    MatrixPassNatural (orderedCablePassage c q)
      (successiveCablePassage (orderedCablePassage c q) (orderedCablePassage c q)) D := by
  have perm := physicalExchangeRepresentation_passNatural (n := q + n) R square braid
    (orderedCablePassage c (q + q)) exchange (Core.cableCopyOutputShuffle q).symm
  have copied := interleavedCableCopy_orderedPassNatural c copy q
  have piece : MatrixPassNatural (orderedCablePassage c q) (orderedCablePassage c (q + q))
      (groupedPhysicalCableCopy (n := n) R square braid) :=
    MatrixPassNatural.mul perm copied
  have natural := piece.reindex (Equiv.refl H) (Fin.appendEquiv q q)
  rw [reindexMatrixPassage_refl, reindexMatrixPassage_ordered_append] at natural
  exact natural

variable (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R)

local notation "P" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)
local notation "m" => physicalRegularProduct (n := n) R square braid self fix natural

end SymPlGH.CopyPartition
