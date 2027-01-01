module

public import SymPlGH.Core.OrderedTwoPortPassage
public import SymPlGH.Core.InterleavedMergeOrderedPassage
public import SymPlGH.Core.Physical.PhysicalRegularSlotPassage

/-!
# The generator laws for the regular passage

COPY, merge, unit and the local exchange generate the maps used
by the one-code regular opening. The ordered passage through
the generators restricts to the regular support, including
the product and the slot maps.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C]

omit [Fintype C] in
private theorem interleavedCableCopy_one :
    interleavedCableCopy (C := C) 1 = copyLastWireMatrix (C := C) (K := ℂ) (n := 0) := by
  ext y x
  rw [interleavedCableCopy_apply]
  have equal : appendLastCopy x = Core.interleavedCableCopyRow 1 x := by
    funext j
    fin_cases j <;> rfl
  change (if y = Core.interleavedCableCopyRow 1 x then (1 : ℂ) else 0) =
    if appendLastCopy x = y then 1 else 0
  rw [equal]
  by_cases same : y = Core.interleavedCableCopyRow 1 x
  · subst y
    simp
  · simp [same, Ne.symm same]

/-- The range projection of the one-cable copy is the coordinate equality projection. -/
theorem interleavedCableCopy_one_range :
    interleavedCableCopy (C := C) 1 * (interleavedCableCopy (C := C) 1)ᴴ =
      coordinateEqualityProjection (C := C) (K := ℂ) (0 : Fin 2) 1 := by
  rw [interleavedCableCopy_one, copyLastWireMatrix_mul_adjoint]
  rfl

variable {Y : Type*} [Fintype Y] [DecidableEq Y] {n : ℕ}

private theorem coordinateEqualityProjection_first_orderedPassNatural
    (c : Matrix (Y × C) (C × Y) ℂ)
    (copy : MatrixPassNatural (orderedCablePassage c 1) (orderedCablePassage c 2)
      (interleavedCableCopy (C := C) 1))
    (merge : MatrixPassNatural (orderedCablePassage c 2) (orderedCablePassage c 1)
      (interleavedCableCopy (C := C) 1)ᴴ) :
    MatrixPassNatural (orderedCablePassage c (n + 2)) (orderedCablePassage c (n + 2))
      (coordinateEqualityProjection (C := C) (K := ℂ) (firstOfPair n) (secondOfPair n)) := by
  have placed := (copy.mul merge).localize_adjacent_wire_ports c _ (0 : Fin (n + 1))
  rw [interleavedCableCopy_one_range, localizeMatrix_coordinateEqualityProjection] at placed
  exact placed

variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R)

local notation "q" => (n + 2)
local notation "H" => (Fin (n + 2) → C)
local notation "P" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)
local notation "D" => physicalCableCopy (n := n) R square braid

/-- The COPY and exchange generator laws give naturality of the
physical regular projection. -/
theorem physicalDistinctTupleProjection_generatorPassNatural
    (c : Matrix (Y × C) (C × Y) ℂ)
    (copy : MatrixPassNatural (orderedCablePassage c 1) (orderedCablePassage c 2)
      (interleavedCableCopy (C := C) 1))
    (merge : MatrixPassNatural (orderedCablePassage c 2) (orderedCablePassage c 1)
      (interleavedCableCopy (C := C) 1)ᴴ)
    (exchange : MatrixPassNatural (orderedCablePassage c 2) (orderedCablePassage c 2) R) :
    MatrixPassNatural (orderedCablePassage c q) (orderedCablePassage c q) P :=
  physicalDistinctTupleProjection_passNatural R square braid (orderedCablePassage c q)
    (fun i => exchange.localize_adjacent_wire_ports c R i) self fix
    (coordinateEqualityProjection_first_orderedPassNatural c copy merge) natural

include self in
/-- The merge and exchange generator laws give naturality of the
grouped physical cable product. -/
theorem ambientCableProduct_generatorPassNatural
    (c : Matrix (Y × C) (C × Y) ℂ)
    (merge : MatrixPassNatural (orderedCablePassage c 2) (orderedCablePassage c 1)
      (interleavedCableCopy (C := C) 1)ᴴ)
    (exchange : MatrixPassNatural (orderedCablePassage c 2) (orderedCablePassage c 2) R) :
    MatrixPassNatural (successiveCablePassage (orderedCablePassage c q) (orderedCablePassage c q))
      (orderedCablePassage c q) Dᴴ := by
  let σ := (Core.cableCopyOutputShuffle q).symm
  have move := physicalExchangeRepresentation_passNatural (n := q + n) R square braid
    (orderedCablePassage c (q + q)) (fun i => exchange.localize_adjacent_wire_ports c R i) σ⁻¹
  have grouped : MatrixPassNatural (orderedCablePassage c (q + q)) (orderedCablePassage c q)
      (groupedPhysicalCableCopy (n := n) R square braid)ᴴ := by
    let F : Matrix (Fin (q + q) → C) (Fin (q + q) → C) ℂ :=
      physicalExchangeRepresentation R square braid σ
    let B : Matrix (Fin (q + q) → C) H ℂ := interleavedCableCopy q
    have adj : Fᴴ = physicalExchangeRepresentation R square braid σ⁻¹ :=
      physicalExchangeRepresentation_conjTranspose R square braid self σ
    change MatrixPassNatural (orderedCablePassage c (q + q)) (orderedCablePassage c q) (F * B)ᴴ
    rw [Matrix.conjTranspose_mul F B, adj]
    exact (interleavedCableMerge_orderedPassNatural c merge q).mul move
  have read := grouped.reindex (Fin.appendEquiv q q) (Equiv.refl H)
  rw [reindexMatrixPassage_ordered_append, reindexMatrixPassage_refl] at read
  simpa only [physicalCableCopy, Matrix.conjTranspose_submatrix, Equiv.coe_refl] using read

/-- The generator laws alone imply the product law for the
restricted regular passage. -/
theorem physicalRegularProduct_generatorPassNatural
    (c : Matrix (Y × C) (C × Y) ℂ)
    (copy : MatrixPassNatural (orderedCablePassage c 1) (orderedCablePassage c 2)
      (interleavedCableCopy (C := C) 1))
    (merge : MatrixPassNatural (orderedCablePassage c 2) (orderedCablePassage c 1)
      (interleavedCableCopy (C := C) 1)ᴴ)
    (exchange : MatrixPassNatural (orderedCablePassage c 2) (orderedCablePassage c 2) R) :
    MatrixPassNatural
      (successiveCablePassage (projectedMatrixPassage P (orderedCablePassage c q))
        (projectedMatrixPassage P (orderedCablePassage c q)))
      (projectedMatrixPassage P (orderedCablePassage c q))
      (physicalRegularProduct (n := n) R square braid self fix natural) :=
  physicalRegularProduct_projectedPassNatural R square braid self fix natural
    (orderedCablePassage c q)
    (physicalDistinctTupleProjection_generatorPassNatural R square braid self fix natural c copy merge exchange)
    (ambientCableProduct_generatorPassNatural R square braid self c merge exchange)

end SymPlGH.CopyPartition
