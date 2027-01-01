module

public import SymPlGH.Core.Physical.PhysicalRegularGeneratorPassage
public import SymPlGH.Core.Physical.PhysicalRegularOrderedUnit
public import SymPlGH.Core.Physical.PhysicalRegularPointIdempotents
public import SymPlGH.Core.OrderedCodePassageSquares

/-!
# Pointed regular operations through an ordered carrier

The two COPY laws and local exchange preserve the regular projection
and multiplication. A uniform unit and a transparent point of the
original code give the regular unit and each regular slot point.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Matrix

section BaseColumn

variable {C X : Type} [Fintype C] [Fintype X] [DecidableEq X]
  {c : Matrix (X × C) (C × X) ℂ} {p : Matrix C Unit ℂ}

/-- Read a transparent code point in the ordered singleton basis. -/
theorem MatrixPassNatural.orderedOneColumn (h : MatrixPassNatural unitCarrierPassage c p) :
    MatrixPassNatural unitCarrierPassage (orderedCablePassage c 1)
      (p.submatrix (oneCodeIndex C) id) := by
  have read := h.reindex (Equiv.refl Unit) (oneCodeIndex C)
  simpa only [reindexMatrixPassage_refl,← orderedCablePassage_one,Equiv.coe_refl] using read

/-- Read the uniform code column with its genuine empty ordered input. -/
theorem MatrixPassNatural.orderedBaseUnit
    (h : MatrixPassNatural unitCarrierPassage c (Matrix.of fun (_ : C) (_ : Unit) => (1 : ℂ))) :
    MatrixPassNatural (orderedCablePassage c 0) (orderedCablePassage c 1)
      (cableUnitMatrix (C := C) 1) := by
  have read := h.reindex (Equiv.ofUnique (Fin 0 → C) Unit) (oneCodeIndex C)
  rw [orderedCablePassage_zero_eq c,orderedCablePassage_one c]
  exact read

end BaseColumn

variable {C X : Type} [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X]
  {n : ℕ} (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R)

local notation "O" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)
local notation "m" => physicalRegularProduct (n := n) R square braid self fix natural
local notation "η" => physicalRegularProductUnit (n := n) R square braid self fix natural
local notation "z" => physicalRegularSlotPoint (n := n) R square braid self fix natural

/-- The ordered passage preserves the regular product, uniform unit,
and each original slot state of a transparent code point. -/
theorem pointedRegularGeneratorNaturality
    (c : Matrix (X × C) (C × X) ℂ)
    (unit : MatrixPassNatural (orderedCablePassage c 0) (orderedCablePassage c 1)
      (cableUnitMatrix (C := C) 1))
    (copy : MatrixPassNatural (orderedCablePassage c 1) (orderedCablePassage c 2)
      (interleavedCableCopy (C := C) 1))
    (merge : MatrixPassNatural (orderedCablePassage c 2) (orderedCablePassage c 1)
      (interleavedCableCopy (C := C) 1)ᴴ)
    (exchange : MatrixPassNatural (orderedCablePassage c 2) (orderedCablePassage c 2) R)
    (p : Matrix (Fin 1 → C) Unit ℂ)
    (point : MatrixPassNatural unitCarrierPassage (orderedCablePassage c 1) p) :
    let pass := orderedCablePassage c (n+2)
    MatrixPassNatural pass pass O ∧
      MatrixPassNatural (successiveCablePassage pass pass) pass m ∧
      MatrixPassNatural unitCarrierPassage pass η ∧
      (∀ i : Fin (n+2), MatrixPassNatural unitCarrierPassage pass (z p i)) := by
  intro pass
  have keeps := physicalDistinctTupleProjection_generatorPassNatural (n := n) R square braid self fix natural
    c copy merge exchange
  have product := ambientCableProduct_generatorPassNatural (n := n) R square braid self c merge exchange
  refine ⟨keeps,keeps.mul product,physicalRegularProductUnit_passNatural_of_ordered R square braid self fix
    natural c unit keeps,fun i => ?_⟩
  have slot := physicalRegularSlotMap_orderedPassNatural R square braid self fix natural c unit
    (fun j => exchange.localize_adjacent_wire_ports c R j) keeps i
  exact slot.mul point

end SymPlGH.CopyPartition
