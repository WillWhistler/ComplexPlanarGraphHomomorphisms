module

public import SymPlGH.Core.Physical.PhysicalCableUnit

/-!
# Multiplication with the first live slot from the left

Padding all ports of the first block except its first port with units, and keeping the whole
second block live, the grouped cable merge reduces to COPY of the first wire. The ungrouping
exchange moves only units past live wires: the first port of the first block is never crossed,
and every other wire of the first block is a unit. This is the mirror image of
`physicalCableCopy_lastSlotMerge`, where the whole first block and the last port of the second
block are live.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix Equiv
open scoped Classical Kronecker

variable {C : Type*} [Fintype C] [DecidableEq C]

variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (flip : SatisfiesCopyUnitFlip R)

local notation "ρ" => physicalExchangeRepresentation R square braid
local notation "σ" => Core.cableCopyOutputShuffle

variable {n : ℕ}

local notation "q" => (n + 2)
local notation "H" => (Fin (n + 2) → C)
local notation "W" => (Fin ((n + 2) + (n + 2)) → C)
local notation "H₁" => (Fin 1 → C)
local notation "D" => physicalCableCopy (n := n) R square braid

variable (self : Rᴴ = R)

end SymPlGH.CopyPartition
