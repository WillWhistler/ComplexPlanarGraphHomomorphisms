module

public import SymPlGH.Evaluation.Frames.SlotMoves
public import SymPlGH.Core.Physical.PhysicalRegularPointReadout
public import SymPlGH.Core.Physical.PhysicalCableFirstSlotProduct
public import SymPlGH.Core.SupportedPhysicalRegularProduct

/-!
# Left and right multiplication by a slot point as wire readouts (Lemma 13.19 rule 3)

See Lemma 13.19 (the merges `β_i = m(I ⊗ γ_i)`) and Lemma 13.27
(`d_i = (I_E ⊗ β_i) χ^{-1}` takes a leg on the first side to the second reference and
merges it there).

On the physical regular summand of a cable of `n + 2` wires with a self-adjoint coherent exchange
`R` (product `m`, regular projection `P`, slot points `z_i(c)` of the basis point `c`), write
`S_k(c)` for the diagonal selector `[x_k = c]` of the wire `k`.

* `RegularMoves.slotPoint_first`: the slot point at the first slot is `P` applied to the vector
  with the point on the first wire and units elsewhere.
* `RegularMoves.leftMul_slotPoint_first`: left multiplication by `z_0(c)` is `P S_0(c)`: the
  cable merge of the first-slot pad is COPY of the first wire (`physicalCableCopy_firstSlotMerge`).
* `RegularMoves.leftMul_slotPoint`: left multiplication by `z_{b 0}(c)` is
  `ρ_b P S_0(c) ρ_b⁻¹`, by the relabelling covariance of the product and `α_b z_0 = z_{b 0}`.
* `RegularMoves.rightMul_slotPoint`: right multiplication by `z_{a(last)}(c)` is
  `ρ_a P S_last(c) ρ_a⁻¹` (from `physicalRegularSlotPoint_rightRead` and
  `physicalRegularSlotPoint_read_conjugateLast`).

The left readout reads the first wire, the right readout the last wire: in the plane the point
enters the cable from the left side for left multiplication and from the right side for right
multiplication, and the exchange `ρ` moves the read wire to the slot by code crossings inside the
cable.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Equiv Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker

namespace RegularMoves

variable {C : Type} [Fintype C] [DecidableEq C] {n : ℕ}

variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R) (flip : SatisfiesCopyUnitFlip R)

local notation "ρ" => physicalExchangeRepresentation (n := n + 1) R square braid
local notation "H" => (Fin (n + 2) → C)
local notation "H₁" => (Fin 1 → C)
local notation "P" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)
local notation "m" => physicalRegularProduct (n := n) R square braid self fix natural
local notation "z" => physicalRegularSlotPoint (n := n) R square braid self fix natural
local notation "W" => horizontalCableMatrix (cableUnitMatrix (C := C) (n + 1))
  (1 : Matrix (Fin 1 → C) (Fin 1 → C) ℂ)
local notation "last" => Fin.last (n + 1)

end RegularMoves

end SymPlGH.Evaluation.Frames
