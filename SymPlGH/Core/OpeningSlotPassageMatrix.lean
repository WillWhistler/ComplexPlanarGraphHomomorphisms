module

public import SymPlGH.Core.SupportedOpeningTensorator
/-!
# Passage in finite coordinates at one opening slot

Naturality of the slot map allows the source passage to be
undone before multiplication. Its readout is the slot
multiplication tensored with the untouched carrier identity.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix Equiv
open scoped Classical Kronecker

variable {U D Y : Type*} [Fintype U] [DecidableEq U] [Fintype D] [Fintype Y] [DecidableEq Y]

local notation "I" => (1 : Matrix U U ℂ)
local notation "IY" => (1 : Matrix Y Y ℂ)

end SymPlGH.CopyPartition
