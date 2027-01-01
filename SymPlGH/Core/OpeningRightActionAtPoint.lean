module

public import SymPlGH.Core.OpeningSlotPassageMatrix

/-!
# Inserting a code point into the opened right action

The inverse code passage can be moved across the slot insertion
before the right action is applied. This leaves the multiplication
of the base on the left and the inverse code passage on the carrier.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix Equiv
open scoped Classical Kronecker

variable {H D Y : Type*} [Fintype H] [Fintype D] [Fintype Y]
  [DecidableEq H] [DecidableEq D] [DecidableEq Y]

local notation "I" => (1 : Matrix H H ℂ)
local notation "IY" => (1 : Matrix Y Y ℂ)

end SymPlGH.CopyPartition
