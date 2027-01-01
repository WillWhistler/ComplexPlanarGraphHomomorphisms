module

public import SymPlGH.Core.SupportedOpeningTensorator
/-!
# Naturality at the first carrier of the opening

A carrier map passing the inverse passage can move past
the right action. In the tensorator the final carrier stays
fixed, giving the corresponding naturality square.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix Equiv
open scoped Classical Kronecker

variable {U X Y Z : Type*} [Fintype U] [DecidableEq U] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

local notation "IX" => (1 : Matrix X X ℂ)
local notation "IY" => (1 : Matrix Y Y ℂ)
local notation "IZ" => (1 : Matrix Z Z ℂ)
local notation "IU" => (1 : Matrix U U ℂ)

end SymPlGH.CopyPartition
