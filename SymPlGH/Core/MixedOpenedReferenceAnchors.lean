module

public import SymPlGH.Core.OpenReferenceCarrierWord

/-!
# Two anchor insertions in one regular reference
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.CopyPartition

open Matrix
open scoped Kronecker

variable {U V A B : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

local notation "Id[" T "]" => (1 : Matrix T T ℂ)

end SymPlGH.CopyPartition
