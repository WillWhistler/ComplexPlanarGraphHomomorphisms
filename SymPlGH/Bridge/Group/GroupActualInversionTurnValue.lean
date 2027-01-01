module

public import SymPlGH.Bridge.Group.GroupActualInversionCollar

/-!
# Value of an actual inversion turn

The physical collar followed by cyclic boundary rotation inverts the
moved coordinate and preserves all others.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical

variable {G F : Type} [Group G] [Field F] {d : ℕ}

private theorem rotateTensor_apply (n : ℕ)
    (value : boundaryTensor (F := F) (d := d) n)
    (assignment : Fin n → Domain d) :
    (rotateBoundaryTensorLinear n value) assignment =
      value (assignment ∘ finRotate n) := rfl

end SymPlGH.Bridge
