module

public import Mathlib.Tactic

/-!
# A pinned state-colour assignment in group coordinates

An exact state equivalence changes the values of every coordinate
and preserves an identity pin. This finite equivalence is used when
a fixed-domain CSP sum is compared with a group-valued gauge chart.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical BigOperators

/-- Pointwise decoding of finite state colours, restricted to an
assignment pinned at one coordinate. -/
def finitePinnedColourEquiv
    {X Colour G : Type}
    (states : Colour ≃ G)
    (root : X) (value : G) :
    {assignment : X → Colour //
      states (assignment root) = value} ≃
      {assignment : X → G // assignment root = value} where
  toFun := fun assignment =>
    ⟨fun index => states (assignment.1 index), assignment.2⟩
  invFun := fun assignment =>
    ⟨fun index => states.symm (assignment.1 index), by
      simpa using assignment.2⟩
  left_inv := by
    intro assignment
    apply Subtype.ext
    funext index
    exact states.symm_apply_apply (assignment.1 index)
  right_inv := by
    intro assignment
    apply Subtype.ext
    funext index
    exact states.apply_symm_apply (assignment.1 index)

/-- The pinned colour equivalence applies the state map. -/
@[simp] theorem finitePinnedColourEquiv_apply
    {X Colour G : Type}
    (states : Colour ≃ G)
    (root : X) (value : G)
    (assignment :
      {assignment : X → Colour //
        states (assignment root) = value})
    (index : X) :
    (finitePinnedColourEquiv states root value assignment).1 index =
      states (assignment.1 index) := rfl

/-- The inverse pinned colour equivalence applies the inverse state map. -/
@[simp] theorem finitePinnedColourEquiv_symm_apply
    {X Colour G : Type}
    (states : Colour ≃ G)
    (root : X) (value : G)
    (assignment :
      {assignment : X → G // assignment root = value})
    (index : X) :
    ((finitePinnedColourEquiv states root value).symm
      assignment).1 index =
      states.symm (assignment.1 index) := rfl

end SymPlGH.Core
