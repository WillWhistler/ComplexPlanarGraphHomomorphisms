module

public import Mathlib.Tactic

/-!
# Prefixes of finite assignments

The first `base` coordinates of an assignment of length `total` form
its base assignment. A fixed default value extends any base assignment
to the full variable range. Equality of prefixes is exactly agreement
on the base coordinates.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical

/-- Restrict an assignment to its first `base` variables. -/
def finitePrefixRestrict
    {α : Type} {base total : ℕ}
    (hbound : base ≤ total)
    (assignment : Fin total → α) : Fin base → α :=
  fun position => assignment
    ⟨position.val, lt_of_lt_of_le position.isLt hbound⟩

/-- Extend a base assignment with one fixed value on the remaining
variables. -/
def finitePrefixExtend
    {α : Type} {base total : ℕ}
    (default : α)
    (assignment : Fin base → α) : Fin total → α :=
  fun position =>
    if h : position.val < base then
      assignment ⟨position.val, h⟩
    else default

/-- Restricting an extended assignment to the prefix recovers it. -/
@[simp] theorem finitePrefixRestrict_extend
    {α : Type} {base total : ℕ}
    (hbound : base ≤ total)
    (default : α)
    (assignment : Fin base → α) :
    finitePrefixRestrict hbound
        (finitePrefixExtend (total := total) default assignment) =
      assignment := by
  funext position
  simp [finitePrefixRestrict, finitePrefixExtend,
    position.isLt]

end SymPlGH.Core
