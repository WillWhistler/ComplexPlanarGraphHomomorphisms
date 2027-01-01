module

public import SymPlGH.Evaluation.Odd.Overlap.Collection
public import SymPlGH.Algebra.Super.Sign

/-!
# The ring sign over `ℂ`

Over `ℂ` the ring sign `Overlap.sgn ℂ` of the collection is the sign `sgn` of the graded matrix
algebras (`SymPlGH.Algebra.Super.Sign`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

/-- Over `ℂ` the ring sign is the sign of the graded matrix algebras. -/
@[simp]
theorem sgn_complex (e : ZMod 2) : sgn ℂ e = SymPlGH.Algebra.Super.sgn e := rfl

end SymPlGH.Evaluation.Odd.Overlap
