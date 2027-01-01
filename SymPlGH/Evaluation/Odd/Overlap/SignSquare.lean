module

public import SymPlGH.Evaluation.Odd.Overlap.Collection

/-!
# The square of a sign

The sign `sgn 𝕜 e` of a parity `e` squares to one in every ring (`sgn_mul_self_eq_one`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

/-- The sign of a parity squares to one. -/
theorem sgn_mul_self_eq_one {𝕜 : Type} [Ring 𝕜] (e : ZMod 2) : sgn 𝕜 e * sgn 𝕜 e = 1 := by
  unfold sgn; split_ifs <;> simp

end SymPlGH.Evaluation.Odd.Overlap
