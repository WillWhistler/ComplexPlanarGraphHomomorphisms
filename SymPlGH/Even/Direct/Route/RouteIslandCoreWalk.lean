module

public import SymPlGH.Even.Direct.Route.RouteIslandCores

/-!
# An island core is read by the walk

See Section 14. An island core with independent leg addresses opens with its closure
coupon, so it is neither a leaf of the probe evaluator nor an occurrence read at its output
(`islandCoreCK_walk`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S : CouponSignature n} {closeL localL stripL leafL : ℕ → Bool}

/-- **An island core is neither a leaf nor an occurrence read at its output**: its first arm is the table of its
closure coupon. -/
theorem islandCoreCK_walk (carries : Fin S.coupons → Bool) {cl U : CExpr S}
    (h : IslandCoreCK closeL localL stripL leafL (.comp cl U)) :
    (isLeafC leafL (.comp cl U) || occReadNode carries cl U) = false := by
  match cl, h with
  | .table _ _ _, _ => cases U <;> rfl

end SymPlGH.Record.Direct
