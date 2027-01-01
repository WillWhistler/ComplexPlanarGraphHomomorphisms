module

public import SymPlGH.Problem.Native.NativeColumnCouponResidue
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery

/-!
# Powered column queries in the bare sorted language

Both shores have modulus one. The physical coupon writer can therefore
ask the original bare two-sorted oracle on every emitted query.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Complexity (numberFieldEncoding)
open SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact

namespace NativeColumnCoupon

open PlanarHom.Complexity PlanarHom.Complexity.MixedCode

/-- The unmarked coupon language has no degree restrictions. -/
abbrev BareDegreeGuard : Bool → ℕ → Prop := fun _ degree => 1 ∣ degree

end NativeColumnCoupon
end SymPlGH.TwoSorted
