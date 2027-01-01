module

public import SymPlGH.Problem.DirectRailSeamControls
public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardSiteCouponMenu
public import SymPlGH.Problem.Native.NativeRailRosterProgram

/-!
# Assemble the printed graph and exterior row of an interval seam

The two marked input graphs and physical port lists pass through
the native roster writer. Their paired ports receive the
shared names from the same counted word as the resulting exterior.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeRailPiece

open SymPlGH SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted.MarkedRectangularOperator.CheckerboardSiteCouponMenu

variable {l r : ℕ} (P : Presentation l r)

abbrev N_directRailSeamLayoutWriter := natBitEncoding
private abbrev U := unaryNatBitEncoding
abbrev DirectRailSeamLayoutWriter.Ends := prodBitEncoding N_directRailSeamLayoutWriter N_directRailSeamLayoutWriter
open DirectRailSeamLayoutWriter
private abbrev Socket := templateSocketBits
private abbrev Sockets := listBitEncoding Socket
private abbrev Both := prodBitEncoding Sockets Sockets
private abbrev Counts := prodBitEncoding U U
private abbrev Plan := prodBitEncoding Counts Both
abbrev DirectRailSeamLayoutWriter.Coupon := localCouponBits P
abbrev DirectRailSeamLayoutWriter.Coupons := prodBitEncoding (Coupon P) (Coupon P)
abbrev DirectRailSeamLayoutWriter.Request := prodBitEncoding Ends (Coupons P)

/-- A seam request: an interval and two coupons. -/
abbrev DirectRailSeamRequest := (ℕ × ℕ) × (LocalCoupon P × LocalCoupon P)
/-- The bit encoding of `DirectRailSeamRequest P`. -/
abbrev directRailSeamRequestBits : BitEncoding (DirectRailSeamRequest P) := Request P

end SymPlGH.TwoSorted.NativeRailPiece
