module

public import SymPlGH.Problem.RawDirectRailSeam
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.UnaryConversion

/-!
# Numerical series and parallel steps for rectangular marked sites
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeRailPiece

open SymPlGH SymPlGH.Complexity.Structured

abbrev N_rawRectangularSeams := natBitEncoding
abbrev RawRectangularSeams.Widths := prodBitEncoding N_rawRectangularSeams N_rawRectangularSeams
open RawRectangularSeams
private abbrev Sockets := listBitEncoding templateSocketBits
abbrev RawRectangularSeams.Coupon := rawRailCouponBits
private abbrev Site := rawNativeRailSiteBits

/-- The entry width, exit width, and the actual numbered marked graph with
its physical rectangular contour. -/
abbrev RawRailRectangle := (ℕ × ℕ) × RawRailCoupon
/-- The bit encoding of `RawRailRectangle`, as pairs of `Widths` and `Coupon`. -/
abbrev rawRailRectangleBits : BitEncoding RawRailRectangle := prodBitEncoding Widths Coupon

private abbrev Rect := rawRailRectangleBits

private abbrev widths := projectFirst Widths Coupon
private abbrev inputWidth := (projectFirst N_rawRectangularSeams N_rawRectangularSeams).comp widths
private abbrev outputWidth := (projectSecond N_rawRectangularSeams N_rawRectangularSeams).comp widths
private abbrev coupon := projectSecond Widths Coupon
private abbrev ports := (projectSecond Site Sockets).comp coupon
private abbrev graph := (projectFirst Site Sockets).comp coupon

end SymPlGH.TwoSorted.NativeRailPiece
