module

public import SymPlGH.Problem.RawTwoRailTemplates
public import SymPlGH.Problem.DirectRailSeamControls

/-!
# Sew raw marked sites while retaining the actual boundary addresses
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.NativeRailPiece

open SymPlGH SymPlGH.Complexity.Structured

abbrev RawDirectRailSeam.Socket := templateSocketBits
open RawDirectRailSeam
abbrev RawDirectRailSeam.Sockets := listBitEncoding Socket
private abbrev Both := prodBitEncoding Sockets Sockets
private abbrev Counts := prodBitEncoding unaryNatBitEncoding unaryNatBitEncoding
private abbrev Widths := prodBitEncoding natBitEncoding natBitEncoding
private abbrev Plan := prodBitEncoding Counts Both

/-- A raw rail coupon: a raw native rail site with its template sockets. -/
abbrev RawRailCoupon := RawNativeRailSite × List TemplateSocket
/-- The bit encoding of `RawRailCoupon`, as pairs of `rawNativeRailSiteBits` and `Sockets`. -/
abbrev rawRailCouponBits : BitEncoding RawRailCoupon := prodBitEncoding rawNativeRailSiteBits Sockets
private abbrev Coupons := prodBitEncoding rawRailCouponBits rawRailCouponBits

variable {l r : ℕ} (P : Presentation l r)

/-- The raw rail coupon of a fielded input row with its sockets. -/
def readRawCoupon (row : FieldedInput P × List TemplateSocket) : RawRailCoupon := (readRawFielded P row.1,row.2)

/-- The polynomial-time program sending `row` to `readRawCoupon P row`. -/
def readRawCouponProgram : Program (FieldedInput P × List TemplateSocket) RawRailCoupon
    (prodBitEncoding (fieldedInputBits P) Sockets) rawRailCouponBits :=
  (readRawFieldedProgram P).mapFirst Sockets

/-- Running `readRawCouponProgram` on `row` returns `readRawCoupon P row`. -/
@[simp] theorem readRawCouponProgram_run (row : FieldedInput P × List TemplateSocket) :
    (readRawCouponProgram P).run row = readRawCoupon P row := by
  rcases row with ⟨site,ports⟩
  simp only [readRawCouponProgram,Program.mapFirst_run,readRawFieldedProgram_run,readRawCoupon]

end SymPlGH.TwoSorted.NativeRailPiece
