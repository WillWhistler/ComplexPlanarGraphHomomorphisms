module

public import SymPlGH.Problem.CompletedEntranceTemplate
public import SymPlGH.Problem.Entrance.EntranceComparisonKeyProgram
public import SymPlGH.Problem.Native.NativeCompletedEntranceSlotReader
public import SymPlGH.Complexity.Structured.OptionMapWithRetained

/-!
# Emit the completed template selected at an original midpoint

The same numbered comparison key resolves the two bank labels and
one paid owner. Shared rail names are attached to its original
marked contour, without reading a separate comparison label.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open SymPlGH.Record SymPlGH.TwoSorted.NativeRailPiece SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.MapCode
open SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted.MarkedRectangularOperator.CheckerboardSiteCouponMenu
open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {L : NativeUniformCodeModel R false lc embed} {Q : NativeUniformCodeModel R true rc embed}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData Q}
  {Kind Slot : Type} [Fintype Kind] [Fintype Slot]
  {original : Kind → NativeOriginalSegment source} {kind : Slot → Kind}
  (roster : NativeSourceOneRoster DL DR one original kind) {width count : ℕ}
  (slots : Slot ≃ Fin width) (coupons : Fin count → FixedCoupon original kind)

private abbrev Names := listBitEncoding templateSocketBits
private abbrev Shared := prodBitEncoding (prodBitEncoding Names Names) Names
private abbrev CouponBits (P : Presentation l r) := prodBitEncoding (localCouponBits P) Shared
private abbrev Vacuum := optionBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)
private abbrev Complete (P : Presentation l r) := optionBitEncoding (CouponBits P)
private abbrev In := prodBitEncoding entranceComparisonKeyInputBits Shared

variable (D : FramedProductData P R)
  {V E : Type} {G : MultiGraph V E} [Fintype E] [DecidableEq (Dart (E × Bool))]
  {code : MapCode} {well : code.WellFormed} (align : EdgeOccurrenceAlignment code well G.subdivide)
  (endSlot : E → Bool → Slot)

end SymPlGH.TwoSorted.NativeSourceOneRoster
