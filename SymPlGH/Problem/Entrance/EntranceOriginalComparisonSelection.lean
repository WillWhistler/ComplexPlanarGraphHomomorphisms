module

public import SymPlGH.Problem.Entrance.EntrancePaidTemplateGeometry
public import SymPlGH.Problem.Entrance.EntrancePaidRosterProgram
public import SymPlGH.Problem.CertifiedPairSuffixSeam

/-!
# Read the original midpoint key and its two old output banks

The positive original atlas determines the transverse permutation.
The first outgoing half-lane row is in forward order and the second
is in reverse order. The key uses the same positive midpoint flag.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.TwoSorted.NativeRailPiece
open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion SymPlGH.Record
open SymPlGH.Source.MapCode
open SymPlGH.TwoSorted.MarkedRectangularOperator.CheckerboardSiteCouponMenu

abbrev Names_entranceOriginalComparisonSelection := listBitEncoding templateSocketBits
abbrev Banks_entranceOriginalComparisonSelection := prodBitEncoding Names_entranceOriginalComparisonSelection Names_entranceOriginalComparisonSelection
abbrev Source_entranceOriginalComparisonSelection := prodBitEncoding entranceComparisonKeyInputBits Banks_entranceOriginalComparisonSelection

variable {V E : Type} {G : MultiGraph V E} {drawing : PlaneDrawing G.subdivide}
  (A : ExactRibbonAtlas drawing)
  (row : ∀ e, NumberedRimCapMeasure (A.vertex (Sum.inr e)).rayAligned.chart
    (outgoingRibbonCap A.strip (Sum.inr e)))
  (width : E × Bool → ℕ)

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (D : FramedProductData P R) {Slot : Type} [Fintype E] [DecidableEq (Dart (E × Bool))]
  {code : SymPlGH.Source.MapCode} {well : code.WellFormed} (align : EdgeOccurrenceAlignment code well G.subdivide)
  {n : ℕ} (slots : Slot ≃ Fin n) (endSlot : E → Bool → Slot)

end SymPlGH.TwoSorted.NativeSourceOneRoster
