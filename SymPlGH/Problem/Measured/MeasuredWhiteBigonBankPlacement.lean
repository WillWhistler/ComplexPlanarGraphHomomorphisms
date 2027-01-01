module

public import SymPlGH.Problem.Measured.MeasuredWhiteBigonGrouping
public import SymPlGH.Problem.NativeSource.NativeSourceOneBankChart
public import SymPlGH.Problem.Native.NativeOccupiedEmptyChart
public import SymPlGH.Problem.Native.NativeGroupedBankCharts
public import SymPlGH.Problem.Measured.MeasuredOppositeBankPairing
public import SymPlGH.Problem.White.WhiteBigonSelectedNativeRim

/-!
# Identify the emitted charged banks with their measured cut

The original directed word handles determine every individual
port comparison. The two complete comparisons bind the exact
printed handles to the measured contour and its paired caps.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision

open SymPlGH SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.NativeOwner
open SymPlGH.Complexity.Structured SymPlGH.PhysicalPassage SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeOccupiedCut
open Set PlaneDrawing BodyContour Kasteleyn PlanarityLRRealization
open CategoryTheory MonoidalCategory ExactPairing

variable {V E B : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
  {H W : Plane ≃ₜ Plane} {boundary : B → Set Plane} [Fintype E] [Fintype B]
  {old : SweptSegmentChart H (fun e : E => range (D.curve e))}
  {gates : SweptSegmentChart H boundary} (M : old.SweptWindowSubdivision gates W)
  {code : MapCode} {well : code.WellFormed} (align : EdgeOccurrenceAlignment code well G)
  (edges : Fin (Fintype.card E) ≃ E) (gateNumber : B ↪ ℕ)
  [Finite V] [DecidableEq (Dart E)] [DecidableEq (Dart M.cuts.Piece)] [DecidableEq M.cuts.Piece]
  [DecidableEq ((M.cuts.drawing D).SweptCutPort W)] [DecidableEq ((M.cuts.drawing D).SweptRegionLabel W)]
  {rim : (M.cuts.drawing D).SweptSharedComponentRim W M.clear M.rimRow}
  (banks : SweptSharedComponentRim.NumberedBanks rim)

local notation "Piece" => OrderedEdgeCuts.Piece (SweptWindowSubdivision.cuts M)
local notation "Draw" => OrderedEdgeCuts.drawing (SweptWindowSubdivision.cuts M) D
local notation "Port" => PlaneDrawing.SweptCutPort Draw W
local notation "contact" => (SweptSharedComponentRim.contactDart : Port → Dart Piece)
local notation "flag" => Fin.val ∘ EdgeOccurrenceAlignment.rotationDartNumber (numberedCutAlignment M align edges)

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  (L : CheckerboardEncoderControl R false lc embed) (Q : CheckerboardEncoderControl R true rc embed)
  (letter : ℕ → NativeSourceOneSegment sources one) {words : WordDag ℕ n}

local notation "C" => NativeOccupiedCut.Category R embed
local notation "Host" => checkerboardHosts L Q
attribute [local irreducible] whiteBigonWordsAtMeasuredRimProgram measuredWhiteBigonCutAndWordsProgram
  NativeSourceOneSegment.tape

end PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision
