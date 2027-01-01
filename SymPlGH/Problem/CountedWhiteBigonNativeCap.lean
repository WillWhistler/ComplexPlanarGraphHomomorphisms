module

public import SymPlGH.Problem.CountedWhiteBigonTypedHostBanks
public import SymPlGH.Problem.Native.NativeWhiteRimDirectedAddress
public import SymPlGH.Problem.Rational.RationalOriginalRootedRimAssembly
public import SymPlGH.Problem.Measured.MeasuredWhiteBigonBankPlacement

/-!
# Assemble the native cap on the counted original white gate

The original coupon table uses the occupied packet stored at
its opposite contact flag. Both banks and all cap states are
read from the same measured subdivision of the selected gate.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneSegment

open PlanarHom MultiGraph Kasteleyn PlanarityLRRealization
open SymPlGH.NativeOwner

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  (L : CheckerboardEncoderControl R false lc embed) (Q : CheckerboardEncoderControl R true rc embed)
  (letter : ℕ → NativeSourceOneSegment sources one) (words : WordDag ℕ n)
  {E : Type} (oldWord : Dart E → Fin n)

/-- At an outward old coupon dart, the original directory is
read at its inward flag. No change is made to the stored packet. -/
abbrev oldCouponPacket (d : Dart E) : NativeSourceOneSegment sources one :=
  (tape L Q letter words).get (oldWord (reversePerm _ d))

end SymPlGH.TwoSorted.NativeSourceOneSegment

namespace SymPlGH.Record.CountedWhiteBigonGateSnapshot

open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing BodyContour Kasteleyn Set PlaneOrientation PlanarityLRRealization
open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Bridge.RotationWheel SymPlGH.NativeOwner
open SymPlGH.Complexity.Structured SymPlGH.PhysicalPassage SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeOccupiedCut
open PlaneDrawing.SweptSharedComponentRim SweptSegmentChart
open CategoryTheory MonoidalCategory ExactPairing

variable {source : MapCode} {well : source.WellFormed} {step : FieldedCheckerboardStep}
  {C : FieldedCheckerboardCutRead source well step}
  {drawn : PlaneDrawing (source.checkerboardTrackGraph well)} {clock : ℕ}
  (snapshot : CountedWhiteBigonGateSnapshot C drawn clock)
  {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G} [Fintype E] {chart : Plane ≃ₜ Plane}
  {old : SweptSegmentChart chart (fun e : E => range (D.curve e))}
  {gates : SweptSegmentChart chart snapshot.gate.physicalRimTrace}
  (M : old.SweptWindowSubdivision gates snapshot.gate.chart)
  {code : MapCode} {valid : code.WellFormed} (align : EdgeOccurrenceAlignment code valid G)
  (edges : Fin (Fintype.card E) ≃ E) {m : ℕ} (site : V ≃ Fin m)

local notation "H" => snapshot.gate.chart
local notation "Piece" => OrderedEdgeCuts.Piece (SweptWindowSubdivision.cuts M)
local notation "Draw" => OrderedEdgeCuts.drawing (SweptWindowSubdivision.cuts M) D
local notation "Port" => PlaneDrawing.SweptCutPort Draw H
local notation "contact" => (SweptSharedComponentRim.contactDart : Port → Dart Piece)
local notation "component" => PlaneDrawing.sweptCutComponent Draw H
local notation "active" => PlaneDrawing.sweptActiveComponents Draw H
local notation "Site" => (V ⊕ M.cuts.Cut) ⊕ Piece
local notation "oldGraph" => OrderedEdgeCuts.graph (SweptWindowSubdivision.cuts M) G

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  (L : CheckerboardEncoderControl R false lc embed) (Q : CheckerboardEncoderControl R true rc embed)
  (letter : ℕ → NativeSourceOneSegment sources one) (words : WordDag ℕ n) (oldWord : Dart E → Fin n)

local notation "Host" => checkerboardHosts L Q
local notation "packet" => NativeSourceOneSegment.oldCouponPacket L Q letter words oldWord
local notation "CouponKind" => fun d : Dart E => Sigma.fst (NativeSourceOneSegment.bankChart (packet d))
local notation "CouponPass" => fun d : Dart E => NativeSourceOneSegment.bankRead L Q (packet d)
local notation "CutKind" => fun d : Dart (Piece × Bool) => Sigma.fst (NativeSourceOneSegment.bankChart (packet (M.cuts.subdividedOriginalDart d)))
local notation "CutPass" => fun d : Dart (Piece × Bool) => NativeSourceOneSegment.bankRead L Q (packet (M.cuts.subdividedOriginalDart d))

attribute [local irreducible] NativeSourceOneSegment.tape

variable [Finite V] [DecidableEq E] [DecidableEq M.cuts.Piece]
  [DecidableEq ((M.cuts.drawing D).SweptCutPort snapshot.gate.chart)]
  [DecidableEq ((M.cuts.drawing D).SweptRegionLabel snapshot.gate.chart)]
local notation "numEdge" => M.capEdgeNumber align edges
local notation "numPort" => M.capPortNumber align edges

end SymPlGH.Record.CountedWhiteBigonGateSnapshot
