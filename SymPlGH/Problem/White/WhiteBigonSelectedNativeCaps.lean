module

public import SymPlGH.Problem.Native.NativeOccupiedWordShape
public import SymPlGH.Problem.Numbered.NumberedClearedNativeBanks
public import SymPlGH.Problem.Native.NativeArchivedHostStrip

/-!
# Read the charged caps on the two actual grouped native handles

The old geometry supplies the measured coupon placements and
its genuine current pairings. Both categorical bank coordinates
are those of the already decoded word handles, in the same
original order; their shore rows are retyped without moving a port.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeOccupiedCut
open SymPlGH.PhysicalPassage CategoryTheory MonoidalCategory ExactPairing
open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn BodyContour
open scoped Kronecker

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {words : WordDag ℕ n} {letters : ℕ → NativeFringeEntry.PortRow R}

/-- The categorical shape of the original signed word keeps the
native port order and both occupied call coordinates. -/
abbrev NativeArchivedHostStrip.orderedBankWord (strip : NativeArchivedHostStrip words letters sources one) :=
  OrderedWord.fromShoreVector strip.shores

/-- This packet has exactly the original typed word, with its
shore vector written on the recorded marked shape. -/
def NativeArchivedHostStrip.orderedBankPacket (strip : NativeArchivedHostStrip words letters sources one) :
    NativeMarkedSourcePacket sources one one strip.orderedBankWord.marks.shores
      (strip.currents ∘ Fin.cast strip.orderedBankWord.size) strip.Carrier :=
  strip.orderedBankWord.packet strip.packet

variable (L : CheckerboardEncoderControl R false lc embed) (Q : CheckerboardEncoderControl R true rc embed)
  (incoming outgoing : NativeArchivedHostStrip words letters sources one)

local notation "C" => NativeOccupiedCut.Category R embed
local notation "In" => chartOf (OrderedWord.marks (NativeArchivedHostStrip.orderedBankWord incoming)) (NativeMarkedSourcePacket.cut (NativeArchivedHostStrip.orderedBankPacket incoming))
local notation "Out" => chartOf (OrderedWord.marks (NativeArchivedHostStrip.orderedBankWord outgoing)) (NativeMarkedSourcePacket.cut (NativeArchivedHostStrip.orderedBankPacket outgoing))
local notation "Host" => checkerboardHosts L Q
local notation "First" => bankPassages L Q (OrderedWord.marks (NativeArchivedHostStrip.orderedBankWord incoming)) (NativeArchivedHostStrip.orderedBankPacket incoming)
local notation "Last" => bankPassages L Q (OrderedWord.marks (NativeArchivedHostStrip.orderedBankWord outgoing)) (NativeArchivedHostStrip.orderedBankPacket outgoing)

variable {Vertex Edge : Type} {G : MultiGraph Vertex Edge} {D : PlaneDrawing G} {H : Plane ≃ₜ Plane}
  [DecidableEq Edge] [DecidableEq (D.SweptCutPort H)] {root : Vertex ⊕ Edge}

local notation "Port" => Dart (Edge × Bool) ⊕ PlaneDrawing.SweptCutPort D H

/-- The actual cleared body and its measured, current-aware
caps between these specific grouped banks. -/
structure SelectedWhiteBigonNativeCaps (cap : D.SweptRegionCapPlacement H root) where
  kind : Dart (Edge × Bool) → C
  passes : ∀ d, Passages Host (kind d)
  pairings : ∀ e : Edge × Bool, ∀ side : Bool, ExactPairing (kind (e,!side)) (kind (e,side))
  coupons : NaturalRibbonCoupons cap.plates cap.bands (D.sweptRegionComponent H root).vertices kind passes
  body : NaturalSweptRegionBody pairings cap coupons
  right : List Port
  leftDual : List Port
  sides : cap.contour.exteriorPorts = right ++ leftDual
  inputPair : ExactPairing (In).1 (tensorWord (kind ∘ D.sweptCapOriginalDart H) leftDual)
  edgeNumber : Edge × Bool ↪ ℕ
  portNumber : Port ↪ ℕ
  reads : cap.ReadsPaidCaps edgeNumber portNumber
  capNatural : ∀ e s, letI := pairings e s
    Natural (pair (passes (e,s)) (passes (e,!s))) (unit Host) (ε_ (kind (e,!s)) (kind (e,s)))
  inputNatural : letI := inputPair
    Natural (pair (wordPassages (kind ∘ D.sweptCapOriginalDart H) (fun d => passes (D.sweptCapOriginalDart H d))
        leftDual)
      First) (unit Host) (ε_ (In).1 (tensorWord (kind ∘ D.sweptCapOriginalDart H) leftDual))
  rebracket : tensorWord (kind ∘ D.sweptCapOriginalDart H) right ≅ (Out).1
  rightNatural : Natural (wordPassages (kind ∘ D.sweptCapOriginalDart H) (fun d => passes (D.sweptCapOriginalDart H d))
      right)
    Last rebracket.hom

variable {cap : D.SweptRegionCapPlacement H root} (geometry : SelectedWhiteBigonNativeCaps L Q incoming outgoing cap)

/-- The rectangular old map is the actual numbered cap read
on the occupied coordinates of the two emitted handles. -/
def SelectedWhiteBigonNativeCaps.Reads (old : Matrix outgoing.Carrier incoming.Carrier ℂ) : Prop :=
  letI := geometry.inputPair
  let printed := numberedBodyResidualRoster
    (cap.contour.remaining.toList.map geometry.edgeNumber,cap.contour.ports.map geometry.portNumber)
  ∃ close : tensorWord (geometry.kind ∘ D.sweptCapOriginalDart H) cap.contour.ports ⟶
      tensorWord (geometry.kind ∘ D.sweptCapOriginalDart H) cap.contour.exteriorPorts,
    let opened : (In).1 ⟶ tensorWord (geometry.kind ∘ D.sweptCapOriginalDart H) geometry.right :=
      openWhiteBigonCap (W := (In).1) cap.contour (geometry.kind ∘ D.sweptCapOriginalDart H)
        (right := geometry.right) (leftDual := geometry.leftDual) geometry.sides (geometry.body.uncapped ≫ close)
    NumberedNaturalCap (geometry.kind ∘ D.sweptCapOriginalDart H) geometry.pairings cap.contour printed.2 close ∧
    printed.1 = geometry.right.map geometry.portNumber ++ geometry.leftDual.map geometry.portNumber ∧
    printed.2.length = cap.contour.remaining.card ∧
    old = (In).2.read (Out).2 (opened ≫ geometry.rebracket.hom)

/-- The measured geometry gives both forward equations for its
literal old map and the very same two typed signed packets. -/
theorem SelectedWhiteBigonNativeCaps.exists_read :
    ∃ old : Matrix outgoing.Carrier incoming.Carrier ℂ,
      let Id := (1 : Matrix I I ℂ)
      SelectedWhiteBigonNativeCaps.Reads L Q incoming outgoing geometry old ∧
      outgoing.packet.left.operator * (Id ⊗ₖ old) = (old ⊗ₖ Id) * incoming.packet.left.operator ∧
      outgoing.packet.right.operator * (Id ⊗ₖ old) = (old ⊗ₖ Id) * incoming.packet.right.operator := by
  let _ := geometry.inputPair
  obtain ⟨close,caps,ports,count,left,right⟩ := exists_numberedClearedNativeBankMap L Q
    incoming.orderedBankWord.marks outgoing.orderedBankWord.marks incoming.orderedBankPacket outgoing.orderedBankPacket
    geometry.body geometry.sides geometry.edgeNumber geometry.portNumber geometry.reads
    geometry.capNatural geometry.inputNatural geometry.rebracket geometry.rightNatural
  let opened : (In).1 ⟶ tensorWord (geometry.kind ∘ D.sweptCapOriginalDart H) geometry.right :=
    openWhiteBigonCap (W := (In).1) cap.contour (geometry.kind ∘ D.sweptCapOriginalDart H)
      (right := geometry.right) (leftDual := geometry.leftDual) geometry.sides (geometry.body.uncapped ≫ close)
  let old := (In).2.read (Out).2 (opened ≫ geometry.rebracket.hom)
  have inRead := incoming.orderedBankWord.packet_reads incoming.packet L Q
  have outRead := outgoing.orderedBankWord.packet_reads outgoing.packet L Q
  change incoming.orderedBankPacket.left.operator = _ ∧ incoming.orderedBankPacket.right.operator = _ ∧ _ at inRead
  change outgoing.orderedBankPacket.left.operator = _ ∧ outgoing.orderedBankPacket.right.operator = _ ∧ _ at outRead
  refine ⟨old,⟨close,caps,ports,count,rfl⟩,?_,?_⟩
  · change outgoing.orderedBankPacket.left.operator * ((1 : Matrix I I ℂ) ⊗ₖ old) =
      (old ⊗ₖ (1 : Matrix I I ℂ)) * incoming.orderedBankPacket.left.operator at left
    rwa [inRead.1,outRead.1] at left
  · change outgoing.orderedBankPacket.right.operator * ((1 : Matrix I I ℂ) ⊗ₖ old) =
      (old ⊗ₖ (1 : Matrix I I ℂ)) * incoming.orderedBankPacket.right.operator at right
    rwa [inRead.2.1,outRead.2.1] at right

end SymPlGH.Record
