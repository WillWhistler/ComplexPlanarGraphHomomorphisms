module

public import SymPlGH.Problem.Initial.InitialLeftMixedAtlas
public import SymPlGH.Problem.Initial.InitialRightMixedSeamPiece
public import SymPlGH.Problem.Initial.InitialSharedSquareSeamPiece
public import SymPlGH.Problem.Mixed.MixedEntranceTargetWord
public import SymPlGH.Problem.Initial.InitialTraceMixedAtlas
public import SymPlGH.Problem.BlackFace.BlackFaceNativeHadamardCap
public import SymPlGH.Problem.Initial.InitialRightSiteMeasuredOrder
public import SymPlGH.Problem.ExactRibbonChartExtension
public import SymPlGH.Problem.Native.NativeOriginalComponents
public import SymPlGH.Problem.ParallelMeasuredRestriction
public import SymPlGH.Problem.Mixed.MixedEntranceConnectorPlacement
public import SymPlGH.Problem.Entrance.EntranceVacuumCollar
public import SymPlGH.Problem.ClosedDiskSimultaneousCollars
public import SymPlGH.Problem.CompletedEntranceMeasuredRibbons
public import SymPlGH.Problem.Placed.PlacedInitialSignedSquare

/-!
# The common measured original source-one atlas

All original vertex, signed square and black trace pieces use
one measured drawing. Their current conditions apply at the
literal two ends of every original directed rail.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Bridge.RotationWheel
open SymPlGH.TwoSorted FieldReaderCycle FramedProductData RightEntranceCarriers
open SymPlGH.TwoSorted.NativeSourceOneRoster SymPlGH.TwoSorted.NativeRailPiece
open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn PlanarityLRRealization
open PlanarCounting.Statement (toPlanarHomGraph)
open scoped Classical BigOperators

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} [Nonempty (Fin q)]
  {LM : NativeUniformCodeModel (P := D.transpose.presentation) D.transpose.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.presentation.field.complexEmbedding}
  {QM : NativeUniformCodeModel (P := D.transpose.presentation) D.transpose.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.presentation.field.complexEmbedding}
  {Q : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (ML : NativeBankShoreData LM) (MR : NativeBankShoreData QM)
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData Q)
  (M : D.transpose.RightEntranceCarriers MR.control period phasePeriod)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2^a)
  (x : FieldedNonzeroConnectedInput D.residuePalette)

abbrev InitialMixedSourceOneAtlas.initialEdges {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
    (D : FramedProductData P R) (x : FieldedNonzeroConnectedInput D.residuePalette) :=
  PublicNegativeEdge x.val.val.val.val.graph ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val.success ×
      Bool
open InitialMixedSourceOneAtlas

local notation "graph" => x.val.val.val.val.graph
local notation "run" => ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val
local notation "V" => CheckerboardNativeCoupon graph (run).success (run).seed
local notation "E" => initialEdges D x
local notation "HostIds" => PublicBlackDart graph × Fin 2
local notation "G" => checkerboardNativeRailSkeleton graph (run).success (run).seed
local notation "roster" => initialMixedSourceRoster ML MR DL DR M C divides
local notation "slot" => initialMixedSourceSlot MR DR M C divides twoPower x
local notation "before[" e "]" => (roster).encoding ((slot) e)
local notation "W" => mixedSignedComparisonWidths (roster) (slot) (slot) (fun _ => rfl)
local notation "Width" => mixedEntranceWidth (H := (HostIds)) (W)
local notation "hostCharge" => fun (h : HostIds) => if h.2 = 0 then (1 : D.residuePalette.PortCurrent) else -1

variable {count : ℕ} (coupons : Fin count → FixedCoupon (initialMixedOriginalSegment ML MR DL DR M C divides) id)
  (measured : MeasuredPlaneDrawing (initialNativeExchangedRows D x))
  (A : ExactRibbonAtlas measured.drawing.subdivide)

local notation "J" => fun e : E => (roster).entranceCompletion coupons (.inr ⟨((slot) e,(slot) e),rfl⟩)
local notation "size" => fun e : E =>
  (rfl : ((roster).comparisonState ((slot) e) ((slot) e) rfl).arity = (W) (e,true)+(W) (e,false))
local notation "Rows" => ∀ e : E, NumberedRimCapMeasure (A.vertex (Sum.inr (Sum.inl e))).rayAligned.chart
  (outgoingRibbonCap A.strip (Sum.inr (Sum.inl e)))

variable (row : ∀ e : initialEdges D x, NumberedRimCapMeasure (A.vertex (Sum.inr (Sum.inl e))).rayAligned.chart
  (outgoingRibbonCap A.strip (Sum.inr (Sum.inl e))))

local notation "target" => mixedEntranceRailShore A row (W) (J) (size)
local notation "Port[" v "]" => EntranceSitePort (G) (Width) (.inl v)
local notation "Piece[" v "]" => NativeOrderedRailPiece D.residuePalette Port[v]
  ((target) ∘ mixedEntranceSeam (G) (W) (.inl v))
local notation "outside" => fineRibbonDrawing A.strip A.strips (Width)
local notation "Square" => PublicNegativeEdge graph (run).success
local notation "Colour" => (Fin q ⊕ Fin q)

def squareIncomingPins (e : Square) {a b : RightCarryLabel period phasePeriod}
    (left : (slot) (e,true) = .inl a) (right : (slot) (e,false) = .inr b)
    (pins : Port[.inr (.inl e)] → Colour) :
    Fin (((roster).encoding (.inl a)).arity + ((roster).encoding (.inr b)).arity) → Colour :=
  Fin.append
    (fun i => pins ⟨⟨(.inl (e,true),true),Fin.cast
      (congrArg (fun x => ((roster).encoding x).arity) left).symm i⟩,
        checkerboardNativeSignedRail_dst graph (run).success (run).seed (e,true)⟩)
    (fun i => pins ⟨⟨(.inl (e,false),true),Fin.cast
      (congrArg (fun x => ((roster).encoding x).arity) right).symm i⟩,
        checkerboardNativeSignedRail_dst graph (run).success (run).seed (e,false)⟩)

def ReadsOriginalSquare (e : Square) (piece : Piece[.inr (.inl e)]) : Prop :=
  ∃ (a b : RightCarryLabel period phasePeriod)
    (left : (slot) (e,true) = .inl a) (right : (slot) (e,false) = .inr b)
    (lp : a.power.val = 1) (rp : b.power.val = 1), ∀ pins,
    piece.socketTensor pins = (initialSharedSignedSquare ML MR DL DR M C divides a b lp rp).placed.table
      Fin.elim0 (squareIncomingPins ML MR DL DR M C divides twoPower x e left right pins)

abbrev ExteriorRead :=
  ∀ {S T : Type} {u : S → Bool} {v : T → Bool},
      NativeOrderedRailPiece D.residuePalette T v → NativeOrderedRailPiece D.residuePalette S u →
        (S ≃ T) → Prop

def readsOriginalLeftExteriorUsing (read : ExteriorRead (D := D))
    (v : Fin x.val.val.val.val.graph.val.leftVertices) (F : OriginalLeftRootDecoder ML MR M divides twoPower x v)
    (piece : Piece[.inl (.inl v)]) : Prop :=
  let n := (checkerboardArmWord (checkerboardPrintedSiteRow graph (.inl v))).length
  let width (j : Fin n) := ((roster).encoding (.inl
    (rightTailArmLabel divides twoPower (leftMirrorBase M.large divides) n j))).arity
  ∃ (names : InitialLeftMixedPort ML MR DL DR M C divides twoPower x v ≃ Port[.inl (.inl v)]),
    (∀ (j : Fin n) (i : Fin (width j)),
      (names ⟨j,Fin.castAdd 2 i⟩).val = ⟨(.inl (initialLeftSiteSignedRail D x v j),false),
        Fin.cast (initialMixedLeftCutRead ML MR DL DR M C divides twoPower x v j).width.symm i⟩) ∧
    (∀ (j : Fin n) (k : Fin 2),
      (names ⟨j,Fin.natAdd (width j) k⟩).val = ⟨(.inr (initialLeftSitePhysicalHost D x v j k),false),(0 : Fin 1)⟩) ∧
    read piece (initialLeftMixedOrderedPiece ML MR DL DR M C divides twoPower x v F) names

def readsOriginalRightExteriorUsing (read : ExteriorRead (D := D))
    (v : Fin x.val.val.val.val.graph.val.rightVertices) (F : OriginalRightSiteDecoder DL DR C divides twoPower x v)
    (piece : Piece[.inl (.inr v)]) : Prop :=
  let n := initialRightSiteArmCount D x v
  let one := nativeSourceOne (phasePeriod := phasePeriod) C.large
  let width (j : Fin n) := ((C.sourceOneRoster DL DR).encoding
    (rightTailArmLabel divides twoPower one n j)).arity
  ∃ (names : InterleavedRightSitePort DL DR C divides twoPower one n ≃ Port[.inl (.inr v)]),
    (∀ (j : Fin n) (i : Fin (width j)),
      (names ⟨j,Fin.castAdd 2 i⟩).val = ⟨(.inl (initialRightSiteSignedRail D x v j),false),
        Fin.cast (initialMixedRightCutRead ML MR DL DR M C divides twoPower x v j).width.symm i⟩) ∧
    (∀ (j : Fin n) (k : Fin 2),
      (names ⟨j,Fin.natAdd (width j) k⟩).val = ⟨(.inr (initialRightSitePhysicalHost D x v j k),false),(0 : Fin 1)⟩) ∧
    read piece F.originalRightInterleavedPiece names

def readsOriginalExteriorUsing (read : ExteriorRead (D := D)) :
    ∀ v : PublicExteriorSite graph, Piece[.inl v] → Prop
  | .inl v,piece => ∃ F, readsOriginalLeftExteriorUsing ML MR DL DR M C divides twoPower x coupons measured A row read v F piece
  | .inr v,piece => ∃ F, readsOriginalRightExteriorUsing ML MR DL DR M C divides twoPower x coupons measured A row read v F piece

/-- The exact tensor of the original decoder at each measured signed and host socket. -/
def ReadsOriginalExterior : ∀ v : PublicExteriorSite graph, Piece[.inl v] → Prop :=
  readsOriginalExteriorUsing ML MR DL DR M C divides twoPower x coupons measured A row
    (fun placed original names => ∀ pins, placed.socketTensor pins = original.socketTensor (pins ∘ names))

def exactExteriorRead : ExteriorRead (D := D) :=
  fun placed original names =>
    (∀ pins, placed.socketTensor pins = original.socketTensor (pins ∘ names)) ∧
    ∀ address, placed.templateOccurrence placed.order address =
      original.templateOccurrence original.order (address ∘ names)

/-- The same selected decoder supplies the tensor and the exact marked
graph in its original local numbering, with all renamed sockets. -/
def ReadsOriginalExteriorWithTemplate : ∀ v : PublicExteriorSite graph, Piece[.inl v] → Prop :=
  readsOriginalExteriorUsing ML MR DL DR M C divides twoPower x coupons measured A row exactExteriorRead

/-- A piece that reads the original exterior together with the template reads the original
    exterior. -/
theorem ReadsOriginalExteriorWithTemplate.value {v : PublicExteriorSite graph} {piece : Piece[.inl v]}
    (read : ReadsOriginalExteriorWithTemplate ML MR DL DR M C divides twoPower x coupons measured A row v piece) :
    ReadsOriginalExterior ML MR DL DR M C divides twoPower x coupons measured A row v piece := by
  rcases v with v | v
  · obtain ⟨F,names,arms,hosts,tensor,_⟩ := read
    exact ⟨F,names,arms,hosts,tensor⟩
  · obtain ⟨F,names,arms,hosts,tensor,_⟩ := read
    exact ⟨F,names,arms,hosts,tensor⟩

/-- The retained trace reads matrix units in the original contour order. -/
def ReadsOriginalTrace (f : CheckerboardNativeFace graph (run).seed) (piece : Piece[.inr (.inr f)]) : Prop :=
  let n := checkerboardNativeFaceWidth graph (run).seed f
  let host (j : Fin n) (k : Fin 2) : HostIds :=
    (publicCheckerboardContourSlots graph (run).success (run).seed
      (checkerboardNativeFaceSlot graph (run).seed f j),k)
  ∀ (h : HostIds → Fin q) (pins : Port[.inr (.inr f)] → Colour),
    (∀ a (atFace : (G).dst (.inr a) = .inr (.inr f)),
      pins ⟨⟨(.inr a,true),(0 : Fin 1)⟩,atFace⟩ = .inl (h a)) →
    piece.socketTensor pins =
      ((q : D.presentation.field.K)^2)^n *
        ∏ j : Fin n, if h (host j 1) = h (host (finRotate n j) 0) then 1 else 0

include C in
omit [Nonempty (Fin q)] in
theorem initialMixedTraceCap_exists :
    ∃ cap : ResidueBoundaryGadget D.residuePalette (fun _ : Fin 2 => false),
      (∀ j : Fin 2, D.residuePalette.CurrentNeutral false
        (cap.portCurrent j + if j = 0 then 1 else -1)) ∧
      ∀ u v : Fin q, cap.tensor ![.inl u,.inl v] =
        (q : D.presentation.field.K)^2 * (if u = v then 1 else 0) :=
  exists_nativeFaceCap_of_hadamard D.residuePalette period (Nat.zero_lt_of_lt C.large)
    C.rightDivides C.leftDivides C.torsion C.hadamard true

/-- The fixed paid cap used by every original trace. -/
def initialMixedTraceCap : ResidueBoundaryGadget D.residuePalette (fun _ : Fin 2 => false) :=
  Classical.choose (initialMixedTraceCap_exists DR C)

/-- The actual placed trace retains its full serial template,
with the original host visits in its physical contour order. -/
def ReadsOriginalTraceTemplate (f : CheckerboardNativeFace graph (run).seed)
    (piece : Piece[.inr (.inr f)]) : Prop :=
  ∀ wire : MixedEntranceRail (H := HostIds) (W) → TemplateSocket,
    piece.templateOccurrence piece.order (wire ∘ mixedEntranceSeam (G) (W) (.inl (.inr (.inr f)))) =
      mixedTraceLiteralTemplate (initialMixedTraceCap DR C) (checkerboardNativeFaceWidth graph (run).seed f)
        (wire ∘ Sum.inr ∘ initialNativeTraceHostAt D x f)

/-- The original part of the mixed atlas, with its complete
measured support and the physical current at every directed occurrence. -/
structure InitialMixedOriginalSites where
  old : ∀ v : V, Piece[v]
  drawing : ∀ v : V, PlaneDrawing (toPlanarHomGraph ((old v).gadget.input.graph.val.toGraph
    (Classical.choose (old v).gadget.input.graph.property)))
  inside : ∀ v, (drawing v).support ⊆ (A.vertex (.inl v)).rayAligned.disk
  point : ∀ v (p : Port[v]), (drawing v).point ((old v).ports p) = (outside).point (p.val,!p.val.1.2)
  source_current : ∀ e (i : Fin (before[e]).arity), D.residuePalette.CurrentNeutral ((before[e]).word i)
    ((old ((G).src (.inl e))).socketCurrent ⟨⟨(.inl e,false),i⟩,rfl⟩ - (before[e]).currents i)
  target_current : ∀ e (i : Fin (before[e]).arity), D.residuePalette.CurrentNeutral ((before[e]).word i)
    ((old ((G).dst (.inl e))).socketCurrent ⟨⟨(.inl e,true),i⟩,rfl⟩ + (before[e]).currents i)
  hostSource : ∀ h : HostIds, D.residuePalette.CurrentNeutral false
    ((old ((G).src (.inr h))).socketCurrent ⟨⟨(.inr h,false),(0 : Fin 1)⟩,rfl⟩ - (hostCharge) h)
  hostTarget : ∀ h : HostIds, D.residuePalette.CurrentNeutral false
    ((old ((G).dst (.inr h))).socketCurrent ⟨⟨(.inr h,true),(0 : Fin 1)⟩,rfl⟩ + (hostCharge) h)
  squareValue : ∀ e : Square, ReadsOriginalSquare ML MR DL DR M C divides twoPower x coupons measured A row e
    (old (.inr (.inl e)))
  traceValue : ∀ f, ReadsOriginalTrace ML MR DL DR M C divides twoPower x coupons measured A row f (old (.inr (.inr f)))
  traceTemplate : ∀ f, ReadsOriginalTraceTemplate ML MR DL DR M C divides twoPower x coupons measured A row f
    (old (.inr (.inr f)))
  exteriorValue : ∀ v, ReadsOriginalExterior ML MR DL DR M C divides twoPower x coupons measured A row v (old (.inl v))

/-- An original measured atlas with the literal local numbering of
each selected exterior decoder still accessible. -/
structure InitialMixedOriginalSitesWithExterior where
  atlas : InitialMixedOriginalSites ML MR DL DR M C divides twoPower x coupons measured A row
  exterior : ∀ v, ReadsOriginalExteriorWithTemplate ML MR DL DR M C divides twoPower x coupons measured A row v
      (atlas.old (.inl v))

local notation "Geometry[" v "," p "]" =>
  ∃ drawing : PlaneDrawing (toPlanarHomGraph ((p).gadget.input.graph.val.toGraph
    (Classical.choose (p).gadget.input.graph.property))),
    drawing.support ⊆ (A.vertex (.inl v)).rayAligned.disk ∧
    ∀ a : Port[v], drawing.point ((p).ports a) = (outside).point (a.val,!a.val.1.2)

local notation "ExteriorGeometry[" v "," p "]" =>
  ∃ drawing : PlaneDrawing (toPlanarHomGraph ((p).gadget.input.graph.val.toGraph
    (Classical.choose (p).gadget.input.graph.property))),
    drawing.support ⊆ (A.vertex (.inl v)).rayAligned.disk ∧
    (∀ a : Port[v], drawing.point ((p).ports a) = (outside).point (a.val,!a.val.1.2)) ∧
    drawing.support ∩ frontier (A.vertex (.inl v)).rayAligned.disk =
      Set.range (fun a : Port[v] => (outside).point (a.val,!a.val.1.2))

end SymPlGH.Record
