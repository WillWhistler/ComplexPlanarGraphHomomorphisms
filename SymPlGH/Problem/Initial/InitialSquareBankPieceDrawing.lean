module

public import SymPlGH.Problem.Initial.InitialSquareBankEntrancePieces
public import SymPlGH.Problem.Mixed.MixedEntranceConnectorPlacement

/-!
# The actual local drawings of the expanded square entrance

The new bank sockets and retained old sockets use the exact same
vertices as the measured placement and the emitted template.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Bridge.RotationWheel
open SymPlGH.TwoSorted FieldReaderCycle FramedProductData RightEntranceCarriers NativeOrderedRailPiece
open SymPlGH.TwoSorted.NativeSourceOneRoster SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion
open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn PlanarityLRRealization Set unitInterval
open scoped Classical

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

local notation "graph" => x.val.val.val.val.graph
local notation "roster" => initialMixedSourceRoster ML MR DL DR M C divides
local notation "slot" => initialMixedSourceSlot MR DR M C divides twoPower x

local notation "run" => ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val
local notation "G" => checkerboardNativeRailSkeleton graph (run).success (run).seed
local notation "W" => mixedSignedComparisonWidths (roster) (slot) (slot) (fun _ => rfl)
local notation "Width" => mixedEntranceWidth (H := PublicBlackDart graph × Fin 2) (W)

variable {count : ℕ} (coupons : Fin count → FixedCoupon (initialMixedOriginalSegment ML MR DL DR M C divides) id)

variable (measured : MeasuredPlaneDrawing (initialNativeExchangedRows D x))
  (A : ExactRibbonAtlas measured.drawing.subdivide)

local notation "Exterior" => PublicExteriorSite graph
local notation "Trace" => CheckerboardNativeFace graph (run).seed
local notation "V" => CheckerboardNativeCoupon graph (run).success (run).seed
local notation "S" => PublicNegativeEdge graph (run).success
local notation "E" => (S × Bool)
local notation "Host" => (PublicBlackDart graph × Fin 2)

local notation "J" => fun e : E => (roster).entranceCompletion coupons (.inr ⟨((slot) e,(slot) e),rfl⟩)
local notation "size" => fun e : E =>
  (rfl : ((roster).comparisonState ((slot) e) ((slot) e) rfl).arity = (W) (e,true)+(W) (e,false))

variable (placed : InitialEntranceBankPlacements ML MR DL DR M C divides twoPower x measured A coupons)
  (old : InitialMixedOriginalSites ML MR DL DR M C divides twoPower x coupons measured A placed.row)

local notation "original" => mixedEntrancePieces A placed.row (W) (J) (size) old.old
local notation "oldPort" => MixedEntrancePort (G) (W)
local notation "oldEnds" => mixedEntranceEnds (G) (W)
local notation "oldSide" => mixedEntranceRailShore A placed.row (W) (J) (size)
local notation "Site" => (EntrancePaidSite V E ⊕ (S × Bool))

local notation "oldGraph" => mixedEntranceGraph A placed.row (W) (J) (size) old.old
local notation
    "expanded" => initialSquareBankEntranceGraph ML MR DL DR M C divides twoPower x coupons measured A placed old
local notation "outside" => fineRibbonDrawing A.strip A.strips (Width)
local notation "oldDrawing" => mixedEntrancePieceDrawing A placed.row (W) (J) (size)
  old.old old.drawing placed.comparison placed.comparisonBanks
local notation "squareChart[" s "]" => (A.vertex (.inl (.inr (.inl s)))).rayAligned.chart

/-- The old pieces are transported only by their exact typed port
names. The square pieces and the two added sources use their
original measured placements. -/
def initialSquareBankPieceDrawing : ∀ c : Site, PlaneDrawing ((expanded).localGraph c)
  | .inl (.inl (.inl v)) => (oldDrawing) (.inl (.inl v))
  | .inl (.inl (.inr (.inl s))) => (placed.square s).completedSquareDrawing
  | .inl (.inl (.inr (.inr f))) => (oldDrawing) (.inl (.inr (.inr f)))
  | .inl (.inr c) => (oldDrawing) (.inr c)
  | .inr (s,false) => namedEntranceCouponDrawing
      (DL.paidPacketVacuum (placed.square s).completed.leftLabel).placed.gadget
      (Equiv.refl _) _ (placed.squareBanks s).leftSource
  | .inr (s,true) => namedEntranceCouponDrawing
      (DR.paidPacketVacuum (placed.square s).completed.rightLabel).placed.gadget
      (Equiv.refl _) _ (placed.squareBanks s).rightSource

local notation
    "drawing" => initialSquareBankPieceDrawing ML MR DL DR M C divides twoPower x coupons measured A placed old

/-- The drawing of a square entrance owner has the support of the square drawing. -/
theorem initialSquareBankPieceDrawing_squareSupport (s : S) :
    (drawing (.inl (squareBankEntranceOwner s))).support = (placed.square s).drawing.support :=
  (placed.square s).completedSquareDrawing_support

/-- The drawing of the left bank piece has the support of the left bank source. -/
theorem initialSquareBankPieceDrawing_leftSupport (s : S) :
    (drawing (.inr (s,false))).support = (placed.squareBanks s).leftSource.support :=
  (placed.squareBanks s).leftSource.support_transport _

/-- The drawing of the right bank piece has the support of the right bank source. -/
theorem initialSquareBankPieceDrawing_rightSupport (s : S) :
    (drawing (.inr (s,true))).support = (placed.squareBanks s).rightSource.support :=
  (placed.squareBanks s).rightSource.support_transport _

/-- Every retained socket still marks the same exact point of
its original outside ribbon, even when its owner is completed. -/
theorem initialSquareBankPieceDrawing_oldPort (c : EntrancePaidSite V E) (p : (oldPort) c) :
    (drawing (.inl c)).point ((expanded).ports (.inl c) (squareBankRetainedPort c p)) =
      ((oldDrawing) c).point ((oldGraph).ports c p) := by
  rcases c with (v | comparison)
  · rcases v with (outer | (s | f))
    · rfl
    · change (placed.square s).completedSquareDrawing.point ((placed.square s).completedSquarePiece.ports (.inl p)) =
        (old.drawing (.inr (.inl s))).point ((old.old (.inr (.inl s))).ports p)
      exact ((placed.square s).completedSquarePiece_old p).trans (old.point (.inr (.inl s)) p).symm
    · rfl
  · rfl

local notation "arc[" s "," b "," i "]" =>
  completedVacuumConnector (squareChart[s]) (placed.square s).row.base (placed.square s).gap placed.radius b i

/-- The actual new source and owner ports are the two directed
endpoints of the assigned radial connector. -/
theorem initialSquareBankPieceDrawing_bankPorts (s : S) (b : Bool) (i : Fin 2) :
    (arc[s,b,i]) 0 = (drawing (.inr (s,b))).point ((expanded).ports (.inr (s,b)) i) ∧
    (arc[s,b,i]) 1 = (drawing (.inl (squareBankEntranceOwner s))).point
      ((expanded).ports (.inl (squareBankEntranceOwner s)) (.inr (b,i))) := by
  have owner := PlacedInitialSignedSquare.vacuumConnectors_ownerInputs ML MR DL DR M C
    divides twoPower x s measured A (placed.square s) placed.radius i
  have same := (placed.square s).completedSquarePiece_bank i
  cases b
  · refine ⟨?_, owner.2.trans same.2.symm⟩
    exact ((namedEntranceCouponDrawing_port (DL.paidPacketVacuum (placed.square s).completed.leftLabel).placed.gadget
      (Equiv.refl _) _ (placed.squareBanks s).leftSource i).trans ((placed.squareBanks s).leftAt i)).symm
  · refine ⟨?_, owner.1.trans same.1.symm⟩
    exact ((namedEntranceCouponDrawing_port (DR.paidPacketVacuum (placed.square s).completed.rightLabel).placed.gadget
      (Equiv.refl _) _ (placed.squareBanks s).rightSource i).trans ((placed.squareBanks s).rightAt i)).symm

end SymPlGH.Record
