module

public import SymPlGH.Problem.Initial.InitialSquareBankPieceDrawing
public import SymPlGH.Problem.Mixed.MixedEntranceHostInterior

/-!
# Separate the expanded entrance pieces and connectors on one atlas

The two new banks and their leads lie within the widened disc of
their actual owner and outside the retained fine ribbon support.
Every old connector remains on its original measured path.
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

local notation
    "drawing" => initialSquareBankPieceDrawing ML MR DL DR M C divides twoPower x coupons measured A placed old

local notation "OldSite" => EntrancePaidSite V E
local notation "AtlasSite" => (V ⊕ (E ⊕ Host))
local notation "Wire" => MixedEntranceRail (H := Host) (W)

private def oldPlate {X Y Z : Type} : EntrancePaidSite X Y → X ⊕ (Y ⊕ Z)
  | .inl v => .inl v
  | .inr (.inl e) => .inr (.inl e)
  | .inr (.inr (e,_)) => .inr (.inl e)

private def squarePart {X Y Z F : Type} (s : Y) : Option Bool →
    EntrancePaidSite (X ⊕ (Y ⊕ Z)) F ⊕ (Y × Bool)
  | none => .inl (squareBankEntranceOwner s)
  | some b => .inr (s,b)

local notation "disc[" c "]" => (A.vertex c).rayAligned.disk
local notation "enlarged[" c "]" =>
  homeomorphicClosedDiskAtRadius (fun v => (A.vertex v).rayAligned.chart) (fun _ => placed.radius) c
local notation "squarePlate[" s "]" => (.inl (.inr (.inl s)) : AtlasSite)
local notation "midPlate[" s "]" => (Sum.inr s : AtlasSite)
local notation "oldConnector" => mixedEntranceConnector A placed.row (W) placed.radius
local notation "arc[" s "," b "," i "]" =>
  completedVacuumConnector (squareChart[s]) (placed.square s).row.base (placed.square s).gap placed.radius b i

private def initialSquareOldPlacement : (oldGraph).ConnectorPlacement (oldEnds) :=
  mixedEntranceConnectorPlacement A placed.row (W) (J) (size) old.old old.drawing
    placed.comparison placed.comparisonBanks placed.wide placed.disjointDiscs old.inside old.point

local notation
    "oldPlacement" => initialSquareOldPlacement ML MR DL DR M C divides twoPower x coupons measured A placed old

private theorem originalDisc_subset (v : AtlasSite) : disc[v] ⊆ enlarged[v] :=
  image_mono (Metric.closedBall_subset_closedBall placed.wide.le)

omit [Nonempty (Fin q)] in
private theorem outside_square_cases (c : Site) :
    (∃ d : OldSite, c = .inl d ∧ ∀ s : S, d ≠ squareBankEntranceOwner s) ∨
      ∃ s : S, ∃ b : Option Bool, c = squarePart s b := by
  rcases c with (((v | (s | f)) | e) | ⟨s,b⟩)
  · exact Or.inl ⟨_,rfl,fun _ different => Sum.inl_ne_inr (Sum.inl.inj different)⟩
  · exact Or.inr ⟨s,none,rfl⟩
  · exact Or.inl ⟨_,rfl,fun _ different => Sum.inr_ne_inl (Sum.inr.inj (Sum.inl.inj different))⟩
  · exact Or.inl ⟨_,rfl,fun _ different => Sum.inr_ne_inl different⟩
  · exact Or.inr ⟨s,some b,rfl⟩

omit [Nonempty (Fin q)] in
private theorem oldPlate_offSquare (d : OldSite) (s : S) (off : d ≠ squareBankEntranceOwner s) :
    oldPlate d ≠ squarePlate[s] := by
  intro same
  rcases d with (v | (e | ⟨e,b⟩))
  · exact off (congrArg Sum.inl (Sum.inl.inj same))
  · exact Sum.inr_ne_inl same
  · exact Sum.inr_ne_inl same

private theorem kept_support (d : OldSite) (off : ∀ s : S, d ≠ squareBankEntranceOwner s) :
    (drawing (.inl d)).support = ((oldDrawing) d).support := by
  rcases d with ((v | (s | f)) | e)
  · rfl
  · exact (off s rfl).elim
  · rfl
  · rfl

private theorem oldSupport_enlarged (d : OldSite) :
    ((oldDrawing) d).support ⊆ enlarged[oldPlate d] := by
  rcases d with (v | (e | ⟨e,b⟩))
  · exact (old.inside v).trans (originalDisc_subset ML MR DL DR M C divides twoPower x coupons measured A placed _)
  · rw [show ((oldDrawing) (.inr (.inl e))).support = (placed.comparison e).drawing.support from
      (placed.comparison e).drawing.support_transport _]
    exact subset_union_right.trans (placed.comparisonBanks e).sourceBounds
  · cases b
    · rw [show ((oldDrawing) (.inr (.inr (e,false)))).support = (placed.comparisonBanks e).leftSource.support from
        (placed.comparisonBanks e).leftSource.support_transport _]
      exact (subset_union_right.trans subset_union_left).trans (placed.comparisonBanks e).sourceBounds
    · rw [show ((oldDrawing) (.inr (.inr (e,true)))).support = (placed.comparisonBanks e).rightSource.support from
        (placed.comparisonBanks e).rightSource.support_transport _]
      exact (subset_union_left.trans subset_union_left).trans (placed.comparisonBanks e).sourceBounds

private theorem squareSupport_enlarged (s : S) (b : Option Bool) :
    (drawing (squarePart s b)).support ⊆ enlarged[squarePlate[s]] := by
  rcases b with (_ | b)
  · change (placed.square s).completedSquareDrawing.support ⊆ _
    rw [(placed.square s).completedSquareDrawing_support]
    exact subset_union_right.trans (placed.squareBanks s).sourceBounds
  · cases b
    · rw [show squarePart s (some false) = Sum.inr (s,false) from rfl,
        initialSquareBankPieceDrawing_leftSupport]
      exact (subset_union_right.trans subset_union_left).trans (placed.squareBanks s).sourceBounds
    · rw [show squarePart s (some true) = Sum.inr (s,true) from rfl,
        initialSquareBankPieceDrawing_rightSupport]
      exact (subset_union_left.trans subset_union_left).trans (placed.squareBanks s).sourceBounds

private theorem squareSupport_disjoint (s : S) {b c : Option Bool} (different : b ≠ c) :
    Disjoint (drawing (squarePart s b)).support (drawing (squarePart s c)).support := by
  have square := initialSquareBankPieceDrawing_squareSupport ML MR DL DR M C divides twoPower x coupons measured A placed old s
  have left := initialSquareBankPieceDrawing_leftSupport ML MR DL DR M C divides twoPower x coupons measured A placed old s
  have right := initialSquareBankPieceDrawing_rightSupport ML MR DL DR M C divides twoPower x coupons measured A placed old s
  rcases b with (_ | b) <;> rcases c with (_ | c)
  · exact (different rfl).elim
  · cases c
    · exact (left.symm ▸ square.symm ▸ (placed.squareBanks s).leftApart).symm
    · exact (right.symm ▸ square.symm ▸ (placed.squareBanks s).rightApart).symm
  · cases b
    · exact left.symm ▸ square.symm ▸ (placed.squareBanks s).leftApart
    · exact right.symm ▸ square.symm ▸ (placed.squareBanks s).rightApart
  · cases b <;> cases c
    · exact (different rfl).elim
    · exact left.symm ▸ right.symm ▸ (placed.squareBanks s).disjointSources
    · exact left.symm ▸ right.symm ▸ (placed.squareBanks s).disjointSources.symm
    · exact (different rfl).elim

theorem expandedPieces_disjoint :
    Pairwise fun c d : Site => Disjoint (drawing c).support (drawing d).support := by
  intro c d distinct
  rcases outside_square_cases (x := x) c with ⟨v,rfl,offV⟩ | ⟨s,b,rfl⟩ <;>
    rcases outside_square_cases (x := x) d with ⟨w,rfl,offW⟩ | ⟨t,f,rfl⟩
  · rw [kept_support ML MR DL DR M C divides twoPower x coupons measured A placed old v offV,
        kept_support ML MR DL DR M C divides twoPower x coupons measured A placed old w offW]
    exact (oldPlacement).separated _ _ (fun same => distinct (congrArg Sum.inl same))
  · rw [kept_support ML MR DL DR M C divides twoPower x coupons measured A placed old v offV]
    exact (placed.disjointDiscs (oldPlate_offSquare (x := x) v t (offV t))).mono
      (oldSupport_enlarged ML MR DL DR M C divides twoPower x coupons measured A placed old v)
      (squareSupport_enlarged ML MR DL DR M C divides twoPower x coupons measured A placed old t f)
  · rw [kept_support ML MR DL DR M C divides twoPower x coupons measured A placed old w offW]
    exact ((placed.disjointDiscs (oldPlate_offSquare (x := x) w s (offW s))).mono
      (oldSupport_enlarged ML MR DL DR M C divides twoPower x coupons measured A placed old w)
      (squareSupport_enlarged ML MR DL DR M C divides twoPower x coupons measured A placed old s b)).symm
  · by_cases same : s = t
    · subst t
      exact squareSupport_disjoint ML MR DL DR M C divides twoPower x coupons measured A placed old s
        (fun h => distinct (congrArg (squarePart s) h))
    · exact (placed.disjointDiscs (show squarePlate[s] ≠ squarePlate[t] by
        intro h; exact same (Sum.inl.inj (Sum.inr.inj (Sum.inl.inj h))))).mono
        (squareSupport_enlarged ML MR DL DR M C divides twoPower x coupons measured A placed old s b)
        (squareSupport_enlarged ML MR DL DR M C divides twoPower x coupons measured A placed old t f)

/-- The old rail or the new square-to-bank rail has the same
actual source, target and unbroken path from the corresponding chart. -/
def initialSquareBankConnector : Wire ⊕ (S × Bool × Fin 2) → C(unitInterval,Plane)
  | .inl w => (oldConnector) w
  | .inr (s,b,i) => arc[s,b,i]

local notation "curves" => initialSquareBankConnector ML MR DL DR M C divides twoPower x coupons measured A placed
local notation "ends" => squareBankEntranceEnds (oldEnds)

private theorem base_connector_interior (w : Wire) (t : unitInterval) (active : Inside t) :
    (∃ lane : EntranceFineLane (Width), ∃ u : unitInterval, Inside u ∧
      (oldConnector) w t = (outside).curve lane u) ∨
    ∃ e : E ⊕ Host, (oldConnector) w t ∈ enlarged[midPlate[e]] := by
  rcases w with ((⟨⟨e,b⟩,i⟩ | ⟨e,b,i⟩) | h)
  · exact Or.inl ⟨⟨(.inl e,b),i⟩,t,active,rfl⟩
  · exact Or.inr ⟨.inl e,(placed.comparisonBanks e).connectorBounds b i t⟩
  · rcases mixedHostRibbonPath_interior_cases A (W) h t active with hit | ⟨b,u,proper,read⟩
    · exact Or.inr ⟨.inr h,originalDisc_subset ML MR DL DR M C divides twoPower x coupons measured A placed _ hit⟩
    · exact Or.inl ⟨mixedHostLane (W) h b,u,proper,read⟩

private theorem strip_in_support (lane : EntranceFineLane (Width)) (t : unitInterval) :
    (outside).curve lane t ∈ (outside).support :=
  Or.inr (mem_iUnion.mpr ⟨lane,t,rfl⟩)

private theorem oldCurve_avoids (w : Wire) (t : unitInterval) (active : Inside t)
    (s : S) (body : Set Plane) (bound : body ⊆ enlarged[squarePlate[s]])
    (free : ∀ lane u, Inside u → (outside).curve lane u ∉ body) : (oldConnector) w t ∉ body := by
  intro hit
  rcases base_connector_interior ML MR DL DR M C divides twoPower x coupons measured A placed w t active with
    ⟨lane,u,proper,eq⟩ | ⟨m,inDisc⟩
  · exact free lane u proper (eq ▸ hit)
  · exact disjoint_left.mp (placed.disjointDiscs (show midPlate[m] ≠ squarePlate[s] from Sum.inr_ne_inl)) inDisc
      (bound hit)

private theorem oldCurve_offSquarePart (w : Wire) (t : unitInterval) (active : Inside t)
    (s : S) (b : Option Bool) : (oldConnector) w t ∉ (drawing (squarePart s b)).support := by
  apply oldCurve_avoids ML MR DL DR M C divides twoPower x coupons measured A placed w t active s _
    (squareSupport_enlarged ML MR DL DR M C divides twoPower x coupons measured A placed old s b)
  intro lane u proper hit
  rcases b with (_ | side)
  · have atOwner := initialSquareBankPieceDrawing_squareSupport ML MR DL DR M C divides twoPower x coupons measured A placed old s
    exact fineRibbonDrawing_off_disks A.strip A.strips (Width) lane u proper (squarePlate[s])
      ((placed.square s).supportInside (atOwner ▸ hit))
  · have onStrip := strip_in_support ML MR DL DR M C divides twoPower x measured A lane u
    have clear := (placed.squareBanks s).sourcesOutside
    cases side
    · have atLeft := initialSquareBankPieceDrawing_leftSupport ML MR DL DR M C divides twoPower x coupons measured A placed old s
      exact disjoint_left.mp clear (Or.inr (atLeft ▸ hit)) onStrip
    · have atRight := initialSquareBankPieceDrawing_rightSupport ML MR DL DR M C divides twoPower x coupons measured A placed old s
      exact disjoint_left.mp clear (Or.inl (atRight ▸ hit)) onStrip

theorem oldCurve_offPlaced (w : Wire) (t : unitInterval) (active : Inside t) (c : Site) :
    (oldConnector) w t ∉ (drawing c).support := by
  rcases outside_square_cases (x := x) c with ⟨v,rfl,off⟩ | ⟨s,b,rfl⟩
  · rw [kept_support ML MR DL DR M C divides twoPower x coupons measured A placed old v off]
    exact (oldPlacement).avoid_pieces w t active v
  · exact oldCurve_offSquarePart ML MR DL DR M C divides twoPower x coupons measured A placed old w t active s b

theorem squareCurve_offPlaced (s : S) (b : Bool) (i : Fin 2) (t : unitInterval)
    (active : Inside t) (c : Site) : (arc[s,b,i]) t ∉ (drawing c).support := by
  intro hit
  have inDisc := (placed.squareBanks s).connectorBounds b i t
  rcases outside_square_cases (x := x) c with ⟨v,rfl,off⟩ | ⟨u,bank,rfl⟩
  · have kept := kept_support ML MR DL DR M C divides twoPower x coupons measured A placed old v off
    exact disjoint_left.mp (placed.disjointDiscs (oldPlate_offSquare (x := x) v s (off s)).symm) inDisc
      (oldSupport_enlarged ML MR DL DR M C divides twoPower x coupons measured A placed old v (kept ▸ hit))
  · by_cases same : s = u
    · subst u
      rcases bank with (_ | side)
      · have atOwner := initialSquareBankPieceDrawing_squareSupport ML MR DL DR M C divides twoPower x coupons measured A placed old s
        exact (placed.squareBanks s).avoidsOwner b i t active (atOwner ▸ hit)
      · cases side
        · have atLeft := initialSquareBankPieceDrawing_leftSupport ML MR DL DR M C divides twoPower x coupons measured A placed old s
          exact (placed.squareBanks s).avoidsSources b i t active (Or.inr (atLeft ▸ hit))
        · have atRight := initialSquareBankPieceDrawing_rightSupport ML MR DL DR M C divides twoPower x coupons measured A placed old s
          exact (placed.squareBanks s).avoidsSources b i t active (Or.inl (atRight ▸ hit))
    · have no : squarePlate[s] ≠ squarePlate[u] := fun samePlate =>
        same (Sum.inl.inj (Sum.inr.inj (Sum.inl.inj samePlate)))
      exact disjoint_left.mp (placed.disjointDiscs no) inDisc
        (squareSupport_enlarged ML MR DL DR M C divides twoPower x coupons measured A placed old u bank hit)

private theorem oldAndSquareCurve_disjoint (w : Wire) (t : unitInterval) (active : Inside t)
    (s : S) (b : Bool) (i : Fin 2) (u : unitInterval) : (oldConnector) w t ≠ (arc[s,b,i]) u := by
  apply oldCurve_avoids ML MR DL DR M C divides twoPower x coupons measured A placed w t active s
    ({(arc[s,b,i]) u} : Set Plane) (singleton_subset_iff.mpr ((placed.squareBanks s).connectorBounds b i u)) ?_
  intro lane time _ hit
  have eq := Set.mem_singleton_iff.mp hit
  exact (placed.squareBanks s).avoidsStrips b i u
    (eq ▸ strip_in_support ML MR DL DR M C divides twoPower x measured A lane time)

include old in
theorem expandedConnector_separate
    (a b : Wire ⊕ (S × Bool × Fin 2)) (u v : unitInterval) (liveU : Inside u) (liveV : Inside v)
    (agree : curves a u = curves b v) : a = b ∧ u = v := by
  rcases a with (oldA | ⟨s,sideA,i⟩) <;> rcases b with (oldB | ⟨t,d,j⟩)
  · obtain ⟨names,read⟩ := (oldPlacement).separate_connectors oldA oldB u v liveU liveV agree
    exact ⟨congrArg Sum.inl names,read⟩
  · exact (oldAndSquareCurve_disjoint ML MR DL DR M C divides twoPower x coupons measured A placed oldA u liveU t d j v
      agree).elim
  · exact (oldAndSquareCurve_disjoint ML MR DL DR M C divides twoPower x coupons measured A placed oldB v liveV s sideA
      i u agree.symm).elim
  · by_cases same : s = t
    · subst t
      obtain ⟨name,time⟩ := completedVacuumConnector_injective (squareChart[s]) (placed.square s).row.base
        (placed.square s).gap placed.radius placed.wide agree
      exact ⟨congrArg (fun p : Bool × Fin 2 => Sum.inr (s,p)) name,time⟩
    · have no : squarePlate[s] ≠ squarePlate[t] := fun samePlate =>
        same (Sum.inl.inj (Sum.inr.inj (Sum.inl.inj samePlate)))
      exact (disjoint_left.mp (placed.disjointDiscs no) ((placed.squareBanks s).connectorBounds sideA i u)
        (agree.symm ▸ (placed.squareBanks t).connectorBounds d j v)).elim

theorem expandedConnector_end (w : Wire ⊕ (S × Bool × Fin 2)) (bit : Bool) :
    let p := (ends).symm (w,bit)
    curves w (if bit then 1 else 0) = (drawing p.1).point ((expanded).ports p.1 p.2) := by
  intro p
  cases w with
  | inl w =>
    let q := (oldEnds).symm (w,bit)
    have atPort : p = ⟨.inl q.1,squareBankRetainedPort q.1 q.2⟩ := squareBankEntranceEnds_old (oldEnds) w bit
    rw [atPort]
    exact ((oldPlacement).endsAt w bit).trans
      (initialSquareBankPieceDrawing_oldPort ML MR DL DR M C divides twoPower x coupons measured A placed old q.1
          q.2).symm
  | inr w =>
    obtain ⟨s,b,i⟩ := w
    have f := initialSquareBankPieceDrawing_bankPorts ML MR DL DR M C divides twoPower x coupons measured A placed old s b i
    cases bit
    · exact f.1
    · exact f.2

/-- The complete expanded query graph uses the same single
measured atlas with its four original-square leads per owner. -/
def initialSquareBankConnectorPlacement : (expanded).ConnectorPlacement (ends) where
  region c := (drawing c).support
  separated := expandedPieces_disjoint ML MR DL DR M C divides twoPower x coupons measured A placed old
  piece := drawing
  points _ v := Or.inl ⟨v,rfl⟩
  interiors _ e t _ := Or.inr (mem_iUnion.mpr ⟨e,t,rfl⟩)
  connector := curves
  endsAt := expandedConnector_end ML MR DL DR M C divides twoPower x coupons measured A placed old
  separate_connectors := expandedConnector_separate ML MR DL DR M C divides twoPower x coupons measured A placed old
  avoid_pieces
    | .inl w,t,active => oldCurve_offPlaced ML MR DL DR M C divides twoPower x coupons measured A placed old w t active
    | .inr (s, b, i), t,
        active => squareCurve_offPlaced ML MR DL DR M C divides twoPower x coupons measured A placed old s b i t active


local notation "traceSite[" f "]" => (.inl (.inl (.inr (.inr f))) : Site)
local notation "tracePlate[" f "]" => (.inl (.inr (.inr f)) : AtlasSite)
local notation "installed" => initialSquareBankConnectorPlacement ML MR DL DR M C divides twoPower x
  coupons measured A placed old

end SymPlGH.Record
