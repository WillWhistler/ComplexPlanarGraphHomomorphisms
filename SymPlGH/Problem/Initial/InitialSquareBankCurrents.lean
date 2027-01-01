module

public import SymPlGH.Problem.Initial.InitialSquareBankEntrancePieces
public import SymPlGH.Problem.Initial.InitialMixedSourceOneConnector
public import SymPlGH.Problem.Mixed.MixedEntrancePaidLegality

/-!
# Match every shared current in the expanded original entrance

On each retained socket the old and completed current differ by a
neutral quantity on that exact shore. The new source rails cancel
at their actual paired vacuum marks.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Bridge.RotationWheel
open SymPlGH.TwoSorted FieldReaderCycle FramedProductData RightEntranceCarriers NativeOrderedRailPiece
open SymPlGH.TwoSorted.NativeSourceOneRoster SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion
open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn PlanarityLRRealization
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
local notation "res" => D.residuePalette
local notation "Wire" => MixedEntranceRail (H := Host) (W)
local notation "directed" => squareBankEntranceEnds (oldEnds)
local notation "nativeCurrent[" c "," p "]" => (res).vertexCurrent
  ((expanded).input c) ((expanded).ports c p)
local notation "baseCurrent[" c "," p "]" => (res).vertexCurrent
  ((oldGraph).input c) ((oldGraph).ports c p)

private theorem retained_current_difference (c : EntrancePaidSite V E) (p : (oldPort) c) :
    (res).CurrentNeutral ((oldSide) ((oldEnds) ⟨c,p⟩).1)
      (nativeCurrent[.inl c,squareBankRetainedPort c p]-baseCurrent[c,p]) := by
  rcases c with ((v | (s | f)) | dest)
  · change (res).CurrentNeutral _ (baseCurrent[.inl (.inl v),p]-baseCurrent[.inl (.inl v),p])
    rw [sub_self]
    simp [ResiduePalette.CurrentNeutral]
  · obtain ⟨b,i,rfl⟩ := (placed.square s).incomingPorts_cover p
    let p := PlacedInitialSignedSquare.incomingPort (ML := ML) (MR := MR) (DL := DL) (DR := DR)
      (M := M) (C := C) (divides := divides) (twoPower := twoPower) (x := x) (e := s) b i
    have side := mixedEntranceRailShore_signedTarget A placed.row (roster) (slot) (slot) (fun _ => rfl)
      (J) (s,b) (placed.orientation (s,b)) i
    have next := ((placed.square s).originalIncoming_lead b i).2
    let word := (roster).encoding ((slot) (s,b))
    have priorAt (v : V) (matched : (G).dst (.inl (s,b)) = v) :
        (res).CurrentNeutral (word.word i)
          ((old.old v).socketCurrent ⟨⟨(.inl (s,b),true),i⟩,matched⟩ + word.currents i) := by
      subst v
      exact old.target_current (s,b) i
    have prior := priorAt (.inr (.inl s)) (checkerboardNativeSignedRail_dst graph (run).success (run).seed (s,b))
    change (res).CurrentNeutral ((oldSide) (.inl (.inl ⟨((s,b),true),i⟩)))
      ((placed.square s).completedSquarePiece.socketCurrent (.inl p)-(old.old (.inr (.inl s))).socketCurrent p)
    rw [side]
    have cancel (a b c : (res).PortCurrent) : (a+c)+ -(b+c) = a-b := by abel
    exact (congrArg ((res).CurrentNeutral (word.word i)) (cancel _ _ _)).mp
      ((res).currentNeutral_add _ next ((res).currentNeutral_neg _ prior))
  · change (res).CurrentNeutral _ (baseCurrent[.inl (.inr (.inr f)),p]-baseCurrent[.inl (.inr (.inr f)),p])
    rw [sub_self]
    simp [ResiduePalette.CurrentNeutral]
  · change (res).CurrentNeutral _ (baseCurrent[.inr dest,p]-baseCurrent[.inr dest,p])
    rw [sub_self]
    simp [ResiduePalette.CurrentNeutral]

private theorem newBank_currentNeutral (s : S) (b : Bool) (i : Fin 2) :
    let rail : Wire ⊕ (S × Bool × Fin 2) := .inr (s,b,i)
    (res).CurrentNeutral ((expanded).side rail)
      ((expanded).endCurrent (directed) (res) rail false + (expanded).endCurrent (directed) (res) rail true) := by
  intro rail
  let Q := placed.square s
  let completion := Q.completed
  have owner (b : Bool) :
      Q.completedSquarePiece.socketCurrent (.inr (b,i)) =
        completion.owner.placed.gadget.portCurrent (Q.completedSquarePortOrder.symm (.inr (b,i))) :=
    ResidueBoundaryGadget.castMarkedWord_current Q.native_contour completion.owner.placed.gadget _
  cases b
  · let vac := completedEntranceBankPiece DL completion.leftLabel
    change (res).CurrentNeutral false
      (vac.socketCurrent i + Q.completedSquarePiece.socketCurrent (.inr (false,i)))
    rw [owner,Q.completedSquarePortOrder_bank]
    have left : vac.socketCurrent i = (DL.paidPacketVacuum completion.leftLabel).placed.gadget.portCurrent i :=
      ResidueBoundaryGadget.castMarkedWord_current _ _ _
    rw [left]
    exact completion.leftVacuumPort_currentNeutral i
  · let vac := completedEntranceBankPiece DR completion.rightLabel
    change (res).CurrentNeutral true
      (vac.socketCurrent i + Q.completedSquarePiece.socketCurrent (.inr (true,i)))
    rw [owner,Q.completedSquarePortOrder_bank]
    have right : vac.socketCurrent i = (DR.paidPacketVacuum completion.rightLabel).placed.gadget.portCurrent i :=
      ResidueBoundaryGadget.castMarkedWord_current _ _ _
    rw [right]
    exact completion.rightVacuumPort_currentNeutral i

/-- Every actual shared number carries balanced current in the
same expanded graph used by the measured placement. -/
theorem initialSquareBankEntrance_currentNeutral (w : Wire ⊕ (S × Bool × Fin 2)) :
    (res).CurrentNeutral ((expanded).side w)
      ((expanded).endCurrent (directed) (res) w false + (expanded).endCurrent (directed) (res) w true) := by
  rcases w with w | ⟨s,b,i⟩
  · let f (bit : Bool) := (oldEnds).symm (w,bit)
    have shore (bit : Bool) : ((oldEnds) ⟨(f bit).1,(f bit).2⟩).1 = w :=
      congrArg Prod.fst ((oldEnds).apply_symm_apply (w,bit))
    have cmp (bit : Bool) :
        (res).CurrentNeutral ((oldSide) w)
          ((expanded).endCurrent (directed) (res) (.inl w) bit -
            (oldGraph).endCurrent (oldEnds) (res) w bit) := by
      have out := retained_current_difference ML MR DL DR M C divides twoPower x coupons measured A
        placed old (f bit).1 (f bit).2
      rw [shore bit] at out
      unfold NativeSeamGraph.endCurrent
      rw [squareBankEntranceEnds_old]
      exact out
    let previous := initialMixedOriginalSites_connector ML MR DL DR M C divides twoPower x coupons measured A
      placed.row old placed.orientation placed.comparison placed.comparisonBanks placed.wide placed.disjointDiscs
    have oldNeutral : (res).CurrentNeutral ((oldSide) w)
        ((oldGraph).endCurrent (oldEnds) (res) w false + (oldGraph).endCurrent (oldEnds) (res) w true) := by
      rcases w with ((lane | ⟨e,b,i⟩) | h)
      · exact previous.2.1 lane
      · exact mixedEntranceBank_currentNeutral A placed.row (W) (J) (size) old.old e b i
      · exact previous.2.2 h
    have cancel (a b c d : (res).PortCurrent) : a+b+(c-a+(d-b)) = c+d := by abel
    exact (congrArg ((res).CurrentNeutral ((oldSide) w)) (cancel _ _ _ _)).mp
      ((res).currentNeutral_add ((oldSide) w) oldNeutral
        ((res).currentNeutral_add ((oldSide) w) (cmp false) (cmp true)))
  · exact newBank_currentNeutral ML MR DL DR M C divides twoPower x coupons measured A placed old s b i

end SymPlGH.Record
