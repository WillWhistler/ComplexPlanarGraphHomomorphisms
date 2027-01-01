module

public import SymPlGH.Problem.Mixed.MixedEntranceConnectorPlacement
public import SymPlGH.Problem.Mixed.MixedEntrancePaidAtlas

/-!
# The measured mixed placement certifies the emitted query

The shared rail names and each local marked graph are the ones read
by the costed mixed layout. The two vacuum banks balance at their
actual ports. The original seams use the currents of the retained
coupons at the two literal ordered endpoints.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion Set unitInterval
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I₀ U : Type} [Fintype I₀] [DecidableEq I₀] [Nonempty I₀] {lc rc : I₀ ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {L : NativeUniformCodeModel R false lc embed} {Q : NativeUniformCodeModel R true rc embed}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData Q}
  {V E H : Type} {G : MultiGraph V (E ⊕ H)} {D : PlaneDrawing G.subdivide}
  (A : ExactRibbonAtlas D)
  (row : ∀ e : E, NumberedRimCapMeasure (A.vertex (Sum.inr (Sum.inl e))).rayAligned.chart
    (outgoingRibbonCap A.strip (Sum.inr (Sum.inl e))))
  (width : E × Bool → ℕ)
  {state : E → EntranceState source one} (J : ∀ e, EntranceCompletion DL DR (state e))
  (arity : ∀ e, (state e).arity = width (e,true)+width (e,false))
  (old : ∀ v, NativeOrderedRailPiece R (MixedEntrancePort G width (.inl v))
    (mixedEntranceRailShore A row width J arity ∘ mixedEntranceSeam G width (.inl v)))

local notation "N" => mixedEntranceGraph A row width J arity old

local notation "ends" => mixedEntranceEnds G width
local notation "SideNumber[" e "]" => mixedEntranceComparisonPortNumber A row width arity e

/-- The actual signed comparison cancels each entry of its paid
vacuum banks in the same mixed graph that is printed. -/
theorem mixedEntranceBank_currentNeutral (e : E) (b : Bool) (i : Fin 2) :
    let wire : MixedEntranceRail (H := H) width := .inl (.inr (e,b,i))
    R.CurrentNeutral ((N).side wire) ((N).endCurrent (ends) R wire false + (N).endCurrent (ends) R wire true) := by
  intro wire
  let comparison := mixedEntranceComparisonPiece A row width J arity e
  cases b
  · let source := completedEntranceBankPiece DL (J e).leftLabel
    change R.CurrentNeutral false (R.vertexCurrent source.gadget.input (source.ports i) +
      R.vertexCurrent comparison.gadget.input (comparison.ports (.inl (false,i))))
    rw [show R.vertexCurrent source.gadget.input (source.ports i) =
      (DL.paidPacketVacuum (J e).leftLabel).placed.gadget.portCurrent i from
      ResidueBoundaryGadget.castMarkedWord_current _ _ _,
      show R.vertexCurrent comparison.gadget.input (comparison.ports (.inl (false,i))) =
        (J e).owner.placed.gadget.portCurrent (SideNumber[e] (.inl (false,i))) from
        ResidueBoundaryGadget.castMarkedWord_current _ _ _]
    exact (J e).leftVacuumPort_currentNeutral i
  · let source := completedEntranceBankPiece DR (J e).rightLabel
    change R.CurrentNeutral true (R.vertexCurrent source.gadget.input (source.ports i) +
      R.vertexCurrent comparison.gadget.input (comparison.ports (.inl (true,i))))
    rw [show R.vertexCurrent source.gadget.input (source.ports i) =
      (DR.paidPacketVacuum (J e).rightLabel).placed.gadget.portCurrent i from
      ResidueBoundaryGadget.castMarkedWord_current _ _ _,
      show R.vertexCurrent comparison.gadget.input (comparison.ports (.inl (true,i))) =
        (J e).owner.placed.gadget.portCurrent (SideNumber[e] (.inl (true,i))) from
        ResidueBoundaryGadget.castMarkedWord_current _ _ _]
    exact (J e).rightVacuumPort_currentNeutral i

local notation "balanced" wire => R.CurrentNeutral ((N).side wire)
  ((N).endCurrent (ends) R wire false + (N).endCurrent (ends) R wire true)

variable [Fintype V] [Fintype E] [Fintype H]

section Printed

variable {Kind Slot : Type} [Fintype Kind] [Fintype Slot]
  {original : Kind → NativeOriginalSegment source} {kind : Slot → Kind}
  (roster : NativeSourceOneRoster DL DR one original kind) {w count : ℕ}
  (slots : Slot ≃ Fin w) (coupons : Fin count → FixedCoupon original kind)
  (label : E → EntranceLabel count kind)
  (shape : ∀ e, (roster.entranceState coupons (label e)).arity = width (e,true)+width (e,false))
  (pieces : ∀ v, NativeOrderedRailPiece R (MixedEntrancePort G width (.inl v))
    (mixedEntranceRailShore A row width (fun e => roster.entranceCompletion coupons (label e)) shape ∘
      mixedEntranceSeam G width (.inl v)))
  {nv ne nh left right : ℕ} (vertex : Fin nv ≃ V) (edge : Fin ne ≃ E) (hosts : H ≃ Fin nh)
  (oldNames : EntranceFineLane width ≃ Fin left ⊕ Fin right)
  (oldScale : V → P.field.K) (fallback : CompletedEntranceCoupon P)

local notation "complete" => fun e => roster.entranceCompletion coupons (label e)
local notation "graph" => mixedEntranceGraph A row width (complete) shape pieces
local notation "pays" => roster.paidEntranceTemplateRowsProgram slots coupons fallback
local notation "input" => mixedEntrancePaidAtlasInput A row width vertex edge hosts oldNames roster slots coupons label shape pieces oldScale
local notation "neutral" wire => R.CurrentNeutral ((graph).side wire)
  ((graph).endCurrent (ends) R wire false + (graph).endCurrent (ends) R wire true)

end Printed
end SymPlGH.TwoSorted.NativeSourceOneRoster
