module

public import SymPlGH.Problem.Mixed.MixedEntranceRailNumbers
public import SymPlGH.Problem.Mixed.MixedEntranceTemplateRead
public import SymPlGH.Problem.Entrance.EntrancePaidAtlasQuery

/-!
# Emit the original mixed entrance as one paid query

The same old piece rows carry the direct host wires and signed fine
wires. Only the signed comparisons are selected for completion, and
only their fired field factors are added to those of the old pieces.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.TwoSorted.NativeRailPiece SymPlGH.TwoSorted.NativeOrderedRailPiece
open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion
open scoped Classical BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {L : NativeUniformCodeModel R false lc embed} {Q : NativeUniformCodeModel R true rc embed}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData Q}
  {V E H : Type} {G : MultiGraph V (E ⊕ H)} {D : PlaneDrawing G.subdivide}
  (A : ExactRibbonAtlas D)
  (row : ∀ e : E, NumberedRimCapMeasure (A.vertex (Sum.inr (Sum.inl e))).rayAligned.chart
    (outgoingRibbonCap A.strip (Sum.inr (Sum.inl e))))
  (width : E × Bool → ℕ)
  {nv ne nh left right : ℕ} (vertex : Fin nv ≃ V) (edge : Fin ne ≃ E) (hosts : H ≃ Fin nh)
  (oldNames : EntranceFineLane width ≃ Fin left ⊕ Fin right)

section Names

variable {state : E → EntranceState source one} (J : ∀ e, EntranceCompletion DL DR (state e))
  (arity : ∀ e, (state e).arity = width (e,true)+width (e,false))
  (old : ∀ v, NativeOrderedRailPiece R (MixedEntrancePort G width (.inl v))
    (mixedEntranceRailShore A row width J arity ∘ mixedEntranceSeam G width (.inl v)))

theorem entry_shore {m n : ℕ} (i : Fin m ⊕ Fin n) : (entranceSocketAddress i).1 = shoreSide i := by
  cases i <;> rfl

/-- The shared roster contains the original vertices and the
three paid pieces of each signed comparison. The host vertices
are already among the shared addresses. -/
def mixedEntranceRosterNames
    (typed : ∀ lane, shoreSide (oldNames lane) = mixedEntranceRailShore A row width J arity (.inl (.inl lane))) :
    NativeSeamRosterNames (mixedEntranceSeam G width) (mixedEntranceRailShore A row width J arity)
      (mixedEntrancePieces A row width J arity old) where
  count := nv+ne*3
  coupon := entrancePaidSiteNumber vertex edge
  shared := ((left+nh)+ne*2,right+ne*2)
  wire := mixedEntranceRailNumber oldNames hosts edge.symm
  wire_shore w := by
    rw [← entry_shore]
    rcases w with (lane | ⟨e,b,i⟩) | h
    · rw [mixedEntranceRailNumber_signed,entry_shore,typed]
    · rw [mixedEntranceRailNumber_bank]
      rfl
    · rw [mixedEntranceRailNumber_host]
      rfl
  logical c := (mixedEntrancePieces A row width J arity old c).order

end Names

variable {Kind Slot : Type} [Fintype Kind] [Fintype Slot]
  {original : Kind → NativeOriginalSegment source} {kind : Slot → Kind}
  (roster : NativeSourceOneRoster DL DR one original kind) {w count : ℕ}
  (slots : Slot ≃ Fin w) (coupons : Fin count → FixedCoupon original kind)
  (label : E → EntranceLabel count kind)
  (arity : ∀ e, (roster.entranceState coupons (label e)).arity = width (e,true)+width (e,false))
  (old : ∀ v, NativeOrderedRailPiece R (MixedEntrancePort G width (.inl v))
    (mixedEntranceRailShore A row width (fun e => roster.entranceCompletion coupons (label e)) arity ∘
      mixedEntranceSeam G width (.inl v)))

local notation "J" => fun e => roster.entranceCompletion coupons (label e)
local notation "names" => mixedEntranceRosterNames A row width vertex edge hosts oldNames J arity old
local notation "address" => entranceSocketAddress ∘ mixedEntranceRailNumber oldNames hosts edge.symm

/-- The costed writer sees the actual old vertex templates and
only the selected signed midpoints, in their original numeric order. -/
def mixedEntrancePaidAtlasInput (oldScale : V → P.field.K) : EntrancePaidRosterInput P :=
  let kept := List.ofFn fun j =>
    let C := old (vertex j)
    (C.templateOccurrence C.order (address ∘ mixedEntranceSeam G width (.inl (vertex j))),oldScale (vertex j))
  let selected := List.ofFn fun j =>
    let e := edge j
    (entranceLabelNumber slots (label e),List.ofFn (mixedEntranceComparisonOldSocket A row width arity address e))
  ((left+nh,right),(kept,selected))

private def pieceScale (oldScale : V → P.field.K) : EntrancePaidSite V E → P.field.K
  | .inl v => oldScale v
  | .inr (.inl e) => ((J) e).owner.scale
  | .inr (.inr (e,false)) => (DL.paidPacketVacuum ((J) e).leftLabel).scale
  | .inr (.inr (e,true)) => (DR.paidPacketVacuum ((J) e).rightLabel).scale

variable (oldScale : V → P.field.K) (fallback : CompletedEntranceCoupon P)

local notation "input" => mixedEntrancePaidAtlasInput A row width vertex edge hosts oldNames roster slots coupons label arity old oldScale
local notation "write" => roster.paidEntranceTemplateRowsProgram slots coupons fallback
local notation "Pay" => pieceScale roster coupons label oldScale

variable [Fintype V] [Fintype E] [Fintype H]

end SymPlGH.TwoSorted.NativeSourceOneRoster
