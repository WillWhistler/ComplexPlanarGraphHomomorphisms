module

public import SymPlGH.Problem.Entrance.EntrancePaidAtlasRoster
public import SymPlGH.Problem.Entrance.EntranceNativeConnectorAssembly
public import SymPlGH.Problem.Entrance.EntranceNativeLayoutLegal
public import SymPlGH.Problem.Entrance.EntranceOriginalVertexPorts
public import SymPlGH.Problem.Native.NativeRailOrderedTemplate
public import SymPlGH.Problem.Ordered.OrderedMeasuredRimPatch
public import SymPlGH.Problem.NativeSeam.NativeSeamRosterContraction

/-!
# Certify the costed entrance query on the measured atlas

The costed layout's rows agree with the cross-cut coupon graphs.
Their original rail geometry certifies the exact public query.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.TwoSorted.NativeRailPiece SymPlGH.TwoSorted.NativeOrderedRailPiece
open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion Set

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {L : NativeUniformCodeModel R false lc embed} {Q : NativeUniformCodeModel R true rc embed}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData Q}
  {V E : Type} [Fintype V] [Fintype E] {G : MultiGraph V E} {drawing : PlaneDrawing G.subdivide}
  (A : ExactRibbonAtlas drawing)
  (row : ∀ e, NumberedRimCapMeasure (A.vertex (Sum.inr e)).rayAligned.chart
    (outgoingRibbonCap A.strip (Sum.inr e)))
  (width : E × Bool → ℕ)
  {nv ne left right : ℕ} (vertex : Fin nv ≃ V) (edge : Fin ne ≃ E)
  (oldNames : EntranceFineLane width ≃ Fin left ⊕ Fin right)
  {Kind Slot : Type} [Fintype Kind] [Fintype Slot]
  {original : Kind → NativeOriginalSegment source} {kind : Slot → Kind}
  (roster : NativeSourceOneRoster DL DR one original kind) {w count : ℕ}
  (slots : Slot ≃ Fin w) (coupons : Fin count → FixedCoupon original kind)
  (label : E → EntranceLabel count kind)
  (sameArity : ∀ e, (roster.entranceState coupons (label e)).arity = width (e,true)+width (e,false))
  (old : ∀ v, NativeOrderedRailPiece R (EntranceSitePort G width (.inl v))
    (entranceRailShore A row width (fun e => roster.entranceCompletion coupons (label e)) sameArity ∘
      entranceSeam G width (.inl v)))
  (oldScale : V → P.field.K) (fallback : CompletedEntranceCoupon P)

local notation "J" => (fun e => roster.entranceCompletion coupons (label e))
local notation "readRows" => roster.paidEntranceTemplateRowsProgram slots coupons fallback
local notation "inputRows" => entrancePaidAtlasInput A row width vertex edge oldNames roster slots coupons
  label sameArity old oldScale

end SymPlGH.TwoSorted.NativeSourceOneRoster
