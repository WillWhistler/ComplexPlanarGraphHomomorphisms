module

public import SymPlGH.Problem.Entrance.EntrancePaidTemplateGeometry
public import SymPlGH.Problem.Entrance.EntrancePaidSiteNumbering
public import SymPlGH.Problem.Entrance.EntrancePaidRosterQuery

/-!
# Read the costed roster on the actual original atlas

The retained coupons and selected edge positions determine all names.
The writer uses one shared address for the two ends of each original
half-lane and each new bank rail, with no arbitrary template labels.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.TwoSorted.NativeRailPiece SymPlGH.TwoSorted.NativeOrderedRailPiece
open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {L : NativeUniformCodeModel R false lc embed} {Q : NativeUniformCodeModel R true rc embed}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData Q}
  {V E : Type} {G : MultiGraph V E} {drawing : PlaneDrawing G.subdivide}
  (A : ExactRibbonAtlas drawing)
  (row : ∀ e, NumberedRimCapMeasure (A.vertex (Sum.inr e)).rayAligned.chart
    (outgoingRibbonCap A.strip (Sum.inr e)))
  (width : E × Bool → ℕ)
  {nv ne left right : ℕ} (vertex : Fin nv ≃ V) (edge : Fin ne ≃ E)
  (oldNames : EntranceFineLane width ≃ Fin left ⊕ Fin right)

section Names

variable {state : E → EntranceState source one} (J : ∀ e, EntranceCompletion DL DR (state e))
  (arity : ∀ e, (state e).arity = width (e,true)+width (e,false))
  (old : ∀ v, NativeOrderedRailPiece R (EntranceSitePort G width (.inl v))
    (entranceRailShore A row width J arity ∘ entranceSeam G width (.inl v)))

end Names

private theorem mapIdx_ofFn {X Y : Type} {n : ℕ} (f : Fin n → X) (g : ℕ → X → Y) :
    (List.ofFn f).mapIdx g = List.ofFn fun i : Fin n => g i.val (f i) := by
  apply List.ext_getElem
  · simp only [List.length_mapIdx,List.length_ofFn]
  · intro i before after
    simp only [List.getElem_mapIdx,List.getElem_ofFn]

variable {Kind Slot : Type} [Fintype Kind] [Fintype Slot]
  {original : Kind → NativeOriginalSegment source} {kind : Slot → Kind}
  (roster : NativeSourceOneRoster DL DR one original kind) {w count : ℕ}
  (slots : Slot ≃ Fin w) (coupons : Fin count → FixedCoupon original kind)
  (label : E → EntranceLabel count kind)
  (sameArity : ∀ e, (roster.entranceState coupons (label e)).arity = width (e,true)+width (e,false))
  (old : ∀ v, NativeOrderedRailPiece R (EntranceSitePort G width (.inl v))
    (entranceRailShore A row width (fun e => roster.entranceCompletion coupons (label e)) sameArity ∘
      entranceSeam G width (.inl v)))

/-- The original printed input data at these exact paid sites. -/
def entrancePaidAtlasInput (oldScale : V → P.field.K) :
    EntrancePaidRosterInput P :=
  let wire := entranceSocketAddress ∘ entranceSharedRailNumber oldNames edge.symm
  let kept := List.ofFn fun i =>
    let C := old (vertex i)
    (C.templateOccurrence C.order (wire ∘ entranceSeam G width (.inl (vertex i))),oldScale (vertex i))
  let selected := List.ofFn fun i =>
    (entranceLabelNumber slots (label (edge i)), List.ofFn
        (entranceComparisonOldSocket A row width wire (edge i) (sameArity (edge i))))
  ((left,right),(kept,selected))

end SymPlGH.TwoSorted.NativeSourceOneRoster
