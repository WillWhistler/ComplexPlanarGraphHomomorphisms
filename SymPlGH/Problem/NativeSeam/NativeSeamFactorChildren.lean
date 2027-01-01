module

public import SymPlGH.Problem.NativeMeasured.NativeMeasuredFactor

/-!
# Read the paid factors in the actual child rooms of a serial patch
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.NativeSeamPlacement

open PlanarHom MultiGraph Set unitInterval
open SymPlGH.TwoSorted.NativeRailPiece SymPlGH.TwoSorted.NativeOrderedRailPiece SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical

variable {q a b c n : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {Site Wire : Type} {Port : Site → Type}
  {A : NativeSeamPlacement R Port Wire} {site : Site}

abbrev selection (site : Site) : Finset Site := {site}

namespace RegionReplacement

variable {selected : Set Site} {clip : Option (A.ExteriorClip selected)}
  (patch : RegionReplacement A selected (RectangularSeriesPort a b c) (Fin b) clip)

/-- In a series patch every new internal wire runs between the
two different factors. The other wires retain an old outside end. -/
theorem seriesChild_noLoop (old : Fin (a+c) ≃ A.CutSocket selected)
    (ends : patch.ends = rectangularSeriesEnds old) (s : Bool) (p : RectangularSeriesPort a b c s) :
    patch.placement.seam (.inr s) p ∉ patch.placement.internalWires
        (selection (Sum.inr s : {keep : Site // keep ∉ selected} ⊕ Bool) : Set _) := by
  intro both
  let w := patch.placement.seam (.inr s) p
  have inside : w ∈ patch.placement.internalWires (range Sum.inr) := by
    intro bit
    exact ⟨s,(Finset.mem_singleton.mp (both bit)).symm⟩
  rw [patch.placement_internalWires] at inside
  obtain ⟨e,wire⟩ := inside
  have atFirst : patch.ends.symm (.inr (e,false)) = ⟨false,Fin.natAdd a e⟩ := by
    apply patch.ends.symm_apply_eq.mpr
    rw [ends,rectangularSeriesEnds_firstInner]
  have atSecond : patch.ends.symm (.inr (e,true)) = ⟨true,Fin.natAdd c e⟩ := by
    apply patch.ends.symm_apply_eq.mpr
    rw [ends,rectangularSeriesEnds_secondInner]
  have here (bit : Bool) : (patch.placement.ends.symm (.inr e,bit)).1 = .inr s := by
    rw [wire]
    exact Finset.mem_singleton.mp (both bit)
  have first := here false
  have second := here true
  rw [patch.placement_insertedEnd,atFirst] at first
  rw [patch.placement_insertedEnd,atSecond] at second
  exact Bool.false_ne_true ((Sum.inr.inj first).trans (Sum.inr.inj second).symm)

end RegionReplacement
/-- A tile reads a named factor with the same input, socket numbers and order. -/
theorem namedFactorRead {Socket : Type} {word : Fin n → Bool} {side other : Socket → Bool}
    (tile : NativeOrderedRailPiece R Socket side) (G : ResidueBoundaryGadget R word)
    (order : Fin n ≃ Socket) (types : word = other ∘ order) (sameSide : side = other)
    (literal : HEq tile (nameSockets G order types)) :
    ∃ size : n = tile.width, tile.gadget.input = G.input ∧
      (∀ i, localSocketNumber (tile.gadget.ports (Fin.cast size i)) = localSocketNumber (G.ports i)) ∧
      ∀ i, tile.order (Fin.cast size i) = order i := by
  subst side
  have same := eq_of_heq literal
  subst tile
  exact ⟨rfl,nameSockets_input G order types,fun i => G.castMarkedWord_portNumber types i,fun _ => rfl⟩

/-- Read one of the measured children on the literal common seam,
including a child mounted on a clipped, multi-tile region. -/
theorem exists_measuredSeriesChild
    {selected : Set Site} {clip : Option (A.ExteriorClip selected)}
    (patch : RegionReplacement A selected (RectangularSeriesPort a b c) (Fin b) clip)
    (old : Fin (a+c) ≃ A.CutSocket selected) (ends : patch.ends = rectangularSeriesEnds old)
    (s : Bool) {word : Fin n → Bool} (G : ResidueBoundaryGadget R word)
    (order : Fin n ≃ RectangularSeriesPort a b c s)
    (named : ∃ size : n = (patch.pieces s).width, (patch.pieces s).gadget.input = G.input ∧
      (∀ i, localSocketNumber ((patch.pieces s).gadget.ports (Fin.cast size i)) = localSocketNumber (G.ports i)) ∧
      ∀ i, (patch.pieces s).order (Fin.cast size i) = order i)
    (H : Plane ≃ₜ Plane) (time : Fin (patch.placement.pieces (.inr s)).width → I)
    (room : patch.placement.placement.region (.inr s) = homeomorphicClosedDisk H)
    (live : ∀ i, Inside (time i)) (sorted : StrictMono time)
    (marks : ∀ i, roundRimTraversal H 1 (time i) =
      (patch.placement.placement.piece (.inr s)).point
        (patch.placement.graph.ports (.inr s) ((patch.placement.pieces (.inr s)).order i))) :
    ∃ placed : patch.placement.MeasuredFactor (.inr s) G, placed.order = order ∧ placed.room = H := by
  obtain ⟨size,raw,ports,ordered⟩ := named
  exact ⟨{
    rank := finCongr size
    input := raw
    ports := ports
    outside := patch.seriesChild_noLoop old ends s
    room := H
    base := 1
    time := time ∘ Fin.cast size
    fits := room.symm ▸ subset_rfl
    live := fun i => live (Fin.cast size i)
    sorted := sorted.comp (Fin.cast_strictMono size)
    point := fun i => marks (Fin.cast size i) },Equiv.ext ordered,rfl⟩


namespace MeasuredFactor

open SymPlGH.Complexity.Structured (reverse_of_fn_rev)

variable {v : Fin a → Bool} {w : Fin b → Bool}
  {p : Fin a → R.PortCurrent} {t : Fin b → R.PortCurrent}
  (G : MarkedRectangularOperator R v w p t)

/-- The literal reversed contour of the second series factor. -/
def seriesTurnOrder (a b : ℕ) : Fin (a+b) ≃ Fin (b+a) :=
  Fin.revPerm.trans (finCongr (Nat.add_comm a b))

/-- Reversing the printed serial cut reflects its existing chart.
Both the local vertex numbers and the ambient sign are exact. -/
theorem exists_unturn_withOrder_andSign (F : A.MeasuredFactor site G.gadget.turnOperatorCut) :
    ∃ read : A.MeasuredFactor site G.gadget, read.order = (seriesTurnOrder a b).trans F.order ∧
      PlaneOrientation.planeSign read.room = -PlaneOrientation.planeSign F.room := by
  let e := seriesTurnOrder a b
  let flipped := PlaneOrientation.reflectHeight.trans F.room
  let newTime (i : Fin (a+b)) := unitInterval.symm (F.time (e i))
  let read : A.MeasuredFactor site G.gadget := {
    rank := e.trans F.rank
    input := F.input.trans G.gadget.turnOperatorCut_input
    ports := fun i => by
      refine (F.ports (e i)).trans ?_
      rw [G.gadget.turnOperatorCut_portNumber]
      have j : Fin.cast (Nat.add_comm b a) (e i) = i.rev := Fin.ext rfl
      rw [j,Fin.rev_rev]
    outside := F.outside
    room := flipped
    base := F.base⁻¹
    time := newTime
    fits := (homeomorphicClosedDisk_reflectHeight F.room).symm ▸ F.fits
    live := fun i => (inside_symm_iff _).mpr (F.live (e i))
    sorted := fun _ _ h => unitInterval.symm_lt_symm.mpr (F.sorted (Fin.rev_lt_rev.mpr h))
    point := fun i => by
      change roundRimTraversal flipped F.base⁻¹ (unitInterval.symm (F.time (e i))) = _
      rw [← roundRimTraversal_reverse F.room F.base,unitInterval.symm_symm]
      exact F.point (e i) }
  refine ⟨read,Equiv.ext (fun _ => rfl),?_⟩
  change PlaneOrientation.planeSign flipped = _
  rw [PlaneOrientation.planeSign_trans,PlaneOrientation.planeSign_reflectHeight,neg_one_mul]

end MeasuredFactor

variable {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool}
  {p : Fin a → R.PortCurrent} {mid : Fin b → R.PortCurrent} {t : Fin c → R.PortCurrent}
  [Fintype Site] [Fintype Wire]
  (G : MarkedRectangularOperator R u v p mid) (T : MarkedRectangularOperator R v w mid t)
/-- Both children of a field-scaled series replacement retain
the measured ports and the directed connector band. -/
theorem exists_refineSeriesScaledWithPortOrder_andArcsAndSign
    (out : ∀ p : Port site, A.seam site p ∉ A.internalWires (selection site : Set Site))
    (order : Fin (a+c) ≃ Port site)
    (typed : operatorContour u w = A.shore ∘ A.seam site ∘ order)
    (factor : P.field.K)
    (paid : ∀ pins, (A.pieces site).socketTensor pins = factor * (G.series T).gadget.tensor (pins ∘ order))
    (H : Plane ≃ₜ Plane) (base : Circle) (time : Fin (a+c) → I)
    (live : ∀ i, Inside (time i)) (sorted : StrictMono time)
    (room : homeomorphicClosedDisk H ⊆ A.placement.region site)
    (marks : ∀ i, roundRimTraversal H base (time i) =
      (A.placement.piece site).point (A.graph.ports site (order i))) :
    ∃ patch : RegionReplacement A (selection site : Set Site) (RectangularSeriesPort a b c) (Fin b),
      patch.ends = rectangularSeriesEnds (order.trans (A.portsOfSingletonCut site out)) ∧
      patch.room = homeomorphicClosedDisk H ∧ A.tensorContraction = factor * patch.placement.tensorContraction ∧
      (∀ exterior : A.graph.CutExterior (A.internalWires (selection site : Set Site)),
        A.graph.cutInsideTensor (A.internalWires (selection site : Set Site)) (selection site) exterior =
        factor * patch.placement.graph.cutInsideTensor (patch.placement.internalWires (range Sum.inr))
          (RegionReplacement.insertedRegion (selection site) Bool) (patch.exteriorColours exterior)) ∧
      ∃ child : Bool → Plane ≃ₜ Plane,
        Nonempty (SymPlGH.OrderedPortDrawing.DetachedSeamBand H child patch.connector) ∧
        Nonempty (SymPlGH.OrderedPortDrawing.DetachedSeamOuterArcs H child (roundRimTraversal H base ∘ time)) ∧
        (∀ s, patch.placement.placement.region (.inr s) = homeomorphicClosedDisk (child s)) ∧
        (∃ actual : patch.placement.MeasuredFactor (.inr false) G.gadget,
          actual.order = Equiv.refl _ ∧ actual.room = child false ∧
            PlaneOrientation.planeSign actual.room = PlaneOrientation.planeSign H) ∧
        ∃ actual : patch.placement.MeasuredFactor (.inr true) T.gadget,
          actual.order = MeasuredFactor.seriesTurnOrder b c ∧
            PlaneOrientation.planeSign actual.room = PlaneOrientation.planeSign H := by
  obtain ⟨patch,ends,shore,atRoom,literal,value,regional,child,clock,band,outer,sign,chart⟩ :=
    A.exists_refinePlacedSeries_scaledWithArcsAndSign G T site out order typed factor paid H base time live sorted room
        marks
  let old := order.trans (A.portsOfSingletonCut site out)
  have sameSide (s : Bool) :
      (fun (pin : RectangularSeriesPort a b c s) => A.replacementSocketShore (selection site : Set Site)
        patch.shore (patch.ends ⟨s,pin⟩)) =
      (fun pin => A.replacementSocketShore (selection site : Set Site) v
        (rectangularSeriesEnds old ⟨s,pin⟩)) := by
    rw [shore,ends]
  have left : ∃ actual : patch.placement.MeasuredFactor (.inr false) G.gadget,
      actual.order = Equiv.refl _ ∧ actual.room = child false := by
    have same := literal false
    change HEq (patch.pieces false) (nameSockets G.gadget (Equiv.refl _) _) at same
    have raw := namedFactorRead _ _ _ _ (sameSide false) same
    obtain ⟨disk,alive,sorted,marks⟩ := chart false
    exact exists_measuredSeriesChild patch old ends false G.gadget (Equiv.refl _) raw _ _ disk alive sorted marks
  have right : ∃ actual : patch.placement.MeasuredFactor (.inr true) T.gadget.turnOperatorCut,
      actual.order = Equiv.refl _ ∧ actual.room = child true := by
    have same := literal true
    change HEq (patch.pieces true) (nameSockets T.gadget.turnOperatorCut (Equiv.refl _) _) at same
    have raw := namedFactorRead _ _ _ _ (sameSide true) same
    obtain ⟨disk,alive,sorted,marks⟩ := chart true
    exact exists_measuredSeriesChild patch old ends true T.gadget.turnOperatorCut (Equiv.refl _) raw _ _ disk alive
        sorted marks
  obtain ⟨left,leftOrder,leftRoom⟩ := left
  obtain ⟨right,rightOrder,rightRoom⟩ := right
  obtain ⟨read,turn,rightSign⟩ := right.exists_unturn_withOrder_andSign T
  have agreesLeft : PlaneOrientation.planeSign left.room = PlaneOrientation.planeSign H := by
    rw [leftRoom]
    exact sign false
  refine ⟨patch,ends,atRoom,value,regional,child,band,outer,fun s => (chart s).1,
    ⟨left,leftOrder,leftRoom,agreesLeft⟩,read,?_,?_⟩
  · rw [turn,rightOrder,Equiv.trans_refl]
  · have raw : PlaneOrientation.planeSign right.room = -PlaneOrientation.planeSign H := by
      rw [rightRoom]
      exact sign true
    first | rw [rightSign,raw,neg_neg] | (rw [rightSign, raw]; dsimp only; rw [neg_neg])

/-- Split the measured series using its original boundary. Both
children can immediately be used at the original printed orientation. -/
theorem exists_refineSeriesWithPortOrder_andArcsAndSign
    (out : ∀ p : Port site, A.seam site p ∉ A.internalWires (selection site : Set Site))
    (order : Fin (a+c) ≃ Port site)
    (typed : operatorContour u w = A.shore ∘ A.seam site ∘ order)
    (paid : ∀ pins, (A.pieces site).socketTensor pins = (G.series T).gadget.tensor (pins ∘ order))
    (H : Plane ≃ₜ Plane) (base : Circle) (time : Fin (a+c) → I)
    (live : ∀ i, Inside (time i)) (sorted : StrictMono time)
    (room : homeomorphicClosedDisk H ⊆ A.placement.region site)
    (marks : ∀ i, roundRimTraversal H base (time i) =
      (A.placement.piece site).point (A.graph.ports site (order i))) :
    ∃ patch : RegionReplacement A (selection site : Set Site) (RectangularSeriesPort a b c) (Fin b),
      patch.ends = rectangularSeriesEnds (order.trans (A.portsOfSingletonCut site out)) ∧
      patch.room = homeomorphicClosedDisk H ∧ patch.placement.tensorContraction = A.tensorContraction ∧
      ∃ child : Bool → Plane ≃ₜ Plane,
        Nonempty (SymPlGH.OrderedPortDrawing.DetachedSeamBand H child patch.connector) ∧
        Nonempty (SymPlGH.OrderedPortDrawing.DetachedSeamOuterArcs H child (roundRimTraversal H base ∘ time)) ∧
        (∀ s, patch.placement.placement.region (.inr s) = homeomorphicClosedDisk (child s)) ∧
        (∃ actual : patch.placement.MeasuredFactor (.inr false) G.gadget,
          actual.order = Equiv.refl _ ∧ actual.room = child false ∧
            PlaneOrientation.planeSign actual.room = PlaneOrientation.planeSign H) ∧
        ∃ actual : patch.placement.MeasuredFactor (.inr true) T.gadget,
          actual.order = MeasuredFactor.seriesTurnOrder b c ∧
            PlaneOrientation.planeSign actual.room = PlaneOrientation.planeSign H := by
  obtain ⟨patch,ends,atRoom,value,_,child,band,outer,chart,left,right⟩ :=
    exists_refineSeriesScaledWithPortOrder_andArcsAndSign G T out order typed 1
      (fun pins => (paid pins).trans (one_mul _).symm) H base time live sorted room marks
  exact ⟨patch,ends,atRoom,(value.trans (one_mul _)).symm,child,band,outer,chart,left,right⟩

/-- A series factor can be refined into a region replacement with prescribed ends and arcs. -/
theorem exists_refineSeriesWithPortOrder_andArcs
    (out : ∀ p : Port site, A.seam site p ∉ A.internalWires (selection site : Set Site))
    (order : Fin (a+c) ≃ Port site)
    (typed : operatorContour u w = A.shore ∘ A.seam site ∘ order)
    (paid : ∀ pins, (A.pieces site).socketTensor pins = (G.series T).gadget.tensor (pins ∘ order))
    (H : Plane ≃ₜ Plane) (base : Circle) (time : Fin (a+c) → I)
    (live : ∀ i, Inside (time i)) (sorted : StrictMono time)
    (room : homeomorphicClosedDisk H ⊆ A.placement.region site)
    (marks : ∀ i, roundRimTraversal H base (time i) =
      (A.placement.piece site).point (A.graph.ports site (order i))) :
    ∃ patch : RegionReplacement A (selection site : Set Site) (RectangularSeriesPort a b c) (Fin b),
      patch.ends = rectangularSeriesEnds (order.trans (A.portsOfSingletonCut site out)) ∧
      patch.room = homeomorphicClosedDisk H ∧ patch.placement.tensorContraction = A.tensorContraction ∧
      ∃ child : Bool → Plane ≃ₜ Plane,
        Nonempty (SymPlGH.OrderedPortDrawing.DetachedSeamBand H child patch.connector) ∧
        Nonempty (SymPlGH.OrderedPortDrawing.DetachedSeamOuterArcs H child (roundRimTraversal H base ∘ time)) ∧
        (∀ s, patch.placement.placement.region (.inr s) = homeomorphicClosedDisk (child s)) ∧
        (∃ actual : patch.placement.MeasuredFactor (.inr false) G.gadget,
          actual.order = Equiv.refl _ ∧ actual.room = child false) ∧
        ∃ actual : patch.placement.MeasuredFactor (.inr true) T.gadget,
          actual.order = MeasuredFactor.seriesTurnOrder b c := by
  obtain ⟨patch,ends,atRoom,value,child,band,outer,rooms,
    ⟨left,leftOrder,leftRoom,_⟩,⟨right,rightOrder,_⟩⟩ :=
    exists_refineSeriesWithPortOrder_andArcsAndSign G T out order typed paid H base time live sorted room marks
  exact ⟨patch,ends,atRoom,value,child,band,outer,rooms,⟨left,leftOrder,leftRoom⟩,right,rightOrder⟩

/-- The same measured children retain the through band. -/
theorem exists_refineSeriesWithPortOrder_andBand
    (out : ∀ p : Port site, A.seam site p ∉ A.internalWires (selection site : Set Site))
    (order : Fin (a+c) ≃ Port site)
    (typed : operatorContour u w = A.shore ∘ A.seam site ∘ order)
    (paid : ∀ pins, (A.pieces site).socketTensor pins = (G.series T).gadget.tensor (pins ∘ order))
    (H : Plane ≃ₜ Plane) (base : Circle) (time : Fin (a+c) → I)
    (live : ∀ i, Inside (time i)) (sorted : StrictMono time)
    (room : homeomorphicClosedDisk H ⊆ A.placement.region site)
    (marks : ∀ i, roundRimTraversal H base (time i) =
      (A.placement.piece site).point (A.graph.ports site (order i))) :
    ∃ patch : RegionReplacement A (selection site : Set Site) (RectangularSeriesPort a b c) (Fin b),
      patch.ends = rectangularSeriesEnds (order.trans (A.portsOfSingletonCut site out)) ∧
      patch.room = homeomorphicClosedDisk H ∧ patch.placement.tensorContraction = A.tensorContraction ∧
      (∃ actual : patch.placement.MeasuredFactor (.inr false) G.gadget, actual.order = Equiv.refl _) ∧
      (∃ actual : patch.placement.MeasuredFactor (.inr true) T.gadget,
          actual.order = MeasuredFactor.seriesTurnOrder b c) ∧
      ∃ child : Bool → Plane ≃ₜ Plane,
        Nonempty (SymPlGH.OrderedPortDrawing.DetachedSeamBand H child patch.connector) ∧
        ∀ s, patch.placement.placement.region (.inr s) = homeomorphicClosedDisk (child s) := by
  obtain ⟨patch,ends,disk,value,child,band,_,read,⟨left,leftOrder,_⟩,right⟩ :=
    exists_refineSeriesWithPortOrder_andArcs G T out order typed paid H base time live sorted room marks
  exact ⟨patch,ends,disk,value,⟨left,leftOrder⟩,right,child,band,read⟩

/-- Read the two measured children at their printed orientations. -/
theorem exists_refineSeriesWithPortOrder
    (out : ∀ p : Port site, A.seam site p ∉ A.internalWires (selection site : Set Site))
    (order : Fin (a+c) ≃ Port site)
    (typed : operatorContour u w = A.shore ∘ A.seam site ∘ order)
    (paid : ∀ pins, (A.pieces site).socketTensor pins = (G.series T).gadget.tensor (pins ∘ order))
    (H : Plane ≃ₜ Plane) (base : Circle) (time : Fin (a+c) → I)
    (live : ∀ i, Inside (time i)) (sorted : StrictMono time)
    (room : homeomorphicClosedDisk H ⊆ A.placement.region site)
    (marks : ∀ i, roundRimTraversal H base (time i) =
      (A.placement.piece site).point (A.graph.ports site (order i))) :
    ∃ patch : RegionReplacement A (selection site : Set Site) (RectangularSeriesPort a b c) (Fin b),
      patch.ends = rectangularSeriesEnds (order.trans (A.portsOfSingletonCut site out)) ∧
      patch.room = homeomorphicClosedDisk H ∧ patch.placement.tensorContraction = A.tensorContraction ∧
      (∃ actual : patch.placement.MeasuredFactor (.inr false) G.gadget, actual.order = Equiv.refl _) ∧
      (∃ actual : patch.placement.MeasuredFactor (.inr true) T.gadget,
          actual.order = MeasuredFactor.seriesTurnOrder b c) := by
  obtain ⟨patch,ends,room,value,left,right,_⟩ :=
    exists_refineSeriesWithPortOrder_andBand G T out order typed paid H base time live sorted room marks
  exact ⟨patch,ends,room,value,left,right⟩


section Parallel

open SymPlGH.TwoSorted.ResidueBoundaryGadget

variable {d : ℕ}
  {u₁ : Fin a → Bool} {v₁ : Fin b → Bool} {u₂ : Fin c → Bool} {v₂ : Fin d → Bool}
  {p₁ : Fin a → R.PortCurrent} {t₁ : Fin b → R.PortCurrent}
  {p₂ : Fin c → R.PortCurrent} {t₂ : Fin d → R.PortCurrent}
  (G₁ : MarkedRectangularOperator R u₁ v₁ p₁ t₁) (G₂ : MarkedRectangularOperator R u₂ v₂ p₂ t₂)

namespace MeasuredFactor

end MeasuredFactor

end Parallel

end SymPlGH.TwoSorted.NativeSeamPlacement
