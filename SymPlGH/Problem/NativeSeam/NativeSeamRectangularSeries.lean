module

public import SymPlGH.Problem.NativeSeam.NativeSeamConnectedRefinement
public import SymPlGH.Problem.NativeSeam.NativeSeamPiecePartition
public import SymPlGH.Problem.NativeSeam.NativeSeamRegionReplacement
public import SymPlGH.Problem.Ordered.OrderedMeasuredRimPatch
public import SymPlGH.Problem.Ordered.OrderedDetachedSeam
public import SymPlGH.Problem.FiredComparisonTypedSeam
public import SymPlGH.Problem.BlackFace.BlackFaceNativeSeededWireRead

/-!
# Refine a serial marked operator on its existing measured room
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.NativeSeamPlacement

open PlanarHom MultiGraph Set unitInterval
open SymPlGH.OrderedPortDrawing
open SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.NativeOrderedRailPiece
open scoped Classical BigOperators

/-- The first and second pieces each read the common suffix in
its original order. The second piece uses its turned contour. -/
abbrev RectangularSeriesPort (a b c : ℕ) : Bool → Type
  | false => Fin (a+b)
  | true => Fin (c+b)

variable {a b c : ℕ} {Socket : Type}

/-- The retained directed sockets of the composed operator and
the two distinct ends of each inserted connector. -/
def rectangularSeriesEnds (outer : Fin (a+c) ≃ Socket) :
    (Σ s, RectangularSeriesPort a b c s) ≃ Socket ⊕ (Fin b × Bool) where
  toFun
    | ⟨false,i⟩ => Fin.addCases (fun k => .inl (outer (Fin.castAdd c k))) (fun j => .inr (j,false)) i
    | ⟨true,i⟩ => Fin.addCases (fun k => .inl (outer (Fin.natAdd a k.rev))) (fun j => .inr (j,true)) i
  invFun
    | .inl i => Fin.addCases (fun k => ⟨false,Fin.castAdd b k⟩)
        (fun k => ⟨true,Fin.castAdd b k.rev⟩) (outer.symm i)
    | .inr (j,false) => ⟨false,Fin.natAdd a j⟩
    | .inr (j,true) => ⟨true,Fin.natAdd c j⟩
  left_inv := by
    rintro ⟨(_|_),i⟩ <;> refine Fin.addCases (fun k => ?_) (fun j => ?_) i <;>
      simp only [Fin.addCases_left,Fin.addCases_right,Equiv.symm_apply_apply,Fin.rev_rev]
  right_inv := by
    rintro (i | ⟨j,(_|_)⟩)
    · obtain ⟨i,rfl⟩ := outer.surjective i
      simp only [Equiv.symm_apply_apply]
      refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;>
        simp only [Fin.addCases_left,Fin.addCases_right,Fin.rev_rev]
    · exact Fin.addCases_right _
    · exact Fin.addCases_right _

/-- The outer input `i` of the first factor is the outer socket `i`. -/
@[simp] theorem rectangularSeriesEnds_firstOuter (outer : Fin (a+c) ≃ Socket) (i : Fin a) :
    rectangularSeriesEnds (b := b) outer ⟨false,Fin.castAdd b i⟩ = .inl (outer (Fin.castAdd c i)) := by
  simp only [rectangularSeriesEnds,Equiv.coe_fn_mk,Fin.addCases_left]

/-- The inner port `j` of the first factor is the first end of seam wire `j`. -/
@[simp] theorem rectangularSeriesEnds_firstInner (outer : Fin (a+c) ≃ Socket) (j : Fin b) :
    rectangularSeriesEnds outer ⟨false,Fin.natAdd a j⟩ = .inr (j,false) := by
  simp only [rectangularSeriesEnds,Equiv.coe_fn_mk,Fin.addCases_right]

/-- The outer output `i` of the second factor is the outer socket at the reversed position `i`. -/
@[simp] theorem rectangularSeriesEnds_secondOuter (outer : Fin (a+c) ≃ Socket) (i : Fin c) :
    rectangularSeriesEnds (b := b) outer ⟨true,Fin.castAdd b i⟩ = .inl (outer (Fin.natAdd a i.rev)) := by
  simp only [rectangularSeriesEnds,Equiv.coe_fn_mk,Fin.addCases_left]

/-- The inner port `j` of the second factor is the second end of seam wire `j`. -/
@[simp] theorem rectangularSeriesEnds_secondInner (outer : Fin (a+c) ≃ Socket) (j : Fin b) :
    rectangularSeriesEnds outer ⟨true,Fin.natAdd c j⟩ = .inr (j,true) := by
  simp only [rectangularSeriesEnds,Equiv.coe_fn_mk,Fin.addCases_right]

section MeasuredSeam

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {Site Wire : Type} {Port : Site → Type}
  (A : NativeSeamPlacement R Port Wire) (selected : Set Site)
  (clip : Option (A.ExteriorClip selected))
  (outer : Fin (a+c) ≃ A.CutSocket selected) (shore : Fin b → Bool)

local notation "Ends" => rectangularSeriesEnds (a := a) (b := b) (c := c) outer

/-- The shore of a port of a rectangular series. -/
abbrev rectangularSeamShore (flag : Bool) (p : RectangularSeriesPort a b c flag) : Bool :=
  A.replacementSocketShore selected shore ((Ends) ⟨flag,p⟩)

variable
  (left : ResidueBoundaryGadget R (rectangularSeamShore A selected outer shore false))
  (right : ResidueBoundaryGadget R (rectangularSeamShore A selected outer shore true))
/-- The two placed pieces retain the given gadgets at their
declared exterior and seam ranks. -/
def rectangularSeamPieces :
    ∀ s, NativeOrderedRailPiece R (RectangularSeriesPort a b c s) (rectangularSeamShore A selected outer shore s)
  | false => ⟨a+b,Equiv.refl _,left⟩
  | true => ⟨c+b,Equiv.refl _,right⟩


include left right in
/-- Mount two ordered pieces on consecutive blocks of a measured
rim, using the numbered exterior and common seam. -/
theorem exists_rectangularSeamOnClippedRim
    (H : Plane ≃ₜ Plane) (base : Circle) (time : Fin (a+c) → I)
    (live : ∀ i, Inside (time i)) (ordered : StrictMono time)
    (marks : ∀ i, roundRimTraversal H base (time i) =
      ExteriorClip.socketPoint clip (outer i).val.1 (outer i).val.2)
    (piecesClear : ∀ t ∉ selected, Disjoint (homeomorphicClosedDisk H) (A.placement.region t))
    (wiresClear : ∀ (w : A.ExteriorWire selected) t, Inside t →
      ExteriorClip.connector clip w t ∉ homeomorphicClosedDisk H) :
    ∃ patch : A.RegionReplacement selected (RectangularSeriesPort a b c) (Fin b) clip,
      patch.ends = Ends ∧ patch.shore = shore ∧ patch.room = homeomorphicClosedDisk H ∧
      (∀ s, HEq (patch.pieces s) (rectangularSeamPieces A selected outer shore left right s) ∧
        (patch.pieces s).socketTensor = (rectangularSeamPieces A selected outer shore left right s).socketTensor) ∧
      ∃ (child : Bool → Plane ≃ₜ Plane)
        (clock : ∀ s, Fin (patch.placement.pieces (.inr s)).width → I),
        Nonempty (DetachedSeamBand H child patch.connector) ∧
        Nonempty (DetachedSeamOuterArcs H child (roundRimTraversal H base ∘ time)) ∧
        (∀ s, PlaneOrientation.planeSign (child s) =
          if s then -PlaneOrientation.planeSign H else PlaneOrientation.planeSign H) ∧
        ∀ s, patch.placement.placement.region (.inr s) = homeomorphicClosedDisk (child s) ∧
          (∀ i, Inside (clock s i)) ∧ StrictMono (clock s) ∧
          ∀ i, roundRimTraversal (child s) 1 (clock s i) =
            (patch.placement.placement.piece (.inr s)).point
              (patch.placement.graph.ports (.inr s) ((patch.placement.pieces (.inr s)).order i)) := by
  let tile := rectangularSeamPieces A selected outer shore left right
  let names := (Ends)
  obtain ⟨D,dv,de,da,ds⟩ := (tile false).gadget.ordered
  obtain ⟨E,ev,ee,ea,es⟩ := (tile true).gadget.ordered
  obtain ⟨geometry,band,arcs,sign⟩ :=
    (OrderedPortDrawing.mk D dv de da ds).exists_detachedSeamAtRoundRim_withArcsAndSign
      (OrderedPortDrawing.mk E ev ee ea es) H base time live ordered
  let draw (s : Bool) : PlaneDrawing (PlanarCounting.Statement.toPlanarHomGraph
      ((tile s).gadget.input.graph.val.toGraph (Classical.choose (tile s).gadget.input.graph.property))) :=
    match s with
    | false => geometry.first
    | true => geometry.second
  have leftOld (i : Fin a) :
      names.symm (.inl (outer (Fin.castAdd c i))) = ⟨false,Fin.castAdd b i⟩ :=
    names.symm_apply_eq.mpr (rectangularSeriesEnds_firstOuter _ i).symm
  have rightOld (i : Fin c) :
      names.symm (.inl (outer (Fin.natAdd a i))) = ⟨true,Fin.castAdd b i.rev⟩ := by
    apply names.symm_apply_eq.mpr
    rw [rectangularSeriesEnds_secondOuter,Fin.rev_rev]
  have leftNew (j : Fin b) : names.symm (.inr (j,false)) = ⟨false,Fin.natAdd a j⟩ :=
    names.symm_apply_eq.mpr (rectangularSeriesEnds_firstInner _ j).symm
  have rightNew (j : Fin b) : names.symm (.inr (j,true)) = ⟨true,Fin.natAdd c j⟩ :=
    names.symm_apply_eq.mpr (rectangularSeriesEnds_secondInner _ j).symm
  let patch : RegionReplacement A selected (RectangularSeriesPort a b c) (Fin b) clip := {
    ends := names
    shore := shore
    pieces := tile
    room := homeomorphicClosedDisk H
    region := fun s => homeomorphicClosedDisk (geometry.room s)
    separatePieces := by
      rintro (_|_) (_|_) off
      · exact (off rfl).elim
      · exact geometry.apart
      · exact geometry.apart.symm
      · exact (off rfl).elim
    draws := draw
    fits := fun s => match s with
      | false => geometry.firstFits
      | true => geometry.secondFits
    inRoom := geometry.contained
    clearPieces := piecesClear
    clearWires := wiresClear
    connector := geometry.link
    connectorInRoom := geometry.inRoom
    connectorAway := geometry.clear
    separate_connectors := geometry.separate
    at_boundary := by
      intro port
      obtain ⟨i,rfl⟩ := outer.surjective port
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · dsimp only
        rw [leftOld]
        exact (geometry.firstOuter j).trans (marks _)
      · dsimp only
        rw [rightOld]
        have read := geometry.secondOuter j.rev
        rw [Fin.rev_rev] at read
        exact read.trans (marks _)
    atEnds := fun e s => by
      cases s
      · dsimp only [Bool.false_eq_true,ite_false]
        rw [leftNew]
        exact (geometry.endpoints e).1
      · dsimp only [ite_true]
        rw [rightNew]
        exact (geometry.endpoints e).2 }
  let clock (s : Bool) : Fin (patch.placement.pieces (.inr s)).width → I :=
    match s with
    | false => geometry.firstTime
    | true => geometry.secondTime
  refine ⟨patch,rfl,rfl,rfl,fun _ => ⟨HEq.rfl,rfl⟩,geometry.room,clock,band,arcs,sign,?_⟩
  intro s
  cases s
  · exact ⟨rfl,geometry.firstLive,geometry.firstClock,fun i => (geometry.firstRim i).symm⟩
  · exact ⟨rfl,geometry.secondLive,geometry.secondClock,fun i => (geometry.secondRim i).symm⟩

end MeasuredSeam

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool}
  {input : Fin a → R.PortCurrent} {middle : Fin b → R.PortCurrent} {output : Fin c → R.PortCurrent}
  (G : MarkedRectangularOperator R u v input middle)
  (T : MarkedRectangularOperator R v w middle output)

theorem table_series_atTypedWord (x : Fin a → Fin q ⊕ Fin q) (y : Fin c → Fin q ⊕ Fin q) :
    (G.series T).table y x = ∑ z : Fin b → Fin q,
      G.table (shorePinWord v z) x * T.table y (shorePinWord v z) := by
  let pins : (Fin b → Fin q) ↪ (Fin b → Fin q ⊕ Fin q) :=
    ⟨shorePinWord v,fun _ _ same => funext fun i =>
      cyclicShoreColour_injective (v i) (congrFun same i)⟩
  have complete (p : Fin b → Fin q ⊕ Fin q) (typed : ∀ j, shoreSide (p j) = v j) :
      p ∈ range pins := by
    refine ⟨fun i => (p i).elim id id,funext fun i => ?_⟩
    have side := typed i
    change cyclicShoreColour (v i) ((p i).elim id id) = p i
    rcases read : p i with k | k
    · rw [read] at side
      rw [← side]
      rfl
    · rw [read] at side
      rw [← side]
      rfl
  have all := G.table_series_submatrix T id pins id complete
  have atPins := congrFun (congrFun all y) x
  rw [Matrix.mul_apply] at atPins
  exact atPins.trans (Finset.sum_congr rfl (fun _ _ => mul_comm _ _))

variable {Site Wire : Type} {Port : Site → Type}
  (A : NativeSeamPlacement R Port Wire) (site : Site)

abbrev NativeSeamRectangularSeries.chosen (site : Site) : Finset Site := {site}
open NativeSeamRectangularSeries

variable (out : ∀ p : Port site, A.seam site p ∉ A.internalWires (chosen site : Set Site))
  (order : Fin (a+c) ≃ Port site)
  (typed : operatorContour u w = A.shore ∘ A.seam site ∘ order)

abbrev oldNames := order.trans (A.portsOfSingletonCut site out)
abbrev names := rectangularSeriesEnds (b := b) (oldNames A site out order)
abbrev sideAt (s : Bool) (p : RectangularSeriesPort a b c s) :=
  A.replacementSocketShore (chosen site : Set Site) v (names (b := b) A site out order ⟨s,p⟩)
include typed in
theorem firstTyped : operatorContour u v = sideAt (v := v) A site out order false := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · change operatorContour u v (Fin.castAdd b j) =
      A.replacementSocketShore (chosen site : Set Site) v (names (b := b) A site out order ⟨false,Fin.castAdd b j⟩)
    rw [rectangularSeriesEnds_firstOuter]
    change operatorContour u v (Fin.castAdd b j) = A.shore (A.seam site (order (Fin.castAdd c j)))
    have same := congrFun typed (Fin.castAdd c j)
    simpa only [operatorContour,Fin.append_left,Function.comp_apply] using same
  · simp only [sideAt,rectangularSeriesEnds_firstInner,operatorContour,Fin.append_right]
    rfl

include typed in
theorem secondTyped : operatorContour w v = sideAt (v := v) A site out order true := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · change operatorContour w v (Fin.castAdd b j) =
      A.replacementSocketShore (chosen site : Set Site) v (names (b := b) A site out order ⟨true,Fin.castAdd b j⟩)
    rw [rectangularSeriesEnds_secondOuter]
    change operatorContour w v (Fin.castAdd b j) = A.shore (A.seam site (order (Fin.natAdd a j.rev)))
    have same := congrFun typed (Fin.natAdd a j.rev)
    simpa only [operatorContour,Fin.append_left,Fin.append_right,Function.comp_apply] using same
  · simp only [sideAt,rectangularSeriesEnds_secondInner,operatorContour,Fin.append_right]
    rfl


/-- The pieces of a rectangular series. -/
def seriesPieces (typed : operatorContour u w = A.shore ∘ A.seam site ∘ order) :
    ∀ s, NativeOrderedRailPiece R (RectangularSeriesPort a b c s) (sideAt (v := v) A site out order s)
  | false => nameSockets G.gadget (Equiv.refl _) (by
    change operatorContour u v = sideAt (v := v) A site out order false
    exact firstTyped A site out order typed)
  | true => nameSockets T.gadget.turnOperatorCut (Equiv.refl _) (by
    change operatorContour w v = sideAt (v := v) A site out order true
    exact secondTyped A site out order typed)

theorem originalPortAt (i : Fin (a+c)) :
    ExteriorClip.socketPoint (none : Option (A.ExteriorClip (chosen site : Set Site)))
      (oldNames A site out order i).val.1 (oldNames A site out order i).val.2 =
      (A.placement.piece site).point (A.graph.ports site (order i)) := by
  change A.drawing.point (.inl ((oldNames A site out order i).val.1.val,(oldNames A site out order i).val.2)) = _
  rw [show ((oldNames A site out order i).val.1.val,(oldNames A site out order i).val.2) =
      A.ends ⟨site,order i⟩ from A.portsOfSingletonCut_read site out (order i),
    A.drawing_point_socket]

variable [Fintype Site] [Fintype Wire]
/-- Place two serial child pieces on the same measured rim.
The regional comparison uses the given exact field factor, with
all old ports and the complete new connector band kept. -/
theorem exists_refinePlacedSeries_scaledWithArcsAndSign (factor : P.field.K)
    (couponValue : ∀ pins, (A.pieces site).socketTensor pins =
      factor * (G.series T).gadget.tensor (pins ∘ order))
    (H : Plane ≃ₜ Plane) (base : Circle) (time : Fin (a+c) → I)
    (live : ∀ i, Inside (time i)) (ordered : StrictMono time)
    (room : homeomorphicClosedDisk H ⊆ A.placement.region site)
    (marks : ∀ i, roundRimTraversal H base (time i) =
      (A.placement.piece site).point (A.graph.ports site (order i))) :
    ∃ patch : RegionReplacement A (chosen site : Set Site) (RectangularSeriesPort a b c) (Fin b),
      patch.ends = names (b := b) A site out order ∧ patch.shore = v ∧
      patch.room = homeomorphicClosedDisk H ∧
      (∀ s, HEq (patch.pieces s) (seriesPieces G T A site out order typed s)) ∧
      A.tensorContraction = factor * patch.placement.tensorContraction ∧
      (∀ outside : A.graph.CutExterior (A.internalWires (chosen site : Set Site)),
        A.graph.cutInsideTensor (A.internalWires (chosen site : Set Site)) (chosen site) outside =
        factor * patch.placement.graph.cutInsideTensor (patch.placement.internalWires (range Sum.inr))
          (RegionReplacement.insertedRegion (chosen site) Bool) (patch.exteriorColours outside)) ∧
      ∃ (child : Bool → Plane ≃ₜ Plane)
        (clock : ∀ s, Fin (patch.placement.pieces (.inr s)).width → I),
        Nonempty (DetachedSeamBand H child patch.connector) ∧
        Nonempty (DetachedSeamOuterArcs H child (roundRimTraversal H base ∘ time)) ∧
        (∀ s, PlaneOrientation.planeSign (child s) =
          if s then -PlaneOrientation.planeSign H else PlaneOrientation.planeSign H) ∧
        ∀ s, patch.placement.placement.region (.inr s) = homeomorphicClosedDisk (child s) ∧
          (∀ i, Inside (clock s i)) ∧ StrictMono (clock s) ∧
          ∀ i, roundRimTraversal (child s) 1 (clock s i) =
            (patch.placement.placement.piece (.inr s)).point
              (patch.placement.graph.ports (.inr s) ((patch.placement.pieces (.inr s)).order i)) := by
  let tile := seriesPieces G T A site out order typed
  let names := names (b := b) A site out order
  obtain ⟨patch,atEnds,atShore,atRoom,atTiles,child,clock,band,arcs,sign,tileCharts⟩ :=
    A.exists_rectangularSeamOnClippedRim (chosen site : Set Site) none (oldNames A site out order) v
      (tile false).gadget (tile true).gadget H base time live ordered
      (fun i => (marks i).trans (originalPortAt A site out order i).symm)
      (fun s off => (A.placement.separated site s
        (fun equal => off (Finset.mem_singleton.mpr equal.symm))).mono_left room)
      (fun wire t ht inRoom => A.placement.avoid_pieces wire.val t ht site (room inRoom))
  have literal (z : Bool) : HEq (patch.pieces z) (tile z) := by
    cases z
    · exact (atTiles false).1
    · exact (atTiles true).1
  have tables (z : Bool) : (patch.pieces z).socketTensor = (tile z).socketTensor := by
    cases z
    · exact (atTiles false).2
    · exact (atTiles true).2
  have regional := A.cutInsideTensor_refineConnectedPiece_scaled site patch out factor (by
    intro before
    let old_pins := A.graph.sharedColour before ∘ A.seam site
    let x (i : Fin a) := old_pins (order (Fin.castAdd c i.rev))
    let y (i : Fin c) := old_pins (order (Fin.natAdd a i))
    have old_contour : old_pins ∘ order = operatorContour x y := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [operatorContour,Fin.append_left,Function.comp_apply,Fin.rev_rev,x]
      · simp only [operatorContour,Fin.append_right,Function.comp_apply,y]
    have leftContour (z : Fin b → Fin q) :
        patch.namedRegionSocket (selected := chosen site) before z (c := false) =
          operatorContour x (shorePinWord v z) := by
      funext i
      unfold RegionReplacement.namedRegionSocket
      rw [atEnds,
        atShore]
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [rectangularSeriesEnds_firstOuter,operatorContour,Fin.append_left,Function.comp_apply,x,Fin.rev_rev]
        rfl
      · simp only [rectangularSeriesEnds_firstInner,operatorContour,Fin.append_right,shorePinWord,cyclicShoreColour]
        cases v j <;> rfl
    have right_contour (z : Fin b → Fin q) :
        patch.namedRegionSocket (selected := chosen site) before z (c := true) =
          operatorContour y (shorePinWord v z) := by
      funext i
      unfold RegionReplacement.namedRegionSocket
      rw [atEnds,
        atShore]
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [rectangularSeriesEnds_secondOuter,operatorContour,Fin.append_left,Function.comp_apply,y]
        rfl
      · simp only [rectangularSeriesEnds_secondInner,operatorContour,Fin.append_right,shorePinWord,cyclicShoreColour]
        cases v j <;> rfl
    have oldValue : (A.pieces site).socketTensor old_pins = factor * (G.series T).table y x := by
      rw [couponValue,old_contour]
      rfl
    change (A.pieces site).socketTensor old_pins = _
    rw [oldValue]
    apply congrArg (factor * ·)
    refine (table_series_atTypedWord G T x y).trans ?_
    apply Finset.sum_congr (by ext i; simp only [Finset.mem_univ])
    intro z _
    rw [Fintype.prod_bool]
    have atLeft : (patch.pieces false).socketTensor (patch.namedRegionSocket (selected := chosen site) before z
        (c := false)) =
        G.table (shorePinWord v z) x := by
      rw [tables false,leftContour]
      change (nameSockets G.gadget (Equiv.refl _) _).socketTensor _ = _
      rw [nameSockets_socketTensor]
      rfl
    have atRight : (patch.pieces true).socketTensor (patch.namedRegionSocket (selected := chosen site) before z
        (c := true)) =
        T.table y (shorePinWord v z) := by
      rw [tables true,right_contour]
      change (nameSockets T.gadget.turnOperatorCut (Equiv.refl _) _).socketTensor _ = _
      rw [nameSockets_socketTensor]
      exact T.gadget.turnOperatorCut_tensor _ _
    rw [atLeft,atRight]
    exact mul_comm _ _)
  have scalar := patch.tensorContraction_of_region (selected := chosen site) factor regional
  exact ⟨patch,atEnds,atShore,atRoom,literal,scalar,regional,child,clock,band,arcs,sign,tileCharts⟩


end SymPlGH.TwoSorted.NativeSeamPlacement
