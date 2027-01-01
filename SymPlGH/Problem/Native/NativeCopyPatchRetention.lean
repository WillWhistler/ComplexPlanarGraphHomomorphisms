module

public import SymPlGH.Problem.NativeMeasured.NativeMeasuredCopyRotation
public import SymPlGH.Problem.NativeMeasured.NativeMeasuredCopyConnectorTree
public import SymPlGH.Problem.NativeMeasured.NativeMeasuredCopyCurrents
public import SymPlGH.Problem.Measured.MeasuredCopyPacking
public import SymPlGH.Problem.Native.NativeCopyCutCensus
public import SymPlGH.Problem.SavedHostMeasuredRetention
public import SymPlGH.Problem.Native.NativeNeutralCopyContour
public import SymPlGH.Problem.NativeMeasured.NativeMeasuredCopyBoundary

/-!
# Keep an untouched measured COPY through a region replacement
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.NativeSeamPlacement

open PlanarHom MultiGraph PlaneOrientation PlanarityLRRealization Kasteleyn Set Relation
open Equiv Equiv.Perm SymPlGH.Source SymPlGH.Source.Permutation
open scoped BigOperators Classical

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {side : Bool}
  {S W T Z : Type} {Port : S → Type} {Other : T → Type}
  {A : NativeSeamPlacement R Port W} {B : NativeSeamPlacement R Other Z} {edited : Set S}

namespace RetainedMeasuredFactors

variable (keep : RetainedMeasuredFactors A B edited)

/-- Only wires incident to a surviving tile need distinct names. Each
retained measured factor uses its original room chart. -/
structure ReadsCopyTransport : Prop where
  surviving : Set.InjOn keep.wire (A.internalWires edited)ᶜ
  room : keep.ReadsRooms

/-- The owner of a retained measured end is the retained site. -/
theorem owner_atMeasuredEnd (s : {c : S // c ∉ edited}) {n : ℕ} {word : Fin n → Bool}
    {G : ResidueBoundaryGadget R word} (F : A.MeasuredFactor s.val G) {p : W × Bool}
    (atSite : (A.ends.symm p).1 = s.val) :
    (B.ends.symm (keep.endName p)).1 = keep.site s := by
  let tile : A.LocatedFactor G := ⟨s.val,F⟩
  obtain ⟨i,oldPin⟩ := tile.exists_pin_of_owner atSite
  have moved := keep.atPin s F i
  change B.ends ⟨keep.site s,(keep.factor s F).order i⟩ = keep.endName (tile.atPin i) at moved
  rw [oldPin] at moved
  rw [← moved,B.ends.symm_apply_apply]

/-- Every measured end at a retained site comes from an old end. -/
theorem exists_oldMeasuredEnd (s : {c : S // c ∉ edited}) {n : ℕ} {word : Fin n → Bool}
    {G : ResidueBoundaryGadget R word} (F : A.MeasuredFactor s.val G) {p : Z × Bool}
    (atSite : (B.ends.symm p).1 = keep.site s) :
    ∃ e : W × Bool, (A.ends.symm e).1 = s.val ∧ p = keep.endName e := by
  let tile : B.LocatedFactor G := ⟨keep.site s, keep.factor s F⟩
  let old : A.LocatedFactor G := ⟨s.val,F⟩
  obtain ⟨i,here⟩ := tile.exists_pin_of_owner atSite
  exact ⟨old.atPin i,LocatedFactor.owner_atPin A old i,here.symm.trans (keep.atPin s F i)⟩

end RetainedMeasuredFactors

namespace RegionReplacement

variable {Y E : Type} {NewPort : Y → Type} {clip : Option (A.ExteriorClip edited)}
  (patch : A.RegionReplacement edited NewPort E clip)

end RegionReplacement

namespace MeasuredCopyInventory

variable (old : A.MeasuredCopyInventory side)
  (keep : RetainedMeasuredFactors A B edited) (live : ∀ s ∈ old.region, s ∉ edited)

def movedSite (s : {s : S // s ∈ old.region}) : T :=
  keep.site ⟨s.val,live s.val s.property⟩

theorem movedSite_injective : Function.Injective (old.movedSite keep live) :=
  fun _ _ eq => Subtype.ext (congrArg (fun u : {c : S // c ∉ edited} => u.val) (keep.site.injective eq))

def movedRegion : Finset T :=
  old.region.attach.map ⟨old.movedSite keep live,old.movedSite_injective keep live⟩

theorem mem_movedRegion_iff (t : T) :
    t ∈ old.movedRegion keep live ↔ ∃ s : {s : S // s ∈ old.region}, old.movedSite keep live s = t := by
  constructor
  · intro h
    obtain ⟨s,_,here⟩ := Finset.mem_map.mp h
    exact ⟨s,here⟩
  · rintro ⟨s,rfl⟩
    exact Finset.mem_map.mpr ⟨s,Finset.mem_attach _ _,rfl⟩

def movedSites : {s : S // s ∈ old.region} ≃ {t : T // t ∈ old.movedRegion keep live} :=
  Equiv.ofBijective (fun s => ⟨old.movedSite keep live s,(old.mem_movedRegion_iff keep live _).mpr ⟨s,rfl⟩⟩)
    ⟨fun _ _ eq => old.movedSite_injective keep live (congrArg Subtype.val eq),
      fun t => by
        obtain ⟨s,here⟩ := (old.mem_movedRegion_iff keep live _).mp t.property
        exact ⟨s,Subtype.ext here⟩⟩

def localTile (s : {c : S // c ∈ old.region}) : B.MeasuredCopyTile side (old.movedSite keep live s) where
  arity := (old.tile s).arity
  word := (old.tile s).word
  gadget := (old.tile s).gadget
  measured := keep.factor ⟨s.val,live s.val s.property⟩ (old.tile s).measured
  uniform := (old.tile s).uniform
  scale := (old.tile s).scale
  delta := (old.tile s).delta

def movedTile (t : {c : T // c ∈ old.movedRegion keep live}) : B.MeasuredCopyTile side t.val :=
  let seats := old.movedSites keep live
  (congrArg Subtype.val (seats.apply_symm_apply t)) ▸ old.localTile keep live (seats.symm t)

include live in
theorem survive (p : W × Bool) (here : (A.ends.symm p).1 ∈ old.region) :
    p.1 ∈ (A.internalWires edited)ᶜ :=
  fun bad => live _ here (bad p.2)

theorem moved_owner (p : W × Bool) (here : (A.ends.symm p).1 ∈ old.region) :
    (B.ends.symm (keep.endName p)).1 = old.movedSite keep live ⟨(A.ends.symm p).1,here⟩ :=
  keep.owner_atMeasuredEnd ⟨_,live _ here⟩ (old.tile ⟨_,here⟩).measured rfl

def carrySite (s : S) : T :=
  if here : s ∈ old.region then old.movedSite keep live ⟨s,here⟩
  else old.movedSite keep live ⟨old.root,old.rootIn⟩

theorem carrySite_apply (s : S) (inside : s ∈ old.region) :
    old.carrySite keep live s = old.movedSite keep live ⟨s,inside⟩ :=
  dite_eq_left inside

private def restoreSite (s : T) : S :=
  if here : s ∈ Set.range keep.site then (Classical.choose here : {c : S // c ∉ edited}).val
  else old.root

private theorem restoreSite_apply (s : {s : S // s ∈ old.region}) :
    old.restoreSite keep (old.movedSite keep live s) = s.val := by
  let prior : {c : S // c ∉ edited} := ⟨s.val,live s.val s.property⟩
  have seen : keep.site prior ∈ Set.range keep.site := ⟨prior,rfl⟩
  change (if here : keep.site prior ∈ Set.range keep.site then
    (Classical.choose here : {c : S // c ∉ edited}).val else old.root) = s.val
  rw [dite_eq_left seen]
  exact congrArg Subtype.val (keep.site.injective (Classical.choose_spec seen))

private theorem transport_connected {U V : Type} {src : U → U → Prop} {dst : V → V → Prop}
    (map : U → V) (edges : ∀ a b, src a b → dst (map a) (map b)) {a b : U} (path : EqvGen src a b) :
    EqvGen dst (map a) (map b) := by
  induction path with
  | rel a b edge => exact .rel _ _ (edges a b edge)
  | refl a => exact .refl _
  | symm a b _ h => exact .symm _ _ h
  | trans a b c _ _ first last => exact .trans _ _ _ first last

theorem forward_connected {edges : Set W}
    (internal : ∀ w ∈ edges, ∀ b, (A.ends.symm (w,b)).1 ∈ old.region) {x y : S}
    (path : NamedEdgeConnected A.tileConnectorGraph.src A.tileConnectorGraph.dst edges x y) :
    NamedEdgeConnected B.tileConnectorGraph.src B.tileConnectorGraph.dst (keep.wire '' edges)
      (old.carrySite keep live x) (old.carrySite keep live y) := by
  apply transport_connected (old.carrySite keep live) ?_ path
  rintro _ _ ⟨w,here,rfl,rfl⟩
  refine ⟨keep.wire w,⟨w,here,rfl⟩,?_,?_⟩
  · have source := internal w here false
    change (B.ends.symm (keep.endName (w,false))).1 =
      old.carrySite keep live (A.ends.symm (w,false)).1
    rw [old.carrySite_apply keep live _ source]
    exact old.moved_owner keep live _ source
  · have target := internal w here true
    change (B.ends.symm (keep.endName (w,true))).1 =
      old.carrySite keep live (A.ends.symm (w,true)).1
    rw [old.carrySite_apply keep live _ target]
    exact old.moved_owner keep live _ target

theorem forward_internal {edges : Set W}
    (internal : ∀ w ∈ edges, ∀ b, (A.ends.symm (w,b)).1 ∈ old.region) :
    keep.wire '' edges ⊆ B.internalWires (old.movedRegion keep live : Set T) := by
  rintro _ ⟨w,here,rfl⟩ b
  have belongs := internal w here b
  change (B.ends.symm (keep.endName (w,b))).1 ∈ old.movedRegion keep live
  rw [old.moved_owner keep live _ belongs]
  exact (old.mem_movedRegion_iff keep live _).mpr ⟨⟨_,belongs⟩,rfl⟩

/-- Reuse the actual paid tile at every surviving COPY site. Only
the connectors internal to this inventory are used for connectivity. -/
def transport : B.MeasuredCopyInventory side := by
  let first := old.movedSites keep live ⟨old.root,old.rootIn⟩
  refine ⟨old.movedRegion keep live,old.movedTile keep live,first.val,first.property,?_⟩
  intro c here
  obtain ⟨u,rfl⟩ := (old.mem_movedRegion_iff keep live _).mp here
  apply ((B.internalTileSubgraph (old.movedRegion keep live : Set T)).reachable_iff_namedEdgeConnected
      first.property).mpr
  let oldEdges := A.internalWires old.region
  have own (w : W) (inside : w ∈ oldEdges) (b : Bool) : (A.ends.symm (w,b)).1 ∈ old.region :=
    inside b
  have route := ((A.internalTileSubgraph (old.region : Set S)).reachable_iff_namedEdgeConnected
    old.rootIn).mp (old.reaches u.val u.property)
  have carried := old.forward_connected keep live own route
  rw [old.carrySite_apply keep live _ old.rootIn,old.carrySite_apply keep live _ u.property] at carried
  exact namedEdgeConnected_mono _ _ (old.forward_internal keep live own) _ _ carried

/-- A site lies in the transported region exactly when it is the kept image of a site of the old
    region. -/
theorem mem_transport_iff (c : T) :
    c ∈ (old.transport keep live).region ↔
      ∃ s : {c : S // c ∈ old.region}, keep.site ⟨s.val,live s.val s.property⟩ = c :=
  old.mem_movedRegion_iff keep live c

/-- Transport keeps the root. -/
theorem transport_root :
    (old.transport keep live).root = keep.site ⟨old.root,live old.root old.rootIn⟩ :=
  rfl

private theorem transport_tile_at (s : {c : S // c ∈ old.region}) :
    (old.transport keep live).tile (old.movedSites keep live s) = old.localTile keep live s := by
  have align {original : {c : S // c ∈ old.region}} (same : original = s)
      (site : old.movedSite keep live original = old.movedSite keep live s) :
      (site ▸ old.localTile keep live original : B.MeasuredCopyTile side (old.movedSite keep live s)) =
        old.localTile keep live s := by
    subst original
    rfl
  exact align ((old.movedSites keep live).symm_apply_apply s) _

variable (law : keep.ReadsCopyTransport)

include law in
/-- An end owner lies in the transported region exactly when the old owner lies in the old region. -/
theorem transport_owner_iff {p : W × Bool} (survives : p.1 ∈ (A.internalWires edited)ᶜ) :
    (B.ends.symm (keep.endName p)).1 ∈ (old.transport keep live).region ↔ (A.ends.symm p).1 ∈ old.region := by
  constructor
  · intro there
    obtain ⟨s,place⟩ := (old.mem_transport_iff keep live _).mp there
    obtain ⟨e,owner,read⟩ := keep.exists_oldMeasuredEnd ⟨s.val,live s.val s.property⟩
      (old.tile s).measured place.symm
    have belongs : (A.ends.symm e).1 ∈ old.region := owner.symm ▸ s.property
    have name : p = e := Prod.ext
      (law.surviving survives (old.survive live e belongs) (congrArg Prod.fst read))
      (congrArg (fun e : Z × Bool => e.2) read)
    exact name.symm ▸ belongs
  · intro here
    rw [old.moved_owner keep live p here]
    exact (old.mem_transport_iff keep live _).mpr ⟨⟨_,here⟩,rfl⟩

include law in
/-- An end is a cut end of the transported region exactly when the old end is a cut end of the old
    region. -/
theorem transport_cutEnd_iff {p : W × Bool} (survives : p.1 ∈ (A.internalWires edited)ᶜ) :
    B.IsCutEnd (old.transport keep live).region (keep.endName p) ↔ A.IsCutEnd old.region p := by
  exact and_congr (old.transport_owner_iff keep live law survives)
    (not_congr (old.transport_owner_iff keep live law (p := (p.1,!p.2)) survives))

include law in
/-- Every port at a surviving COPY tile still comes from its exact old
socket, even when the other end is replaced. -/
theorem exists_oldCutEnd {p : Z × Bool} (cut : B.IsCutEnd (old.transport keep live).region p) :
    ∃ e : W × Bool, A.IsCutEnd old.region e ∧ keep.endName e = p := by
  obtain ⟨s,here⟩ := (old.mem_transport_iff keep live _).mp cut.1
  obtain ⟨e,owner,read⟩ := keep.exists_oldMeasuredEnd ⟨s.val,live s.val s.property⟩
    (old.tile s).measured here.symm
  have owns : (A.ends.symm e).1 ∈ old.region := owner.symm ▸ s.property
  exact ⟨e,(old.transport_cutEnd_iff keep live law (old.survive live e owns)).mp (read ▸ cut),read.symm⟩

/-- A connector tree of untouched wires transports to the retained inventory. -/
theorem ConnectorTree.transport {wires : Set W} (tree : old.ConnectorTree wires)
    (internal : ∀ w ∈ wires, ∀ b, (A.ends.symm (w,b)).1 ∈ old.region) :
    (old.transport keep live).ConnectorTree (keep.wire '' wires) := by
  refine ⟨?_,?_⟩
  · rintro _ ⟨w,used,rfl⟩ cycle
    apply tree.forest w used
    have originalEnd (e : W) (on : e ∈ wires) (b : Bool) :
        old.restoreSite keep (B.ends.symm (keep.endName (e,b))).1 = (A.ends.symm (e,b)).1 := by
      rw [old.moved_owner keep live _ (internal e on b)]
      exact old.restoreSite_apply keep live _
    have step (a b : T) (h : NamedEdgeStep B.tileConnectorGraph.src B.tileConnectorGraph.dst
        (keep.wire '' wires \ {keep.wire w}) a b) :
        NamedEdgeStep A.tileConnectorGraph.src A.tileConnectorGraph.dst (wires \ {w})
          (old.restoreSite keep a) (old.restoreSite keep b) := by
      obtain ⟨_,⟨⟨e,on,rfl⟩,different⟩,rfl,rfl⟩ := h
      exact ⟨e,⟨on,fun eq => different (congrArg keep.wire (Set.mem_singleton_iff.mp eq))⟩,
        (originalEnd e on false).symm,(originalEnd e on true).symm⟩
    have path := transport_connected (old.restoreSite keep) step cycle
    change NamedEdgeConnected A.tileConnectorGraph.src A.tileConnectorGraph.dst (wires \ {w})
      (old.restoreSite keep (B.ends.symm (keep.endName (w,false))).1)
      (old.restoreSite keep (B.ends.symm (keep.endName (w,true))).1) at path
    rwa [originalEnd w used false,originalEnd w used true] at path
  · intro t here
    obtain ⟨s,name⟩ := (old.mem_transport_iff keep live _).mp here
    have route := old.forward_connected keep live internal (tree.spans s.val s.property)
    rw [old.carrySite_apply keep live _ old.rootIn,old.carrySite_apply keep live _ s.property] at route
    exact name ▸ route

/-- Transporting a copy patch preserves the product of its scales over the region. -/
theorem scaleProduct_transport :
    (∏ c ∈ (old.transport keep live).region, (old.transport keep live).scale c) = ∏ c ∈ old.region, old.scale c := by
  symm
  apply Finset.prod_bij (fun s here => keep.site ⟨s,live s here⟩)
  · exact fun s here => (old.mem_transport_iff keep live _).mpr ⟨⟨s,here⟩,rfl⟩
  · intro a ha b hb same
    exact congrArg Subtype.val (keep.site.injective same)
  · intro c here
    obtain ⟨s,read⟩ := (old.mem_transport_iff keep live _).mp here
    exact ⟨s.val,s.property,read⟩
  · intro s here
    let dest := old.movedSites keep live ⟨s,here⟩
    change old.scale s = (old.transport keep live).scale dest.val
    have kept : dest.val ∈ (old.transport keep live).region := dest.property
    simp only [scale,dite_eq_left here,dite_eq_left kept]
    exact (congrArg MeasuredCopyTile.scale (old.transport_tile_at keep live ⟨s,here⟩)).symm

/-- Neutral tiles transport to the retained inventory. -/
theorem HasNeutralTiles.transport (neutral : old.HasNeutralTiles) :
    (old.transport keep live).HasNeutralTiles := by
  intro c
  obtain ⟨s,rfl⟩ := (old.movedSites keep live).surjective c
  rw [old.transport_tile_at keep live s]
  exact neutral s

/-- A packing transports to the retained inventory. -/
theorem HasPacking.transport {width : ℕ} (packed : old.HasPacking width) :
    (old.transport keep live).HasPacking width := by
  obtain ⟨piece,neutral,value⟩ := packed
  refine ⟨piece,neutral,?_⟩
  intro pins
  rw [value,old.scaleProduct_transport keep live]

section Rotation

variable [Finite W] [Finite Z]

include law in
/-- The transported rotation row is the old row with renamed ends. -/
theorem transport_rotationRow (s : {c : S // c ∈ old.region}) :
    (old.transport keep live).measuredRotation.row (keep.site ⟨s.val,live s.val s.property⟩) =
      (old.measuredRotation.row s.val).map keep.endName := by
  let dest := old.movedSites keep live s
  change (old.transport keep live).measuredRotation.row dest.val = _
  have on : dest.val ∈ (old.transport keep live).region := dest.property
  rw [(old.transport keep live).measuredRotation_atSite _ on,old.measuredRotation_atSite _ s.property]
  change ((old.transport keep live).tile dest).ribbonRow = _
  rw [old.transport_tile_at keep live s]
  have room : (old.localTile keep live s).measured.room = (old.tile s).measured.room :=
    law.room ⟨s.val,live s.val s.property⟩ (old.tile s).measured
  have sockets : (old.localTile keep live s).socketRow = (old.tile s).socketRow.map keep.endName := by
    rw [MeasuredCopyTile.socketRow,MeasuredCopyTile.socketRow,List.map_ofFn]
    apply congrArg List.ofFn
    funext j
    exact keep.atPin ⟨s.val,live s.val s.property⟩ (old.tile s).measured j
  unfold MeasuredCopyTile.ribbonRow
  rw [room,sockets]
  split
  · simp only [List.map_map]
    rfl
  · simp only [List.map_reverse,List.map_map]
    rfl

omit [Finite W] [Finite Z] in
include live in
private theorem dart_survives (d : Dart W) (inCopy : (A.tileConnectorGraph.dartPair d).1 ∈ old.region) :
    d.1 ∈ (A.internalWires edited)ᶜ := by
  rcases d with ⟨w,b⟩
  cases b
  · exact old.survive live (w,true) inCopy
  · exact old.survive live (w,false) inCopy

omit [Finite W] [Finite Z] in
private theorem dart_movedOwner (d : Dart W) (inCopy : (A.tileConnectorGraph.dartPair d).1 ∈ old.region) :
    (B.tileConnectorGraph.dartPair (keep.endName d)).1 =
      keep.site ⟨(A.tileConnectorGraph.dartPair d).1,live _ inCopy⟩ := by
  rcases d with ⟨w,b⟩
  cases b
  · exact old.moved_owner keep live (w,true) inCopy
  · exact old.moved_owner keep live (w,false) inCopy

omit [Finite W] [Finite Z] in
include law in
theorem endName_injOn {p r : W × Bool} (left : p.1 ∈ (A.internalWires edited)ᶜ)
    (right : r.1 ∈ (A.internalWires edited)ᶜ) (same : keep.endName p = keep.endName r) : p = r :=
  Prod.ext (law.surviving left right (congrArg Prod.fst same)) (congrArg (fun e : Z × Bool => e.2) same)

omit [Finite W] [Finite Z] in
include live law in
private theorem dartRow_nodup {row : List (Dart W)} (distinct : row.Nodup)
    (inside : ∀ d ∈ row, (A.tileConnectorGraph.dartPair d).1 ∈ old.region) : (row.map keep.endName).Nodup :=
  distinct.map_on fun a ha b hb => endName_injOn keep law
    (old.dart_survives live a (inside a ha)) (old.dart_survives live b (inside b hb))

include law in
set_option maxRecDepth 3500 in
/-- The return only reads flags on paid COPY tiles. The old and new
turns agree at each of those flags using the surviving wire names. -/
theorem transport_firstReturn (edges : Set W)
    (internal : ∀ w ∈ edges, ∀ b, (A.ends.symm (w,b)).1 ∈ old.region)
    (word : List (Dart W)) (unique : word.Nodup)
    (inCopy : ∀ d ∈ word, (A.tileConnectorGraph.dartPair d).1 ∈ old.region)
    (walk : FirstReturnOnMarked (old.measuredRotation.rotation * selectedRibbonMate edges)
      {d | d ∈ word} word.formPerm) :
    let kept := old.transport keep live
    let row := word.map keep.endName
    FirstReturnOnMarked (kept.measuredRotation.rotation * selectedRibbonMate (keep.wire '' edges))
      {d | d ∈ row} row.formPerm := by
  intro kept row
  let src := old.measuredRotation.rotation * selectedRibbonMate edges
  let dst := kept.measuredRotation.rotation * selectedRibbonMate (keep.wire '' edges)
  let scope := (old.region : Set S)
  have closed (w : W) (on : w ∈ edges) :
      A.tileConnectorGraph.src w ∈ scope ↔ A.tileConnectorGraph.dst w ∈ scope :=
    iff_of_true (internal w on false) (internal w on true)
  have stays (d : Dart W) (inside : (A.tileConnectorGraph.dartPair d).1 ∈ scope) :
      (A.tileConnectorGraph.dartPair (src d)).1 ∈ scope :=
    (selectedRibbonRotation_stays old.measuredRotation edges scope closed d).mpr inside
  have spin (d : Dart W) (inside : (A.tileConnectorGraph.dartPair d).1 ∈ scope) :
      keep.endName (old.measuredRotation.rotation d) = kept.measuredRotation.rotation (keep.endName d) := by
    let c := (A.tileConnectorGraph.dartPair d).1
    have there : d ∈ old.measuredRotation.row c := (old.measuredRotation.mem c d).mpr rfl
    have owns (e : Dart W) (present : e ∈ old.measuredRotation.row c) :
        (A.tileConnectorGraph.dartPair e).1 ∈ old.region :=
      ((old.measuredRotation.mem c e).mp present).symm ▸ inside
    have distinct := old.dartRow_nodup keep live law (old.measuredRotation.nodup c) owns
    have rowAt := old.transport_rotationRow keep live law ⟨c,inside⟩
    change kept.measuredRotation.row (keep.site ⟨c,live c inside⟩) =
      (old.measuredRotation.row c).map keep.endName at rowAt
    rw [RotationRows.rotation_apply,RotationRows.rotation_apply,old.dart_movedOwner keep live d inside,rowAt]
    exact (formPerm_map_apply_of_mem (old.measuredRotation.row c) keep.endName distinct d there).symm
  have flip (d : Dart W) (inside : (A.tileConnectorGraph.dartPair d).1 ∈ scope) :
      keep.endName (selectedRibbonMate edges d) = selectedRibbonMate (keep.wire '' edges) (keep.endName d) := by
    have picked : keep.wire d.1 ∈ keep.wire '' edges ↔ d.1 ∈ edges := by
      constructor
      · rintro ⟨w,on,same⟩
        exact (law.surviving (old.survive live (w,false) (internal w on false))
          (old.dart_survives live d inside) same) ▸ on
      · exact fun on => ⟨d.1,on,rfl⟩
    rw [selectedRibbonMate_apply,selectedRibbonMate_apply]
    change keep.endName (if d.1 ∈ edges then (d.1,!d.2) else d) =
      (if keep.wire d.1 ∈ keep.wire '' edges then ((keep.endName d).1,!(keep.endName d).2) else keep.endName d)
    by_cases on : d.1 ∈ edges
    · rw [ite_eq_left on,ite_eq_left (picked.mpr on)]
      rfl
    · rw [ite_eq_right on,ite_eq_right (fun onNew => on (picked.mp onNew))]
  have step (d : Dart W) (inside : (A.tileConnectorGraph.dartPair d).1 ∈ scope) :
      keep.endName (src d) = dst (keep.endName d) := by
    change keep.endName ((old.measuredRotation.rotation * selectedRibbonMate edges) d) =
      (kept.measuredRotation.rotation * selectedRibbonMate (keep.wire '' edges)) (keep.endName d)
    rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,← flip d inside]
    apply spin
    have here := stays d inside
    change (A.tileConnectorGraph.dartPair ((old.measuredRotation.rotation * selectedRibbonMate edges) d)).1 ∈
        scope at here
    rwa [Equiv.Perm.mul_apply,RotationRows.rotation_host] at here
  have through (d : Dart W) (inside : (A.tileConnectorGraph.dartPair d).1 ∈ scope) (n : ℕ) :
      (A.tileConnectorGraph.dartPair ((src ^ n) d)).1 ∈ scope ∧
      (dst ^ n) (keep.endName d) = keep.endName ((src ^ n) d) := by
    induction n with
    | zero => exact ⟨by simpa only [pow_zero,Equiv.Perm.one_apply] using inside,by simp only [pow_zero,Equiv.Perm.one_apply]⟩
    | succ n ih =>
      rw [pow_succ',pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply]
      exact ⟨stays _ ih.1,(congrArg dst ih.2).trans (step _ ih.1).symm⟩
  change FirstReturnOnMarked dst {d | d ∈ row} row.formPerm
  intro named on_row
  obtain ⟨d,seen,rfl⟩ := List.mem_map.mp on_row
  obtain ⟨length,positive,finish,avoid⟩ := walk d seen
  have inside := inCopy d seen
  have distinct := old.dartRow_nodup keep live law unique inCopy
  refine ⟨length,positive,?_,?_⟩
  · rw [(through d inside length).2,finish]
    exact (formPerm_map_apply_of_mem word keep.endName distinct d seen).symm
  · intro k active early hit
    obtain ⟨mark,onWord,same⟩ := List.mem_map.mp hit
    obtain ⟨within,read⟩ := through d inside k
    have eq := endName_injOn keep law (old.dart_survives live _ (inCopy mark onWord))
      (old.dart_survives live _ within) (same.trans read)
    exact avoid k active early (eq ▸ onWord)

include law in
/-- Reuse the same connector tree and measured rotation on the untouched tiles. -/
def OrderedContour.transport {positive : Bool} {names : List (W × Bool)}
    (order : old.OrderedContour positive names) :
    (old.transport keep live).OrderedContour positive (names.map keep.endName) := by
  refine {
    wires := keep.wire '' order.wires
    internal := fun w on b => old.forward_internal keep live order.internal on b
    tree := ConnectorTree.transport old keep live order.tree order.internal
    owns := ?_
    distinct := order.distinct.map_on (fun a ha b hb => endName_injOn keep law
      (old.survive live a (order.owns a ha)) (old.survive live b (order.owns b hb)))
    read := ?_ }
  · intro q appears
    obtain ⟨p,here,rfl⟩ := List.mem_map.mp appears
    exact (old.transport_owner_iff keep live law (old.survive live p (order.owns p here))).mpr (order.owns p here)
  · let basic := names.map nativeSocketDart
    let written := if positive then basic else basic.reverse
    have owns (d : Dart W) (present : d ∈ written) : (A.tileConnectorGraph.dartPair d).1 ∈ old.region := by
      apply order.flags_owned
      cases positive
      · exact List.mem_reverse.mp present
      · exact present
    have simple : written.Nodup := by
      have distinct : basic.Nodup := order.distinct.map nativeSocketDart_involutive.injective
      cases positive
      · exact List.nodup_reverse.mpr distinct
      · exact distinct
    have read := old.transport_firstReturn keep live law order.wires order.internal written simple owns order.read
    have renamed : (names.map keep.endName).map nativeSocketDart = basic.map keep.endName := by
      simp only [basic,List.map_map]
      rfl
    dsimp only at read ⊢
    rw [renamed]
    cases positive
    · simpa only [written,Bool.false_eq_true,ite_false,List.map_reverse] using read
    · exact read

/-- The measured COPY keeps its original oriented contour and paid packing. -/
def PackedNeutralOrderedContour.transport {positive : Bool} {names : List (W × Bool)}
    (order : old.PackedNeutralOrderedContour positive names) :
    (old.transport keep live).PackedNeutralOrderedContour positive (names.map keep.endName) := by
  refine ⟨⟨OrderedContour.transport old keep live law order.contour,
      HasNeutralTiles.transport old keep live order.neutral⟩, ?_⟩
  rw [List.length_map]
  exact HasPacking.transport old keep live order.packing

end Rotation

end MeasuredCopyInventory

namespace MeasuredCopyBoundary

variable {arms : ℕ} (old : A.MeasuredCopyBoundary side arms)
  (keep : RetainedMeasuredFactors A B edited) (live : ∀ s ∈ old.inventory.region, s ∉ edited)
  (law : keep.ReadsCopyTransport)

theorem onCut (i : Option (Fin arms)) : A.IsCutEnd old.inventory.region (old.name i) :=
  old.at_name i ▸ cutSocket_isCutEnd (old.order i)

/-- Keep the old named anchor and every arm in the complete cut census. -/
def transport : B.MeasuredCopyBoundary side arms := by
  let kept := old.inventory.transport keep live
  let names := keep.endName ∘ old.name
  have intact (i : Option (Fin arms)) : (old.name i).1 ∈ (A.internalWires edited)ᶜ :=
    old.inventory.survive live _ (old.onCut i).1
  refine MeasuredCopyBoundary.ofCensus kept names ?_ ?_ ?_
  · intro a b same
    have named := MeasuredCopyInventory.endName_injOn keep law (intact a) (intact b) same
    apply old.order.injective
    apply A.cutSocketNames_injective (old.inventory.region : Set S)
    exact (old.at_name a).trans (named.trans (old.at_name b).symm)
  · intro p
    constructor
    · intro cut
      obtain ⟨e,oldCut,read⟩ := old.inventory.exists_oldCutEnd keep live law cut
      let i := old.order.symm oldCut.socket
      have atI : old.name i = e := by
        have ends := old.at_name i
        have which : old.order i = oldCut.socket := old.order.apply_symm_apply _
        rw [which] at ends
        exact ends.symm
      exact ⟨i,(congrArg keep.endName atI).trans read⟩
    · rintro ⟨i,rfl⟩
      exact (old.inventory.transport_cutEnd_iff keep live law (intact i)).mpr (old.onCut i)
  · change (B.ends.symm (keep.endName (old.name none))).1 = kept.root
    rw [show kept.root = _ from old.inventory.transport_root keep live]
    exact (old.inventory.moved_owner keep live _ (old.onCut none).1).trans
      (congrArg keep.site (Subtype.ext old.rootAt))

end MeasuredCopyBoundary
end SymPlGH.TwoSorted.NativeSeamPlacement
