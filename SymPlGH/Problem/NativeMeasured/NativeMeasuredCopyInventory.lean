module

public import SymPlGH.Problem.NativeMeasured.NativeMeasuredCopyFootprint
public import SymPlGH.Problem.NativeMeasured.NativeMeasuredCopyDelta
public import SymPlGH.Problem.Native.NativeRetainedWedgeSupport

/-!
# Measured COPY tiles and their named connected scope
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.NativeSeamPlacement

open SymPlGH.Source.MapCode Set
open scoped Classical

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {Site Wire : Type} {Port : Site → Type}
  {A : NativeSeamPlacement R Port Wire} {side : Bool}

/-- The exact measured tile and its intrinsic paid equality tensor. -/
structure MeasuredCopyTile (A : NativeSeamPlacement R Port Wire) (side : Bool) (site : Site) where
  arity : ℕ
  word : Fin arity → Bool
  gadget : ResidueBoundaryGadget R word
  measured : A.MeasuredFactor site gadget
  uniform : ∀ i, word i = side
  scale : P.field.Kˣ
  delta : ∀ colour : Fin arity → Fin q,
    gadget.tensor (cyclicShoreColour side ∘ colour) =
      if ∀ i j, colour i = colour j then (scale : P.field.K) else 0

namespace MeasuredCopyTile

variable {site : Site} (tile : A.MeasuredCopyTile side site)

include tile in
/-- Every seam port of a site is on the inventory's side. -/
theorem grade (p : Port site) : A.shore (A.seam site p) = side := by
  obtain ⟨i,rfl⟩ := tile.measured.order.surjective p
  exact (congrFun tile.measured.typed i).symm.trans (tile.uniform i)

/-- The socket tensor of a copy piece is its tile scale when all socket colours agree, and 0
    otherwise. -/
theorem at_sockets (colour : Port site → Fin q) :
    (A.pieces site).socketTensor (cyclicShoreColour side ∘ colour) =
      if ∀ p r, colour p = colour r then (tile.scale : P.field.K) else 0 := by
  rw [tile.measured.tensor]
  exact (tile.delta (colour ∘ tile.measured.order)).trans
    (if_congr (by
      constructor
      · intro equal p r
        obtain ⟨i,rfl⟩ := tile.measured.order.surjective p
        obtain ⟨j,rfl⟩ := tile.measured.order.surjective r
        exact equal i j
      · exact fun equal i j => equal _ _) rfl rfl)

/-- Keep the actual old gadget and room when another tile is refined. -/
def retain {T Z : Type} {New : T → Type} {B : NativeSeamPlacement R New Z} {edited : Set Site}
    (keep : RetainedFactors A B edited) (live : site ∉ edited) : B.MeasuredCopyTile side (keep.site ⟨site,live⟩) where
  arity := tile.arity
  word := tile.word
  gadget := tile.gadget
  measured := keep.factor ⟨site,live⟩ tile.measured
  uniform := tile.uniform
  scale := tile.scale
  delta := tile.delta

omit tile in
/-- Build an inventory entry from the exact paid tensor at the
original measured socket order. -/
def ofMeasured {n : ℕ} {word : Fin n → Bool} {G : ResidueBoundaryGadget R word}
    (F : A.MeasuredFactor site G) (typed : ∀ i, word i = side) (price : P.field.Kˣ)
    (read : ∀ colour : Port site → Fin q, (A.pieces site).socketTensor (cyclicShoreColour side ∘ colour) =
      if ∀ p r, colour p = colour r then (price : P.field.K) else 0) : A.MeasuredCopyTile side site where
  arity := n
  word := word
  gadget := G
  measured := F
  uniform := typed
  scale := price
  delta := by
    intro colour
    let pin := colour ∘ F.order.symm
    have same : (cyclicShoreColour side ∘ pin) ∘ F.order = cyclicShoreColour side ∘ colour := by
      funext i
      simp only [Function.comp_apply,pin,Equiv.symm_apply_apply]
    rw [← same,← F.tensor]
    exact (read pin).trans (if_congr (by
      constructor
      · intro equal i j
        exact (by simpa only [pin,Function.comp_apply,Equiv.symm_apply_apply]
          using equal (F.order i) (F.order j))
      · exact fun equal p r => equal _ _) rfl rfl)

end MeasuredCopyTile

local notation "owner[" p "]" => (A.ends.symm (p)).1

/-- A finite connected inventory on the actual native placement.
Each included room carries its original paid equality tile. -/
structure MeasuredCopyInventory (A : NativeSeamPlacement R Port Wire) (side : Bool) where
  region : Finset Site
  tile : ∀ s : {s : Site // s ∈ region}, A.MeasuredCopyTile side s.val
  root : Site
  rootIn : root ∈ region
  reaches : ∀ c ∈ region, (A.internalTileSubgraph (region : Set Site)).Reachable root c

namespace MeasuredCopyInventory

variable (old : A.MeasuredCopyInventory side)

omit old in
/-- Use the same inventory at a single newly mounted COPY tile. -/
def single {site : Site} (copy : A.MeasuredCopyTile side site) : A.MeasuredCopyInventory side where
  region := {site}
  tile s := (Finset.mem_singleton.mp s.property).symm ▸ copy
  root := site
  rootIn := Finset.mem_singleton_self _
  reaches c present := by
    have same : c = site := Finset.mem_singleton.mp present
    subst c
    exact .refl _ present

/-- The selected tile disks of the inventory. -/
def disks : A.SelectedTileDisks (old.region : Set Site) :=
  SelectedTileDisks.ofMeasuredFactors A (old.region : Set Site) (fun c => (old.tile c).arity)
    (fun c => (old.tile c).word) (fun c => (old.tile c).gadget) (fun c => (old.tile c).measured)

/-- The scale of a site. -/
def scale (c : Site) : P.field.Kˣ :=
  if present : c ∈ old.region then (old.tile ⟨c,present⟩).scale else 1

/-- Read the full paid COPY-region tensor on the exact cut socket. -/
theorem paid [Fintype Site] [Fintype Wire] (pin : A.CutSocket (old.region : Set Site))
    (atRoot : owner[(pin.val.1.val,pin.val.2)] = old.root) : PaidCopyRegion pin side old.scale := by
  apply PaidCopyRegion.of_internal_tile_subgraph
  · intro c present
    change (A.internalTileSubgraph (old.region : Set Site)).Reachable owner[(pin.val.1.val,pin.val.2)] c
    rw [atRoot]
    exact old.reaches c present
  · exact fun c used p => (old.tile ⟨c,used⟩).grade p
  · intro c used colour
    first | rw [scale,dite_eq_left used] | (rw [scale]; dsimp only; rw [dite_eq_left used])
    exact (old.tile ⟨c,used⟩).at_sockets colour

theorem reaches_in_larger {first last : Site} {small large : Set Site}
    (included : small ⊆ large) (path : (A.internalTileSubgraph small).Reachable first last) :
    (A.internalTileSubgraph large).Reachable first last :=
  reachable_mono (S := A.internalTileSubgraph small) (T := A.internalTileSubgraph large)
    included (fun _ used b => included (used b)) path

/-- Join two inventories along their actual connector.
The edge joins their named endpoint owners, regardless of direction. -/
def join (next : A.MeasuredCopyInventory side)
    (p r : Wire × Bool) (mate : r = (p.1,!p.2))
    (left : owner[p] ∈ old.region) (right : owner[r] ∈ next.region) : A.MeasuredCopyInventory side := by
  let all := old.region ∪ next.region
  have first (c : Site) (used : c ∈ old.region) : c ∈ all := Finset.mem_union_left _ used
  have last (c : Site) (used : c ∈ next.region) : c ∈ all := Finset.mem_union_right _ used
  have join := A.internalTileSubgraph_across (chosen := (all : Set Site)) mate (first _ left) (last _ right)
  have rootToNext : (A.internalTileSubgraph (all : Set Site)).Reachable old.root next.root :=
    (reaches_in_larger (fun _ u => first _ u) (old.reaches _ left)).trans
      (join.trans (reaches_in_larger (fun _ u => last _ u) (reachable_symm (next.reaches _ right))))
  refine {
    region := all
    tile := fun s =>
      if seen : s.val ∈ old.region then old.tile ⟨s.val,seen⟩
      else next.tile ⟨s.val,(Finset.mem_union.mp s.property).resolve_left seen⟩
    root := old.root
    rootIn := first _ old.rootIn
    reaches := ?_ }
  intro c used
  rcases Finset.mem_union.mp used with here | there
  · exact reaches_in_larger (fun _ h => first _ h) (old.reaches c here)
  · exact rootToNext.trans (reaches_in_larger (fun _ h => last _ h) (next.reaches c there))

section Retain

variable {S W : Type} {Outer : S → Type} {B : NativeSeamPlacement R Outer W}
  {edited : Set Site} (keep : RetainedFactors A B edited) (live : ∀ s ∈ old.region, s ∉ edited)

def carriedSite (s : {s : Site // s ∈ old.region}) : S := keep.site ⟨s.val,live s.val s.property⟩

def carriedRegion : Finset S :=
  old.region.attach.map ⟨old.carriedSite keep live,fun _ _ same =>
    Subtype.ext (congrArg (fun t : {s : Site // s ∉ edited} => t.val) (keep.site.injective same))⟩

theorem carriedRegion_mem (s : {s : Site // s ∈ old.region}) :
    old.carriedSite keep live s ∈ old.carriedRegion keep live :=
  Finset.mem_map.mpr ⟨s,Finset.mem_attach _ _,rfl⟩

theorem carried_reach (ports : keep.ReadsPorts) {u v : Site}
    (path : (A.internalTileSubgraph (old.region : Set Site)).Reachable u v) :
    ∀ hu hv, (B.internalTileSubgraph (old.carriedRegion keep live : Set S)).Reachable
      (old.carriedSite keep live ⟨u,hu⟩) (old.carriedSite keep live ⟨v,hv⟩) := by
  have atWire (w : Wire) (used : w ∈ A.internalWires (old.region : Set Site)) (b : Bool) :
      (B.ends.symm (keep.wire w,b)).1 = old.carriedSite keep live ⟨owner[(w,b)],used b⟩ :=
    keep.owner_atEndName ports (w,b) (live _ (used b))
  have across (w : Wire) (used : w ∈ A.internalWires (old.region : Set Site)) :
      (B.internalTileSubgraph (old.carriedRegion keep live : Set S)).Reachable
        (old.carriedSite keep live ⟨owner[(w,false)],used false⟩)
        (old.carriedSite keep live ⟨owner[(w,true)],used true⟩) := by
    have wire : keep.wire w ∈ B.internalWires (old.carriedRegion keep live : Set S) :=
      fun b => atWire w used b ▸ old.carriedRegion_mem keep live ⟨_,used b⟩
    have along : (B.internalTileSubgraph (old.carriedRegion keep live : Set S)).Reachable
      (B.ends.symm (keep.wire w,false)).1 (B.ends.symm (keep.wire w,true)).1 := .forward _ wire
    rw [atWire w used false,atWire w used true] at along
    exact along
  have canEnd {a b : Site} (walk : (A.internalTileSubgraph (old.region : Set Site)).Reachable a b) :
      b ∈ old.region := by
    induction walk with
    | refl _ atSite => exact atSite
    | forward w used => exact used true
    | backward w used => exact used false
    | trans _ _ _ final => exact final
  induction path with
  | refl c used => exact fun _ _ => .refl _ (old.carriedRegion_mem keep live ⟨c,used⟩)
  | forward w used => exact fun _ _ => across w used
  | backward w used => exact fun _ _ => reachable_symm (across w used)
  | trans first _ firstRead lastRead =>
    intro left right
    exact (firstRead left (canEnd first)).trans (lastRead (canEnd first) right)

/-- A disjoint measured expansion keeps all actual COPY tiles and
all the directed connectors of their selected footprint. -/
def retain (ports : keep.ReadsPorts) : B.MeasuredCopyInventory side where
  region := old.carriedRegion keep live
  tile c := by
    have existsRead := Finset.mem_map.mp c.property
    let s := existsRead.choose
    have read : old.carriedSite keep live s = c.val := existsRead.choose_spec.2
    exact read ▸ (old.tile s).retain keep (live s.val s.property)
  root := old.carriedSite keep live ⟨old.root,old.rootIn⟩
  rootIn := old.carriedRegion_mem keep live _
  reaches c present := by
    obtain ⟨s,_,rfl⟩ := Finset.mem_map.mp present
    exact old.carried_reach keep live ports (old.reaches s.val s.property) old.rootIn s.property

/-- Every used site of the old region is retained. -/
theorem retain_mem (ports : keep.ReadsPorts) (s : Site) (used : s ∈ old.region) :
    keep.site ⟨s,live s used⟩ ∈ (old.retain keep live ports).region :=
  old.carriedRegion_mem keep live ⟨s,used⟩

end Retain

end MeasuredCopyInventory
end SymPlGH.TwoSorted.NativeSeamPlacement
