module

public import SymPlGH.Problem.NativeSeam.NativeSeamDrawnTreeCut
public import SymPlGH.Problem.Body.BodySpanningForest
public import SymPlGH.Problem.NativeMeasured.NativeMeasuredFactor
public import SymPlGH.Problem.RadialVertexStar
public import SymPlGH.Source.Checkerboard.CheckerboardLiveTrackConnected

/-!
# The selected tile disks and their original connector occurrences
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.NativeSeamPlacement

open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing SymPlGH.Source Set unitInterval
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {Site Wire : Type} {Port : Site → Type} (A : NativeSeamPlacement R Port Wire)
  (chosen : Set Site)

local notation "Tile" => {s : Site // s ∈ chosen}
local notation "End" => Wire × Bool
local notation "endSite" => fun e : End => (A.ends.symm e).1
local notation "endPoint" => fun atEnd : End => A.drawing.point (.inl atEnd)
local notation "Spoke" => {e : End // (endSite) e ∈ chosen}

/-- Each chosen tile has a disk inside its placed region with the
actual named connector ends on the rim. -/
structure SelectedTileDisks where
  room : Tile → Plane ≃ₜ Plane
  fits : ∀ s : Tile, homeomorphicClosedDisk (room s) ⊆ A.placement.region s.val
  portOn : ∀ e : Spoke, (endPoint) e.val ∈ frontier (homeomorphicClosedDisk (room ⟨(endSite) e.val,e.property⟩))

/-- The placed tiles are the vertices. Each original connector names its
two actual tile owners, in its original direction. -/
def tileConnectorGraph : MultiGraph Site Wire where
  src w := (A.ends.symm (w,false)).1
  dst w := (A.ends.symm (w,true)).1

/-- The selected macro tiles have one hub and one radial edge per
actual port. All original wires, including those outside the cut, keep
their separate occurrences and their exact old endpoints. -/
def selectedTileGraph : MultiGraph (Tile ⊕ End) (Spoke ⊕ Wire) where
  src
    | .inl e => .inl ⟨(endSite) e.val,e.property⟩
    | .inr w => .inr (w,false)
  dst
    | .inl e => .inr e.val
    | .inr w => .inr (w,true)

namespace SelectedTileDisks

variable {A chosen} (B : A.SelectedTileDisks chosen)

local notation "disk[" s "]" => homeomorphicClosedDisk (B.room s)
local notation "hub[" s "]" => roundDiskChart (B.room s) 0
local notation "site[" p "]" => (⟨(endSite) (p).val,(p).property⟩ : Tile)
local notation "V" => Tile ⊕ End
local notation "E" => Spoke ⊕ Wire

private theorem disjoint : Pairwise fun s t => Disjoint (disk[s]) (disk[t]) :=
  fun _ _ different =>
    (A.placement.separated _ _ (fun eq => different (Subtype.ext eq))).mono (B.fits _) (B.fits _)

private theorem segment_clear (w : Wire) (t : I) (live : Inside t) (s : Tile) :
    A.placement.connector w t ∉ disk[s] :=
  fun within => A.placement.avoid_pieces w t live s.val (B.fits s within)

private theorem namedPort_injective : Function.Injective (endPoint) :=
  fun _ _ same => Sum.inl.inj (A.drawing.point_injective same)

private theorem port_in_region (e : End) :
    (endPoint) e ∈ A.placement.region ((endSite) e) := by
  rcases e with ⟨w,b⟩
  change A.drawing.point (.inl (w,b)) ∈ A.placement.region (A.ends.symm (w,b)).1
  rw [A.drawing_point_end]
  exact A.placement.points _ _

private def star (s : Tile) :
    ProperVertexStar {e : End // (endSite) e = s.val} (B.room s) (hub[s]) (fun e => (endPoint) e.val) :=
  ProperVertexStar.radial (B.room s) (fun e => (endPoint) e.val) (fun e => by
    let port : Spoke := ⟨e.val,e.property.symm ▸ s.property⟩
    let owner := (site[port])
    have live : (endPoint) e.val ∈ frontier (disk[owner]) := B.portOn port
    have read : owner = s := Subtype.ext e.property
    rwa [read] at live)
    (fun _ _ same => Subtype.ext (namedPort_injective same))

def arm (s : Tile) (e : End) : Path (hub[s]) ((endPoint) e) :=
  roundDiskChord (B.room s) (hub[s]) ((endPoint) e)

private theorem arm_inside (e : Spoke) (t : I) (early : t < 1) :
    B.arm (site[e]) e.val t ∈ interior (disk[site[e]]) :=
  (B.star (site[e])).inside ⟨e.val,rfl⟩ t early

private theorem hub_inside (s : Tile) : (hub[s]) ∈ interior (disk[s]) :=
  (B.star s).rootInside

private theorem end_avoids_interior (s : Tile) (e : End) :
    (endPoint) e ∉ interior (disk[s]) := by
  intro hit
  by_cases same : (endSite) e = s.val
  · have atRim := B.portOn ⟨e,same.symm ▸ s.property⟩
    have atSite : (⟨(endSite) e,same.symm ▸ s.property⟩ : Tile) = s := Subtype.ext same
    exact (atSite ▸ atRim).2 hit
  · exact disjoint_left.mp (A.placement.separated _ _ (Ne.symm same))
      (B.fits s (interior_subset hit)) (port_in_region e)

def point : V → Plane
  | .inl s => hub[s]
  | .inr e => (endPoint) e

theorem point_injective : Function.Injective B.point := by
  rintro (s|e) (t|f) same
  · change (hub[s]) = (hub[t]) at same
    by_contra distinct
    have inBoth : (hub[s]) ∈ disk[t] := by rw [same]; exact interior_subset (B.hub_inside t)
    exact disjoint_left.mp (B.disjoint (fun h => distinct (congrArg Sum.inl h)))
      (interior_subset (B.hub_inside s)) inBoth
  · change (hub[s]) = (endPoint) f at same
    exact ((B.end_avoids_interior s f) (same ▸ B.hub_inside s)).elim
  · change (endPoint) e = (hub[t]) at same
    exact ((B.end_avoids_interior t e) (same.symm ▸ B.hub_inside t)).elim
  · exact congrArg Sum.inr (namedPort_injective same)

def curve : E → C(I,Plane)
  | .inl e => (B.arm (site[e]) e.val).toContinuousMap
  | .inr w => A.placement.connector w

private theorem same_arm (s : Tile) {e f : End} (left : (endSite) e = s.val) (right : (endSite) f = s.val)
    (t u : I) (live : Inside t) (same : B.arm s e t = B.arm s f u) : e = f ∧ t = u := by
  let a : {e : End // (endSite) e = s.val} := ⟨e,left⟩
  let b : {e : End // (endSite) e = s.val} := ⟨f,right⟩
  let S := B.star s
  have hit : S.arm a t = S.arm b u := same
  by_cases named : a = b
  · exact ⟨congrArg Subtype.val named,S.simple a (named.symm ▸ hit)⟩
  · have atHub := S.apart named (show S.arm a t ∈ range (S.arm a) ∩ range (S.arm b) from
      ⟨mem_range_self t,⟨u,hit.symm⟩⟩)
    have eq : S.arm a t = S.arm a 0 := (mem_singleton_iff.mp atHub).trans (S.arm a).source.symm
    exact (live.1.ne' (congrArg Subtype.val (S.simple a eq))).elim

theorem interior_injective (e f : E) (t u : I) (live : Inside t) (next : Inside u)
    (same : B.curve e t = B.curve f u) : e = f ∧ t = u := by
  rcases e with e|e <;> rcases f with f|f
  · change B.arm (site[e]) e.val t = B.arm (site[f]) f.val u at same
    by_cases owner : (site[e]) = (site[f])
    · have this := B.same_arm (site[e]) rfl (congrArg Subtype.val owner.symm) t u live (owner.symm ▸ same)
      exact ⟨congrArg Sum.inl (Subtype.ext this.1),this.2⟩
    · exact (disjoint_left.mp (B.disjoint owner) (interior_subset (B.arm_inside e t live.2))
        (same ▸ interior_subset (B.arm_inside f u next.2))).elim
  · exact (B.segment_clear f u next (site[e]) (same ▸ interior_subset (B.arm_inside e t live.2))).elim
  · exact (B.segment_clear e t live (site[f]) (same.symm ▸ interior_subset (B.arm_inside f u next.2))).elim
  · obtain ⟨rfl,clock⟩ := A.placement.separate_connectors e f t u live next same
    exact ⟨rfl,clock⟩

theorem interior_avoids (e : E) (t : I) (live : Inside t) (v : V) :
    B.curve e t ≠ B.point v := by
  rcases e with e | e <;> rcases v with s | p
  · intro same
    change B.arm (site[e]) e.val t = (hub[s]) at same
    by_cases here : (site[e]) = s
    · have hit : B.arm (site[e]) e.val t = B.arm (site[e]) e.val 0 := by
        rw [(B.arm (site[e]) e.val).source]
        rwa [← here] at same
      have clock := (B.star (site[e])).simple ⟨e.val,rfl⟩ hit
      exact live.1.ne' (congrArg Subtype.val clock)
    · exact disjoint_left.mp (B.disjoint here) (interior_subset (B.arm_inside e t live.2))
        (same ▸ interior_subset (B.hub_inside s))
  · intro same
    change B.arm (site[e]) e.val t = (endPoint) p at same
    exact B.end_avoids_interior (site[e]) p (same ▸ B.arm_inside e t live.2)
  · exact fun same => B.segment_clear e t live s (same.symm ▸ interior_subset (B.hub_inside s))
  · exact A.drawing.interior_avoids (.inr e) t live (.inl p)

/-- Draw a selected tile as a radial star in its own old disk.
The spokes are used only for the contour calculation. -/
def drawing : PlaneDrawing (A.selectedTileGraph chosen) where
  point := B.point
  point_injective := B.point_injective
  curve := B.curve
  curve_zero
    | .inl e => (B.arm (site[e]) e.val).source
    | .inr w => A.drawing.curve_zero (.inr w)
  curve_one
    | .inl e => (B.arm (site[e]) e.val).target
    | .inr w => A.drawing.curve_one (.inr w)
  interior_injective := B.interior_injective
  interior_avoids := B.interior_avoids

/-- Port vertices keep their points. -/
@[simp] theorem drawing_point_port (w : Wire) (b : Bool) :
    B.drawing.point (.inr (w,b)) = A.drawing.point (.inl (w,b)) := rfl

/-- Connectors keep their curves. -/
@[simp] theorem drawing_curve_connector (w : Wire) :
    B.drawing.curve (.inr w) = A.placement.connector w := rfl

end SelectedTileDisks

section Lift

variable (T : SelectedSubgraph A.tileConnectorGraph) (atSites : T.vertices = chosen)

local notation "Graph" => A.selectedTileGraph chosen
local notation "V" => Tile ⊕ End
local notation "E" => Spoke ⊕ Wire

/-- Expand each selected connector into its original middle segment with
its two radial paths. Every selected disk also keeps its exterior spokes. -/
private def liftedTileSubgraph : SelectedSubgraph (Graph) where
  vertices := {v | Sum.elim (fun _ => True) (fun p => (endSite) p ∈ chosen) v}
  edges := {e | Sum.elim (fun _ => True) (fun w => w ∈ T.edges) e}
  source_mem
    | .inl _, _ => trivial
    | .inr w, used => atSites ▸ T.source_mem w used
  target_mem
    | .inl p, _ => p.property
    | .inr w, used => atSites ▸ T.target_mem w used

local notation "Lifted" => A.liftedTileSubgraph chosen T atSites

end Lift

section Measure

variable {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (placed : NativeSeamPlacement R₀ Port Wire) (chosen : Set Site)

local notation "MeasuredSite" => {s : Site // s ∈ chosen}

/-- The selected disk profile comes directly from the measured
factor at each selected tile. -/
def SelectedTileDisks.ofMeasuredFactors (arity : MeasuredSite → ℕ) (word : ∀ s : MeasuredSite, Fin (arity s) → Bool)
    (gadget : ∀ s : MeasuredSite, ResidueBoundaryGadget R₀ (word s))
    (factor : ∀ s : MeasuredSite, placed.MeasuredFactor s.val (gadget s)) :
    placed.SelectedTileDisks chosen where
  room s := (factor s).room
  fits s := (factor s).fits
  portOn := by
    rintro ⟨⟨w,b⟩,here⟩
    let p := placed.ends.symm (w,b)
    let s : MeasuredSite := ⟨p.1,here⟩
    let F := factor s
    let i := F.order.symm p.2
    have read : (placed.pieces s.val).order (F.rank i) = p.2 := by
      exact F.order.apply_symm_apply p.2
    have hit := F.point i
    rw [read] at hit
    have onRim : roundRimTraversal F.room F.base (F.time i) ∈ frontier (homeomorphicClosedDisk F.room) := by
      rw [← roundRimTraversal_range F.room F.base]
      exact mem_range_self _
    change placed.drawing.point (.inl (w,b)) ∈ frontier (homeomorphicClosedDisk F.room)
    rw [placed.drawing_point_end]
    exact hit ▸ onRim

end Measure

end SymPlGH.TwoSorted.NativeSeamPlacement
