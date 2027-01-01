module

public import SymPlGH.Problem.Native.NativeCopyInventoryRetention
public import SymPlGH.Problem.NativeMeasured.NativeMeasuredRetainedRoom

/-!
# Keep the original room and directed socket row of a retained COPY
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.NativeSeamPlacement

open PlanarHom MultiGraph PlaneOrientation Set
open scoped Classical

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {side : Bool}
  {S W T Z : Type} {Port : S → Type} {Other : T → Type}
  {A : NativeSeamPlacement R Port W} {B : NativeSeamPlacement R Other Z} {edited : Set S}

namespace MeasuredCopyTile

/-- Read the directed sockets in the exact measured tile order. -/
def socketRow {site : S} (tile : A.MeasuredCopyTile side site) : List (W × Bool) :=
  List.ofFn (fun i => A.ends ⟨site,tile.measured.order i⟩)

/-- Choose the retained measured factor in its original room. -/
def retainInOriginalRoom {site : S} (tile : A.MeasuredCopyTile side site)
    (keep : RetainedFactors A B edited) (live : site ∉ edited)
    (ends : keep.ReadsEnds) (regions : keep.ReadsRegions) :
    B.MeasuredCopyTile side (keep.site ⟨site,live⟩) :=
  { tile.retain keep live with
    measured := keep.factorInOriginalRoom ends regions ⟨site,live⟩ tile.measured }

/-- Retaining a copy in its room renames its socket row. -/
theorem retainInOriginalRoom_socketRow {site : S} (tile : A.MeasuredCopyTile side site)
    (keep : RetainedFactors A B edited) (live : site ∉ edited)
    (ends : keep.ReadsEnds) (regions : keep.ReadsRegions) :
    (tile.retainInOriginalRoom keep live ends regions).socketRow = tile.socketRow.map keep.endName := by
  rw [socketRow,socketRow,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  exact ends ⟨site,live⟩ tile.measured i

end MeasuredCopyTile

namespace MeasuredCopyInventory

variable (old : A.MeasuredCopyInventory side) (keep : RetainedFactors A B edited)
  (live : ∀ s ∈ old.region, s ∉ edited) (ports : keep.ReadsPorts)

def sourceAt (c : {s : T // s ∈ (old.retain keep live ports).region}) : {s : S // s ∈ old.region} :=
  ((old.mem_retain_iff keep live ports c.val).mp c.property).choose

theorem sourceAt_image (c : {s : T // s ∈ (old.retain keep live ports).region}) :
    let s := old.sourceAt keep live ports c
    keep.site ⟨s.val,live s.val s.property⟩ = c.val :=
  ((old.mem_retain_iff keep live ports c.val).mp c.property).choose_spec

/-- Transport the same COPY inventory using the old measured chart for
each retained tile. Its region, root, and connectivity are unchanged
from the existing retained inventory. -/
def retainInOriginalRooms (ends : keep.ReadsEnds) (regions : keep.ReadsRegions) :
    B.MeasuredCopyInventory side where
  region := (old.retain keep live ports).region
  root := (old.retain keep live ports).root
  rootIn := (old.retain keep live ports).rootIn
  reaches := (old.retain keep live ports).reaches
  tile c :=
    let source := old.sourceAt keep live ports c
    (old.sourceAt_image keep live ports c) ▸ (old.tile source).retainInOriginalRoom keep
      (live source.val source.property) ends regions

/-- Retaining a copy patch in its original rooms keeps each tile's room and scale and renames its
    socket row by the kept end names. -/
theorem retainInOriginalRooms_atSite (ends : keep.ReadsEnds) (regions : keep.ReadsRegions)
    (s : {s : S // s ∈ old.region}) :
    let retained := old.retainInOriginalRooms keep live ports ends regions
    let c : {s : T // s ∈ retained.region} :=
      ⟨keep.site ⟨s.val,live s.val s.property⟩,old.retain_mem keep live ports s.val s.property⟩
    let copy := retained.tile c
    copy.measured.room = (old.tile s).measured.room ∧ copy.scale = (old.tile s).scale ∧
      copy.socketRow = (old.tile s).socketRow.map keep.endName := by
  intro retained c copy
  have source : old.sourceAt keep live ports c = s := by
    apply Subtype.ext
    exact congrArg (fun a : {a : S // a ∉ edited} => a.val)
      (keep.site.injective (old.sourceAt_image keep live ports c))
  have tileEq : copy = (old.tile s).retainInOriginalRoom keep (live s.val s.property) ends regions := by
    have restore (read : {u : S // u ∈ old.region})
        (name : keep.site ⟨read.val,live read.val read.property⟩ = c.val) (same : read = s) :
        (name ▸ (old.tile read).retainInOriginalRoom keep (live read.val read.property) ends regions :
            B.MeasuredCopyTile side c.val) =
          (old.tile s).retainInOriginalRoom keep (live s.val s.property) ends regions := by
      subst read
      rfl
    exact restore _ (old.sourceAt_image keep live ports c) source
  rw [tileEq]
  exact ⟨rfl,rfl,(old.tile s).retainInOriginalRoom_socketRow keep (live s.val s.property) ends regions⟩

end MeasuredCopyInventory
end SymPlGH.TwoSorted.NativeSeamPlacement
