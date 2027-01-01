module

public import SymPlGH.Problem.Native.NativeOrderedCopyRetention
public import SymPlGH.Problem.Measured.MeasuredRibbonContourReturn
public import SymPlGH.Source.Permutation.PermutationFormPermMappedWord

/-!
# The intrinsic rotation on a measured COPY's original connectors
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.NativeSeamPlacement

open PlanarHom MultiGraph PlaneOrientation Set Equiv Equiv.Perm PlanarityLRRealization Kasteleyn
    SymPlGH.Source.Permutation
open scoped Classical

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {side : Bool}
  {S W T Z : Type} {Port : S → Type} {Other : T → Type}
  {A : NativeSeamPlacement R Port W} {B : NativeSeamPlacement R Other Z} {edited : Set S}

/-- A directed socket gives the flag leaving its tile. -/
def nativeSocketDart (p : W × Bool) : Dart W := (p.1,!p.2)

/-- The socket dart map is an involution. -/
theorem nativeSocketDart_involutive : Function.Involutive (nativeSocketDart (W := W)) := by
  rintro ⟨w,b⟩
  exact Prod.ext rfl (Bool.not_not b)

/-- In the tile connector graph, the dart at a socket is hosted at the site where that socket ends. -/
theorem tileConnectorGraph_dart_atSocket (p : W × Bool) :
    (A.tileConnectorGraph.dartPair (nativeSocketDart p)).1 = (A.ends.symm p).1 := by
  rcases p with ⟨w,b⟩
  cases b <;> rfl

namespace MeasuredCopyTile

variable {site : S} (tile : A.MeasuredCopyTile side site)

/-- The plane-positive orientation of the room fixes its cyclic
row of original outgoing connector flags. -/
def ribbonRow : List (Dart W) :=
  (if planeSign tile.measured.room = 1 then tile.socketRow else tile.socketRow.reverse).map nativeSocketDart

/-- The socket row of a tile has no repetitions. -/
theorem socketRow_nodup : tile.socketRow.Nodup := by
  apply List.nodup_ofFn_ofInjective
  intro i j same
  exact tile.measured.order.injective (eq_of_heq (Sigma.mk.inj_iff.mp (A.ends.injective same)).2)

/-- A socket lies in the row of a tile exactly when it ends at the tile's site. -/
theorem mem_socketRow (p : W × Bool) : p ∈ tile.socketRow ↔ (A.ends.symm p).1 = site := by
  rw [socketRow,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩
    exact congrArg Sigma.fst (A.ends.symm_apply_apply _)
  · intro hasOwner
    rcases read : A.ends.symm p with ⟨s,port⟩
    rw [read] at hasOwner
    change s = site at hasOwner
    subst s
    refine ⟨tile.measured.order.symm port,A.ends.symm.injective ?_⟩
    rw [A.ends.symm_apply_apply,read,tile.measured.order.apply_symm_apply]

/-- The ribbon row of a copy tile has no repeated darts. -/
theorem ribbonRow_nodup : tile.ribbonRow.Nodup := by
  apply List.Nodup.map nativeSocketDart_involutive.injective
  by_cases positive : planeSign tile.measured.room = 1
  · exact ite_eq_left positive ▸ tile.socketRow_nodup
  · exact ite_eq_right positive ▸ List.nodup_reverse.mpr tile.socketRow_nodup

/-- A dart lies in the ribbon row of a tile exactly when its connector pair starts at the tile's
    site. -/
theorem mem_ribbonRow (d : Dart W) : d ∈ tile.ribbonRow ↔ (A.tileConnectorGraph.dartPair d).1 = site := by
  have stable (p : W × Bool) :
      p ∈ (if planeSign tile.measured.room = 1 then tile.socketRow else tile.socketRow.reverse) ↔
        p ∈ tile.socketRow := by
    split
    · rfl
    · exact List.mem_reverse
  rw [ribbonRow,List.mem_map]
  constructor
  · rintro ⟨p,atPins,rfl⟩
    rw [tileConnectorGraph_dart_atSocket]
    exact (tile.mem_socketRow p).mp ((stable p).mp atPins)
  · intro atSite
    let p := nativeSocketDart d
    have named : nativeSocketDart p = d := nativeSocketDart_involutive d
    refine ⟨p,(stable p).mpr ((tile.mem_socketRow p).mpr ?_),named⟩
    rw [← tileConnectorGraph_dart_atSocket,named]
    exact atSite

end MeasuredCopyTile

namespace RetainedFactors

variable (keep : RetainedFactors A B edited)

/-- Transport the directed flag with its connector name. -/
def dartName (d : Dart W) : Dart Z := (keep.wire d.1,d.2)

/-- Dart renaming is injective. -/
theorem dartName_injective : Function.Injective keep.dartName := by
  intro d e same
  exact Prod.ext (keep.wire.injective (congrArg Prod.fst same)) (congrArg (fun p : Dart Z => p.2) same)

/-- A renamed dart starts at the retained owner. -/
theorem dartName_atRetainedOwner (ports : keep.ReadsPorts) (d : Dart W)
    (live : (A.tileConnectorGraph.dartPair d).1 ∉ edited) :
    (B.tileConnectorGraph.dartPair (keep.dartName d)).1 =
      keep.site ⟨(A.tileConnectorGraph.dartPair d).1,live⟩ := by
  rcases d with ⟨w,b⟩
  cases b
  · exact keep.owner_atEndName ports (w,true) live
  · exact keep.owner_atEndName ports (w,false) live

end RetainedFactors

namespace MeasuredCopyInventory

variable (old : A.MeasuredCopyInventory side) [Finite W]

/-- Measured COPY tiles give rotation rows on their original wires.
Rows away from the inventory are needed only to make a permutation
of the finite ambient carrier. -/
def measuredRotation : RotationRows A.tileConnectorGraph := by
  let _ : Fintype W := Fintype.ofFinite W
  let surrounding (c : S) :=
    Finset.univ.filter (fun d : Dart W => (A.tileConnectorGraph.dartPair d).1 = c)
  let row (c : S) := if inside : c ∈ old.region then (old.tile ⟨c,inside⟩).ribbonRow else (surrounding c).toList
  refine { row := row, nodup := ?_, mem := ?_ }
  · intro c
    dsimp only [row]
    split
    · exact MeasuredCopyTile.ribbonRow_nodup _
    · exact Finset.nodup_toList _
  · intro c d
    dsimp only [row]
    split
    · exact MeasuredCopyTile.mem_ribbonRow _ _
    · simp [surrounding]

/-- The measured rotation row at a site of the copy region is the ribbon row of its tile. -/
theorem measuredRotation_atSite (c : S) (inCopy : c ∈ old.region) :
    old.measuredRotation.row c = (old.tile ⟨c,inCopy⟩).ribbonRow := by
  dsimp only [measuredRotation]
  rw [dite_eq_left inCopy]

variable [Finite Z]
  (keep : RetainedFactors A B edited) (live : ∀ s ∈ old.region, s ∉ edited)
  (ports : keep.ReadsPorts) (ends : keep.ReadsEnds) (regions : keep.ReadsRegions)

/-- Retaining in original rooms keeps rotation rows up to renaming. -/
theorem retainInOriginalRooms_rotationRow (c : S) (inCopy : c ∈ old.region) :
    let retained := old.retainInOriginalRooms keep live ports ends regions
    retained.measuredRotation.row (keep.site ⟨c,live c inCopy⟩) =
      (old.measuredRotation.row c).map keep.dartName := by
  intro retained
  have target : keep.site ⟨c,live c inCopy⟩ ∈ retained.region := old.retain_mem keep live ports c inCopy
  rw [retained.measuredRotation_atSite _ target,old.measuredRotation_atSite c inCopy]
  obtain ⟨chart,_,pins⟩ := old.retainInOriginalRooms_atSite keep live ports ends regions ⟨c,inCopy⟩
  change (retained.tile ⟨keep.site ⟨c,live c inCopy⟩,target⟩).measured.room =
    (old.tile ⟨c,inCopy⟩).measured.room at chart
  change (retained.tile ⟨keep.site ⟨c,live c inCopy⟩,target⟩).socketRow =
    (old.tile ⟨c,inCopy⟩).socketRow.map keep.endName at pins
  unfold MeasuredCopyTile.ribbonRow
  first | rw [chart,pins] | (rw [chart]; dsimp only; rw [pins])
  split
  · simp only [List.map_map]
    rfl
  · simp only [List.map_reverse,List.map_map]
    rfl


set_option maxRecDepth 3500 in
/-- Carry the marked first return inside the retained measured
COPY. The retained connector embedding preserves the spent
edge set and every named port of the old return. -/
theorem retainInOriginalRooms_firstReturn (edges : Set W)
    (internal : ∀ w ∈ edges, ∀ b, (A.ends.symm (w,b)).1 ∈ old.region)
    (word : List (Dart W)) (unique : word.Nodup)
    (inCopy : ∀ d ∈ word, (A.tileConnectorGraph.dartPair d).1 ∈ old.region)
    (walk : FirstReturnOnMarked (old.measuredRotation.rotation * selectedRibbonMate edges)
      {d | d ∈ word} word.formPerm) :
    let retained := old.retainInOriginalRooms keep live ports ends regions
    let newEdges := keep.wire '' edges
    let row := word.map keep.dartName
    FirstReturnOnMarked (retained.measuredRotation.rotation * selectedRibbonMate newEdges)
      {d | d ∈ row} row.formPerm := by
  intro retained newEdges row
  let src := (old.measuredRotation.rotation * selectedRibbonMate edges)
  let dst := (retained.measuredRotation.rotation * selectedRibbonMate newEdges)
  let scope := (old.region : Set S)
  have closed (w : W) (on : w ∈ edges) :
      A.tileConnectorGraph.src w ∈ scope ↔ A.tileConnectorGraph.dst w ∈ scope :=
    iff_of_true (internal w on false) (internal w on true)
  have stays (d : Dart W) (inside : (A.tileConnectorGraph.dartPair d).1 ∈ scope) :
      (A.tileConnectorGraph.dartPair (src d)).1 ∈ scope :=
    (selectedRibbonRotation_stays old.measuredRotation edges scope closed d).mpr inside
  have spin (d : Dart W) (inside : (A.tileConnectorGraph.dartPair d).1 ∈ scope) :
      keep.dartName (old.measuredRotation.rotation d) = retained.measuredRotation.rotation (keep.dartName d) := by
    let c := (A.tileConnectorGraph.dartPair d).1
    have into := keep.dartName_atRetainedOwner ports d (live c inside)
    have rowAt := old.retainInOriginalRooms_rotationRow keep live ports ends regions c inside
    have there : d ∈ old.measuredRotation.row c := (old.measuredRotation.mem c d).mpr rfl
    have different := (old.measuredRotation.nodup c).map keep.dartName_injective
    rw [RotationRows.rotation_apply,RotationRows.rotation_apply,into,rowAt]
    exact (formPerm_map_apply_of_mem (old.measuredRotation.row c) keep.dartName different d there).symm
  have move (d : Dart W) : keep.dartName (selectedRibbonMate edges d) =
      selectedRibbonMate newEdges (keep.dartName d) := by
    have same : keep.wire d.1 ∈ newEdges ↔ d.1 ∈ edges := by
      constructor
      · rintro ⟨f,on,eq⟩
        exact keep.wire.injective eq ▸ on
      · exact fun on => ⟨d.1,on,rfl⟩
    rw [selectedRibbonMate_apply,selectedRibbonMate_apply]
    change keep.dartName (if d.1 ∈ edges then (d.1,!d.2) else d) =
      (if keep.wire d.1 ∈ newEdges then ((keep.dartName d).1,!(keep.dartName d).2) else keep.dartName d)
    by_cases on : d.1 ∈ edges
    · rw [ite_eq_left on,ite_eq_left (same.mpr on)]
      rfl
    · rw [ite_eq_right on,ite_eq_right (fun chosen => on (same.mp chosen))]
  have step (d : Dart W) (inside : (A.tileConnectorGraph.dartPair d).1 ∈ scope) :
      keep.dartName (src d) = dst (keep.dartName d) := by
    change keep.dartName ((old.measuredRotation.rotation * selectedRibbonMate edges) d) =
      (retained.measuredRotation.rotation * selectedRibbonMate newEdges) (keep.dartName d)
    rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,← move d]
    apply spin
    have here := stays d inside
    change (A.tileConnectorGraph.dartPair ((old.measuredRotation.rotation * selectedRibbonMate edges) d)).1 ∈
        scope at here
    rwa [Equiv.Perm.mul_apply,RotationRows.rotation_host] at here
  have through (d : Dart W) (inside : (A.tileConnectorGraph.dartPair d).1 ∈ scope) (n : ℕ) :
      (A.tileConnectorGraph.dartPair ((src ^ n) d)).1 ∈ scope ∧
      (dst ^ n) (keep.dartName d) = keep.dartName ((src ^ n) d) := by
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
  refine ⟨length,positive,?_,?_⟩
  · rw [(through d inside length).2,finish]
    exact (formPerm_map_apply_of_mem word keep.dartName (unique.map keep.dartName_injective) d seen).symm
  · intro k live early hit
    obtain ⟨r,oldMark,same⟩ := List.mem_map.mp hit
    exact avoid k live early (keep.dartName_injective (same.trans (through d inside k).2) ▸ oldMark)

end MeasuredCopyInventory
end SymPlGH.TwoSorted.NativeSeamPlacement
