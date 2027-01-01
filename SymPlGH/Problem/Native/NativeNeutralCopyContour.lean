module

public import SymPlGH.Problem.Native.NativeOrderedCopyContour
public import SymPlGH.Problem.NativeMeasured.NativeMeasuredCopyCurrents
public import SymPlGH.Problem.Measured.MeasuredCopyPacking

/-!
# The ordered COPY tree with neutral currents on its literal tiles
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.NativeSeamPlacement.MeasuredCopyInventory

open Set PlanarHom.PlaneOrientation
open scoped Classical

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {side : Bool}
  {S W T Z : Type} {Port : S → Type} {Other : T → Type}
  {A : NativeSeamPlacement R Port W} {B : NativeSeamPlacement R Other Z} {edited : Set S}
  [Finite W]

/-- The physical contour and the neutral current law use the same
paid COPY tiles and the same ordered connector names. -/
structure NeutralOrderedContour (old : A.MeasuredCopyInventory side)
    (positive : Bool) (names : List (W × Bool)) where
  contour : old.OrderedContour positive names
  neutral : old.HasNeutralTiles

namespace NeutralOrderedContour

variable {old next : A.MeasuredCopyInventory side} {positive : Bool} {names front child : List (W × Bool)}
  {entry mate : W × Bool}

/-- Restrict an ordered contour to the kept sites. -/
def retain [Finite Z] (order : old.NeutralOrderedContour positive names)
    (keep : RetainedFactors A B edited) (live : ∀ s ∈ old.region, s ∉ edited)
    (ports : keep.ReadsPorts) (ends : keep.ReadsEnds) (regions : keep.ReadsRegions) :
    (old.retainInOriginalRooms keep live ports ends regions).NeutralOrderedContour
      positive (names.map keep.endName) :=
  ⟨order.contour.retain keep live ports ends regions,order.neutral.retain keep live ports ends regions⟩

/-- A newly mounted COPY of any arity reads its own measured port order. -/
def singleInSocketOrder {site : S} (tile : A.MeasuredCopyTile side site)
    (neutral : tile.gadget.HasNeutralPorts) (named : tile.socketRow = names)
    (sign : planeSign tile.measured.room = if positive then 1 else -1) :
    (single tile).NeutralOrderedContour positive names := by
  refine ⟨{
    wires := ∅
    internal := fun _ on _ => on.elim
    tree := ConnectorTree.single tile
    owns := fun p used => Finset.mem_singleton.mpr ((tile.mem_socketRow p).mp (named.symm ▸ used))
    distinct := named ▸ tile.socketRow_nodup
    read := ?_ },HasNeutralTiles.single tile neutral⟩
  have returns := single_firstReturn tile
  have printed : tile.ribbonRow = if positive then names.map nativeSocketDart
      else (names.map nativeSocketDart).reverse := by
    unfold MeasuredCopyTile.ribbonRow
    rw [named]
    cases positive
    · have opposite : planeSign tile.measured.room ≠ 1 := fun yes =>
        (by decide : (1 : ℤ) ≠ -1) (yes.symm.trans sign)
      simp only [ite_eq_right opposite,Bool.false_eq_true,ite_false,List.map_reverse]
    · rw [ite_eq_left (show planeSign tile.measured.room = 1 from sign)]
      rfl
  dsimp only at returns ⊢
  rw [printed] at returns
  exact returns

end NeutralOrderedContour

/-- The measured port list also gives the arity of the paid packed COPY. -/
structure PackedNeutralOrderedContour (old : A.MeasuredCopyInventory side)
    (positive : Bool) (names : List (W × Bool)) extends old.NeutralOrderedContour positive names where
  packing : old.HasPacking names.length

/-- A newly mounted neutral COPY carries its paid unit on its measured socket list. -/
def PackedNeutralOrderedContour.singleInSocketOrder {site : S} {positive : Bool} {names : List (W × Bool)}
    (tile : A.MeasuredCopyTile side site) (neutral : tile.gadget.HasNeutralPorts)
    (named : tile.socketRow = names)
    (sign : planeSign tile.measured.room = if positive then 1 else -1) :
    (single tile).PackedNeutralOrderedContour positive names := by
  refine ⟨NeutralOrderedContour.singleInSocketOrder tile neutral named sign,?_⟩
  rw [← named]
  simpa only [MeasuredCopyTile.socketRow,List.length_ofFn] using HasPacking.single tile neutral

/-- Restrict a packed contour to the kept sites. -/
def PackedNeutralOrderedContour.retain [Finite Z] {old : A.MeasuredCopyInventory side}
    {positive : Bool} {names : List (W × Bool)} (order : old.PackedNeutralOrderedContour positive names)
    (keep : RetainedFactors A B edited) (live : ∀ s ∈ old.region, s ∉ edited)
    (ports : keep.ReadsPorts) (ends : keep.ReadsEnds) (regions : keep.ReadsRegions) :
    (old.retainInOriginalRooms keep live ports ends regions).PackedNeutralOrderedContour
      positive (names.map keep.endName) := by
  refine ⟨order.toNeutralOrderedContour.retain keep live ports ends regions,?_⟩
  simpa only [List.length_map] using order.packing.retainInOriginalRooms keep live ports ends regions

section Cyclic

variable {positive : Bool} {names : List (W × Bool)}

/-- Read a newly mounted COPY at any base of its measured oriented row. -/
def NeutralOrderedContour.singleAlongCyclicRow {site : S} (tile : A.MeasuredCopyTile side site)
    (neutral : tile.gadget.HasNeutralPorts)
    (order : tile.ribbonRow ~r
      (if positive then names.map nativeSocketDart else (names.map nativeSocketDart).reverse)) :
    (single tile).NeutralOrderedContour positive names := by
  let row := if positive then names.map nativeSocketDart else (names.map nativeSocketDart).reverse
  have mappedMem (p : W × Bool) : nativeSocketDart p ∈ names.map nativeSocketDart ↔ p ∈ names := by
    rw [List.mem_map]
    exact ⟨fun ⟨w,here,same⟩ => nativeSocketDart_involutive.injective same ▸ here,
      fun here => ⟨p,here,rfl⟩⟩
  have namedMem (p : W × Bool) : nativeSocketDart p ∈ row ↔ p ∈ names := by
    cases positive
    · simpa only [row,Bool.false_eq_true,ite_false,List.mem_reverse] using mappedMem p
    · exact mappedMem p
  have distinct := order.nodup_iff.mp tile.ribbonRow_nodup
  have mappedDistinct : (names.map nativeSocketDart).Nodup := by
    cases positive
    · exact List.nodup_reverse.mp distinct
    · exact distinct
  refine ⟨{
    wires := ∅
    internal := fun _ on _ => on.elim
    tree := ConnectorTree.single tile
    owns := ?_
    distinct := List.Nodup.of_map nativeSocketDart mappedDistinct
    read := ?_ },HasNeutralTiles.single tile neutral⟩
  · intro p here
    have found := (order.mem_iff (a := nativeSocketDart p)).mpr ((namedMem p).mpr here)
    have atSite := (tile.mem_ribbonRow (nativeSocketDart p)).mp found
    rw [tileConnectorGraph_dart_atSocket] at atSite
    exact Finset.mem_singleton.mpr atSite
  · have scope : {d | d ∈ tile.ribbonRow} = {d | d ∈ row} := Set.ext fun _ => order.mem_iff
    have returns := single_firstReturn tile
    dsimp only at returns ⊢
    rw [scope,List.formPerm_eq_of_isRotated tile.ribbonRow_nodup order] at returns
    exact returns

/-- Keep the paid product unit when the socket list starts at a different base. -/
def PackedNeutralOrderedContour.singleAlongCyclicRow {site : S} (tile : A.MeasuredCopyTile side site)
    (neutral : tile.gadget.HasNeutralPorts)
    (order : tile.ribbonRow ~r
      (if positive then names.map nativeSocketDart else (names.map nativeSocketDart).reverse)) :
    (single tile).PackedNeutralOrderedContour positive names := by
  have source : tile.ribbonRow.length = tile.arity := by
    unfold MeasuredCopyTile.ribbonRow
    split <;> simp only [List.length_map,List.length_reverse,MeasuredCopyTile.socketRow,List.length_ofFn]
  have target : (if positive then names.map nativeSocketDart else (names.map nativeSocketDart).reverse).length
      = names.length := by
    split <;> simp only [List.length_map,List.length_reverse]
  have width : tile.arity = names.length := source.symm.trans (order.perm.length_eq.trans target)
  exact ⟨NeutralOrderedContour.singleAlongCyclicRow tile neutral order,width ▸ HasPacking.single tile neutral⟩

end Cyclic

end SymPlGH.TwoSorted.NativeSeamPlacement.MeasuredCopyInventory
