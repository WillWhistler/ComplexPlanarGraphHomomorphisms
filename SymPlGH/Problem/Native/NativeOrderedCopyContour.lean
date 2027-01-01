module

public import SymPlGH.Problem.Native.NativeCopyForkOrderedInventory
public import SymPlGH.Problem.NativeMeasured.NativeMeasuredCopyConnectorTree

/-!
# The ordered connector circuit carried by a measured COPY inventory
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.NativeSeamPlacement.MeasuredCopyInventory

open Set PlanarHom.MultiGraph.Kasteleyn SymPlGH.Source.Permutation
open scoped Classical

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {side : Bool}
  {S W T Z : Type} {Port : S → Type} {Other : T → Type}
  {A : NativeSeamPlacement R Port W} {B : NativeSeamPlacement R Other Z} {edited : Set S}
  [Finite W]

/-- The oriented return on a named row keeps only the actual selected
connector occurrences of the paid COPY circuit. -/
structure OrderedContour (old : A.MeasuredCopyInventory side) (positive : Bool) (names : List (W × Bool)) where
  wires : Set W
  internal : ∀ w ∈ wires, ∀ b, (A.ends.symm (w,b)).1 ∈ old.region
  tree : old.ConnectorTree wires
  owns : ∀ p ∈ names, (A.ends.symm p).1 ∈ old.region
  distinct : names.Nodup
  read :
    let flags := names.map nativeSocketDart
    let row := if positive then flags else flags.reverse
    FirstReturnOnMarked (old.measuredRotation.rotation * PlanarHom.MultiGraph.selectedRibbonMate wires)
      {d | d ∈ row} row.formPerm

namespace OrderedContour

open PlanarHom.MultiGraph PlanarHom.PlaneOrientation

variable {old : A.MeasuredCopyInventory side} {positive : Bool} {names : List (W × Bool)}
  (order : old.OrderedContour positive names)

include order in
/-- Every dart flagged by a socket name belongs to a site of the old region. -/
theorem flags_owned (d : Dart W) (on : d ∈ names.map nativeSocketDart) :
    (A.tileConnectorGraph.dartPair d).1 ∈ old.region := by
  obtain ⟨p,there,rfl⟩ := List.mem_map.mp on
  rw [tileConnectorGraph_dart_atSocket]
  exact order.owns p there

section Retain

variable [Finite Z] (keep : RetainedFactors A B edited)
  (live : ∀ s ∈ old.region, s ∉ edited) (ports : keep.ReadsPorts) (ends : keep.ReadsEnds)
  (regions : keep.ReadsRegions)

omit [Finite W] [Finite Z] in
theorem endName_injective : Function.Injective keep.endName := by
  intro p r same
  exact Prod.ext (keep.wire.injective (congrArg Prod.fst same)) (congrArg (fun x : Z × Bool => x.2) same)

/-- Retain an entire ordered COPY using precisely the transported
original rooms and connector names of the surrounding replacement. -/
def retain : (old.retainInOriginalRooms keep live ports ends regions).OrderedContour
    positive (names.map keep.endName) := by
  let placed := old.retainInOriginalRooms keep live ports ends regions
  have readPort (p : W × Bool) (member : (A.ends.symm p).1 ∈ old.region) :
      (B.ends.symm (keep.endName p)).1 ∈ placed.region := by
    rw [keep.owner_atEndName ports p (live _ member)]
    exact old.retain_mem keep live ports _ member
  refine {
    wires := keep.wire '' order.wires
    tree := order.tree.retain order.internal keep live ports ends regions
    internal := ?_
    owns := ?_
    distinct := order.distinct.map (endName_injective keep)
    read := ?_ }
  · rintro _ ⟨w,there,rfl⟩ b
    exact readPort (w,b) (order.internal w there b)
  · intro p there
    obtain ⟨oldPin,on,rfl⟩ := List.mem_map.mp there
    exact readPort _ (order.owns _ on)
  · let printed := names.map nativeSocketDart
    let oriented := if positive then printed else printed.reverse
    have knownOwners (p : Dart W) (seen : p ∈ oriented) : (A.tileConnectorGraph.dartPair p).1 ∈ old.region := by
      apply order.flags_owned
      cases positive
      · exact List.mem_reverse.mp seen
      · exact seen
    have unique : oriented.Nodup := by
      have simple : printed.Nodup := order.distinct.map nativeSocketDart_involutive.injective
      cases positive
      · exact List.nodup_reverse.mpr simple
      · exact simple
    have read := old.retainInOriginalRooms_firstReturn keep live ports ends regions order.wires
      order.internal oriented unique knownOwners order.read
    have mapped : (names.map keep.endName).map nativeSocketDart = printed.map keep.dartName := by
      simp only [printed,List.map_map]
      rfl
    change FirstReturnOnMarked (placed.measuredRotation.rotation * selectedRibbonMate (keep.wire '' order.wires))
      {d | d ∈ if positive then (names.map keep.endName).map nativeSocketDart
        else ((names.map keep.endName).map nativeSocketDart).reverse}
      (if positive then (names.map keep.endName).map nativeSocketDart
        else ((names.map keep.endName).map nativeSocketDart).reverse).formPerm
    rw [mapped]
    cases positive
    · simpa only [oriented,Bool.false_eq_true,ite_false,List.map_reverse] using read
    · exact read

end Retain

variable {next : A.MeasuredCopyInventory side} {front child : List (W × Bool)}
  {entry mate : W × Bool}
  (first : old.OrderedContour positive (front ++ [entry]))
  (last : next.OrderedContour positive (mate :: child))
  (paired : mate = (entry.1,!entry.2))

end OrderedContour


open PlanarHom.MultiGraph PlanarHom.PlaneOrientation

variable {firstWord lastWord : Fin 2 → Bool} {copyWord : Fin 3 → Bool}
  {firstGadget : ResidueBoundaryGadget R firstWord} {lastGadget : ResidueBoundaryGadget R lastWord}
  {copyGadget : ResidueBoundaryGadget R copyWord}
  (lead : A.LocatedFactor firstGadget) (trail : A.LocatedFactor lastGadget) (copy : A.LocatedFactor copyGadget)
  (leading : A.MeasuredCopyTile side lead.site) (trailing : A.MeasuredCopyTile side trail.site)
  (branching : A.MeasuredCopyTile side copy.site)

end SymPlGH.TwoSorted.NativeSeamPlacement.MeasuredCopyInventory
