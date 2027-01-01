module

public import SymPlGH.Problem.Native.NativeOrderedCopyRetention
public import SymPlGH.Problem.NativeMeasured.NativeMeasuredCopyFork
public import SymPlGH.Problem.NativeMeasured.NativeMeasuredCopySeam

/-!
# Pack paid measured COPY regions without changing their total unit
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.NativeSeamPlacement.MeasuredCopyInventory

open scoped BigOperators Classical

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {side : Bool}
  {S W : Type} {Port : S → Type} {A : NativeSeamPlacement R Port W}
  {old next : A.MeasuredCopyInventory side}

abbrev K := P.field.K
local notation "unitOf[" I "]" => (∏ s ∈ (I).region, (I).scale s : Kˣ)

/-- Multiply the units of the actual paid tiles, once per site. -/
def scaleProduct (I : A.MeasuredCopyInventory side) : P.field.Kˣ := unitOf[I]

/-- A single tile has its own scale as scale product. -/
theorem scaleProduct_single {s : S} (tile : A.MeasuredCopyTile side s) :
    (MeasuredCopyInventory.single tile).scaleProduct = tile.scale := by
  unfold scaleProduct
  rw [show (MeasuredCopyInventory.single tile).region = {s} from rfl,Finset.prod_singleton]
  unfold MeasuredCopyInventory.scale
  rw [dite_eq_left (show s ∈ (MeasuredCopyInventory.single tile).region from Finset.mem_singleton_self s)]
  rfl

/-- A single neutral ordered boundary has the exact summed tensor of
the inventory, with its original units multiplied once each. -/
def HasPacking (I : A.MeasuredCopyInventory side) (width : ℕ) : Prop :=
  ∃ piece : ResidueBoundaryGadget R (fun _ : Fin width => side),
    piece.HasNeutralPorts ∧ ∀ pins : Fin width → Fin q,
      piece.tensor (cyclicShoreColour side ∘ pins) =
        if ∀ i j, pins i = pins j then (unitOf[I] : K) else 0

/-- A single neutral tile has a packing. -/
theorem HasPacking.single {s : S} (tile : A.MeasuredCopyTile side s)
    (neutral : tile.gadget.HasNeutralPorts) :
    (MeasuredCopyInventory.single tile).HasPacking tile.arity := by
  let fixed := funext tile.uniform
  refine ⟨fixed ▸ tile.gadget,?_,?_⟩
  · intro i
    rw [ResidueBoundaryGadget.castMarkedWord_current]
    exact (congrArg (fun tag => R.CurrentNeutral tag (tile.gadget.portCurrent i)) (tile.uniform i)).mp (neutral i)
  · intro pins
    rw [ResidueBoundaryGadget.castMarkedWord_tensor,tile.delta]
    have single : unitOf[MeasuredCopyInventory.single tile] = tile.scale := scaleProduct_single tile
    first | rw [single] | (dsimp only; rw [single])

/-- Joining inventories multiplies their scale products. -/
theorem scaleProduct_join {p r : W × Bool} (mate : r = (p.1,!p.2))
    (left : (A.ends.symm p).1 ∈ old.region) (right : (A.ends.symm r).1 ∈ next.region)
    (apart : Disjoint old.region next.region) :
    unitOf[old.join next p r mate left right] = unitOf[old] * unitOf[next] := by
  let joined := old.join next p r mate left right
  change unitOf[joined] = _
  have footprint : joined.region = old.region ∪ next.region := rfl
  rw [footprint,Finset.prod_union apart]
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro s here
    simp only [MeasuredCopyInventory.scale,dite_eq_left here,
      dite_eq_left (show s ∈ joined.region from footprint ▸ Finset.mem_union_left _ here)]
    let chosen : A.MeasuredCopyTile side s :=
      if used : s ∈ old.region then old.tile ⟨s,used⟩ else
        next.tile ⟨s,(Finset.mem_union.mp (Finset.mem_union_left _ here)).resolve_left used⟩
    change chosen.scale = _
    unfold chosen
    rw [dite_eq_left here]
  · apply Finset.prod_congr rfl
    intro s here
    have missing : s ∉ old.region := fun present => Finset.disjoint_left.mp apart present here
    simp only [MeasuredCopyInventory.scale,dite_eq_left here,
      dite_eq_left (show s ∈ joined.region from footprint ▸ Finset.mem_union_right _ here)]
    let chosen : A.MeasuredCopyTile side s :=
      if used : s ∈ old.region then old.tile ⟨s,used⟩ else
        next.tile ⟨s,(Finset.mem_union.mp (Finset.mem_union_right _ here)).resolve_left used⟩
    change chosen.scale = _
    unfold chosen
    rw [dite_eq_right missing]

/-- At a directed join the retained left interval still contains the
root port. The new packed boundary adds the other tile's remaining ports. -/
theorem HasPacking.join {a c : ℕ} (first : old.HasPacking (a+2)) (second : next.HasPacking (c+1))
    {p r : W × Bool} (mate : r = (p.1,!p.2))
    (left : (A.ends.symm p).1 ∈ old.region) (right : (A.ends.symm r).1 ∈ next.region)
    (apart : Disjoint old.region next.region) :
    (old.join next p r mate left right).HasPacking (a+1+c) := by
  obtain ⟨G,gNeutral,gPaid⟩ := first
  obtain ⟨H,hNeutral,hPaid⟩ := second
  obtain ⟨B,neutral,paid⟩ := ResidueBoundaryGadget.exists_neutralMarkedJoin_paidCopy (a := a) (c := c) G H
    (fun _ => rfl) (fun _ => rfl) gNeutral hNeutral _ _ gPaid hPaid
  let sameWord : boundarySeamWord (fun _ : Fin ((a+1)+1) => side) (fun _ : Fin (c+1) => side) =
      (fun _ : Fin (a+1+c) => side) := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      exact Fin.append_left _ _ j
    · intro j
      exact Fin.append_right _ _ j
  refine ⟨sameWord ▸ B,?_,?_⟩
  · intro i
    rw [ResidueBoundaryGadget.castMarkedWord_current]
    exact (congrArg (fun tag => R.CurrentNeutral tag (B.portCurrent i)) (congrFun sameWord i)).mp (neutral i)
  · intro pins
    rw [ResidueBoundaryGadget.castMarkedWord_tensor,paid,scaleProduct_join mate left right apart,Units.val_mul]
    apply if_congr ?_ rfl rfl
    exact ⟨fun equal i j => (equal i).trans (equal j).symm,fun equal i => equal i 0⟩

section Split

variable {firstWord lastWord : Fin 2 → Bool} {branch_word : Fin 3 → Bool}
  {firstGadget : ResidueBoundaryGadget R firstWord} {lastGadget : ResidueBoundaryGadget R lastWord}
  {branchGadget : ResidueBoundaryGadget R branch_word}
  (lead : A.LocatedFactor firstGadget) (trail : A.LocatedFactor lastGadget) (copy : A.LocatedFactor branchGadget)
  (leading : A.MeasuredCopyTile side lead.site) (trailing : A.MeasuredCopyTile side trail.site)
  (branching : A.MeasuredCopyTile side copy.site)

end Split

section Retain

variable {T Z : Type} {Other : T → Type} {B : NativeSeamPlacement R Other Z} {edited : Set S}
  (keep : RetainedFactors A B edited) (live : ∀ s ∈ old.region, s ∉ edited)
  (ports : keep.ReadsPorts) (ends : keep.ReadsEnds) (regions : keep.ReadsRegions)

/-- Retaining tiles in their original rooms keeps the scale product. -/
theorem scaleProduct_retainInOriginalRooms :
    unitOf[old.retainInOriginalRooms keep live ports ends regions] = unitOf[old] := by
  let kept := old.retainInOriginalRooms keep live ports ends regions
  symm
  apply Finset.prod_bij (fun s present => keep.site ⟨s,live s present⟩)
  · exact fun s present => old.retain_mem keep live ports s present
  · intro s here t there same
    exact congrArg Subtype.val (keep.site.injective same)
  · intro s present
    obtain ⟨u,name⟩ := (old.mem_retain_iff keep live ports s).mp present
    exact ⟨u.val,u.property,name⟩
  · intro s present
    let c := keep.site ⟨s,live s present⟩
    have mem : c ∈ kept.region := old.retain_mem keep live ports s present
    change old.scale s = kept.scale c
    simp only [MeasuredCopyInventory.scale,dite_eq_left present,dite_eq_left mem]
    exact (old.retainInOriginalRooms_atSite keep live ports ends regions ⟨s,present⟩).2.1.symm

/-- An edit outside the measured COPY keeps its packed gadget and
its exact full scalar. -/
theorem HasPacking.retainInOriginalRooms {width : ℕ} (packed : old.HasPacking width) :
    (old.retainInOriginalRooms keep live ports ends regions).HasPacking width := by
  obtain ⟨piece,neutral,value⟩ := packed
  refine ⟨piece,neutral,?_⟩
  intro pins
  rw [value,scaleProduct_retainInOriginalRooms keep live ports ends regions]

end Retain

end SymPlGH.TwoSorted.NativeSeamPlacement.MeasuredCopyInventory
