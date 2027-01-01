module

public import SymPlGH.Problem.NativeMeasured.NativeMeasuredCopyRotation

/-!
# Join the ordered connector circuits of two measured COPY regions
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.NativeSeamPlacement.MeasuredCopyInventory

open PlanarHom MultiGraph Set Kasteleyn PlanarityLRRealization
open Equiv Equiv.Perm SymPlGH.Source.Permutation
open scoped Classical

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {side : Bool}
  {S W : Type} {Port : S → Type} {A : NativeSeamPlacement R Port W} [Finite W]
  (old next : A.MeasuredCopyInventory side) (joinEnd mateEnd : W × Bool)
  (paired : mateEnd = (joinEnd.1,!joinEnd.2))

local notation "Owner" => fun (p : W × Bool) => (A.ends.symm p).1
local notation "Host" => fun (p : Dart W) => (A.tileConnectorGraph.dartPair p).1
local notation "JoinDart" => nativeSocketDart joinEnd
local notation "MateDart" => nativeSocketDart mateEnd

variable (entry : (A.ends.symm joinEnd).1 ∈ old.region)
  (receive : (A.ends.symm mateEnd).1 ∈ next.region)

local notation "Joined" => old.join next joinEnd mateEnd paired entry receive

omit old next joinEnd mateEnd in
/-- A single measured paid COPY or sleeve yields its own original
socket rotation, with no internal connector yet selected. -/
theorem single_firstReturn {site : S} (copy : A.MeasuredCopyTile side site) :
    let rotor := (MeasuredCopyInventory.single copy).measuredRotation.rotation * selectedRibbonMate (∅ : Set W)
    FirstReturnOnMarked rotor {d | d ∈ copy.ribbonRow} copy.ribbonRow.formPerm := by
  intro rotor d there
  have atSite := (copy.mem_ribbonRow d).mp there
  have inside : site ∈ (MeasuredCopyInventory.single copy).region := Finset.mem_singleton_self _
  have reading : (MeasuredCopyInventory.single copy).measuredRotation.row site = copy.ribbonRow := by
    rw [measuredRotation_atSite _ _ inside]
    rfl
  refine ⟨1,by decide,?_,fun k live early => by omega⟩
  change (((MeasuredCopyInventory.single copy).measuredRotation.rotation *
    selectedRibbonMate (∅ : Set W)) ^ (1 : ℕ)) d = _
  rw [pow_one,selectedRibbonMate_empty,mul_one,RotationRows.rotation_apply,atSite,reading]

end SymPlGH.TwoSorted.NativeSeamPlacement.MeasuredCopyInventory
