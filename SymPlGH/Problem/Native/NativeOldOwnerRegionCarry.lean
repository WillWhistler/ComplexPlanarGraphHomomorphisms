module

public import SymPlGH.Problem.Native.NativeOldOwnerSocketTransport
public import SymPlGH.Problem.NativeSeam.NativeSeamRegionReplacement

/-!
# Carry the old owner attachment through an actual placed replacement
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.NativeSeamPlacement.RegionReplacement

open SymPlGH.Record Set

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {C Wire Y E : Type} {Port : C → Type} {NewPort : Y → Type}
  {A : NativeSeamPlacement R Port Wire} {selected : Set C} {clip : Option (A.ExteriorClip selected)}
  (patch : A.RegionReplacement selected NewPort E clip)
  {layout : CheckerboardMacroPlacement} {owners : Set C} {represented : Set Wire}
  (read : A.OldOwnerMacroSockets layout owners represented)

/-- The surviving owners enter the successor as its literal
retained sites. -/
def retainedOwnerSites : (owners \ selected : Set C) ↪ ({c : C // c ∉ selected} ⊕ Y) :=
  ⟨fun c => .inl ⟨c.val,c.property.2⟩,
    fun _ _ same => Subtype.ext (congrArg (fun c : {c : C // c ∉ selected} => c.val) (Sum.inl.inj same))⟩

/-- A wire touching a retained owner is exterior to this replacement.
This includes the connector of a retained port whose other end is cut. -/
def retainedOwnerWires : A.ownerWires (owners \ selected) ↪ (A.ExteriorWire selected ⊕ E) := by
  have exterior (w : A.ownerWires (owners \ selected)) : w.val ∉ A.internalWires selected := by
    obtain ⟨c,p,atPort⟩ := w.property
    rw [← atPort]
    exact A.seam_exterior selected c.property.2 p
  exact ⟨fun w => .inl ⟨w.val,exterior w⟩,
    fun _ _ same => Subtype.ext (congrArg (fun w : A.ExteriorWire selected => w.val) (Sum.inl.inj same))⟩

local notation "Kept" => read.restrictTo (owners \ selected) (fun _ h => by exact h.1)
local notation "Sites" => retainedOwnerSites (owners := owners) (selected := selected) (Y := Y)
local notation "Wires" => retainedOwnerWires (A := A) (owners := owners) (selected := selected) (E := E)

end SymPlGH.TwoSorted.NativeSeamPlacement.RegionReplacement
