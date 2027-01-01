module

public import SymPlGH.Problem.Native.NativeOldOwnerRegionCarry

/-!
# Match the numbered coefficient census to the scoped physical owners
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.NativeSeamPlacement

open SymPlGH.Record Set

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {C Wire : Type} {Port : C → Type} {A : NativeSeamPlacement R Port Wire}
  {layout : CheckerboardMacroPlacement} {owners : Set C} {wires : Set Wire}
  (read : A.OldOwnerMacroSockets layout owners wires)

namespace OldOwnerMacroSockets

end OldOwnerMacroSockets

namespace RegionReplacement

variable {selected : Set C} {Y E : Type} {NewPort : Y → Type} {clip : Option (A.ExteriorClip selected)}
  (patch : A.RegionReplacement selected NewPort E clip)
  (edit : CheckerboardMacroReplayEdit)

local notation "After" => checkerboardMacroReplayEditProgram.run (layout,edit)

end RegionReplacement
end SymPlGH.TwoSorted.NativeSeamPlacement
