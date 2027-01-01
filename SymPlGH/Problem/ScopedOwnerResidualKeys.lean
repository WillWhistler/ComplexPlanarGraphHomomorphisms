module

public import SymPlGH.Problem.Native.NativeScopedOwnerCensus

/-!
# Keep residual coefficient names through a paid physical replacement
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.NativeSeamPlacement.OldOwnerMacroSockets

open SymPlGH.Record Set

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {Site Wire : Type} {Port : Site → Type} {A : NativeSeamPlacement R Port Wire}
  {layout : CheckerboardMacroPlacement} {owners : Set Site} {wires : Set Wire}
  (read : A.OldOwnerMacroSockets layout owners wires)

/-- Printed coefficient keys without a separate factor in the
physical scope. They contribute inside the complementary contraction. -/
def residualKeys : Set ℕ :=
  {key | (∃ site, layout.ownerKeyAt site = some key) ∧ key ∉ Set.range read.key}

end SymPlGH.TwoSorted.NativeSeamPlacement.OldOwnerMacroSockets

namespace SymPlGH.TwoSorted.NativeSeamPlacement.RegionReplacement

open SymPlGH.Record Set

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {Site Wire : Type} {Port : Site → Type} {A : NativeSeamPlacement R Port Wire}
  {layout : CheckerboardMacroPlacement} {owners : Set Site} {wires : Set Wire}
  (read : A.OldOwnerMacroSockets layout owners wires)
  {selected : Set Site} {Y E : Type} {NewPort : Y → Type} {clip : Option (A.ExteriorClip selected)}
  (patch : A.RegionReplacement selected NewPort E clip)
  (edit : CheckerboardMacroReplayEdit)

local notation "After" => checkerboardMacroReplayEditProgram.run (layout,edit)

end SymPlGH.TwoSorted.NativeSeamPlacement.RegionReplacement
