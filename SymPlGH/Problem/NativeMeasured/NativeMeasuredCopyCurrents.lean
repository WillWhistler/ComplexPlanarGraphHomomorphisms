module

public import SymPlGH.Problem.Native.NativeOrderedCopyRetention
public import SymPlGH.Problem.NativeMeasured.NativeMeasuredCopyFork
public import SymPlGH.Problem.Marked.MarkedTwoSidedReturn
public import SymPlGH.Problem.Marked.MarkedUniformOperators

/-!
# The literal port currents of measured COPY tiles
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.NativeSeamPlacement

open SymPlGH.TwoSorted.NativeOrderedRailPiece SymPlGH.TwoSorted.NativeRailPiece SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.Record.CheckerboardSiteCoupon (localSocket_injective)
open SymPlGH.Source
open scoped Classical

variable {q n : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {Site Wire : Type} {Port : Site → Type} {A : NativeSeamPlacement R Port Wire}
  {site : Site} {word : Fin n → Bool} {G : ResidueBoundaryGadget R word}

variable {side : Bool}

end SymPlGH.TwoSorted.NativeSeamPlacement

namespace SymPlGH.TwoSorted.NativeSeamPlacement.MeasuredCopyInventory

open Set SymPlGH.TwoSorted.NativeRailPiece
open scoped Classical

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {side : Bool}
  {S W T Z : Type} {Port : S → Type} {Other : T → Type}
  {A : NativeSeamPlacement R Port W} {B : NativeSeamPlacement R Other Z}
  {old next : A.MeasuredCopyInventory side}

/-- The measured neutral tiles keep their literal legal seam currents. -/
def HasNeutralTiles (old : A.MeasuredCopyInventory side) : Prop :=
  ∀ c : {s : S // s ∈ old.region}, (old.tile c).gadget.HasNeutralPorts

/-- A single neutral tile has neutral tiles. -/
theorem HasNeutralTiles.single {s : S} (tile : A.MeasuredCopyTile side s)
    (neutral : tile.gadget.HasNeutralPorts) : (MeasuredCopyInventory.single tile).HasNeutralTiles := by
  rintro ⟨c,used⟩
  have same : c = s := Finset.mem_singleton.mp used
  subst c
  exact neutral

/-- Joining two inventories with neutral tiles gives neutral tiles. -/
theorem HasNeutralTiles.join (before : old.HasNeutralTiles) (after : next.HasNeutralTiles)
    {p r : W × Bool} {mate : r = (p.1,!p.2)}
    {left : (A.ends.symm p).1 ∈ old.region} {right : (A.ends.symm r).1 ∈ next.region} :
    (old.join next p r mate left right).HasNeutralTiles := by
  intro c
  let chosen : A.MeasuredCopyTile side c.val :=
    if used : c.val ∈ old.region then old.tile ⟨c.val,used⟩
    else next.tile ⟨c.val,(Finset.mem_union.mp c.property).resolve_left used⟩
  change chosen.gadget.HasNeutralPorts
  let legal (tile : A.MeasuredCopyTile side c.val) := tile.gadget.HasNeutralPorts
  by_cases used : c.val ∈ old.region
  · have selected : chosen = old.tile ⟨c.val,used⟩ := dite_eq_left used
    exact (congrArg legal selected).mpr (before _)
  · have selected : chosen = next.tile ⟨c.val,(Finset.mem_union.mp c.property).resolve_left used⟩ :=
      dite_eq_right used
    exact (congrArg legal selected).mpr (after _)

/-- Retaining factors keeps neutral tiles. -/
theorem HasNeutralTiles.retain (before : old.HasNeutralTiles)
    {edited : Set S} (keep : RetainedFactors A B edited) (live : ∀ s ∈ old.region, s ∉ edited)
    (ports : keep.ReadsPorts) (ends : keep.ReadsEnds) (regions : keep.ReadsRegions) :
    (old.retainInOriginalRooms keep live ports ends regions).HasNeutralTiles := by
  intro c
  have preserve {a b : T} {tile : B.MeasuredCopyTile side a} (same : a = b)
      (neutral : tile.gadget.HasNeutralPorts) :
      (same ▸ tile : B.MeasuredCopyTile side b).gadget.HasNeutralPorts := by
    subst b
    exact neutral
  change ((old.retainInOriginalRooms keep live ports ends regions).tile c).gadget.HasNeutralPorts
  unfold retainInOriginalRooms
  exact preserve _ (before _)

variable {firstWord lastWord : Fin 2 → Bool} {copyWord : Fin 3 → Bool}
  {firstGadget : ResidueBoundaryGadget R firstWord} {lastGadget : ResidueBoundaryGadget R lastWord}
  {copyGadget : ResidueBoundaryGadget R copyWord}
  (lead : A.LocatedFactor firstGadget) (trail : A.LocatedFactor lastGadget) (copy : A.LocatedFactor copyGadget)
  (leading : A.MeasuredCopyTile side lead.site) (trailing : A.MeasuredCopyTile side trail.site)
  (branching : A.MeasuredCopyTile side copy.site)

end SymPlGH.TwoSorted.NativeSeamPlacement.MeasuredCopyInventory

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

variable {q a b : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → R.PortCurrent} {r : Fin b → R.PortCurrent}

end SymPlGH.TwoSorted.MarkedRectangularOperator
