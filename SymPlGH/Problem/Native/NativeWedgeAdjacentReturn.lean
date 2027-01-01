module

public import SymPlGH.Problem.Paid.PaidSavedHostTileTree
public import SymPlGH.Problem.Measured.MeasuredTerminalRibbonPiece
public import SymPlGH.Problem.Numbered.NumberedOccurrencePathReversal
public import SymPlGH.Problem.Numbered.NumberedOccurrencePathAppend
public import SymPlGH.Problem.Ordered.OrderedCutDartRows
public import SymPlGH.Problem.Measured.MeasuredTerminalWedgeGate
public import SymPlGH.Problem.Directed.DirectedCycleJordan
public import SymPlGH.Problem.Selected.SelectedDrawingSupport
public import SymPlGH.Problem.CycleFromTwoPaths
public import SymPlGH.Problem.DirectOriginalDart
public import SymPlGH.Problem.Numbered.NumberedOccurrencePath
public import SymPlGH.Source.NamedEdgeForest
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import SymPlGH.Problem.Projected.ProjectedHostPlacedCycle

/-!
# Follow the measured join of an adjacent pair of host factors
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.NativeSeamPlacement.HostSocketLink

open PlanarHom MultiGraph Set SymPlGH.Source

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {S W : Type} {Port : S → Type} {A : NativeSeamPlacement R Port W}
  {first last : W × Bool}

/-- Follow exactly the same tiles and connectors in the other direction. -/
def reverse : {first last : W × Bool} → A.HostSocketLink first last → A.HostSocketLink last first
  | _, _, .tile t x y => .tile t y x
  | _, _, .connector w b => by
    cases b <;> exact .connector w _
  | _, _, .join x y => y.reverse.join x.reverse

end SymPlGH.TwoSorted.NativeSeamPlacement.HostSocketLink

namespace SymPlGH.Record.PlacedHostFactorRow

open SymPlGH.TwoSorted NativeSeamPlacement PlanarHom MultiGraph Set SymPlGH.Source

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {S W : Type} {Port : S → Type} {A : NativeSeamPlacement R Port W}
  {before after : List ProjectedHostTree} {left right : ProjectedHostTree}

end SymPlGH.Record.PlacedHostFactorRow
