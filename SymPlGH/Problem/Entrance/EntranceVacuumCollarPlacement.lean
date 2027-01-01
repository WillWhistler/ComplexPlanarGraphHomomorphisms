module

public import SymPlGH.Problem.Entrance.EntranceVacuumCollar
public import SymPlGH.Problem.Two.TwoPortSquarePlacement

/-!
# Carry the marked source into its actual exterior collar

The rectangle's bottom corners are the original selected inputs.
The other source vertices and the open edges lie strictly outside
that plate. Every actual source occurrence keeps its graph name.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion

open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing RibbonDrawing Kasteleyn Set unitInterval
open SymPlGH.OrderedPortDrawing

private abbrev squash := Set.projIcc (0 : ℝ) 1 zero_le_one

variable {lo hi : unitInterval} (gap : lo < hi) (right : Bool)
variable (H : Plane ≃ₜ Plane) (base : Circle) (radius : ℝ)

private abbrev start := completedInputTime gap (completedVacuumSlot right 1)
private abbrev finish := completedInputTime gap (completedVacuumSlot right 0)
private abbrev angle := middleParameter (start gap right) (finish gap right) (completedVacuumTimes_lt gap right).le
private abbrev rim := roundRimTraversal H base

variable {V E : Type} {G : MultiGraph V E} {ports : Fin 2 ↪ V}

end SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion
