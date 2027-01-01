module

public import SymPlGH.Problem.Fielded.FieldedCheckerboardDegreeTwoControls
public import SymPlGH.Problem.Checkerboard.CheckerboardDegreeTwoControlPorts
public import SymPlGH.Problem.Checkerboard.CheckerboardAdjacentRedexCells
public import SymPlGH.Problem.Checkerboard.CheckerboardDegreeTwoRedexConfinement

/-!
# The two single-rail crossings in the numbered redex

The retained chart and the newly joined primal connector are
read from the same successor prefix as the two complementary
cells. The port names are original outgoing darts.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Algorithm.Pfaffian
open Equiv Equiv.Perm SymPlGH.TwoSorted PlanarHom PlanarHom.MultiGraph Set
open PlanarHom.PlanarityLRRealization PlanarHom.RadialPottsAssemblyGeometry
open SymPlGH.Bridge.RotationWheel

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

private abbrev code (input : FieldedEvenEdgefulInput R) := publicBlockFaceMap input.val.val.graph
private abbrev livePrefix (input : FieldedEvenEdgefulInput R) (clock : List Unit) :=
  fieldedEvenCheckerboardSchedulePrefix R input clock

end SymPlGH.Record
