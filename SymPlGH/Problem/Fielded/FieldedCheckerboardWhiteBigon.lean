module

public import SymPlGH.Problem.Checkerboard.CheckerboardWhiteBigonHostPath
public import SymPlGH.Problem.Fielded.FieldedCheckerboardColours
public import SymPlGH.Problem.Fielded.FieldedCheckerboardTracks
public import SymPlGH.Problem.Selected.SelectedTrackRedex
public import SymPlGH.Source.Numeric.NumericCheckerboardRetiredDartsStayRetired
public import SymPlGH.Source.Numeric.NumericCheckerboardSourceForests
/-!
# The actual new crosscut of a numbered white bigon

The public edit leaves a surviving black flag on each side.
The new dual forest needs the old white-face path and its two
retired-edge spokes to connect those same flags.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Algorithm.Pfaffian
open Equiv Equiv.Perm Permutation SymPlGH.TwoSorted PlanarHom PlanarHom.MultiGraph Set
open PlanarHom.PlanarityLRRealization PlanarHom.RadialPottsAssemblyGeometry
open SymPlGH.Bridge.RotationWheel unitInterval

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

private abbrev code (input : FieldedEvenEdgefulInput R) := publicBlockFaceMap input.val.val.graph
private abbrev livePrefix (input : FieldedEvenEdgefulInput R) (clock : List Unit) :=
  fieldedEvenCheckerboardSchedulePrefix R input clock

end SymPlGH.Record
