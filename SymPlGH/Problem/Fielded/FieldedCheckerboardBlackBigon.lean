module

public import SymPlGH.Problem.Checkerboard.CheckerboardAdjacentRedexCells
public import SymPlGH.Problem.Fielded.FieldedCheckerboardColours
public import SymPlGH.Problem.Fielded.FieldedCheckerboardTracks
public import SymPlGH.Source.Checkerboard.CheckerboardBlackBigonTracks
public import SymPlGH.Source.Numeric.NumericCheckerboardRetiredDartsStayRetired
public import SymPlGH.Source.Numeric.NumericCheckerboardSourceForests
/-!
# The two actual black cells of a numbered bigon

The printed face has its original black shade and both of its
flags are retired. No surviving black host adds any new curve.
The two corners of that displayed face keep both original rims
and their exact separate complementary regions.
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
