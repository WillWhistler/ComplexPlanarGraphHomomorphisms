module

public import SymPlGH.Problem.Fielded.FieldedCheckerboardColours
public import SymPlGH.Problem.Fielded.FieldedCheckerboardTracks
public import SymPlGH.Source.Checkerboard.CheckerboardPrimalJoinTracks
public import SymPlGH.Source.Numeric.NumericCheckerboardSourceForests
public import SymPlGH.Source.Numeric.NumericCheckerboardRetiredDartsStayRetired

/-!
# The actual numbered degree-two move has no newly used track

The two joined primal edge names are the ones in the selected edit.
The raw schedule retains the original addresses and the inherited
face bits, so all geometric tracks and singleton sites of the new
carrier are already part of the old one.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Algorithm.Pfaffian SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.TwoSorted PlanarHom PlanarHom.MultiGraph Set

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

private abbrev code (input : FieldedEvenEdgefulInput R) := publicBlockFaceMap input.val.val.graph
private abbrev livePrefix (input : FieldedEvenEdgefulInput R) (clock : List Unit) :=
  fieldedEvenCheckerboardSchedulePrefix R input clock

end SymPlGH.Record
