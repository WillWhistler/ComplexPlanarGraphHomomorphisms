module

public import SymPlGH.Problem.Fielded.FieldedCheckerboardDegreeTwoTracks
public import SymPlGH.Problem.Checkerboard.CheckerboardDegreeTwoRimSeam
public import SymPlGH.Source.Checkerboard.CheckerboardDegreeTwoNumberedConnectors
public import SymPlGH.Source.Checkerboard.CheckerboardDegreeTwoHostCharts
public import SymPlGH.Source.Checkerboard.CheckerboardPrimalArmRetention
public import SymPlGH.Source.Numeric.NumericCheckerboardRetiredDartsStayRetired
public import SymPlGH.Source.Numeric.NumericCheckerboardSourceForests
/-!
# The live control charts of the selected numbered degree-two move

The third host chart keeps both original flag addresses. The
joined primal tree keeps all four original arms of the two
retired charts, in the next prefix's literal carrier.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.Permutation SymPlGH.Algorithm.Pfaffian
open Equiv Equiv.Perm SymPlGH.TwoSorted PlanarHom PlanarHom.MultiGraph Set

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

private abbrev code (input : FieldedEvenEdgefulInput R) := publicBlockFaceMap input.val.val.graph
private abbrev livePrefix (input : FieldedEvenEdgefulInput R) (clock : List Unit) :=
  fieldedEvenCheckerboardSchedulePrefix R input clock

end SymPlGH.Record
