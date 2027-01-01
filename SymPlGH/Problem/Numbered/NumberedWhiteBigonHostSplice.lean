module

public import SymPlGH.Problem.Fielded.FieldedCheckerboardWhiteBigon
public import SymPlGH.Source.Numeric.NumericCheckerboardScheduleForests
public import SymPlGH.Source.Numeric.NumericWhiteBigonHostSlots

/-!
# Retained host slots at the printed white-bigon splice

The new slot at a survivor carries the exact original address
read before cutting. Only the reverse successors across the two
black gaps change. The new successor there is the old predecessor
of the opposite gap.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open SymPlGH.Algorithm.Pfaffian Equiv Equiv.Perm Permutation

variable {source current next : MapCode} {well : source.WellFormed}
  {valid : current.WellFormed} {nextValid : next.WellFormed}
  {old : NumericCheckerboardScheduleState}
  {origin : Fin current.dartCount → Fin source.dartCount}
  {nextOrigin : Fin next.dartCount → Fin source.dartCount}
  {root d : Fin current.dartCount}

end SymPlGH.Source.MapCode

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.TM2ThreadedListFold Equiv SymPlGH.TwoSorted

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

private abbrev code (input : FieldedEvenEdgefulInput R) := publicBlockFaceMap input.val.val.graph
private abbrev livePrefix (input : FieldedEvenEdgefulInput R) (clock : List Unit) :=
  fieldedEvenCheckerboardSchedulePrefix R input clock

end SymPlGH.Record
