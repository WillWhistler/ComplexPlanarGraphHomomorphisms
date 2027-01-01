module

public import SymPlGH.Source.Numeric.NumericCheckerboardForestDisjoint

/-!
# Later checkerboard prefixes use only surviving original darts

The recorded history grows. The complementary live address list
can only shrink, using the exact original-address partition at
both prefixes.
-/

@[expose] public section

namespace SymPlGH.Source.MapCode

open SymPlGH.Algorithm.Pfaffian SymPlGH.Complexity.TM2ThreadedListFold

private noncomputable abbrev prefixState (code : MapCode) (root : Fin code.dartCount) (clock : List Unit) :=
  stateAfter numericCheckerboardScheduleTickProgram.run
    (numericCheckerboardScheduleInitial code.checkerboardMoveRows root.val) clock

end SymPlGH.Source.MapCode
