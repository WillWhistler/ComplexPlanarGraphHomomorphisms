module

public import SymPlGH.Problem.BlackFace.BlackFaceNativeSocketChart
public import SymPlGH.Source.Map.MapNumberedPermutations

/-!
# Number the planar checkerboard rail map

The two endpoint numbers are consecutive for each native rail.
Their common rail number is the original signed rank or the
double matrix position in the original black occurrence order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Source.Permutation SymPlGH.TwoSorted
open scoped Classical

variable (input : PlaneInput)
variable (success : (numberedCheckerboardProgram.run
  (numericCheckerboardTables (publicBlockFaceMap input))).1 = true)

abbrev BlackFaceNumberedRibbons.extra := checkerboardNativeRibbonExtra input success
open BlackFaceNumberedRibbons
private abbrev system := checkerboardNativeRibbonSystem input success
abbrev BlackFaceNumberedRibbons.count :=
  (checkerboardLeftRailCount input + checkerboardRightRailCount input) * 2

/-- The explicit consecutive endpoint numbering of the doubled map. -/
def checkerboardRibbonDartNumber : VariableRibbonDart (extra input success) ≃ Fin (count input) :=
  (checkerboardRibbonDart input success).trans
    (((checkerboardNativeWireNumber input success).trans finSumFinEquiv).prodCongr finTwoEquiv.symm |>.trans finProdFinEquiv)

end SymPlGH.Record
