module

public import SymPlGH.Source.Numeric.NumericChordSwitchCurveProgram
public import SymPlGH.Complexity.Structured.FramedListEnumerate

/-!
# Read the closed-curve component tag at original flag addresses

The reached flag word is computed once per address. A curve is closed
when the reached word contains none of the printed boundary flags.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Diagram SymPlGH.Bridge SymPlGH.Algorithm.Pfaffian SymPlGH.Complexity.Structured

abbrev N_numericCurveClosedMaskProgram := natBitEncoding
abbrev B_numericCurveClosedMaskProgram := boolBitEncoding
abbrev NumericCurveClosedMaskProgram.LN := listBitEncoding N_numericCurveClosedMaskProgram
open NumericCurveClosedMaskProgram
private abbrev Columns := prodBitEncoding LN LN
private abbrev Request := prodBitEncoding numericCurveTablesBits N_numericCurveClosedMaskProgram

noncomputable def avoidFlag : Program (List ℕ × ℕ) Bool (prodBitEncoding LN N_numericCurveClosedMaskProgram) B_numericCurveClosedMaskProgram :=
  (ofFiniteDomain B_numericCurveClosedMaskProgram B_numericCurveClosedMaskProgram Bool.not).comp (numericRowMemberProgram.comp (swapProduct LN N_numericCurveClosedMaskProgram))

@[simp] theorem avoidFlag_run (row : List ℕ) (flag : ℕ) :
    avoidFlag.run (row,flag) = decide (flag ∉ row) := by
  simp [avoidFlag]

end SymPlGH.Source
