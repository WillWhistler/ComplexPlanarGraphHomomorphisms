module

public import SymPlGH.Paper.Census.Data.Simple8_5_0
public import SymPlGH.Paper.Census.Data.Simple8_5_1
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps8_5 : List SimpleStepCert :=
  simpleSteps8_5_0 ++ simpleSteps8_5_1

theorem simpleSteps8_5_check : simpleSteps8_5.all (SimpleStepCert.check simple8_4 simple8_5) = true := by
  simp only [simpleSteps8_5, List.all_append, simpleSteps8_5_0_check, simpleSteps8_5_1_check, Bool.and_self]

/-- Every edge added to every representative of the previous level has a certificate. -/
theorem simpleSteps8_5_cover : simpleSteps8_5.map (fun c => (c.src, c.u, c.w)) =
    (List.range simple8_4.length).flatMap (fun s =>
      (nonEdgesOf (simple8_4.getD s ⟨0, []⟩)).map fun p => (s, p.1, p.2)) := by
  decide +kernel

end SymPlGH.Paper.Census
