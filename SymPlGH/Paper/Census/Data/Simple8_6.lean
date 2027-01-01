module

public import SymPlGH.Paper.Census.Data.Simple8_6_0
public import SymPlGH.Paper.Census.Data.Simple8_6_1
public import SymPlGH.Paper.Census.Data.Simple8_6_2
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps8_6 : List SimpleStepCert :=
  simpleSteps8_6_0 ++ simpleSteps8_6_1 ++ simpleSteps8_6_2

theorem simpleSteps8_6_check : simpleSteps8_6.all (SimpleStepCert.check simple8_5 simple8_6) = true := by
  simp only [simpleSteps8_6, List.all_append, simpleSteps8_6_0_check, simpleSteps8_6_1_check, simpleSteps8_6_2_check, Bool.and_self]

/-- Every edge added to every representative of the previous level has a certificate. -/
theorem simpleSteps8_6_cover : simpleSteps8_6.map (fun c => (c.src, c.u, c.w)) =
    (List.range simple8_5.length).flatMap (fun s =>
      (nonEdgesOf (simple8_5.getD s ⟨0, []⟩)).map fun p => (s, p.1, p.2)) := by
  decide +kernel

end SymPlGH.Paper.Census
