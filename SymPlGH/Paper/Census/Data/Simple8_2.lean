module

public import SymPlGH.Paper.Census.Data.Simple8_2_0
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps8_2 : List SimpleStepCert :=
  simpleSteps8_2_0

theorem simpleSteps8_2_check : simpleSteps8_2.all (SimpleStepCert.check simple8_1 simple8_2) = true := by
  simp only [simpleSteps8_2, List.all_append, simpleSteps8_2_0_check, Bool.and_self]

/-- Every edge added to every representative of the previous level has a certificate. -/
theorem simpleSteps8_2_cover : simpleSteps8_2.map (fun c => (c.src, c.u, c.w)) =
    (List.range simple8_1.length).flatMap (fun s =>
      (nonEdgesOf (simple8_1.getD s ⟨0, []⟩)).map fun p => (s, p.1, p.2)) := by
  decide +kernel

end SymPlGH.Paper.Census
