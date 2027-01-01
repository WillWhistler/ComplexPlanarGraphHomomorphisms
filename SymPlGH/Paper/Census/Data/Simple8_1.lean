module

public import SymPlGH.Paper.Census.Data.Simple8_1_0
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps8_1 : List SimpleStepCert :=
  simpleSteps8_1_0

theorem simpleSteps8_1_check : simpleSteps8_1.all (SimpleStepCert.check simple8_0 simple8_1) = true := by
  simp only [simpleSteps8_1, List.all_append, simpleSteps8_1_0_check, Bool.and_self]

/-- Every edge added to every representative of the previous level has a certificate. -/
theorem simpleSteps8_1_cover : simpleSteps8_1.map (fun c => (c.src, c.u, c.w)) =
    (List.range simple8_0.length).flatMap (fun s =>
      (nonEdgesOf (simple8_0.getD s ⟨0, []⟩)).map fun p => (s, p.1, p.2)) := by
  decide +kernel

end SymPlGH.Paper.Census
