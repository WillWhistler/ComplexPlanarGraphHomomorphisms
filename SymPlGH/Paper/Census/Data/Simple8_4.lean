module

public import SymPlGH.Paper.Census.Data.Simple8_4_0
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps8_4 : List SimpleStepCert :=
  simpleSteps8_4_0

theorem simpleSteps8_4_check : simpleSteps8_4.all (SimpleStepCert.check simple8_3 simple8_4) = true := by
  simp only [simpleSteps8_4, List.all_append, simpleSteps8_4_0_check, Bool.and_self]

/-- Every edge added to every representative of the previous level has a certificate. -/
theorem simpleSteps8_4_cover : simpleSteps8_4.map (fun c => (c.src, c.u, c.w)) =
    (List.range simple8_3.length).flatMap (fun s =>
      (nonEdgesOf (simple8_3.getD s ⟨0, []⟩)).map fun p => (s, p.1, p.2)) := by
  decide +kernel

end SymPlGH.Paper.Census
