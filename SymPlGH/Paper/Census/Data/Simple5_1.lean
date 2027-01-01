module

public import SymPlGH.Paper.Census.Data.Simple5_1_0
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps5_1 : List SimpleStepCert :=
  simpleSteps5_1_0

theorem simpleSteps5_1_check : simpleSteps5_1.all (SimpleStepCert.check simple5_0 simple5_1) = true := by
  simp only [simpleSteps5_1, List.all_append, simpleSteps5_1_0_check, Bool.and_self]

/-- Every edge added to every representative of the previous level has a certificate. -/
theorem simpleSteps5_1_cover : simpleSteps5_1.map (fun c => (c.src, c.u, c.w)) =
    (List.range simple5_0.length).flatMap (fun s =>
      (nonEdgesOf (simple5_0.getD s ⟨0, []⟩)).map fun p => (s, p.1, p.2)) := by
  decide +kernel

end SymPlGH.Paper.Census
