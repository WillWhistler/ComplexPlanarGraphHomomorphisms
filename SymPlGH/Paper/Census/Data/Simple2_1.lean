module

public import SymPlGH.Paper.Census.Data.Simple2_1_0
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps2_1 : List SimpleStepCert :=
  simpleSteps2_1_0

theorem simpleSteps2_1_check : simpleSteps2_1.all (SimpleStepCert.check simple2_0 simple2_1) = true := by
  simp only [simpleSteps2_1, List.all_append, simpleSteps2_1_0_check, Bool.and_self]

/-- Every edge added to every representative of the previous level has a certificate. -/
theorem simpleSteps2_1_cover : simpleSteps2_1.map (fun c => (c.src, c.u, c.w)) =
    (List.range simple2_0.length).flatMap (fun s =>
      (nonEdgesOf (simple2_0.getD s ⟨0, []⟩)).map fun p => (s, p.1, p.2)) := by
  decide +kernel

end SymPlGH.Paper.Census
