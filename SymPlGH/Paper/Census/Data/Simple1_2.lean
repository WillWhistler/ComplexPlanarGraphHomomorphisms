module

public import SymPlGH.Paper.Census.Data.SimpleLevels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps1_2 : List SimpleStepCert :=
  []

theorem simpleSteps1_2_check : simpleSteps1_2.all (SimpleStepCert.check simple1_1 simple1_2) = true := by
  rfl

/-- Every edge added to every representative of the previous level has a certificate. -/
theorem simpleSteps1_2_cover : simpleSteps1_2.map (fun c => (c.src, c.u, c.w)) =
    (List.range simple1_1.length).flatMap (fun s =>
      (nonEdgesOf (simple1_1.getD s ⟨0, []⟩)).map fun p => (s, p.1, p.2)) := by
  decide +kernel

end SymPlGH.Paper.Census
