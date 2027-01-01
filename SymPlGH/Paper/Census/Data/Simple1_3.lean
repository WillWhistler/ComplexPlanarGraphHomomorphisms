module

public import SymPlGH.Paper.Census.Data.SimpleLevels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps1_3 : List SimpleStepCert :=
  []

theorem simpleSteps1_3_check : simpleSteps1_3.all (SimpleStepCert.check simple1_2 simple1_3) = true := by
  rfl

/-- Every edge added to every representative of the previous level has a certificate. -/
theorem simpleSteps1_3_cover : simpleSteps1_3.map (fun c => (c.src, c.u, c.w)) =
    (List.range simple1_2.length).flatMap (fun s =>
      (nonEdgesOf (simple1_2.getD s ⟨0, []⟩)).map fun p => (s, p.1, p.2)) := by
  decide +kernel

end SymPlGH.Paper.Census
