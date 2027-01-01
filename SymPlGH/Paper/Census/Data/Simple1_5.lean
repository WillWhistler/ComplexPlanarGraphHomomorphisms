module

public import SymPlGH.Paper.Census.Data.SimpleLevels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps1_5 : List SimpleStepCert :=
  []

theorem simpleSteps1_5_check : simpleSteps1_5.all (SimpleStepCert.check simple1_4 simple1_5) = true := by
  rfl

/-- Every edge added to every representative of the previous level has a certificate. -/
theorem simpleSteps1_5_cover : simpleSteps1_5.map (fun c => (c.src, c.u, c.w)) =
    (List.range simple1_4.length).flatMap (fun s =>
      (nonEdgesOf (simple1_4.getD s ⟨0, []⟩)).map fun p => (s, p.1, p.2)) := by
  decide +kernel

end SymPlGH.Paper.Census
