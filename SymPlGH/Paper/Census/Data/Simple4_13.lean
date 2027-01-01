module

public import SymPlGH.Paper.Census.Data.SimpleLevels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps4_13 : List SimpleStepCert :=
  []

theorem simpleSteps4_13_check : simpleSteps4_13.all (SimpleStepCert.check simple4_12 simple4_13) = true := by
  rfl

/-- Every edge added to every representative of the previous level has a certificate. -/
theorem simpleSteps4_13_cover : simpleSteps4_13.map (fun c => (c.src, c.u, c.w)) =
    (List.range simple4_12.length).flatMap (fun s =>
      (nonEdgesOf (simple4_12.getD s ⟨0, []⟩)).map fun p => (s, p.1, p.2)) := by
  decide +kernel

end SymPlGH.Paper.Census
