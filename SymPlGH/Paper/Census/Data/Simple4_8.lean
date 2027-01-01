module

public import SymPlGH.Paper.Census.Data.SimpleLevels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps4_8 : List SimpleStepCert :=
  []

theorem simpleSteps4_8_check : simpleSteps4_8.all (SimpleStepCert.check simple4_7 simple4_8) = true := by
  rfl

/-- Every edge added to every representative of the previous level has a certificate. -/
theorem simpleSteps4_8_cover : simpleSteps4_8.map (fun c => (c.src, c.u, c.w)) =
    (List.range simple4_7.length).flatMap (fun s =>
      (nonEdgesOf (simple4_7.getD s ⟨0, []⟩)).map fun p => (s, p.1, p.2)) := by
  decide +kernel

end SymPlGH.Paper.Census
