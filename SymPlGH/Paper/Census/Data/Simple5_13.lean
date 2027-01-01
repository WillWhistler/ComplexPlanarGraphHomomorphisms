module

public import SymPlGH.Paper.Census.Data.SimpleLevels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps5_13 : List SimpleStepCert :=
  []

theorem simpleSteps5_13_check : simpleSteps5_13.all (SimpleStepCert.check simple5_12 simple5_13) = true := by
  rfl

/-- Every edge added to every representative of the previous level has a certificate. -/
theorem simpleSteps5_13_cover : simpleSteps5_13.map (fun c => (c.src, c.u, c.w)) =
    (List.range simple5_12.length).flatMap (fun s =>
      (nonEdgesOf (simple5_12.getD s ⟨0, []⟩)).map fun p => (s, p.1, p.2)) := by
  decide +kernel

end SymPlGH.Paper.Census
