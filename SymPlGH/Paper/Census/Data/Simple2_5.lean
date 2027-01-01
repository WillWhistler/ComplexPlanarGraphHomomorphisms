module

public import SymPlGH.Paper.Census.Data.SimpleLevels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps2_5 : List SimpleStepCert :=
  []

theorem simpleSteps2_5_check : simpleSteps2_5.all (SimpleStepCert.check simple2_4 simple2_5) = true := by
  rfl

/-- Every edge added to every representative of the previous level has a certificate. -/
theorem simpleSteps2_5_cover : simpleSteps2_5.map (fun c => (c.src, c.u, c.w)) =
    (List.range simple2_4.length).flatMap (fun s =>
      (nonEdgesOf (simple2_4.getD s ⟨0, []⟩)).map fun p => (s, p.1, p.2)) := by
  decide +kernel

end SymPlGH.Paper.Census
