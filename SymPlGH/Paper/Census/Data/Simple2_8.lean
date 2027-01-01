module

public import SymPlGH.Paper.Census.Data.SimpleLevels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps2_8 : List SimpleStepCert :=
  []

theorem simpleSteps2_8_check : simpleSteps2_8.all (SimpleStepCert.check simple2_7 simple2_8) = true := by
  rfl

/-- Every edge added to every representative of the previous level has a certificate. -/
theorem simpleSteps2_8_cover : simpleSteps2_8.map (fun c => (c.src, c.u, c.w)) =
    (List.range simple2_7.length).flatMap (fun s =>
      (nonEdgesOf (simple2_7.getD s ⟨0, []⟩)).map fun p => (s, p.1, p.2)) := by
  decide +kernel

end SymPlGH.Paper.Census
