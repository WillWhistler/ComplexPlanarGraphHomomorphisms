module

public import SymPlGH.Paper.Census.Data.SimpleLevels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps2_11 : List SimpleStepCert :=
  []

theorem simpleSteps2_11_check : simpleSteps2_11.all (SimpleStepCert.check simple2_10 simple2_11) = true := by
  rfl

/-- Every edge added to every representative of the previous level has a certificate. -/
theorem simpleSteps2_11_cover : simpleSteps2_11.map (fun c => (c.src, c.u, c.w)) =
    (List.range simple2_10.length).flatMap (fun s =>
      (nonEdgesOf (simple2_10.getD s ⟨0, []⟩)).map fun p => (s, p.1, p.2)) := by
  decide +kernel

end SymPlGH.Paper.Census
