module

public import SymPlGH.Paper.Census.Data.Simple5_6_0
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps5_6 : List SimpleStepCert :=
  simpleSteps5_6_0

theorem simpleSteps5_6_check : simpleSteps5_6.all (SimpleStepCert.check simple5_5 simple5_6) = true := by
  simp only [simpleSteps5_6, List.all_append, simpleSteps5_6_0_check, Bool.and_self]

/-- Every edge added to every representative of the previous level has a certificate. -/
theorem simpleSteps5_6_cover : simpleSteps5_6.map (fun c => (c.src, c.u, c.w)) =
    (List.range simple5_5.length).flatMap (fun s =>
      (nonEdgesOf (simple5_5.getD s ⟨0, []⟩)).map fun p => (s, p.1, p.2)) := by
  decide +kernel

end SymPlGH.Paper.Census
