module

public import SymPlGH.Paper.Census.Data.Simple5_5_0
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps5_5 : List SimpleStepCert :=
  simpleSteps5_5_0

theorem simpleSteps5_5_check : simpleSteps5_5.all (SimpleStepCert.check simple5_4 simple5_5) = true := by
  simp only [simpleSteps5_5, List.all_append, simpleSteps5_5_0_check, Bool.and_self]

/-- Every edge added to every representative of the previous level has a certificate. -/
theorem simpleSteps5_5_cover : simpleSteps5_5.map (fun c => (c.src, c.u, c.w)) =
    (List.range simple5_4.length).flatMap (fun s =>
      (nonEdgesOf (simple5_4.getD s ⟨0, []⟩)).map fun p => (s, p.1, p.2)) := by
  decide +kernel

end SymPlGH.Paper.Census
