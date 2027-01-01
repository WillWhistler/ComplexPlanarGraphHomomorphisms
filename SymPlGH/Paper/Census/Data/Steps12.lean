module

public import SymPlGH.Paper.Census.Data.Steps12_0
public import SymPlGH.Paper.Census.Data.Steps12_1
public import SymPlGH.Paper.Census.Data.Steps12_2
public import SymPlGH.Paper.Census.Data.Steps12_3
public import SymPlGH.Paper.Census.Data.Steps12_4
public import SymPlGH.Paper.Census.Data.Steps12_5
public import SymPlGH.Paper.Census.Data.Steps12_6
public import SymPlGH.Paper.Census.Data.Steps12_7
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

/-- The step certificates into the level with 12 edge occurrences. -/
def steps12 : List StepCert :=
  steps12_0 ++ steps12_1 ++ steps12_2 ++ steps12_3 ++ steps12_4 ++ steps12_5 ++ steps12_6 ++ steps12_7

theorem steps12_check : steps12.all (StepCert.check level11 level12) = true := by
  simp only [steps12, List.all_append, steps12_0_check, steps12_1_check, steps12_2_check, steps12_3_check, steps12_4_check, steps12_5_check, steps12_6_check, steps12_7_check, Bool.and_self]

/-- Every operation on every representative of the previous level has a certificate. -/
theorem steps12_cover : steps12.map (fun c => (c.src, c.op)) =
    (List.range level11.length).flatMap (fun s => (opsOf (level11.getD s ⟨0, []⟩)).map (s, ·)) := by
  decide +kernel

end SymPlGH.Paper.Census
