module

public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.Data.Steps10
public import SymPlGH.Paper.Census.Data.Parity10
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

/-- Representatives with a loop or a pendant vertex, each with a certificate of a loop or a pendant edge into it. -/
def parityVia10 : List (ℕ × ℕ) := [(4, 6), (5, 0)]

theorem parityVia10_ok : parityVia10.all (viaOk steps10) = true := by
  decide +kernel

theorem parityVia10_cover : (List.range level10.length).all (fun i =>
    parityIdx10.contains i || (parityVia10.map Prod.fst).contains i) = true := by
  decide +kernel

end SymPlGH.Paper.Census
