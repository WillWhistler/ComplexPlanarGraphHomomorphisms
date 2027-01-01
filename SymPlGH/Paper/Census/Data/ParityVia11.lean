module

public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.Data.Steps11
public import SymPlGH.Paper.Census.Data.Parity11
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

/-- Representatives with a loop or a pendant vertex, each with a certificate of a loop or a pendant edge into it. -/
def parityVia11 : List (ℕ × ℕ) := [(0, 104), (1, 101), (2, 138), (3, 36), (4, 6), (6, 95), (10, 0), (11, 134), (12, 167), (13, 4), (14, 7), (16, 1), (17, 136), (18, 97), (20, 64), (21, 10), (22, 102), (25, 42), (28, 135), (33, 131), (34, 94), (37, 141), (38, 69), (41, 162), (44, 164), (45, 129), (47, 32), (48, 128), (49, 38)]

theorem parityVia11_ok : parityVia11.all (viaOk steps11) = true := by
  decide +kernel

theorem parityVia11_cover : (List.range level11.length).all (fun i =>
    parityIdx11.contains i || (parityVia11.map Prod.fst).contains i) = true := by
  decide +kernel

end SymPlGH.Paper.Census
