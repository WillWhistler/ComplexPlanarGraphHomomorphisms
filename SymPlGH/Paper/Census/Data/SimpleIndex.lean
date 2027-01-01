module

public import SymPlGH.Paper.Census.Data.SimpleLevels

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

/-- The simple graphs on `V` vertices with `e` edges, up to isomorphism (`V ≤ 8`, `e ≤ 13`). -/
def simpleLevel : ℕ → ℕ → List GraphCode
  | 1, 0 => simple1_0
  | 1, 1 => simple1_1
  | 1, 2 => simple1_2
  | 1, 3 => simple1_3
  | 1, 4 => simple1_4
  | 1, 5 => simple1_5
  | 1, 6 => simple1_6
  | 1, 7 => simple1_7
  | 1, 8 => simple1_8
  | 1, 9 => simple1_9
  | 1, 10 => simple1_10
  | 1, 11 => simple1_11
  | 1, 12 => simple1_12
  | 1, 13 => simple1_13
  | 2, 0 => simple2_0
  | 2, 1 => simple2_1
  | 2, 2 => simple2_2
  | 2, 3 => simple2_3
  | 2, 4 => simple2_4
  | 2, 5 => simple2_5
  | 2, 6 => simple2_6
  | 2, 7 => simple2_7
  | 2, 8 => simple2_8
  | 2, 9 => simple2_9
  | 2, 10 => simple2_10
  | 2, 11 => simple2_11
  | 2, 12 => simple2_12
  | 2, 13 => simple2_13
  | 3, 0 => simple3_0
  | 3, 1 => simple3_1
  | 3, 2 => simple3_2
  | 3, 3 => simple3_3
  | 3, 4 => simple3_4
  | 3, 5 => simple3_5
  | 3, 6 => simple3_6
  | 3, 7 => simple3_7
  | 3, 8 => simple3_8
  | 3, 9 => simple3_9
  | 3, 10 => simple3_10
  | 3, 11 => simple3_11
  | 3, 12 => simple3_12
  | 3, 13 => simple3_13
  | 4, 0 => simple4_0
  | 4, 1 => simple4_1
  | 4, 2 => simple4_2
  | 4, 3 => simple4_3
  | 4, 4 => simple4_4
  | 4, 5 => simple4_5
  | 4, 6 => simple4_6
  | 4, 7 => simple4_7
  | 4, 8 => simple4_8
  | 4, 9 => simple4_9
  | 4, 10 => simple4_10
  | 4, 11 => simple4_11
  | 4, 12 => simple4_12
  | 4, 13 => simple4_13
  | 5, 0 => simple5_0
  | 5, 1 => simple5_1
  | 5, 2 => simple5_2
  | 5, 3 => simple5_3
  | 5, 4 => simple5_4
  | 5, 5 => simple5_5
  | 5, 6 => simple5_6
  | 5, 7 => simple5_7
  | 5, 8 => simple5_8
  | 5, 9 => simple5_9
  | 5, 10 => simple5_10
  | 5, 11 => simple5_11
  | 5, 12 => simple5_12
  | 5, 13 => simple5_13
  | 6, 0 => simple6_0
  | 6, 1 => simple6_1
  | 6, 2 => simple6_2
  | 6, 3 => simple6_3
  | 6, 4 => simple6_4
  | 6, 5 => simple6_5
  | 6, 6 => simple6_6
  | 6, 7 => simple6_7
  | 6, 8 => simple6_8
  | 6, 9 => simple6_9
  | 6, 10 => simple6_10
  | 6, 11 => simple6_11
  | 6, 12 => simple6_12
  | 6, 13 => simple6_13
  | 7, 0 => simple7_0
  | 7, 1 => simple7_1
  | 7, 2 => simple7_2
  | 7, 3 => simple7_3
  | 7, 4 => simple7_4
  | 7, 5 => simple7_5
  | 7, 6 => simple7_6
  | 7, 7 => simple7_7
  | 7, 8 => simple7_8
  | 7, 9 => simple7_9
  | 7, 10 => simple7_10
  | 7, 11 => simple7_11
  | 7, 12 => simple7_12
  | 7, 13 => simple7_13
  | 8, 0 => simple8_0
  | 8, 1 => simple8_1
  | 8, 2 => simple8_2
  | 8, 3 => simple8_3
  | 8, 4 => simple8_4
  | 8, 5 => simple8_5
  | 8, 6 => simple8_6
  | 8, 7 => simple8_7
  | 8, 8 => simple8_8
  | 8, 9 => simple8_9
  | 8, 10 => simple8_10
  | 8, 11 => simple8_11
  | 8, 12 => simple8_12
  | 8, 13 => simple8_13
  | _, _ => []

end SymPlGH.Paper.Census
