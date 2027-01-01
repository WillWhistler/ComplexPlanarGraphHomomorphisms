module

public import SymPlGH.Problem.Planar.PlanarPottsTwoCornerEdgeInput
public import SymPlGH.Problem.Planar.PlanarPottsPendantNumericTables

/-!
# Total numeric tables for a two-corner edge insertion

The raw operation updates two selected entries of the framed rotation
table and appends the old successors as the two fresh rotation entries.
It appends a transposed pair to the pairing table. Out-of-range numeric
indices remain total through `List.set` and `getD`; the exact map-table
comparison uses two distinct certified darts.
-/

@[expose] public section

namespace SymPlGH.Problem.Potts

open SymPlGH.Source

/-- Total raw-table update for inserting one edge at two old corners. -/
def twoCornerNumericTables (first second : ℕ)
    (tables : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let n := tables.1.length
  (((tables.1.set first n).set second (n + 1)) ++
      [tables.1[first]?.getD 0, tables.1[second]?.getD 0],
    tables.2 ++ [n + 1, n])

end SymPlGH.Problem.Potts
