module

public import SymPlGH.Source.BoundaryRotationInverse
public import SymPlGH.Source.PairGlueConsecutiveBoundary
public import SymPlGH.Source.DisjointUnionGenus

/-!
# Planar first-leg insertion by an adjacent boundary join

Rotate the host boundary backward so its first physical port is last in
the host block. That port and the first box port are then consecutive in
the disjoint boundary. Gluing them and rotating the survivor to the first
position gives an explicitly planar first-leg insertion.
-/

@[expose] public section

namespace SymPlGH.Diagram.ShapeCode

/-- The backward-rotated host and box joined at consecutive boundary
positions. -/
noncomputable def adjacentFirstBoundaryTwoPortJoin
    (host box : ShapeCode)
    (hhost : host.WellFormed) (hbox : box.WellFormed)
    (n : ℕ) (hcount : host.boundaryCount = n + 1)
    (htwo : box.boundaryCount = 2) : ShapeCode := by
  let turned := host.rotateBoundaryBack
  let input := turned.disjointUnion box
  let hinput := disjointUnion_wellFormed
    (host.rotateBoundaryBack_wellFormed hhost) hbox
  have hsize : input.boundaryCount = n + 3 := by
    simp [input, turned, hcount, htwo]
  let first : Fin input.boundaryCount :=
    Fin.cast hsize.symm ⟨n, by omega⟩
  let second : Fin input.boundaryCount :=
    Fin.cast hsize.symm ⟨n + 1, by omega⟩
  have hne : first ≠ second := by
    intro h
    have hv := congrArg Fin.val h
    change n = n + 1 at hv
    omega
  exact input.gluePair hinput first second hne

/-- Cyclically put the remaining box port first. -/
noncomputable def adjacentInsertTwoPortAtFirstBoundary
    (host box : ShapeCode)
    (hhost : host.WellFormed) (hbox : box.WellFormed)
    (n : ℕ) (hcount : host.boundaryCount = n + 1)
    (htwo : box.boundaryCount = 2) : ShapeCode :=
  (adjacentFirstBoundaryTwoPortJoin
    host box hhost hbox n hcount htwo).rotateBoundary

end SymPlGH.Diagram.ShapeCode

namespace SymPlGH.Source

open SymPlGH.Diagram
open SymPlGH.Diagram.ShapeCode

end SymPlGH.Source
