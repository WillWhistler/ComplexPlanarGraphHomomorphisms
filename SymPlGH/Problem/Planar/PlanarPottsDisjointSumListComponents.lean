module

public import SymPlGH.Problem.Planar.PlanarPottsDisjointSumList
public import SymPlGH.Source.Map.MapDisjointSumConnectedSides
public import SymPlGH.Source.Map.MapDisjointSumJoin
public import SymPlGH.Source.Map.MapFiniteCornerJoinSafeWalk
public import SymPlGH.Source.Map.MapVertexCornerFaceMerge
public import Mathlib.Tactic

/-!
# Component separation in a numbered left fold of disjoint maps

The first map occupies a fixed initial interval of the final fold. No
later disjoint summand can connect a dart in that interval to a dart
outside it. The proof works for arbitrary well-formed summands and does
not require individual connectedness or a planar embedding.
-/

@[expose] public section

namespace SymPlGH.Problem.Potts

open SymPlGH.Source

/-- The disjoint sum of well-formed maps is well formed. -/
theorem disjointSumList_wellFormed
    (head : MapCode) (tail : List MapCode)
    (hhead : head.WellFormed)
    (htail : ∀ code ∈ tail, code.WellFormed) :
    (disjointSumList head tail).WellFormed := by
  unfold disjointSumList
  induction tail generalizing head with
  | nil => simpa using hhead
  | cons next rest ih =>
      simp only [List.foldl_cons]
      exact ih (head.disjointSum next)
        (head.disjointSum_wellFormed next hhead
          (htail next (by simp)))
        (fun code hmem => htail code (by simp [hmem]))

end SymPlGH.Problem.Potts
