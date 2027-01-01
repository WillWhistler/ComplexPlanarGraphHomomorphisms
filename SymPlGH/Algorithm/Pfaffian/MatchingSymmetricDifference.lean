module

public import SymPlGH.Algorithm.Pfaffian.MatchingRelativeOrientation

/-!
# Local structure of the difference of two perfect matchings

Two perfect labelled edge sets select one incident edge at each vertex.
Their symmetric difference therefore has either no incident edge or the
two distinct edges selected by the respective matchings. This is the
local degree-two fact needed before decomposing a difference into
alternating cycles. Edge labels keep parallel edges distinct.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open Finset
open scoped Classical symmDiff

noncomputable section

/-- The unique selected edge incident with one vertex of a perfect
matching. -/
def perfectEdgeAtVertex
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (selected : Finset (Fin e))
    (hperfect : IsPerfectSelection edges selected)
    (vertex : Fin (2 * m)) : Fin e :=
  (Classical.choose (hperfect vertex).exists).val

/-- The edge of a perfect matching at a vertex belongs to the matching. -/
theorem perfectEdgeAtVertex_mem
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (selected : Finset (Fin e))
    (hperfect : IsPerfectSelection edges selected)
    (vertex : Fin (2 * m)) :
    perfectEdgeAtVertex edges selected hperfect vertex ∈ selected :=
  (Classical.choose (hperfect vertex).exists).property

/-- The edge of a perfect matching at a vertex is incident to that vertex. -/
theorem perfectEdgeAtVertex_incident
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (selected : Finset (Fin e))
    (hperfect : IsPerfectSelection edges selected)
    (vertex : Fin (2 * m)) :
    (edges (perfectEdgeAtVertex edges selected hperfect vertex)).Incident
      vertex :=
  Classical.choose_spec (hperfect vertex).exists

/-- Any selected edge incident with the vertex is its unique perfect
edge. -/
theorem eq_perfectEdgeAtVertex_of_mem_incident
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (selected : Finset (Fin e))
    (hperfect : IsPerfectSelection edges selected)
    (vertex : Fin (2 * m))
    (row : Fin e) (hmem : row ∈ selected)
    (hincident : (edges row).Incident vertex) :
    row = perfectEdgeAtVertex edges selected hperfect vertex := by
  have hsub :
      (⟨row, hmem⟩ : {row : Fin e // row ∈ selected}) =
        Classical.choose (hperfect vertex).exists :=
    (hperfect vertex).unique hincident
      (Classical.choose_spec (hperfect vertex).exists)
  exact congrArg Subtype.val hsub

/-- A labelled edge incident with the vertex belongs to the symmetric
difference exactly when the two perfect matchings choose distinct edges
there, and it is one of those two choices. -/
theorem mem_symmDiff_incident_iff
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (first second : Finset (Fin e))
    (hfirst : IsPerfectSelection edges first)
    (hsecond : IsPerfectSelection edges second)
    (vertex : Fin (2 * m)) (row : Fin e)
    (hincident : (edges row).Incident vertex) :
    row ∈ first ∆ second ↔
      perfectEdgeAtVertex edges first hfirst vertex ≠
          perfectEdgeAtVertex edges second hsecond vertex ∧
        (row = perfectEdgeAtVertex edges first hfirst vertex ∨
          row = perfectEdgeAtVertex edges second hsecond vertex) := by
  constructor
  · intro hmem
    rcases Finset.mem_symmDiff.mp hmem with
      ⟨hinFirst, hnotSecond⟩ | ⟨hinSecond, hnotFirst⟩
    · have heq := eq_perfectEdgeAtVertex_of_mem_incident
        edges first hfirst vertex row hinFirst hincident
      refine ⟨?_, Or.inl heq⟩
      intro hsames
      exact hnotSecond (heq.trans hsames ▸
        perfectEdgeAtVertex_mem edges second hsecond vertex)
    · have heq := eq_perfectEdgeAtVertex_of_mem_incident
        edges second hsecond vertex row hinSecond hincident
      refine ⟨?_, Or.inr heq⟩
      intro hsames
      exact hnotFirst (heq.trans hsames.symm ▸
        perfectEdgeAtVertex_mem edges first hfirst vertex)
  · rintro ⟨hdifferent, heq | heq⟩
    · apply Finset.mem_symmDiff.mpr
      left
      subst row
      refine ⟨perfectEdgeAtVertex_mem edges first hfirst vertex, ?_⟩
      intro hsecondMem
      have hsame := eq_perfectEdgeAtVertex_of_mem_incident
        edges second hsecond vertex _ hsecondMem
        (perfectEdgeAtVertex_incident edges first hfirst vertex)
      exact hdifferent hsame
    · apply Finset.mem_symmDiff.mpr
      right
      subst row
      refine ⟨perfectEdgeAtVertex_mem edges second hsecond vertex, ?_⟩
      intro hfirstMem
      have hsame := eq_perfectEdgeAtVertex_of_mem_incident
        edges first hfirst vertex _ hfirstMem
        (perfectEdgeAtVertex_incident edges second hsecond vertex)
      exact hdifferent hsame.symm

end
end SymPlGH.Algorithm.Pfaffian
