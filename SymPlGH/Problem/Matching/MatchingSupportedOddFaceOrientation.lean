module

public import SymPlGH.Problem.Matching.MatchingSupportedLoopPartition
public import SymPlGH.Problem.Matching.MatchingAllComponentOddFaceOrientation

/-!
# Odd-face orientation from a contributing matching

A nonzero-weight perfect selection of the Pfaffian graph avoids its
zero-weight loop placeholders. Via the edge-selection equivalence it is
therefore an actual one-hot assignment of the matching Holant code. The
all-component parity theorem then supplies an odd-face orientation.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Statement
open SymPlGH.Source.Permutation
open SymPlGH.Algorithm.Pfaffian
open scoped Classical

noncomputable section

/-- A contributing perfect edge set gives a valid one-hot Boolean
assignment of the actual Holant code. -/
theorem supportedPerfectSelection_leftOneHot
    {K : Type} [Field K] {m : ℕ}
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (hvertices : code.left.length = 2 * m)
    (selected : Finset (Fin code.right.length))
    (hperfect : IsPerfectSelection
      (allMatchingGraphEdges degrees weights code hcode hvertices) selected)
    (hweight : (∏ row ∈ selected,
      (allMatchingGraphEdges degrees weights code hcode hvertices row).weight) ≠ 0) :
    ∃ selection : Fin code.right.length → Fin 2,
      selectedRows code selection = selected ∧
      LeftOneHot code
        (selectionAssignment degrees weights code hcode selection) := by
  let selection := (edgeSelectionEquiv code).symm selected
  have hrows : selectedRows code selection = selected := by
    exact (edgeSelectionEquiv code).right_inv selected
  have havoid : AvoidsLoops degrees weights code hcode selection := by
    intro row hselected
    apply supportedSelection_row_nonloop degrees weights code hcode
      hvertices selected hweight row
    rw [← hrows]
    exact (mem_selectedRows code selection row).mpr hselected
  refine ⟨selection, hrows, ?_⟩
  by_cases hzero : m = 0
  · have hnoloops := noLoops_of_zero_halfOrder degrees weights code
      hcode hvertices hzero
    apply (leftOneHot_iff_perfectSelection degrees weights code
      hcode hnoloops hvertices selection).mpr
    rw [hrows]
    simpa only [allMatchingGraphEdges, dite_eq_left hzero] using hperfect
  · apply (leftOneHot_iff_perfectSelection_withLoopZeros
      degrees weights code hcode hvertices (by omega)
        selection havoid).mpr
    rw [hrows]
    simpa only [allMatchingGraphEdges, dite_eq_right hzero] using hperfect

/-- A contributing perfect selection chooses exactly one actual
row/flag dart at every rotation vertex orbit. -/
theorem supportedPerfectSelection_rowVertexOneHotFlags
    {K : Type} [Field K] {m : ℕ}
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (hvertices : code.left.length = 2 * m)
    (selected : Finset (Fin code.right.length))
    (hperfect : IsPerfectSelection
      (allMatchingGraphEdges degrees weights code hcode hvertices) selected)
    (hweight : (∏ row ∈ selected,
      (allMatchingGraphEdges degrees weights code hcode hvertices row).weight) ≠ 0)
    (vertex : OrbitQuotient
      (rowGraphSystem degrees weights code hcode).left) :
    ∃ flag : {flag : Fin code.right.length × Fin 2 //
      endpointFlagVertex
        (rowVertexSource (rowGraphSystem degrees weights code hcode))
        (rowVertexTarget (rowGraphSystem degrees weights code hcode))
          flag = vertex ∧ flag.1 ∈ selected},
      ∀ other, other = flag := by
  obtain ⟨selection, hrows, hleft⟩ :=
    supportedPerfectSelection_leftOneHot
      degrees weights code hcode hvertices selected hperfect hweight
  have hselected (row : Fin code.right.length) :
      selection row = 1 ↔ row ∈ selected := by
    rw [← hrows]
    exact (mem_selectedRows code selection row).symm
  obtain ⟨chosen, hunique⟩ :=
    matching_rowVertexOneHotFlags
      degrees weights code hcode selection hleft vertex
  refine ⟨⟨chosen.val, chosen.property.1,
    (hselected chosen.val.1).mp chosen.property.2⟩, ?_⟩
  intro other
  have hother := hunique
    ⟨other.val, other.property.1,
      (hselected other.val.1).mpr other.property.2⟩
  have hval : other.val = chosen.val := congrArg
    (fun flag : {flag : Fin code.right.length × Fin 2 //
      endpointFlagVertex
        (rowVertexSource (rowGraphSystem degrees weights code hcode))
        (rowVertexTarget (rowGraphSystem degrees weights code hcode))
          flag = vertex ∧ selection flag.1 = 1} => flag.val) hother
  exact Subtype.ext hval
/-- Every contributing perfect matching yields an odd-face orientation
on all generated components of the actual code's row/flag rotation
system. This is the orientation-existence input for the supported sign
theorem; planarity enters only in proving that its signs agree. -/
theorem supportedPerfectSelection_exists_oddFaceOrientation_allComponents
    {K : Type} [Field K] {m : ℕ}
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (hvertices : code.left.length = 2 * m)
    (selected : Finset (Fin code.right.length))
    (hperfect : IsPerfectSelection
      (allMatchingGraphEdges degrees weights code hcode hvertices) selected)
    (hweight : (∏ row ∈ selected,
      (allMatchingGraphEdges degrees weights code hcode hvertices row).weight) ≠ 0) :
    ∃ flip : Fin code.right.length → ZMod 2,
      ∀ face : FaceOrbit (rowGraphSystem degrees weights code hcode),
        orientedFaceParity (rowGraphSystem degrees weights code hcode)
          flip face = 1 := by
  obtain ⟨selection, _, hleft⟩ :=
    supportedPerfectSelection_leftOneHot
      degrees weights code hcode hvertices selected hperfect hweight
  exact matching_exists_oddFaceOrientation_allComponents
    degrees weights code hcode selection hleft

end
end SymPlGH.Problem.Matching
