module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPMarkerAnchorDistinct
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPMarkerControlProgram
public import SymPlGH.Bridge.MarkerLeafNumericOldRotation

/-!
# Distinct attached-site controls for Boolean CSP markers

The physical control scanner visits each variable row once. Two
nonempty rows have different last occurrence edges, so their even
attachment sites are distinct. Empty rows carry isolated controls.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem.CSP

/-- The ordered marker-control row never selects the same old dart
twice. Isolated steps carry no selected site. -/
theorem BooleanCSPIncidenceCodeOrder.markerControls_attached_pairwise
    {R : Type} [CommSemiring R]
    (problem : WeightedInstance R 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem) :
    (rawCodeMarkerControlProgram.run (numbering.rawCode problem)).Pairwise
      (fun first second =>
        first.1 = false ∨ second.1 = false ∨ first.2 ≠ second.2) := by
  rw [numbering.markerControlProgram_run, List.pairwise_ofFn]
  intro first second hlt
  by_cases hfirst : 0 < numbering.variableArity problem first
  · by_cases hsecond : 0 < numbering.variableArity problem second
    · have hvariables :
          numbering.variableIndex.symm first ≠
            numbering.variableIndex.symm second := by
        intro heq
        exact (ne_of_lt hlt)
          (numbering.variableIndex.symm.injective heq)
      right
      right
      simpa [hfirst, hsecond] using
        (numbering.markerAnchorNat_ne problem
          (numbering.variableIndex.symm first)
          (numbering.variableIndex.symm second)
          hfirst hsecond hvariables)
    · right
      left
      simp [hsecond]
  · left
    simp [hfirst]

/-- Every attached site lies among the old physical darts. Isolated
controls do not use their site field. -/
theorem BooleanCSPIncidenceCodeOrder.markerControls_attached_bounded
    {R : Type} [CommSemiring R]
    (problem : WeightedInstance R 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem) :
    ∀ control ∈ rawCodeMarkerControlProgram.run
        (numbering.rawCode problem),
      control.1 = false ∨
        control.2 < 2 * Fintype.card (BooleanOccurrencePort problem) := by
  intro control hmem
  rw [numbering.markerControlProgram_run] at hmem
  obtain ⟨row, hrow⟩ := List.mem_ofFn.mp hmem
  rw [← hrow]
  by_cases hpositive : 0 < numbering.variableArity problem row
  · right
    simp only [dite_eq_left hpositive]
    have hbase := numbering.markerAnchorNat_lt_base
      problem (numbering.variableIndex.symm row) hpositive
    change numbering.markerAnchorNat problem
      (numbering.variableIndex.symm row) hpositive <
        Fintype.card (BooleanOccurrencePort problem) * 2 at hbase
    omega
  · left
    simp [hpositive]

/-- Controls after a given row leave that row's newly appended left
dart alone, since attached controls select only original darts. -/
theorem BooleanCSPIncidenceCodeOrder.markerControls_laterAvoidNew
    {R : Type} [CommSemiring R]
    (problem : WeightedInstance R 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (row : Fin (Fintype.card problem.Variable)) :
    MarkerControlsAvoid
      ((rawCodeMarkerControlProgram.run
        (numbering.rawCode problem)).drop (row.val + 1))
      (2 * Fintype.card (BooleanOccurrencePort problem) +
        2 * row.val) := by
  intro control hmem
  have hbound := numbering.markerControls_attached_bounded
    problem control (List.mem_of_mem_drop hmem)
  rcases hbound with hfalse | hsite
  · exact Or.inl hfalse
  · exact Or.inr (by omega)

end SymPlGH.Bridge
