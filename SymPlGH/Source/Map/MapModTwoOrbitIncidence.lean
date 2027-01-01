module

public import SymPlGH.Source.Map.MapModTwoFaceKernel
public import SymPlGH.Source.Permutation.PermutationOrbitIndicatorSpan

/-!
# Vertex-orbit and physical-edge indicators

The vertex boundary of one physical-edge indicator is the sum of the
indicators of its two incident vertex orbits.  This is the concrete
incidence identity used to compute the boundary map's rank on a
connected map.
-/

@[expose] public section

namespace SymPlGH.Source.MapCode

open SymPlGH.Source.Permutation
open scoped Classical BigOperators

variable (code : MapCode) (hwell : code.WellFormed)

/-- The indicator of the rotation orbit containing one dart. -/
noncomputable abbrev modTwoVertexOrbitIndicator
    (dart : Fin code.dartCount) :
    Fin code.dartCount → ZMod 2 :=
  orbitIndicator (code.rotationPermutation hwell) dart

/-- Rotating the root does not change its vertex-orbit indicator. -/
theorem modTwoVertexOrbitIndicator_rotation
    (dart : Fin code.dartCount) :
    code.modTwoVertexOrbitIndicator hwell
        (code.rotationPermutation hwell dart) =
      code.modTwoVertexOrbitIndicator hwell dart := by
  apply orbitIndicator_eq_of_sameCycle
  exact (show (code.rotationPermutation hwell).SameCycle
    dart (code.rotationPermutation hwell dart) from
      ⟨1, by simp⟩).symm

/-- The indicator of the unordered edge containing `dart`. -/
def modTwoEdgeIndicator (dart : Fin code.dartCount) :
    Fin code.dartCount → ZMod 2 :=
  fun other =>
    if other = dart then 1
    else if other = code.pairing dart then 1 else 0

/-- An edge indicator is constant across the two physical darts of
each edge. -/
theorem modTwoEdgeIndicator_mem_edge
    (dart : Fin code.dartCount) :
    code.modTwoEdgeIndicator dart ∈
      code.modTwoEdgeSubmodule hwell := by
  intro other
  change code.modTwoEdgeIndicator dart (code.pairing other) =
    code.modTwoEdgeIndicator dart other
  simp only [modTwoEdgeIndicator]
  by_cases hfirst : other = dart
  · rw [hfirst]
    have hne : code.pairing dart ≠ dart := hwell.2.2 dart
    simp [hne]
  · by_cases hmate : other = code.pairing dart
    · rw [hmate]
      have hne : code.pairing dart ≠ dart := hwell.2.2 dart
      simp [hwell.2.1 dart, hne]
    · have hnotFirst : code.pairing other ≠ dart := by
        intro h
        have hinv := hwell.2.1 other
        rw [h] at hinv
        exact hmate hinv.symm
      have hnotMate :
          code.pairing other ≠ code.pairing dart := by
        intro h
        exact hfirst (hwell.2.1 other ▸
          (hwell.2.1 dart ▸ congrArg code.pairing h))
      simp [hfirst, hmate, hnotFirst, hnotMate]

/-- The boundary of a single edge is the sum of the two incident
vertex-orbit indicators, including a loop whose two terms cancel. -/
theorem modTwoVertexBoundary_edgeIndicator
    (dart : Fin code.dartCount) :
    code.modTwoVertexBoundary hwell
        (code.modTwoEdgeIndicator dart) =
      code.modTwoVertexOrbitIndicator hwell dart +
        code.modTwoVertexOrbitIndicator hwell
          (code.pairing dart) := by
  ext root
  simp only [modTwoVertexBoundary, LinearMap.coe_mk,
    AddHom.coe_mk, Pi.add_apply, modTwoVertexOrbitIndicator,
    orbitIndicator]
  have hsplit : ∀ other,
      code.modTwoEdgeIndicator dart other =
        (if other = dart then (1 : ZMod 2) else 0) +
          (if other = code.pairing dart then 1 else 0) := by
    intro other
    have hne : dart ≠ code.pairing dart :=
      (hwell.2.2 dart).symm
    simp only [modTwoEdgeIndicator]
    split_ifs <;> simp_all
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hfirst :
      (if (code.rotationPermutation hwell).SameCycle root dart
        then (1 : ZMod 2) else 0) =
      if (code.rotationPermutation hwell).SameCycle dart root
        then 1 else 0 :=
    if_congr ⟨fun h => h.symm, fun h => h.symm⟩ rfl rfl
  have hlast :
      (if (code.rotationPermutation hwell).SameCycle root
          (code.pairing dart) then (1 : ZMod 2) else 0) =
      if (code.rotationPermutation hwell).SameCycle
          (code.pairing dart) root then 1 else 0 :=
    if_congr ⟨fun h => h.symm, fun h => h.symm⟩ rfl rfl
  rw [hfirst, hlast]

end SymPlGH.Source.MapCode
