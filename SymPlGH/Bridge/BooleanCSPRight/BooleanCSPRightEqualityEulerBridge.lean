module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityConditionalRawValid
public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityPhysicalContraction
public import SymPlGH.Bridge.Challenge.ChallengeVertexIncidencePlane
public import SymPlGH.Source.Map.MapInvariantComponentPlanarity

/-!
# Euler measure for raw right-equality contraction

The source trace is expressed as a finite two-permutation system, while
the encoded planar CSP source is expressed as a `RawCode`.  This adapter
identifies their exact Euler-zero predicates.  An isomorphism from the
selected-row contraction to the printed survivor rotation is not part of this adapter.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open scoped Classical

/-- The edge count in a raw contraction state is exactly half its dart
carrier, so its Euler measure is the neutral planar Euler measure. -/
theorem rawEqualityContractionState_eulerMeasure_eq_planarEulerMeasure
    (code : RawCode) (rotation : Equiv.Perm (Dart code)) :
    (rawEqualityContractionState code rotation).eulerMeasure =
      (rawPermutationSystem code rotation).planarEulerMeasure := by
  have hcard : Fintype.card (Dart code) / 2 = code.edgeCount := by
    simp [Dart]
  simp only [FiniteContractionState.eulerMeasure,
    rawEqualityContractionState, PermutationSystem.planarEulerMeasure]
  rw [hcard]
  rfl

/-- The exact raw finite contraction state has zero measure precisely
when its integrated combinatorial map is planar. -/
theorem rawEqualityContractionState_eulerMeasure_zero_iff_mapPlanar
    (code : RawCode)
    (rotation : Equiv.Perm (Dart code)) :
    (rawEqualityContractionState code rotation).eulerMeasure = 0 ↔
      (toMapCode code rotation).IsPlanar := by
  let map := toMapCode code rotation
  let hmap := toMapCode_wellFormed code rotation
  have hiso := rawSystemMapIsomorphism code rotation
  rw [rawEqualityContractionState_eulerMeasure_eq_planarEulerMeasure]
  rw [hiso.planarEulerMeasure_eq]
  rw [map.componentPermutationSystem_planarEulerMeasure hmap]
  exact (map.isPlanar_iff_componentEulerMeasure_eq_zero hmap).symm

/-- A planar complete raw code gives zero measure to the exact source
rotation used by the two-edge equality trace. -/
theorem rawEqualityContractionState_eulerMeasure_zero_of_isPlane
    (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (hplane : code.IsPlane) :
    (rawEqualityContractionState code
      (canonicalRotation code hleft hright)).eulerMeasure = 0 := by
  apply (rawEqualityContractionState_eulerMeasure_zero_iff_mapPlanar
    code _).2
  exact (isPlane_iff_canonicalMapIsPlanar_of_incidence
    code hleft hright).1 hplane

end SymPlGH.Bridge
