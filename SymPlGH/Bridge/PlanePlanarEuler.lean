module

public import SymPlGH.Bridge.PlaneVertexParity
public import SymPlGH.Bridge.Challenge.ChallengeComponents
public import SymPlGH.Bridge.Challenge.ChallengeOrbit
public import SymPlGH.Source.Map.MapGeneratedComponents

/-!
Euler counts for the raw map: the map system of the two transported permutations on the integrated
numeric dart set, its isomorphism with the row/flag system, and the resulting vertex and face
counts.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core
open SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Algorithm.Pfaffian
open scoped Classical

noncomputable section

/-- The two transported permutations on the integrated numeric dart
type, before packaging them as a well-formed `MapCode`. -/
def rawMapSystem (code : RawCode)
    (rotation : Equiv.Perm (Dart code)) :
    PermutationSystem (Fin (code.edgeCount * 2)) where
  left := transportPerm (dartEquiv code) rotation
  right := transportPerm (dartEquiv code) (flipPerm code)

/-- The row/flag system and integrated map have the same two
permutations after a finite relabelling. -/
def rawFlagMapSystemIsomorphism (code : RawCode)
    (rotation : Equiv.Perm (Dart code)) :
    PermutationSystem.Isomorphism
      (rawFlagSystem code rotation)
      (rawMapSystem code rotation) where
  pointEquiv := (rawFlagEquiv code).symm.trans (dartEquiv code)
  left_commutes := by
    intro point
    obtain ⟨dart, rfl⟩ := (rawFlagEquiv code).surjective point
    rw [rawFlagSystem_rotation]
    simp [rawMapSystem, transportPerm]
  right_commutes := by
    intro point
    obtain ⟨dart, rfl⟩ := (rawFlagEquiv code).surjective point
    rw [rawFlagSystem_pairing]
    simp [rawMapSystem, transportPerm, flipPerm]

/-- The raw map system is the component permutation system of the map. -/
theorem rawMapSystem_eq_componentPermutationSystem
    (code : RawCode)
    (rotation : Equiv.Perm (Dart code)) :
    rawMapSystem code rotation =
      (toMapCode code rotation).componentPermutationSystem
        (toMapCode_wellFormed code rotation) := by
  apply PermutationSystem.ext
  · apply Equiv.ext
    intro dart
    rfl
  · apply Equiv.ext
    intro dart
    rfl

/-- The flag system has one vertex orbit per active vertex. -/
theorem rawFlagSystem_vertexCard (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (rotation : Equiv.Perm (Dart code))
    (hrotation : RotationMatches code rotation) :
    Fintype.card (OrbitQuotient (rawFlagSystem code rotation).left) =
      activeVertexCount code := by
  rw [Fintype.card_congr
    (rawVertexActiveRowEquiv code hleft hright
      rotation hrotation), Fintype.card_sum,
    card_active_row_indices, card_active_row_indices]
  rfl

/-- The flag system has one face orbit per face of the code. -/
theorem rawFlagSystem_faceCard (code : RawCode)
    (rotation : Equiv.Perm (Dart code)) :
    Fintype.card (FaceOrbit (rawFlagSystem code rotation)) =
      SymPlGH.Statement.orbitCount code
        (facePerm code rotation) := by
  calc
    Fintype.card (FaceOrbit (rawFlagSystem code rotation)) =
        Fintype.card (OrbitQuotient (facePerm code rotation)) :=
      (Fintype.card_congr
        (rawFaceOrbitEquiv code rotation)).symm
    _ = SymPlGH.Source.Permutation.orbitCount
          (facePerm code rotation) := by
      simpa only [Nat.card_eq_fintype_card] using
        (SymPlGH.Source.Permutation.card_orbitQuotient
          (facePerm code rotation))
    _ = SymPlGH.Source.Permutation.orbitCount
          (transportPerm (dartEquiv code)
            (facePerm code rotation)) := by
      apply SymPlGH.Source.Permutation.orbitCount_conj_equiv
        (dartEquiv code)
      intro dart
      simp [transportPerm]
    _ = MapCode.countOrbits
          (transportPerm (dartEquiv code)
            (facePerm code rotation)) := by
      symm
      exact SymPlGH.Source.Permutation.countOrbits_eq_orbitCount
        _ _ (by intro dart; rfl)
    _ = SymPlGH.Statement.orbitCount code
          (facePerm code rotation) :=
      countOrbits_dartEquiv code (facePerm code rotation)

/-- The flag system has one component per component of the code. -/
theorem rawFlagSystem_componentCard (code : RawCode)
    (rotation : Equiv.Perm (Dart code)) :
    Fintype.card
        (rawFlagSystem code rotation).ComponentQuotient =
      SymPlGH.Statement.componentCount code rotation := by
  calc
    Fintype.card
        (rawFlagSystem code rotation).ComponentQuotient =
      (rawFlagSystem code rotation).componentCount := by
        simp [PermutationSystem.componentCount,
          Nat.card_eq_fintype_card]
    _ = (rawMapSystem code rotation).componentCount :=
      (rawFlagMapSystemIsomorphism code rotation).componentCount_eq
    _ = ((toMapCode code rotation).componentPermutationSystem
          (toMapCode_wellFormed code rotation)).componentCount := by
      rw [rawMapSystem_eq_componentPermutationSystem]
      rfl
    _ = (toMapCode code rotation).componentCount :=
      MapCode.componentPermutationSystem_componentCount
        (toMapCode code rotation)
        (toMapCode_wellFormed code rotation)
    _ = SymPlGH.Statement.componentCount code rotation :=
      toMapCode_componentCount code rotation

/-- The challenge plane witness supplies precisely the componentwise
Euler cardinality required by finite row/flag cycle-cut duality. -/
theorem exists_rawFlagSystem_componentEuler_of_isPlane
    (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (hplane : code.IsPlane) :
    ∃ rotation : Equiv.Perm (Dart code),
      RotationMatches code rotation ∧
      Fintype.card (OrbitQuotient
          (rawFlagSystem code rotation).left) +
        Fintype.card (FaceOrbit
          (rawFlagSystem code rotation)) =
        code.edgeCount +
          2 * Fintype.card
            (rawFlagSystem code rotation).ComponentQuotient := by
  obtain ⟨rotation, hrotation, heuler⟩ := hplane
  refine ⟨rotation, hrotation, ?_⟩
  rw [rawFlagSystem_vertexCard code hleft hright
      rotation hrotation,
    rawFlagSystem_faceCard code rotation,
    rawFlagSystem_componentCard code rotation]
  omega

/-- The literal Koszul phase is additive on all even edge flows of a
unit-incidence planar bipartite code. This discharges the geometric
phase-mask hypothesis with no palette or cost assumptions. -/
theorem koszulAdditive_of_isPlane
    (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (hplane : code.IsPlane) :
    KoszulAdditiveOnEvenFlows code := by
  obtain ⟨rotation, hrotation, hEuler⟩ :=
    exists_rawFlagSystem_componentEuler_of_isPlane
      code hleft hright hplane
  exact koszulAdditive_of_flagEuler code hleft hright
    rotation hrotation hEuler
    (evenEdgeFlows_eq_vertexCycleKernel
      code hleft hright rotation hrotation)

end
end SymPlGH.Bridge
