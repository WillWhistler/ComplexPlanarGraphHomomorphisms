module

public import SymPlGH.Bridge.Challenge.ChallengeVertex

/-!
# Planarity from complete incidence alone

Signature labels do not enter the vertex orbit count or Euler
equation. The map-planarity comparison therefore needs only one
occurrence of each edge on each shore.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source

/-- The vertex cycles of a row-matching rotation are exactly the
nonempty rows of a complete bipartite incidence code. -/
theorem toMapCode_vertexCount_of_incidence
    (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (rotation : Equiv.Perm (Dart code))
    (hrotation : RotationMatches code rotation) :
    (toMapCode code rotation).vertexCount =
      activeVertexCount code := by
  classical
  calc
    (toMapCode code rotation).vertexCount =
        Permutation.orbitCount
          (transportPerm (dartEquiv code) rotation) := by
      unfold MapCode.vertexCount
      exact Permutation.countOrbits_eq_orbitCount
        (transportPerm (dartEquiv code) rotation)
        (toMapCode code rotation).rotation (by intro dart; rfl)
    _ = Permutation.orbitCount rotation := by
      symm
      apply Permutation.orbitCount_conj_equiv (dartEquiv code)
      intro dart
      simp [transportPerm]
    _ = Permutation.orbitCount
          (Equiv.Perm.sumCongr (rotateRowPorts code.left)
            (rotateRowPorts code.right)) := by
      symm
      apply Permutation.orbitCount_conj_equiv
        (portsDartEquiv code hleft hright)
      exact portsDartEquiv_intertwines code rotation
        hrotation hleft hright
    _ = Permutation.orbitCount (rotateRowPorts code.left) +
          Permutation.orbitCount (rotateRowPorts code.right) := by
      exact Permutation.orbitCount_sumCongr _ _
    _ = activeVertexCount code := by
      rw [orbitCount_rotateRowPorts, orbitCount_rotateRowPorts]
      rfl

/-- A complete incidence code satisfies the challenge's plane
predicate exactly when some matching rotation gives a planar map. -/
theorem isPlane_iff_exists_mapIsPlanar_of_incidence
    (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1) :
    code.IsPlane ↔
      ∃ rotation : Equiv.Perm (Dart code),
        RotationMatches code rotation ∧
        (toMapCode code rotation).IsPlanar := by
  apply isPlane_iff_exists_mapIsPlanar_of_vertexCount code
  intro rotation hrotation
  exact toMapCode_vertexCount_of_incidence code
    hleft hright rotation hrotation

/-- On complete incidence data, the canonical ordered-port map is
planar exactly when the raw code is plane. -/
theorem isPlane_iff_canonicalMapIsPlanar_of_incidence
    (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1) :
    code.IsPlane ↔
      (toMapCode code
        (canonicalRotation code hleft hright)).IsPlanar := by
  rw [isPlane_iff_exists_mapIsPlanar_of_incidence
    code hleft hright]
  constructor
  · rintro ⟨rotation, hrotation, hplanar⟩
    rwa [rotationMatches_unique code hleft hright
      rotation hrotation] at hplanar
  · intro hplanar
    exact ⟨_, canonicalRotation_matches code
      hleft hright, hplanar⟩

end SymPlGH.Bridge
