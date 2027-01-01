module

public import SymPlGH.Problem.ComputedRotationMap
public import PlanarHom.PlanarityLRFacePermutation
public import SymPlGH.Source.Permutation.PermutationOrbitQuotient

/-!
# Orbit counts of the computed numbered map

The numeric rotation and face permutation have exactly the orbits of
the typed LR permutations. This aligns the executable map vertex and
face counts with the PlanarHom Euler theorems.
-/

@[expose] public section

namespace SymPlGH.Medial

open SymPlGH.Source
open SymPlGH.Source.Permutation
open PlanarHom.Complexity
open PlanarHom.PlanarityLRRealization
open PlanarHom.RadialPotts.Assembly

noncomputable section

/-- The two libraries count the same `SameCycle` quotient. -/
theorem sourceOrbitCount_eq_planarHomCount
    {α : Type*} [Fintype α] [DecidableEq α]
    (permutation : Equiv.Perm α) :
    orbitCount permutation =
      PlanarHom.FinitePermutationCycles.count permutation :=
  (card_orbitQuotient permutation).symm

/-- The proof-side numeric rotation is the conjugate of the computed
typed LR permutation. -/
theorem computedRotationMap_rotationPermutation_eq
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut) :
    (computedRotationMap g hg).rotationPermutation
        (computedRotationMap_wellFormed g hg) =
      (dartIndexEquiv g.edges.length).permCongr
        (computedRotation g hg) := by
  ext dart
  rfl

/-- The proof-side numeric pairing is typed dart reversal. -/
theorem computedRotationMap_pairingPermutation_eq
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut) :
    (computedRotationMap g hg).pairingPermutation
        (computedRotationMap_wellFormed g hg) =
      (dartIndexEquiv g.edges.length).permCongr
        (reversePerm (Fin g.edges.length)) := by
  ext dart
  rfl

/-- The numeric face permutation is conjugate to the exact computed
typed face permutation. -/
theorem computedRotationMap_facePermutation_eq
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut) :
    (computedRotationMap g hg).facePermutation
        (computedRotationMap_wellFormed g hg) =
      (dartIndexEquiv g.edges.length).permCongr
        (facePermutation g hg (PlanarHom.PlanarityLRConstraints.decideAligned g).2) := by
  unfold MapCode.facePermutation
  rw [computedRotationMap_pairingPermutation_eq,
    computedRotationMap_rotationPermutation_eq]
  exact (dartIndexEquiv g.edges.length).permCongr_trans
    (reversePerm (Fin g.edges.length))
    (computedRotation g hg)

/-- The numeric map vertex count is the cycle count of the computed LR
rotation. Isolated graph vertices have no darts and contribute no orbit. -/
theorem computedRotationMap_vertexCount_eq
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut) :
    (computedRotationMap g hg).vertexCount =
      PlanarHom.FinitePermutationCycles.count
        (computedRotation g hg) := by
  rw [(computedRotationMap g hg).vertexCount_eq_orbitCount
    (computedRotationMap_wellFormed g hg),
    sourceOrbitCount_eq_planarHomCount,
    computedRotationMap_rotationPermutation_eq]
  exact PlanarHom.FinitePermutationCycles.count_permCongr
    (computedRotation g hg) (dartIndexEquiv g.edges.length)

/-- The numeric map face count is the cycle count of the computed LR
face permutation. -/
theorem computedRotationMap_faceCount_eq
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut) :
    (computedRotationMap g hg).faceCount =
      PlanarHom.FinitePermutationCycles.count
        (facePermutation g hg
          (PlanarHom.PlanarityLRConstraints.decideAligned g).2) := by
  rw [(computedRotationMap g hg).faceCount_eq_orbitCount
    (computedRotationMap_wellFormed g hg),
    sourceOrbitCount_eq_planarHomCount,
    computedRotationMap_facePermutation_eq]
  exact PlanarHom.FinitePermutationCycles.count_permCongr
    (facePermutation g hg
      (PlanarHom.PlanarityLRConstraints.decideAligned g).2)
    (dartIndexEquiv g.edges.length)

/-- The numeric map retains one physical edge for each source
occurrence. -/
theorem computedRotationMap_edgeCount_eq
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut) :
    (computedRotationMap g hg).edgeCount = g.edges.length := by
  simp [MapCode.edgeCount, computedRotationMap]

/-- Euler characteristic of the numbered map is read directly from
the two typed LR cycle counts and the physical edge count. -/
theorem computedRotationMap_eulerCharacteristic_eq
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut) :
    (computedRotationMap g hg).eulerCharacteristic =
      (PlanarHom.FinitePermutationCycles.count
        (computedRotation g hg) : ℤ) +
      (PlanarHom.FinitePermutationCycles.count
        (facePermutation g hg
          (PlanarHom.PlanarityLRConstraints.decideAligned g).2) : ℤ) -
      (g.edges.length : ℤ) := by
  simp only [MapCode.eulerCharacteristic,
    computedRotationMap_vertexCount_eq,
    computedRotationMap_faceCount_eq,
    computedRotationMap_edgeCount_eq]

end
end SymPlGH.Medial
