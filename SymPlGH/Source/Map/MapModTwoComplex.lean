module

public import SymPlGH.Source.Permutation.PermutationInvariantModTwo
public import SymPlGH.Source.Map.MapEulerBound

/-!
# The mod-two face and vertex maps of a finite rotation system

For a well-formed map, `delta` takes a face-constant dart function to
its change across an edge.  The vertex boundary sums an edge function
around each rotation orbit.  The first half of the planar face-potential
theorem is unconditional: every face coboundary is edge-invariant and
has zero vertex boundary.  The reverse inclusion needs genus zero.

This is a standalone treatment of the neutral linear algebra of the Tait potential;
it imports only SymPlGH and mathlib.
-/

@[expose] public section

namespace SymPlGH.Source.MapCode

open SymPlGH.Source.Permutation
open scoped Classical BigOperators

variable (code : MapCode) (hwell : code.WellFormed)

/-- Face coboundary: difference of the two sides of each physical edge
in characteristic two. -/
def modTwoDelta :
    (Fin code.dartCount → ZMod 2) →ₗ[ZMod 2]
      (Fin code.dartCount → ZMod 2) where
  toFun face dart := face dart + face (code.pairing dart)
  map_add' := by intro first second; ext dart; simp; ring
  map_smul' := by intro scalar face; ext dart; simp; ring

/-- Sum a dart function around the rotation orbit of each vertex. -/
noncomputable def modTwoVertexBoundary :
    (Fin code.dartCount → ZMod 2) →ₗ[ZMod 2]
      (Fin code.dartCount → ZMod 2) where
  toFun edge dart :=
    ∑ other ∈ Finset.univ.filter
      ((code.rotationPermutation hwell).SameCycle dart), edge other
  map_add' := by
    intro first second
    ext dart
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
  map_smul' := by
    intro scalar edge
    ext dart
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← Finset.mul_sum]

/-- Dart functions constant across each physical edge. -/
abbrev modTwoEdgeSubmodule :
    Submodule (ZMod 2) (Fin code.dartCount → ZMod 2) :=
  invariantModTwoSubmodule (code.pairingPermutation hwell)

/-- Dart functions constant around each vertex rotation orbit. -/
noncomputable abbrev modTwoVertexSubmodule :
    Submodule (ZMod 2) (Fin code.dartCount → ZMod 2) :=
  invariantModTwoSubmodule (code.rotationPermutation hwell)

/-- Dart functions constant around each face rotation orbit. -/
noncomputable abbrev modTwoFaceSubmodule :
    Submodule (ZMod 2) (Fin code.dartCount → ZMod 2) :=
  invariantModTwoSubmodule (code.facePermutation hwell)

/-- Every face coboundary is constant on the two darts of an edge. -/
theorem modTwoDelta_image_le_edge :
    Submodule.map code.modTwoDelta
      (code.modTwoFaceSubmodule hwell) ≤
        code.modTwoEdgeSubmodule hwell := by
  intro edge hedge
  rw [Submodule.mem_map] at hedge
  obtain ⟨face, hface, rfl⟩ := hedge
  intro dart
  change face (code.pairing dart) +
      face (code.pairing (code.pairing dart)) =
        face dart + face (code.pairing dart)
  rw [hwell.2.1 dart]
  ring

/-- Rotation preserves the sum over its own orbit. -/
private theorem sum_rotationOrbit_comp
    (rotation : Equiv.Perm (Fin code.dartCount))
    (value : Fin code.dartCount → ZMod 2)
    (dart : Fin code.dartCount) :
    (∑ other ∈ Finset.univ.filter (rotation.SameCycle dart),
      value (rotation other)) =
      ∑ other ∈ Finset.univ.filter (rotation.SameCycle dart),
        value other := by
  apply Finset.sum_nbij (fun other => rotation other)
  · intro other hother
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hother ⊢
    exact hother.trans ⟨1, by simp⟩
  · intro first _ second _ heq
    exact rotation.injective heq
  · intro other hother
    simp only [Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and] at hother
    exact ⟨rotation⁻¹ other,
      ⟨Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hother.trans ⟨-1, by simp⟩⟩),
        by simp⟩⟩
  · intro other _
    rfl

/-- The face rotation after crossing the same edge equals the vertex
rotation: `φ(α d) = σ d`. -/
theorem facePermutation_pairing
    (dart : Fin code.dartCount) :
    code.facePermutation hwell (code.pairing dart) =
      code.rotationPermutation hwell dart := by
  simp [facePermutation_apply, faceRotation,
    hwell.2.1 dart]

/-- Every face coboundary has zero sum at every vertex orbit. -/
theorem modTwoDelta_image_le_ker_vertexBoundary :
    Submodule.map code.modTwoDelta
      (code.modTwoFaceSubmodule hwell) ≤
        LinearMap.ker (code.modTwoVertexBoundary hwell) := by
  intro edge hedge
  rw [Submodule.mem_map] at hedge
  obtain ⟨face, hface, rfl⟩ := hedge
  rw [LinearMap.mem_ker]
  ext dart
  change (∑ other ∈ Finset.univ.filter
      ((code.rotationPermutation hwell).SameCycle dart),
        (face other + face (code.pairing other))) = 0
  rw [Finset.sum_add_distrib]
  have hrewrite : ∀ other : Fin code.dartCount,
      other ∈ Finset.univ.filter
        ((code.rotationPermutation hwell).SameCycle dart) →
        face (code.pairing other) =
          face (code.rotationPermutation hwell other) := by
    intro other _
    have hface' := hface (code.pairing other)
    rw [code.facePermutation_pairing hwell other] at hface'
    exact hface'.symm
  rw [Finset.sum_congr rfl hrewrite,
    code.sum_rotationOrbit_comp
      (code.rotationPermutation hwell) face dart]
  exact CharTwo.add_self_eq_zero _

/-- The face-coboundary image lies in the edge cycles.  This inclusion
holds for every well-formed finite rotation system, regardless of genus. -/
theorem modTwoDelta_image_le_edgeCycles :
    Submodule.map code.modTwoDelta
      (code.modTwoFaceSubmodule hwell) ≤
        code.modTwoEdgeSubmodule hwell ⊓
          LinearMap.ker (code.modTwoVertexBoundary hwell) :=
  le_inf (code.modTwoDelta_image_le_edge hwell)
    (code.modTwoDelta_image_le_ker_vertexBoundary hwell)

end SymPlGH.Source.MapCode
