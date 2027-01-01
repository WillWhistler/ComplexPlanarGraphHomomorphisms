module

public import SymPlGH.Source.Map.MapModTwoEdgeDimension
public import SymPlGH.Source.Map.MapModTwoBoundaryRankComponents

/-!
# Face potentials on a connected plane rotation system

On a connected genus-zero map, every edge-invariant mod-two function
whose sum at each vertex is zero is the coboundary of a face-invariant
function.  The conclusion is an actual face potential on the supplied
finite map, with no external topological axiom.  The proof counts the
dimensions of the edge, vertex, and face spaces using Euler's equation.
-/

@[expose] public section

namespace SymPlGH.Source.MapCode

open SymPlGH.Source.Permutation
open scoped Classical

/-- Rank-nullity for a linear map on an explicitly supplied submodule. -/
private theorem finrank_map_add_finrank_inf_ker
    {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K V]
    (linear : V →ₗ[K] W) (domain : Submodule K V)
    [FiniteDimensional K domain] :
    Module.finrank K ↥(Submodule.map linear domain) +
      Module.finrank K ↥(domain ⊓ LinearMap.ker linear) =
        Module.finrank K ↥domain := by
  have hrank :=
    LinearMap.finrank_range_add_finrank_ker
      (linear.domRestrict domain)
  rw [LinearMap.range_domRestrict,
    LinearMap.ker_domRestrict] at hrank
  have hkernel :
      Module.finrank K
        ↥((LinearMap.ker linear).comap domain.subtype) =
      Module.finrank K ↥(domain ⊓ LinearMap.ker linear) := by
    have hmap :
        Submodule.map domain.subtype
          ((LinearMap.ker linear).comap domain.subtype) =
        domain ⊓ LinearMap.ker linear :=
      Submodule.map_comap_subtype domain (LinearMap.ker linear)
    rw [← hmap]
    exact (Submodule.equivMapOfInjective domain.subtype
      Subtype.val_injective
      ((LinearMap.ker linear).comap domain.subtype)).finrank_eq
  omega

variable (code : MapCode)

/-- Componentwise genus zero suffices for the face-potential converse,
including disconnected and empty maps. -/
theorem modTwoDelta_image_eq_edgeCycles_of_planar
    (hplanar : code.IsPlanar) :
    Submodule.map code.modTwoDelta
        (code.modTwoFaceSubmodule hplanar.1) =
      code.modTwoEdgeSubmodule hplanar.1 ⊓
        LinearMap.ker
          (code.modTwoVertexBoundary hplanar.1) := by
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  let hwell := hplanar.1
  let edge := code.modTwoEdgeSubmodule hwell
  let face := code.modTwoFaceSubmodule hwell
  let delta := code.modTwoDelta
  let boundary := code.modTwoVertexBoundary hwell
  have hEuler :
      code.vertexCount + code.faceCount =
        code.edgeCount + 2 * code.componentCount := by
    have heuler := hplanar.2
    unfold eulerCharacteristic at heuler
    omega
  have hfaceDim :
      Module.finrank (ZMod 2) ↥face =
        code.faceCount := by
    change Module.finrank (ZMod 2)
      ↥(code.modTwoFaceSubmodule hwell) = code.faceCount
    rw [finrank_invariantModTwoSubmodule,
      ← code.faceCount_eq_orbitCount hwell]
  have hedgeDim :
      Module.finrank (ZMod 2) ↥edge =
        code.edgeCount :=
    code.finrank_modTwoEdgeSubmodule_eq_edgeCount hwell
  have hfaceKernel :
      Module.finrank (ZMod 2)
        ↥(face ⊓ LinearMap.ker delta) =
          code.componentCount := by
    exact code.finrank_modTwoFace_inf_ker_delta hwell
  have hdeltaRank := finrank_map_add_finrank_inf_ker
    delta face
  have hboundaryRank := finrank_map_add_finrank_inf_ker
    boundary edge
  have hboundaryLower :
      code.vertexCount ≤
        Module.finrank (ZMod 2)
          ↥(Submodule.map boundary edge) +
            code.componentCount :=
    code.vertexCount_le_finrank_modTwoBoundaryImage_add_componentCount
      hwell
  have hcycleRankLeDeltaRank :
      Module.finrank (ZMod 2)
          ↥(edge ⊓ LinearMap.ker boundary) ≤
        Module.finrank (ZMod 2)
          ↥(Submodule.map delta face) := by
    omega
  exact Submodule.eq_of_le_of_finrank_le
    (code.modTwoDelta_image_le_edgeCycles hwell)
    hcycleRankLeDeltaRank

/-- Every balanced edge assignment on a componentwise planar map is
the coboundary of a face assignment, even with detached components. -/
theorem exists_modTwoFacePotential_of_planar
    (hplanar : code.IsPlanar)
    (edge : Fin code.dartCount → ZMod 2)
    (hedge : edge ∈ code.modTwoEdgeSubmodule hplanar.1)
    (hbalanced :
      code.modTwoVertexBoundary hplanar.1 edge = 0) :
    ∃ face : Fin code.dartCount → ZMod 2,
      face ∈ code.modTwoFaceSubmodule hplanar.1 ∧
        code.modTwoDelta face = edge := by
  have hmem :
      edge ∈ code.modTwoEdgeSubmodule hplanar.1 ⊓
        LinearMap.ker
          (code.modTwoVertexBoundary hplanar.1) :=
    ⟨hedge, LinearMap.mem_ker.mpr hbalanced⟩
  rw [← code.modTwoDelta_image_eq_edgeCycles_of_planar hplanar] at hmem
  exact hmem

end SymPlGH.Source.MapCode
