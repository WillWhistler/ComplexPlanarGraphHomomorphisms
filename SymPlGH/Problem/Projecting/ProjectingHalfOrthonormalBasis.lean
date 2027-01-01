module

public import SymPlGH.Problem.Projecting.ProjectingHalfSimpleSpectrum

/-!
# A simultaneous orthonormal eigenbasis for projecting-half slices

Finite-dimensional compactness reduces the spanning family of joint
Hermitian eigenspaces to a finite subfamily. Mathlib's orthogonal
internal direct-sum construction then provides an orthonormal basis
subordinate to those eigenspaces.
-/

@[expose] public section

namespace SymPlGH.ProjectingSpider

variable {q : ℕ}

/-- Finitely many joint Hermitian eigenspaces already span the colour space. -/
theorem ProjectingHalf.hermitian_joint_finite
    (P : ProjectingHalf q) :
    ∃ s : Finset ((Fin q ⊕ Fin q) → ℂ),
      (⨆ χ ∈ s, ⨅ index,
        Module.End.eigenspace (P.hermitianLin index) (χ index)) = ⊤ := by
  classical
  let b := (EuclideanSpace.basisFun (Fin q) ℂ).toBasis
  have hcompact : IsCompactElement
      (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin q))) := by
    rw [← b.span_eq]
    exact Submodule.finite_span_isCompactElement
      (Set.range b) (Set.finite_range b)
  have htop : (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin q))) ≤
      ⨆ χ : (Fin q ⊕ Fin q) → ℂ,
        ⨅ index, Module.End.eigenspace (P.hermitianLin index) (χ index) := by
    rw [P.jointEigenspaces_span]
  obtain ⟨s, hs⟩ := hcompact.exists_finset_of_le_iSup
    (fun χ : (Fin q ⊕ Fin q) → ℂ =>
      ⨅ index, Module.End.eigenspace (P.hermitianLin index) (χ index)) htop
  exact ⟨s, top_unique hs⟩

set_option maxHeartbeats 300000 in
/-- An orthonormal basis of common eigenvectors for the Hermitian family. -/
theorem ProjectingHalf.exists_jointOrthonormalBasis
    (P : ProjectingHalf q) :
    ∃ b : OrthonormalBasis (Fin q) ℂ (EuclideanSpace ℂ (Fin q)),
      ∃ profile : Fin q → ((Fin q ⊕ Fin q) → ℂ),
        ∀ r index, b r ∈
          Module.End.eigenspace (P.hermitianLin index) (profile r index) := by
  classical
  obtain ⟨s, hs⟩ := P.hermitian_joint_finite
  let V : s → Submodule ℂ (EuclideanSpace ℂ (Fin q)) :=
    fun χ => ⨅ index,
      Module.End.eigenspace (P.hermitianLin index) (χ.1 index)
  have hspan : (⨆ χ : s, V χ) = ⊤ := by
    rw [iSup_subtype]
    exact hs
  have horth : OrthogonalFamily ℂ (fun χ => V χ)
      (fun χ => (V χ).subtypeₗᵢ) := by
    simpa [V] using
      (LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces
        P.hermitianLin_isSymmetric).comp
          (f := fun χ : s => χ.1) Subtype.coe_injective
  have hint : DirectSum.IsInternal V :=
    horth.isInternal_iff.mpr (by rw [hspan, Submodule.top_orthogonal_eq_bot])
  refine ⟨hint.subordinateOrthonormalBasis (finrank_euclideanSpace_fin (𝕜 := ℂ) (n := q)) horth,
    fun r => (hint.subordinateOrthonormalBasisIndex (finrank_euclideanSpace_fin (𝕜 := ℂ) (n := q)) r horth).1, ?_⟩
  intro r index
  have hm := hint.subordinateOrthonormalBasis_subordinate
    (finrank_euclideanSpace_fin (𝕜 := ℂ) (n := q)) r horth
  exact ((Submodule.mem_iInf _).mp hm) index

end SymPlGH.ProjectingSpider
