module

public import SymPlGH.Problem.Projecting.ProjectingHalfOrthonormalBasis

/-!
# A unitary slice eigenbasis for a projecting half

The joint Hermitian basis diagonalizes the original unitary slices.
The corresponding eigenvalues have modulus one.
-/

@[expose] public section

namespace SymPlGH.ProjectingSpider

variable {q : ℕ}

/-- A common orthonormal eigenbasis of the original slices. -/
theorem ProjectingHalf.exists_sliceOrthonormalBasis
    (P : ProjectingHalf q) :
    ∃ b : OrthonormalBasis (Fin q) ℂ (EuclideanSpace ℂ (Fin q)),
      ∃ values : Fin q → Fin q → ℂ,
        ∀ c r, P.sliceLin c (b r) = values c r • b r := by
  obtain ⟨b, profile, hb⟩ := P.exists_jointOrthonormalBasis
  refine ⟨b, (fun c r => (2 : ℂ)⁻¹ *
    (profile r (.inl c) + Complex.I * profile r (.inr c))), ?_⟩
  intro c r
  apply P.sliceLin_apply_of_jointEigenvector (profile r)
  exact (Submodule.mem_iInf _).mpr (hb r)

/-- Slice operators preserve norms. -/
theorem ProjectingHalf.sliceLin_normMap
    (P : ProjectingHalf q) (c : Fin q)
    (v : EuclideanSpace ℂ (Fin q)) :
    ‖P.sliceLin c v‖ = ‖v‖ := by
  apply (LinearMap.norm_map_iff_inner_map_map (P.sliceLin c)).mpr
  intro x y
  rw [← LinearMap.adjoint_inner_right]
  have h := congrArg
    (fun f : EuclideanSpace ℂ (Fin q) →ₗ[ℂ]
      EuclideanSpace ℂ (Fin q) => inner ℂ x (f y))
    (P.sliceLin_unitary_left c)
  simpa only [LinearMap.comp_apply, LinearMap.id_apply] using h

/-- Every slice eigenvalue on a unit vector has modulus one. -/
theorem ProjectingHalf.sliceEigenvalue_norm_one
    (P : ProjectingHalf q)
    (b : OrthonormalBasis (Fin q) ℂ (EuclideanSpace ℂ (Fin q)))
    (values : Fin q → Fin q → ℂ)
    (hb : ∀ c r, P.sliceLin c (b r) = values c r • b r)
    (c r : Fin q) : ‖values c r‖ = 1 := by
  have h := P.sliceLin_normMap c (b r)
  rw [hb c r, norm_smul, b.orthonormal.1 r] at h
  simpa using h

end SymPlGH.ProjectingSpider
