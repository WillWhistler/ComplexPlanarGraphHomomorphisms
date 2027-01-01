module

public import SymPlGH.Core.ProjectiveFrame

/-!
# Numerical tables read from actual tensors

See Lemma 13.28 and Theorem 13.30: the numerical
family is a fixed linear reading of actual tensors at one fixed boundary,
and a finite union of fixed linear images of finitely many rays again has
finite type. These are the forms in which (Section 12) receives its
finite-type hypothesis.
-/

@[expose] public section

namespace SymPlGH.Evaluation.Frames

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- The projective ray of `f x` is the image under `f` of the ray of `x`. -/
theorem projectiveRay_map (f : V →ₗ[ℂ] W) (x : V) :
    projectiveRay ℂ (f x) = (projectiveRay ℂ x).map f := by
  simp only [projectiveRay, Submodule.map_span, Set.image_singleton]

/-- A fixed linear image of a set with finitely many rays has finitely many rays. -/
theorem finite_rays_image (f : V →ₗ[ℂ] W) {S : Set V} (finite : (projectiveRay ℂ '' S).Finite) :
    (projectiveRay ℂ '' (f '' S)).Finite := by
  apply (finite.image (Submodule.map f)).subset
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  exact ⟨projectiveRay ℂ x, ⟨x, hx, rfl⟩, (projectiveRay_map f x).symm⟩

/-- Finitely many fixed linear readings of finitely many ray sets. -/
theorem finite_rays_of_readings {ι : Type*} [Finite ι] {S : ι → Set V} (reading : ι → V →ₗ[ℂ] W)
    (finite : ∀ i, (projectiveRay ℂ '' S i).Finite) {T : Set W}
    (read : ∀ t ∈ T, ∃ i, ∃ x ∈ S i, reading i x = t) : (projectiveRay ℂ '' T).Finite := by
  apply (Set.finite_iUnion fun i => finite_rays_image (reading i) (finite i)).subset
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨i, x, hx, rfl⟩ := read t ht
  exact Set.mem_iUnion.mpr ⟨i, ⟨reading i x, ⟨x, hx, rfl⟩, rfl⟩⟩

end SymPlGH.Evaluation.Frames
