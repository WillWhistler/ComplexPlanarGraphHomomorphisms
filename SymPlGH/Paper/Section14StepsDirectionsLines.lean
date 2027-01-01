module

public import SymPlGH.Core.ProjectiveFrame

/-!
# Finitely many lines: the linear core of Lemma 14.56 (Section 14.10, Lemma 14.56)

The proof of Lemma 14.56 reads the operators `𝔓_{Δ,ω}(z)` off the values of one gadget at a boundary, through linear
maps that depend on the wires of the port, the numbers and the station only, and reads the value `val_Δ(z, ω)` off
the operator of rank one `𝔓_{Δ,ω}(z)`. This file gives the two finiteness steps:

* `finite_rays_iUnion_image` : the images of a set with finitely many lines under finitely many linear maps lie on
  finitely many lines;
* `finite_rays_of_outer` : vectors `v` whose operators of rank one `v v^*` lie on finitely many lines lie on
  finitely many lines (an operator of rank one determines the line of its vector).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDirections

open Matrix SymPlGH

/-- **Finitely many linear maps send a set with finitely many lines onto finitely many lines.** -/
theorem finite_rays_iUnion_image {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {κ : Type} [Finite κ] (F : κ → V →ₗ[ℂ] W) (S : Set V) (hS : (projectiveRay ℂ '' S).Finite) :
    (projectiveRay ℂ '' ⋃ k, F k '' S).Finite := by
  rw [Set.image_iUnion]
  exact Set.finite_iUnion fun k => finite_projectiveRay_image ℂ (F k) S hS

/-- The operator of rank one `v v^*` of a vector. -/
def outer {ι : Type} (v : ι → ℂ) : Matrix ι ι ℂ := Matrix.vecMulVec v (star v)

/-- **An operator of rank one determines the line of its vector**: if `v v^*` and `w w^*` lie on one line, so do
`v` and `w`. -/
theorem ray_eq_of_outer {ι : Type} [Fintype ι] {v w : ι → ℂ}
    (h : projectiveRay ℂ (outer v) = projectiveRay ℂ (outer w)) : projectiveRay ℂ v = projectiveRay ℂ w := by
  by_cases hv : v = 0
  · have : outer v = 0 := by simp [outer, hv]
    rw [this, projectiveRay_zero, eq_comm, projectiveRay_eq_bot_iff] at h
    have hw : w = 0 := by
      by_contra hw
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
      have := congrFun (congrFun h i) i
      simp only [outer, vecMulVec_apply, Pi.star_apply, Matrix.zero_apply] at this
      exact hi (by
        have h2 : w i * star (w i) = 0 := this
        rcases mul_eq_zero.mp h2 with h3 | h3
        · exact h3
        · simpa using h3)
    rw [hv, hw]
  · obtain ⟨c, hc⟩ := (projectiveRay_eq_iff ℂ _ _).mp h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    -- `w = (c v_i^* / w_i^*) v` read off the column `i`
    have hcol : ∀ j, (c : ℂ) * (v j * star (v i)) = w j * star (w i) := fun j => by
      have := congrFun (congrFun hc j) i
      simpa [outer, vecMulVec_apply, Units.smul_def] using this
    have hwi : w i ≠ 0 := by
      intro h0
      have := hcol i
      rw [h0, zero_mul] at this
      have hvv : v i * star (v i) ≠ 0 := mul_ne_zero hi (by simpa using hi)
      exact hvv ((mul_eq_zero.mp this).resolve_left c.ne_zero)
    have hs : star (w i) ≠ 0 := by simpa using hwi
    have hw : w = ((c : ℂ) * star (v i) / star (w i)) • v := by
      funext j
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
      rw [← hcol j]; ring
    have hk : (c : ℂ) * star (v i) / star (w i) ≠ 0 :=
      div_ne_zero (mul_ne_zero c.ne_zero (by simpa using hi)) hs
    rw [hw, projectiveRay_smul_nonzero ℂ _ hk]

/-- **Vectors whose operators of rank one lie on finitely many lines lie on finitely many lines.** -/
theorem finite_rays_of_outer {ι : Type} [Fintype ι] (S : Set (ι → ℂ))
    (h : (projectiveRay ℂ '' (outer '' S)).Finite) : (projectiveRay ℂ '' S).Finite := by
  classical
  -- the line of `v` is a function of the line of `v v^*`
  let f : Submodule ℂ (Matrix ι ι ℂ) → Submodule ℂ (ι → ℂ) := fun L =>
    if hL : ∃ v ∈ S, projectiveRay ℂ (outer v) = L then projectiveRay ℂ hL.choose else ⊥
  refine (h.image f).subset ?_
  rintro _ ⟨v, hv, rfl⟩
  refine ⟨projectiveRay ℂ (outer v), ⟨outer v, ⟨v, hv, rfl⟩, rfl⟩, ?_⟩
  have hL : ∃ v' ∈ S, projectiveRay ℂ (outer v') = projectiveRay ℂ (outer v) := ⟨v, hv, rfl⟩
  simp only [f, dif_pos hL]
  exact ray_eq_of_outer hL.choose_spec.2

end SymPlGH.Paper.StepsDirections
