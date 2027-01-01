module

public import SymPlGH.Algebra.SuperPoly.OrthoProj
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# The projection onto the span of the translates of a piece

For Lemma 15.72(i), an adjoint-closed family of matrices and its commutant both preserve
the span of the images of a cut under the commutant. Its orthogonal projection commutes
with both families and separates the cut from any part annihilating those images.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.Algebra.SuperPoly
open scoped ComplexOrder

private theorem range_proj_hermitian {I : Type} [Fintype I] [DecidableEq I]
    (U : Submodule ℂ (I → ℂ)) (K : Matrix I I ℂ) (hk : ∀ v, K *ᵥ v = projOnto U v) : Kᴴ = K := by
  have h : Kᴴ = Kᴴ * K := by
    refine Matrix.ext_iff_mulVec.mpr fun v => ?_
    rw [← Matrix.mulVec_mulVec, ← sub_eq_zero, ← Matrix.mulVec_sub]
    apply dotProduct_star_self_eq_zero.mp
    rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
    simp only [hk]
    exact herm_sub_projOnto U v (projOnto_mem U _)
  have h' := congrArg Matrix.conjTranspose h
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h'
  exact h.trans h'.symm

/-- The projection onto the span of the ranges of all `T E`, with `T` commuting with `ρ`,
commutes with `ρ` and its commutant. It fixes `E` and is annihilated by `F` whenever every
`F T E` vanishes. -/
theorem exists_commuting_range {I Z : Type} [Fintype I] [DecidableEq I]
    (ρ : Z → Matrix I I ℂ) (hρ : ∀ z, ∃ w, (ρ z)ᴴ = ρ w)
    (E F : Matrix I I ℂ) (hE : Eᴴ = E) (hEc : ∀ z, E * ρ z = ρ z * E)
    (hvan : ∀ T : Matrix I I ℂ, (∀ z, T * ρ z = ρ z * T) → F * T * E = 0) :
    ∃ K : Matrix I I ℂ, Kᴴ = K ∧ K * K = K ∧ E * K = E ∧ F * K = 0 ∧
      (∀ z, K * ρ z = ρ z * K) ∧
      (∀ T : Matrix I I ℂ, (∀ z, T * ρ z = ρ z * T) → K * T = T * K) := by
  let B := fun T : Matrix I I ℂ => ∀ z, T * ρ z = ρ z * T
  let S : Set (I → ℂ) := {x | ∃ T, B T ∧ ∃ v, T *ᵥ (E *ᵥ v) = x}
  let U := Submodule.span ℂ S
  have hBstar (T : Matrix I I ℂ) (hT : B T) : B Tᴴ := by
    intro z
    obtain ⟨w, hw⟩ := hρ z
    have h := congrArg Matrix.conjTranspose (hT w).symm
    rw [conjTranspose_mul, conjTranspose_mul, ← hw, conjTranspose_conjTranspose] at h
    exact h
  have invariant (A : Matrix I I ℂ) (hA : ∀ v ∈ S, A *ᵥ v ∈ U) : ∀ v ∈ U, A *ᵥ v ∈ U := by
    have h : U ≤ U.comap A.toLin' := Submodule.span_le.mpr (fun v hv => hA v hv)
    exact fun _ hv => h hv
  have hρU (z : Z) : ∀ v ∈ U, ρ z *ᵥ v ∈ U := by
    apply invariant
    rintro _ ⟨T, hT, v, rfl⟩
    refine Submodule.subset_span ⟨T, hT, ρ z *ᵥ v, ?_⟩
    rw [mulVec_mulVec v E, hEc z, ← mulVec_mulVec, mulVec_mulVec _ T, hT z, ← mulVec_mulVec]
  have hBU (A : Matrix I I ℂ) (hA : B A) : ∀ v ∈ U, A *ᵥ v ∈ U := by
    apply invariant
    rintro _ ⟨T, hT, v, rfl⟩
    refine Submodule.subset_span ⟨A * T, ?_, v, (Matrix.mulVec_mulVec _ _ _).symm⟩
    intro z
    rw [Matrix.mul_assoc, hT z, ← Matrix.mul_assoc, hA z, Matrix.mul_assoc]
  have hF : U ≤ LinearMap.ker F.toLin' := by
    apply Submodule.span_le.mpr
    rintro _ ⟨T, hT, v, rfl⟩
    change F *ᵥ (T *ᵥ (E *ᵥ v)) = 0
    rw [mulVec_mulVec, mulVec_mulVec, hvan T hT, zero_mulVec]
  let K := LinearMap.toMatrix' (projOnto U)
  have hk : ∀ v, K *ᵥ v = projOnto U v := LinearMap.toMatrix'_mulVec _
  have hadj := range_proj_hermitian U K hk
  have comm (A : Matrix I I ℂ) (ha : ∀ v ∈ U, A *ᵥ v ∈ U) (ha' : ∀ v ∈ U, Aᴴ *ᵥ v ∈ U) :
      K * A = A * K := by
    refine Matrix.ext_iff_mulVec.mpr fun v => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, hk, hk]
    refine projOnto_comm A.toLin' Aᴴ.toLin' ?_ ha ha' v
    intro x y
    change star (A *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (Aᴴ *ᵥ y)
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]
  have hKE : K * E = E := by
    refine Matrix.ext_iff_mulVec.mpr fun v => ?_
    rw [← mulVec_mulVec, hk]
    exact projOnto_eq_self (Submodule.subset_span ⟨1, fun z => by rw [one_mul, mul_one], v, one_mulVec _⟩)
  refine ⟨K, hadj, ?_, ?_, ?_, ?_, fun T hT => comm T (hBU T hT) (hBU _ (hBstar T hT))⟩
  · refine Matrix.ext_iff_mulVec.mpr fun v => ?_
    rw [← mulVec_mulVec, hk, hk]
    exact projOnto_eq_self (projOnto_mem U v)
  · have h := congrArg Matrix.conjTranspose hKE
    rwa [conjTranspose_mul, hadj, hE] at h
  · refine Matrix.ext_iff_mulVec.mpr fun v => ?_
    rw [← mulVec_mulVec, hk, zero_mulVec]
    exact hF (projOnto_mem U v)
  · intro z
    obtain ⟨w, hw⟩ := hρ z
    exact comm _ (hρU z) (hw.symm ▸ hρU w)

end SymPlGH.Paper.Section15Steps
