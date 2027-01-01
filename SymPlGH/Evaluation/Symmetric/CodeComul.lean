module

public import SymPlGH.Evaluation.Symmetric.CodeDual
public import SymPlGH.Literature.NeutralReconstructionFibreTensor

/-!
# The coproduct of the code copies each point

See Section 17. The adjoint `μ†` of the product of the code
category carries each point to `p_a ⊗ p_a` on the fibre (`fib_comul_point`). The evaluation of
conjugated vectors on the fibre of `code ⊗ code` is the product of the evaluations on the two
factors (`fibreCap_conjugate_tensor`), so the tensors `p_b ⊗ p_c` are orthonormal; the pairing of
`μ†(p_a)` with `p_b ⊗ p_c` is the pairing of `μ(p_b ⊗ p_c) = [b = c] p_b` with `p_a`
(`fibreCap_map_adjoint`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger
open scoped TensorProduct

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  (K : CodeOpeningData Φ Kin)

/-- The evaluation of conjugated vectors on a tensor of two fibres is the product. -/
theorem fibreCap_conjugate_tensor {X Y : K.S} (x x' : K.fib.obj X) (y y' : K.fib.obj Y) :
    fibreCap (F := K.fib) (ε_ (X ⊗ Y) ((X ⊗ Y)ᘁ))
        (K.daggerFibre.vectors.conjugate (X ⊗ Y) ((μ K.fib X Y).hom (x ⊗ₜ[ℂ] y)))
        ((μ K.fib X Y).hom (x' ⊗ₜ[ℂ] y')) =
      fibreCap (F := K.fib) (ε_ X (Xᘁ)) (K.daggerFibre.vectors.conjugate X x) x' *
        fibreCap (F := K.fib) (ε_ Y (Yᘁ)) (K.daggerFibre.vectors.conjugate Y y) y' := by
  have t := K.daggerFibre.tensorVector Y X y x
  change K.daggerFibre.vectors.conjugate (X ⊗ Y) ((μ K.fib X Y).hom (x ⊗ₜ[ℂ] y)) = _ at t
  rw [t]
  exact NeutralReconstruction.CoordinateAlgebra.fibreCap_tensor X Y _ _ x' y'

/-- The tensors of two points are orthonormal. -/
theorem fibreCap_point_tensor (b c d e : K.Point) :
    fibreCap (F := K.fib) (ε_ (K.code ⊗ K.code) ((K.code ⊗ K.code)ᘁ))
        (K.daggerFibre.vectors.conjugate (K.code ⊗ K.code)
          ((μ K.fib K.code K.code).hom (K.point b ⊗ₜ[ℂ] K.point c)))
        ((μ K.fib K.code K.code).hom (K.point d ⊗ₜ[ℂ] K.point e)) =
      if b = d ∧ c = e then 1 else 0 := by
  rw [fibreCap_conjugate_tensor, K.point_cap, K.point_cap]
  by_cases h1 : b = d <;> by_cases h2 : c = e <;> simp [h1, h2]

/-- **The coproduct of the code copies each point**: `μ†(p_a) = p_a ⊗ p_a`. -/
theorem fib_comul_point (a : K.Point) :
    (K.fib.map (K.daggerS.adjoint K.mul)).hom (K.point a) =
      (μ K.fib K.code K.code).hom (K.point a ⊗ₜ[ℂ] K.point a) := by
  set B : K.fib.obj (K.code ⊗ K.code) → K.fib.obj (K.code ⊗ K.code) →ₗ[ℂ] ℂ :=
    fun u => (μ K.fib (K.code ⊗ K.code)ᘁ (K.code ⊗ K.code) ≫
      K.fib.map (ε_ (K.code ⊗ K.code) ((K.code ⊗ K.code)ᘁ)) ≫ η K.fib).hom ∘ₗ
        (TensorProduct.mk ℂ _ _ (K.daggerFibre.vectors.conjugate (K.code ⊗ K.code) u)) with hB
  have hBcap : ∀ u z, B u z = fibreCap (F := K.fib) (ε_ (K.code ⊗ K.code) ((K.code ⊗ K.code)ᘁ))
      (K.daggerFibre.vectors.conjugate (K.code ⊗ K.code) u) z := fun _ _ => rfl
  let bt := K.point.tensorProduct K.point
  let e := (Functor.Monoidal.μIso K.fib K.code K.code).toLinearEquiv
  have det : ∀ z, (∀ b c, B ((μ K.fib K.code K.code).hom (K.point b ⊗ₜ[ℂ] K.point c)) z = 0) → z = 0 := by
    intro z hz
    obtain ⟨t, rfl⟩ : ∃ t, (μ K.fib K.code K.code).hom t = z := ⟨e.symm z, e.apply_symm_apply z⟩
    have ht : t = 0 := by
      apply bt.ext_elem
      intro p
      obtain ⟨b, c⟩ := p
      have h := hz b c
      rw [← bt.sum_repr t, map_sum, map_sum] at h
      simp only [map_smul, smul_eq_mul] at h
      rw [Finset.sum_eq_single (b, c)] at h
      · simp only [bt, Module.Basis.tensorProduct_apply, hBcap, fibreCap_point_tensor, and_self,
          ite_true, mul_one] at h
        simpa using h
      · intro p _ hp
        obtain ⟨d, e'⟩ := p
        simp only [bt, Module.Basis.tensorProduct_apply, hBcap, fibreCap_point_tensor]
        rw [ite_eq_right_iff.mpr (fun h' => absurd (Prod.ext h'.1.symm h'.2.symm) hp), mul_zero]
      · simp
    rw [ht, map_zero]
  have hw : ∀ b c, B ((μ K.fib K.code K.code).hom (K.point b ⊗ₜ[ℂ] K.point c))
      ((K.fib.map (K.daggerS.adjoint K.mul)).hom (K.point a)) =
      if b = a ∧ c = a then 1 else 0 := by
    intro b c
    rw [hBcap, ← K.fibreCap_map_adjoint]
    have hm := K.mul_point b c
    change (K.fib.map K.mul).hom ((μ K.fib K.code K.code).hom (K.point b ⊗ₜ[ℂ] K.point c)) = _ at hm
    rw [hm]
    by_cases hbc : b = c
    · rw [ite_eq_left hbc, K.point_cap]
      subst hbc
      by_cases hba : b = a <;> simp [hba]
    · rw [ite_eq_right hbc, map_zero]
      have z : fibreCap (F := K.fib) (ε_ K.code K.codeᘁ) (0 : K.fib.obj K.codeᘁ) (K.point a) = 0 := by
        rw [← zero_smul ℂ (0 : K.fib.obj K.codeᘁ), K.fibreCap_smul_left, zero_mul]
      rw [z]
      have : ¬ (b = a ∧ c = a) := fun h => hbc (h.1.trans h.2.symm)
      rw [ite_eq_right this]
  have hw' : ∀ b c, B ((μ K.fib K.code K.code).hom (K.point b ⊗ₜ[ℂ] K.point c))
      ((μ K.fib K.code K.code).hom (K.point a ⊗ₜ[ℂ] K.point a)) =
      if b = a ∧ c = a then 1 else 0 := by
    intro b c
    rw [hBcap, fibreCap_point_tensor]
  rw [← sub_eq_zero]
  apply det
  intro b c
  rw [map_sub, hw, hw', sub_self]

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
