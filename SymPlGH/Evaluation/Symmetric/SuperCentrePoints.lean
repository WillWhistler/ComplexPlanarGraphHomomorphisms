module

public import SymPlGH.Evaluation.Symmetric.SuperCentreSum

/-!
# The normalized block points of the graded blocks

See Lemmas 17.19 and 17.16. The graded blocks of a
special `*`-superalgebra are even, so their trace pairings are those of their even coordinates; read on orthonormal
points, the normalized block points of blocks of one dimension `D` are orthonormal (`superCentrePt_orth`), and an
endomorphism that is the sum of the projections onto them fixes each of them (`fix_of_sum_orth`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.Algebra.SuperStar
open scoped Matrix

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q} {V : Q} {m m' : ℕ}
  {U : Fin m → (𝟙_ Q ⟶ V)}

/-- **The normalized block points of the graded blocks are orthonormal** on orthonormal even points: the blocks have
no odd coordinates, so their trace pairings `δ k_l` are those of the even coordinates, and `k_l = D`. -/
theorem superCentrePt_orth (horth : ∀ i j, U j ≫ d.adjoint (U i) = if i = j then 𝟙 _ else 0)
    {A : FinSuperStarAlgebra} (hsp : A.m * A.mᴴ = 1) (Zb : A.EvenBlocks) (e : Fin m ⊕ Fin m' ≃ Fin A.N)
    (hodd : ∀ l j, Zb.z l (e (.inr j)) = 0) {D : ℕ} (hk : ∀ l, Zb.k l = D) (hD : D ≠ 0) (i j : Fin Zb.r) :
    centrePt U (fun n => Zb.z j (e (.inl n))) D ≫ d.adjoint (centrePt U (fun n => Zb.z i (e (.inl n))) D) =
      if i = j then 𝟙 _ else 0 := by
  have hpair : star (fun n => Zb.z i (e (.inl n))) ⬝ᵥ (fun n => Zb.z j (e (.inl n))) =
      if i = j then (D : ℂ) else 0 := by
    have h := Zb.inner_z i j
    rw [FinSuperStarAlgebra.inner, dotProduct, ← e.sum_comp, Fintype.sum_sum_type] at h
    simp only [hodd, mul_zero, Finset.sum_const_zero, add_zero] at h
    rw [dotProduct]
    refine h.trans ?_
    split_ifs with hij
    · subst hij
      rw [Zb.τ_z hsp, hk]
    · rfl
  have hc : star (((Real.sqrt D : ℝ) : ℂ)⁻¹) = ((Real.sqrt D : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [centrePt, centrePt, coordPt_comp_adjoint_coordPt horth, star_smul, smul_dotProduct, dotProduct_smul, hc,
    hpair, smul_eq_mul, smul_eq_mul]
  split_ifs
  · rw [← mul_assoc, sqrt_inv_mul_self hD, one_smul]
  · rw [mul_zero, mul_zero, zero_smul]

/-- **An endomorphism that is the sum of the projections onto orthonormal points fixes each of them.** -/
theorem fix_of_sum_orth {r : ℕ} (z : Fin r → (𝟙_ Q ⟶ V))
    (hz : ∀ i j, z j ≫ d.adjoint (z i) = if i = j then 𝟙 _ else 0) {Z : V ⟶ V}
    (hZ : ∑ l, d.adjoint (z l) ≫ z l = Z) (i : Fin r) : z i ≫ Z = z i := by
  rw [← hZ, Preadditive.comp_sum]
  simp_rw [← Category.assoc, hz]
  rw [Finset.sum_eq_single i (fun l _ hl => by rw [ite_eq_right hl, Limits.zero_comp])
    (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl, Category.id_comp]

end SymPlGH.Evaluation.Symmetric
