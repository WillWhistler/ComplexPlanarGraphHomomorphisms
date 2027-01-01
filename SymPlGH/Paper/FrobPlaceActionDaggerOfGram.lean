module

public import SymPlGH.Evaluation.Odd.Codes.FrobOpenedPlaces

/-!
# A multiplicative coisometric action carries the adjoint to the star

Lemma 13.19 (the dagger action of a code), Lemma 15.68.

The adjoint Frobenius equation, read at the left unit, gives `conj m(g; h, k) = Σ_c m(k; c, g) cup(h, c)`
(`FrobCode.star_m_eq_sum_cup`). Let `ρ` be an action of a code that is multiplicative,
`ρ_h ρ_k = Σ_g m(g; h, k) ρ_g`, and coisometric, `Σ_k ρ_k ρ_k^* = 1`. Then
`ρ_h^* = Σ_k ρ_k (ρ_h ρ_k)^* = Σ_c cup(h, c) Σ_g ρ_c ρ_g ρ_g^* = Σ_c cup(h, c) ρ_c`
(`FrobCode.placeSlice_dagger_of_coisometry`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

namespace FrobCode

variable (K : FrobCode) {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The adjoint of the product through the cup on the left** (the adjoint Frobenius equation at the left unit):
`conj m(g; h, k) = Σ_c m(k; c, g) cup(h, c)`. -/
theorem star_m_eq_sum_cup (g h k : K.H) : star (K.m g (h, k)) = ∑ c, K.m k (c, g) * K.cup h c := by
  have e := congrArg Matrix.conjTranspose K.frob.frobenius
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at e
  have e' := congrArg (· * insertLeftUnit K.η) e
  simp only [Matrix.mul_assoc] at e'
  rw [K.frob.leftUnit, K.conjTranspose_m_mul_P] at e'
  have hin : ∀ a c d : K.H, ((multiplyFirstPair K.m)ᴴ * insertLeftUnit K.η) (a, (c, d)) g =
      K.cup a c * (1 : Matrix K.H K.H ℂ) d g := by
    intro a c d
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [multiplyFirstPair, insertLeftUnit, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id,
      Matrix.kroneckerMap_apply, Equiv.prodAssoc_symm_apply, Matrix.one_apply, star_mul', star_ite, star_one,
      star_zero, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rw [cup, Matrix.mul_apply]
    by_cases hd : d = g
    · subst hd
      simp only [ite_true, Matrix.conjTranspose_apply]
    · simp only [hd, Ne.symm hd, ite_false, Finset.sum_const_zero]
  have k1 := congrFun (congrFun e' (h, k)) g
  rw [Matrix.conjTranspose_apply] at k1
  rw [k1, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single h]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single g]
    · rw [hin, Matrix.one_apply_eq, mul_one, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, mul_comm]
    · intro d _ hd
      rw [hin, Matrix.one_apply_ne hd, mul_zero, mul_zero]
    · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm ha), zero_mul, zero_mul]
  · simp

/-- **A multiplicative coisometric action carries the adjoint to the star** (Lemma 13.19): an action `ρ` of a code
with `ρ_h ρ_k = Σ_g m(g; h, k) ρ_g` and `Σ_k ρ_k ρ_k^* = 1` satisfies `ρ_h^* = Σ_c cup(h, c) ρ_c`. -/
theorem placeSlice_dagger_of_coisometry (ρ : Matrix Y (K.H × Y) ℂ)
    (hmul : ∀ h h', placeSlice ρ h * placeSlice ρ h' = ∑ g, K.m g (h, h') • placeSlice ρ g)
    (hg : ∑ k, placeSlice ρ k * (placeSlice ρ k)ᴴ = 1) (h : K.H) :
    (placeSlice ρ h)ᴴ = ∑ c, K.cup h c • placeSlice ρ c := by
  set A := placeSlice ρ with hA
  calc (A h)ᴴ = ∑ k, A k * (A h * A k)ᴴ := by
        simp only [Matrix.conjTranspose_mul, ← Matrix.mul_assoc]
        rw [← Finset.sum_mul, hg, Matrix.one_mul]
    _ = ∑ k, ∑ g, ∑ c, (K.m k (c, g) * K.cup h c) • (A k * (A g)ᴴ) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hmul, Matrix.conjTranspose_sum, Matrix.mul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Matrix.conjTranspose_smul, Matrix.mul_smul, K.star_m_eq_sum_cup, Finset.sum_smul]
    _ = ∑ c, K.cup h c • ∑ g, (∑ k, K.m k (c, g) • A k) * (A g)ᴴ := by
        simp only [Finset.smul_sum, Finset.sum_mul, Matrix.smul_mul, smul_smul]
        refine Finset.sum_comm.trans ?_
        refine (Finset.sum_congr rfl fun g _ => Finset.sum_comm).trans ?_
        refine Finset.sum_comm.trans ?_
        exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun g _ =>
          Finset.sum_congr rfl fun k _ => by rw [mul_comm]
    _ = ∑ c, K.cup h c • A c := by
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [← hmul, Matrix.mul_assoc, ← Matrix.mul_sum, hg, Matrix.mul_one]

end FrobCode

end SymPlGH.Evaluation.Odd.Codes
