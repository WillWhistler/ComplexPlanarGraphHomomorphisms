module

public import SymPlGH.Paper.Section15PiecesChartSignedFibreAlgGeneric

/-!
# A left multiplication of the calculus is a left multiplication of the fibre algebra

For signed coordinates `ω` of a calculus at a cut and the fibre algebra `F` of a special dagger Frobenius object `X`
(`SignedFrobData.fibreAlgebra`), a map `P = μ (p̂ ⊗ 1) λ` of the calculus, the product after a map `p̂` from the unit
placed before the identity (`λ` the left unitor), is read in the coordinates of `F` as the left multiplication by the
element `p = ω(P) u` of `F`, which is `c⁻¹ ω(p̂)`.

* `SignedFrobData.reading_leftMul`: **`ω(P) = L_p` in the coordinates of `F`**, with `p = ω(P) u`.

Paper: Lemma 15.72(ii), Step 8 (the summands `𝔭_i 𝔄` of the grade-zero algebra, read in the coordinates at `e`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

universe u

open Matrix SymPlGH.Algebra.SuperStar SymPlGH.CopyPartition
open scoped Kronecker BigOperators

variable {Fr : MatFrame.{u}} {K : CutCalc Fr} {ω : CutSignedCoords K}

namespace SignedFrobData

variable {X I : Fr.Obj} (D : SignedFrobData ω X I)

/-- The reading of `μ (p̂ ⊗ 1) λ`. -/
theorem reading_mul_unit_left {ph : Matrix (Fr.L X) (Fr.L I) ℂ} (hph : ph ∈ K.maps I X)
    (hmPI : Fr.prodMap ph (K.idm X) ∈ K.maps (Fr.prod I X) (Fr.prod X X))
    (hmμP : D.μ * Fr.prodMap ph (K.idm X) ∈ K.maps (Fr.prod I X) X) :
    ω.ω X X (D.μ * Fr.prodMap ph (K.idm X) * D.lu) = ω.ω _ _ D.μ *
      (((ω.ω I X ph ⊗ₖ (1 : Matrix (ω.S X) (ω.S X) ℂ)).submatrix (ω.split X X) (ω.split I X)) * ω.ω _ _ D.lu) := by
  rw [ω.comp _ _ D.mlu hmμP, ω.comp _ _ hmPI D.mμ, ω.prod _ _ hph D.mI, ω.id, Matrix.mul_assoc]

/-- The entries of the reading of `μ (p̂ ⊗ 1) λ`: `Σ_s ω(μ)(a, s) ω(p̂)(s₁, i₀) [s₂ = b]`. -/
theorem reading_mul_unit_left_apply {ph : Matrix (Fr.L X) (Fr.L I) ℂ} (hph : ph ∈ K.maps I X)
    (hmPI : Fr.prodMap ph (K.idm X) ∈ K.maps (Fr.prod I X) (Fr.prod X X))
    (hmμP : D.μ * Fr.prodMap ph (K.idm X) ∈ K.maps (Fr.prod I X) X) (a b : ω.S X) :
    ω.ω X X (D.μ * Fr.prodMap ph (K.idm X) * D.lu) a b =
      ∑ s, ω.ω _ _ D.μ a s * (ω.ω I X ph (ω.split X X s).1 D.i0 * if (ω.split X X s).2 = b then 1 else 0) := by
  rw [D.reading_mul_unit_left hph hmPI hmμP, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  rw [Matrix.mul_apply, D.hlu]
  rw [Finset.sum_eq_single (D.eL.symm b)]
  · simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, D.split_eL_symm, id, Equiv.apply_symm_apply,
      Matrix.one_apply_eq, mul_one, Matrix.one_apply, if_true]
  · intro t _ ht
    simp only [Matrix.submatrix_apply, id]
    erw [Matrix.one_apply_ne ht, MulZeroClass.mul_zero]
  · simp

/-- The value of `μ (· ⊗ η) ρ` on a map from the unit: `Σ_s ω(μ)(a, s) ω(p̂)(s₁, i₀) ω(η)(s₂, i₀) = ω(p̂)(a, i₀)`. -/
theorem reading_mul_unit_right_value (ph : Matrix (Fr.L X) (Fr.L I) ℂ) (a : ω.S X) :
    ∑ s, ω.ω _ _ D.μ a s * (ω.ω I X ph (ω.split X X s).1 D.i0 * ω.ω I X D.η (ω.split X X s).2 D.i0) =
      ω.ω I X ph a D.i0 := by
  have hU := D.reading_unitR
  have he : ∀ x, ∑ s, ω.ω _ _ D.μ a s * (if (ω.split X X s).1 = x then 1 else 0) *
      ω.ω I X D.η (ω.split X X s).2 D.i0 = if a = x then 1 else 0 := by
    intro x
    have h := congrFun (congrFun hU a) x
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [← h]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.mul_apply, D.hru, Finset.sum_eq_single (D.eR.symm x)]
    · simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, D.split_eR_symm, id, Equiv.apply_symm_apply,
        Matrix.one_apply_eq, mul_one, Matrix.one_apply, mul_assoc, if_true]
    · intro t _ ht
      simp only [Matrix.submatrix_apply, id]
      erw [Matrix.one_apply_ne ht, MulZeroClass.mul_zero]
    · simp
  calc ∑ s, ω.ω _ _ D.μ a s * (ω.ω I X ph (ω.split X X s).1 D.i0 * ω.ω I X D.η (ω.split X X s).2 D.i0)
      = ∑ x, ω.ω I X ph x D.i0 * ∑ s, ω.ω _ _ D.μ a s * (if (ω.split X X s).1 = x then 1 else 0) *
          ω.ω I X D.η (ω.split X X s).2 D.i0 := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_eq_single (ω.split X X s).1]
        · simp only [if_true]; ring
        · intro x _ hx; simp [Ne.symm hx]
        · simp
    _ = ω.ω I X ph a D.i0 := by
        rw [Finset.sum_congr rfl fun x _ => by rw [he x]]
        simp only [mul_ite, mul_one, MulZeroClass.mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
          ite_true]

/-- **A left multiplication of the calculus is a left multiplication of the fibre algebra**: for `P = μ (p̂ ⊗ 1) λ`,
the reading of `P` in the coordinates of the fibre algebra `F` is `L_p` with `p = ω(P) u`. -/
theorem reading_leftMul {ph : Matrix (Fr.L X) (Fr.L I) ℂ} (hph : ph ∈ K.maps I X)
    (hmPI : Fr.prodMap ph (K.idm X) ∈ K.maps (Fr.prod I X) (Fr.prod X X))
    (hmμP : D.μ * Fr.prodMap ph (K.idm X) ∈ K.maps (Fr.prod I X) X)
    {P : Matrix (Fr.L X) (Fr.L X) ℂ} (hP : P = D.μ * Fr.prodMap ph (K.idm X) * D.lu) :
    (ω.ω X X P).submatrix D.fibreAlgebraE.symm D.fibreAlgebraE.symm =
      D.fibreAlgebra.leftMat ((ω.ω X X P).submatrix D.fibreAlgebraE.symm D.fibreAlgebraE.symm *ᵥ
        D.fibreAlgebra.u) := by
  subst hP
  set E := D.fibreAlgebraE
  have hent := D.reading_mul_unit_left_apply hph hmPI hmμP
  -- the element `p` is `c⁻¹ ω(p̂)`
  have hp : (ω.ω X X (D.μ * Fr.prodMap ph (K.idm X) * D.lu)).submatrix E.symm E.symm *ᵥ D.fibreAlgebra.u =
      fun a => D.c⁻¹ * ω.ω I X ph (E.symm a) D.i0 := by
    funext a
    rw [D.fibreAlgebra_u, Matrix.mulVec, dotProduct]
    simp only [Matrix.submatrix_apply, Pi.smul_apply, smul_eq_mul]
    rw [← D.reading_mul_unit_right_value ph (E.symm a), Finset.mul_sum]
    rw [show (∑ b, (ω.ω X X (D.μ * Fr.prodMap ph (K.idm X) * D.lu)) (E.symm a) (E.symm b) *
        (D.c⁻¹ * (ω.ω I X) D.η (E.symm b) D.i0)) = ∑ b', (ω.ω X X (D.μ * Fr.prodMap ph (K.idm X) * D.lu))
          (E.symm a) b' * (D.c⁻¹ * (ω.ω I X) D.η b' D.i0) from
      Equiv.sum_comp E.symm (fun b' => (ω.ω X X (D.μ * Fr.prodMap ph (K.idm X) * D.lu)) (E.symm a) b' *
        (D.c⁻¹ * (ω.ω I X) D.η b' D.i0))]
    simp only [hent, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single (ω.split X X s).2]
    · simp only [if_true]; ring
    · intro b _ hb; rw [if_neg (Ne.symm hb)]; ring
    · simp
  rw [hp]
  refine FinSuperStarAlgebra.mat_ext_mulVec fun z => ?_
  rw [FinSuperStarAlgebra.leftMat_mulVec]
  funext i
  simp only [FinSuperStarAlgebra.mul, D.fibreAlgebra_m, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
    Matrix.smul_apply, smul_eq_mul, vecTensor]
  rw [Fintype.sum_prod_type]
  simp only [hent]
  -- reindex the sum over the coordinates of `X ⊗ X` by the pairs of numbers
  have hs : ∀ j, ∑ s, ω.ω _ _ D.μ (E.symm i) s * (ω.ω I X ph (ω.split X X s).1 D.i0 *
      if (ω.split X X s).2 = E.symm j then 1 else 0) =
      ∑ a, ω.ω _ _ D.μ (E.symm i) ((pairNumbering ω E).symm (a, j)) * ω.ω I X ph (E.symm a) D.i0 := by
    intro j
    have hsp : ∀ ij, ω.split X X ((pairNumbering ω E).symm ij) = (E.symm ij.1, E.symm ij.2) := fun ij => by
      simp only [pairNumbering, Equiv.symm_trans_apply, Equiv.apply_symm_apply]; rfl
    rw [← Equiv.sum_comp (pairNumbering ω E).symm, Fintype.sum_prod_type]
    simp only [hsp]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single j]
    · simp only [if_true, mul_one]
    · intro b _ hb
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [if_neg (fun h => hb (E.symm.injective h)), MulZeroClass.mul_zero, MulZeroClass.mul_zero]
    · simp
  simp only [Finset.sum_mul, hs]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
  have hc := D.c_ne
  field_simp
  ring

end SignedFrobData

end SymPlGH.Paper.Section15Steps
