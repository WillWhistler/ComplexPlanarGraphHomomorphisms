module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCalculus

/-!
# The tensor rule keeps left linearity on the `R` line

Lemma 13.19 (the opened tensor product of bimodule maps is a bimodule map; the
product law of the passage), Lemma 15.17.

The value at the unit of an opened map `F(u) → F(v)` is left-linear on its `R` line when it
commutes with `L_x ⊗ 1`. The tensor rule `(Ẑ c_Y⁻¹ ⊗ 1)(1 ⊗ X̂)(c_Y ⊗ 1)` keeps this
(`tensorConj_leftMul_comm`): `L_x ⊗ 1` passes `c_Y⁻¹` as an operator `K` of left multiplication type
(the product law), `K ⊗ 1` passes `1 ⊗ X̂` because `X̂` is left-linear, and `K` passes back through
`c_Y`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker

variable {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
variable {Y V Y' V' : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V]
  [Fintype Y'] [DecidableEq Y'] [Fintype V'] [DecidableEq V']

omit [DecidableEq Λ] [Fintype Y] [DecidableEq Y] in
/-- Left multiplication tensored with the identity commutes past the first-factor action of `T`. -/
theorem leftMul_kron_mul_onFirst (N : Matrix Λ Λ 𝕜) (T : Matrix (Λ × V) (Y × Λ) 𝕜) :
    (N ⊗ₖ (1 : Matrix (V × V') (V × V') 𝕜)) * onFirst T V' = onFirst ((N ⊗ₖ (1 : Matrix V V 𝕜)) * T) V' := by
  ext ⟨i, v, v'⟩ ⟨y, b, y'⟩
  simp only [onFirst, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, kroneckerMap_apply,
    Matrix.one_apply, Prod.mk.injEq, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, ite_and,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  split_ifs <;> simp

/-- A first-factor Kronecker extension commuting with left multiplication passes through the
first-factor passage. -/
theorem kronFirst_mul_passFirst (P : RefPassage Λ Y 𝕜) (K : Matrix (Y × Λ) (Y × Λ) 𝕜)
    (N : Matrix Λ Λ 𝕜) (hK : K * P.c = P.c * (N ⊗ₖ (1 : Matrix Y Y 𝕜))) :
    kronFirst K Y' * passFirst P Y' = passFirst P Y' * (N ⊗ₖ (1 : Matrix (Y × Y') (Y × Y') 𝕜)) := by
  ext ⟨y, a, y'⟩ ⟨b, z, z'⟩
  have h := congrFun (congrFun hK (y, a)) (b, z)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  simp only [kronFirst, passFirst, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply,
    kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]
  by_cases hy : y' = z'
  · subst hy; simp only [ite_true]; rw [← h]
  · simp [hy]

/-- **The tensor rule keeps left linearity on the `R` line**, under the product law of the first
passage, for left-linear values at the unit of both factors. -/
theorem tensorConj_leftMul_comm (A : RegAlgebra Λ 𝕜) (PY : RefPassage Λ Y 𝕜) (hPY : PY.PassLeft A)
    (Z : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) (X : Matrix (Λ × V') ((Λ × Λ) × Y') 𝕜)
    (hZ : ∀ x, (leftMulR A x ⊗ₖ (1 : Matrix V V 𝕜)) * atUnit A Z =
      atUnit A Z * (leftMulR A x ⊗ₖ (1 : Matrix Y Y 𝕜)))
    (hX : ∀ x, (leftMulR A x ⊗ₖ (1 : Matrix V' V' 𝕜)) * atUnit A X =
      atUnit A X * (leftMulR A x ⊗ₖ (1 : Matrix Y' Y' 𝕜))) (x : Λ → 𝕜) :
    (leftMulR A x ⊗ₖ (1 : Matrix (V × V') (V × V') 𝕜)) * tensorConj A PY Z X =
      tensorConj A PY Z X * (leftMulR A x ⊗ₖ (1 : Matrix (Y × Y') (Y × Y') 𝕜)) := by
  obtain ⟨K, ⟨w, hw⟩, hK⟩ := hPY x
  have hKinv : (leftMulR A x ⊗ₖ (1 : Matrix Y Y 𝕜)) * PY.cinv = PY.cinv * K := by
    calc (leftMulR A x ⊗ₖ (1 : Matrix Y Y 𝕜)) * PY.cinv
          = PY.cinv * (PY.c * (leftMulR A x ⊗ₖ (1 : Matrix Y Y 𝕜))) * PY.cinv := by
            rw [← Matrix.mul_assoc, PY.cinv_c, Matrix.one_mul]
      _ = PY.cinv * K := by rw [hK, Matrix.mul_assoc, Matrix.mul_assoc, PY.c_cinv, Matrix.mul_one]
  have hcomm := onSecond_kronFirst_comm' (V' := Y') (W' := V') A (T := K) w hw (S := atUnit A X) hX
  rw [tensorConj_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, leftMul_kron_mul_onFirst,
    ← Matrix.mul_assoc, hZ, Matrix.mul_assoc (atUnit A Z), hKinv, ← Matrix.mul_assoc, ← onFirst_mul_kronFirst,
    Matrix.mul_assoc _ (kronFirst K V'), ← hcomm, Matrix.mul_assoc, Matrix.mul_assoc,
    kronFirst_mul_passFirst PY K (leftMulR A x) (by rw [← hK])]
  simp only [Matrix.mul_assoc]

end SymPlGH.Evaluation.Odd.Record
