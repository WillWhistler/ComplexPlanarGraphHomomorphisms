module

public import SymPlGH.Evaluation.Odd.Fine.LiftProjections

@[expose] public section

attribute [local simp] Function.swap

/-!
# The Gram identity of the total-zero projection of `D D` (Section 44)

Section 44 (the Gram identity of the pair criterion: `s (1 ⊗ m)(Π ⊗ 1)(1 ⊗ m^*) = 1` on `P ⊗ P`, `Π` the total-zero
projection read on `P ⊗ P`) and Lemma 15.16.

`FineCodeData.totalZeroPair_gram`: with the COPY product `m` of a fine strand,
`s (1 ⊗ m)(P_DD ⊗ 1)(1 ⊗ m^*) = 1` on `D ⊗ D`, `s` the number of atoms of the maximal code: the
sandwich keeps the diagonal of the second atom, which is `1/s` for every atom (`flatAtoms`), and the
transposed first atoms sum to the identity.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
open scoped Classical Matrix Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL)

/-- **The Gram identity of the pair criterion for `P_DD`** on the fine strand: `s (1 ⊗ m)(P_DD ⊗ 1)(1 ⊗ m^*) = 1`. -/
theorem totalZeroPair_gram (i : Bool) :
    ((d.s i : ℂ)) • (((1 : Matrix (FineProbeLabel S T i) (FineProbeLabel S T i) ℂ) ⊗ₖ
        (coordinateCopy (C := FineProbeLabel S T i))ᴴ) *
      (d.totalZeroPair i ⊗ₖ (1 : Matrix (FineProbeLabel S T i) (FineProbeLabel S T i) ℂ)).submatrix
        (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm *
      ((1 : Matrix (FineProbeLabel S T i) (FineProbeLabel S T i) ℂ) ⊗ₖ
        coordinateCopy (C := FineProbeLabel S T i))) = 1 := by
  obtain ⟨-, pos, -, -, diag, -⟩ := d.flatAtoms i
  have hs : ((d.s i : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr pos.ne'
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, coordinateCopy, Matrix.submatrix_apply,
    Equiv.prodAssoc_symm_apply, Matrix.one_apply, totalZeroPair_apply]
  simp only [Prod.mk.injEq, apply_ite star, star_one, star_zero, ite_and, mul_ite, ite_mul, mul_one, one_mul,
    mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_const_zero]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  by_cases hb : b' = b
  · subst hb
    simp only [↓reduceIte, diag]
    have hsum := congrFun (congrFun (d.D i).codeAtom_sum a') a
    rw [Matrix.sum_apply] at hsum
    rw [← Finset.sum_mul, hsum, Matrix.one_apply, ← mul_assoc, mul_comm (↑(d.s i) : ℂ), mul_assoc,
      mul_inv_cancel₀ hs, mul_one]
    by_cases ha : a' = a
    · simp [ha]
    · simp [ha, Ne.symm ha]
  · simp [hb, Ne.symm hb]

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
