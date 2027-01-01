module

public import SymPlGH.Paper.Section15StepsLiftsRulesPadding

/-!
# Section 15.11, Lemma 15.43 (8b): the padding of a passage conjugated by maps of the string

For maps `A : U₂ → U` and `B : U → U₂` and a map `Y : U₂ ⊗ L → L ⊗ U₂`, the padding of `(A ⊗ 1) Y (1 ⊗ B)` is the
padding of `Y` with `A` applied after the concatenation and `B` applied to the source:
`padGen C ψ φ ((A ⊗ 1) Y (1 ⊗ B)) = padGen (C (1 ⊗ A ⊗ 1)) ψ φ Y (1 ⊗ (1 ⊗ B ⊗ 1))`.

* `padGen_conj`: the statement above.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {Mt Ut Ut₂ Lt Ht Xo Tp : Type} [Fintype Mt] [DecidableEq Mt] [Fintype Ut] [DecidableEq Ut]
  [Fintype Ut₂] [DecidableEq Ut₂] [Fintype Lt] [DecidableEq Lt] [Fintype Ht] [DecidableEq Ht]
  [Fintype Xo] [DecidableEq Xo] [Fintype Tp] [DecidableEq Tp]

theorem padA3_conj (A : Matrix Ut Ut₂ ℂ) (B : Matrix Ut₂ Ut ℂ) (Y : Matrix (Ut₂ × Lt) (Lt × Ut₂) ℂ) :
    padA3 (Mt := Mt) (Ht := Ht) ((A ⊗ₖ (1 : Matrix Lt Lt ℂ)) * Y * ((1 : Matrix Lt Lt ℂ) ⊗ₖ B)) =
      ((1 : Matrix Mt Mt ℂ) ⊗ₖ (A ⊗ₖ (1 : Matrix (Lt × Ht) (Lt × Ht) ℂ))) * padA3 (Mt := Mt) (Ht := Ht) Y *
        (((1 : Matrix (Mt × Lt) (Mt × Lt) ℂ) ⊗ₖ B) ⊗ₖ (1 : Matrix Ht Ht ℂ)) := by
  ext ⟨m, ⟨u, ⟨l, h⟩⟩⟩ ⟨⟨⟨m', l'⟩, u'⟩, h'⟩
  simp only [padA2, padA3, padA4, Matrix.submatrix_apply, kroneckerMap_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply, Equiv.trans_apply,
    Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply, Equiv.refl_apply, Prod.map, Equiv.coe_refl, id, Prod.mk.injEq,
    ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum, Finset.sum_mul]
  try (split_ifs <;> ring)

theorem padA2_kron_hetero (ψ : Matrix (Ht × Xo) (Lt × Ht) ℂ) (A : Matrix Ut Ut₂ ℂ) :
    padA2 (Mt := Mt) (Ut := Ut) ψ * ((1 : Matrix Mt Mt ℂ) ⊗ₖ (A ⊗ₖ (1 : Matrix (Lt × Ht) (Lt × Ht) ℂ))) =
      ((((1 : Matrix Mt Mt ℂ) ⊗ₖ A) ⊗ₖ (1 : Matrix Ht Ht ℂ)) ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
        padA2 (Mt := Mt) (Ut := Ut₂) ψ := by
  ext ⟨⟨⟨m, u⟩, h⟩, x⟩ ⟨m', ⟨u', ⟨l', h'⟩⟩⟩
  simp only [padA2, padA3, padA4, Matrix.submatrix_apply, kroneckerMap_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply, Equiv.trans_apply,
    Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply, Equiv.refl_apply, Prod.map, Equiv.coe_refl, id, Prod.mk.injEq,
    ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum, Finset.sum_mul]
  try (split_ifs <;> ring)

theorem kron_padA4_hetero (φ : Matrix (Mt × Lt) (Xo × Mt) ℂ) (B : Matrix Ut₂ Ut ℂ) :
    (((1 : Matrix (Mt × Lt) (Mt × Lt) ℂ) ⊗ₖ B) ⊗ₖ (1 : Matrix Ht Ht ℂ)) * padA4 (Ut := Ut) (Ht := Ht) φ =
      padA4 (Ut := Ut₂) (Ht := Ht) φ *
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ (((1 : Matrix Mt Mt ℂ) ⊗ₖ B) ⊗ₖ (1 : Matrix Ht Ht ℂ))) := by
  ext ⟨⟨⟨m, l⟩, u⟩, h⟩ ⟨x, ⟨⟨m', u'⟩, h'⟩⟩
  simp only [padA2, padA3, padA4, Matrix.submatrix_apply, kroneckerMap_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply, Equiv.trans_apply,
    Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply, Equiv.refl_apply, Prod.map, Equiv.coe_refl, id, Prod.mk.injEq,
    ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum, Finset.sum_mul]
  try (split_ifs <;> ring)


/-- **The padding of a conjugated passage.** -/
theorem padGen_conj (C : Matrix Tp ((Mt × Ut) × Ht) ℂ) (ψ : Matrix (Ht × Xo) (Lt × Ht) ℂ)
    (φ : Matrix (Mt × Lt) (Xo × Mt) ℂ) (A : Matrix Ut Ut₂ ℂ) (B : Matrix Ut₂ Ut ℂ)
    (Y : Matrix (Ut₂ × Lt) (Lt × Ut₂) ℂ) :
    padGen C ψ φ ((A ⊗ₖ (1 : Matrix Lt Lt ℂ)) * Y * ((1 : Matrix Lt Lt ℂ) ⊗ₖ B)) =
      padGen (C * (((1 : Matrix Mt Mt ℂ) ⊗ₖ A) ⊗ₖ (1 : Matrix Ht Ht ℂ))) ψ φ Y *
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ (((1 : Matrix Mt Mt ℂ) ⊗ₖ B) ⊗ₖ (1 : Matrix Ht Ht ℂ))) := by
  unfold padGen
  rw [padA3_conj, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (padA2 ψ), padA2_kron_hetero,
    ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc _ _ (padA4 φ), kron_padA4_hetero]
  simp only [Matrix.mul_assoc]

end SymPlGH.Paper.Section15Steps
