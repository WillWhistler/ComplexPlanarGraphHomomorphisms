module

public import SymPlGH.Paper.Section15StepsLiftsUnique

/-!
# Section 15.11, Lemma 15.43 (8b): maps of the string pass into the padding of a passage of a lift

The padding `padGen Y = (C ⊗ 1)(1 ⊗ 1 ⊗ ψ)(1 ⊗ Y ⊗ 1)(φ ⊗ 1 ⊗ 1)` of a map `Y : U ⊗ L ← L ⊗ U` is natural
in the string `U`: a map `E` of `U` applied after `Y` is applied to the concatenation, and applied before
`Y` it is applied to the source. With the faithfulness of padding (the left inverse `unpadGen`), the rules
(L4) and (L5) of lifts follow from their padded forms.

* `padGen_mul_right`, `padGen_mul_left`: the two naturalities.
* `liftMap_eq_of_padGen`: two maps `L ⊗ U → U ⊗ L` carrying the left actions and fixed by the product over
  `𝒩` that have the same padding agree, at a place of the distinguished classes.
* `liftPassage_comm_of_padded`: **the padded form of (15.anchor) gives (15.anchor)**: if the passage of
  `X` through the padded strings carries the padding of `f`, then `R_{X,T'} (1 ⊗ f) = (f ⊗ 1) R_{X,T}`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.TwoSorted
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {Mt Ut Ut' Lt Ht Xo Tp : Type} [Fintype Mt] [DecidableEq Mt] [Fintype Ut] [DecidableEq Ut]
  [Fintype Ut'] [DecidableEq Ut'] [Fintype Lt] [DecidableEq Lt] [Fintype Ht] [DecidableEq Ht]
  [Fintype Xo] [DecidableEq Xo] [Fintype Tp] [DecidableEq Tp]

theorem padA3_mul_right (Y : Matrix (Ut × Lt) (Lt × Ut) ℂ) (E : Matrix Ut Ut ℂ) :
    padA3 (Mt := Mt) (Ht := Ht) (Y * ((1 : Matrix Lt Lt ℂ) ⊗ₖ E)) =
      padA3 (Mt := Mt) (Ht := Ht) Y * (((1 : Matrix (Mt × Lt) (Mt × Lt) ℂ) ⊗ₖ E) ⊗ₖ (1 : Matrix Ht Ht ℂ)) := by
  ext ⟨m, ⟨u, ⟨l, h⟩⟩⟩ ⟨⟨⟨m', l'⟩, u'⟩, h'⟩
  simp only [padA3, Matrix.submatrix_apply, kroneckerMap_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply, Equiv.trans_apply, Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply,
    Equiv.refl_apply, Prod.map, Equiv.coe_refl, id, Prod.mk.injEq, ite_and, mul_ite, ite_mul, mul_one, one_mul,
    mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.mul_sum, Finset.sum_mul]

theorem padA3_mul_left (Y : Matrix (Ut × Lt) (Lt × Ut) ℂ) (E : Matrix Ut Ut ℂ) :
    padA3 (Mt := Mt) (Ht := Ht) ((E ⊗ₖ (1 : Matrix Lt Lt ℂ)) * Y) =
      ((1 : Matrix Mt Mt ℂ) ⊗ₖ (E ⊗ₖ (1 : Matrix (Lt × Ht) (Lt × Ht) ℂ))) * padA3 (Mt := Mt) (Ht := Ht) Y := by
  ext ⟨m, ⟨u, ⟨l, h⟩⟩⟩ ⟨⟨⟨m', l'⟩, u'⟩, h'⟩
  simp only [padA3, Matrix.submatrix_apply, kroneckerMap_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply, Equiv.trans_apply, Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply,
    Equiv.refl_apply, Prod.map, Equiv.coe_refl, id, Prod.mk.injEq, ite_and, mul_ite, ite_mul, mul_one, one_mul,
    mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.mul_sum, Finset.sum_mul]

theorem kronE_padA4 (φ : Matrix (Mt × Lt) (Xo × Mt) ℂ) (E : Matrix Ut Ut ℂ) :
    (((1 : Matrix (Mt × Lt) (Mt × Lt) ℂ) ⊗ₖ E) ⊗ₖ (1 : Matrix Ht Ht ℂ)) * padA4 (Ut := Ut) (Ht := Ht) φ =
      padA4 (Ut := Ut) (Ht := Ht) φ *
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ (((1 : Matrix Mt Mt ℂ) ⊗ₖ E) ⊗ₖ (1 : Matrix Ht Ht ℂ))) := by
  ext ⟨⟨⟨m, l⟩, u⟩, h⟩ ⟨x, ⟨⟨m', u'⟩, h'⟩⟩
  simp only [padA4, Matrix.submatrix_apply, kroneckerMap_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply, Equiv.trans_apply, Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply,
    Equiv.refl_apply, Prod.map, Equiv.coe_refl, id, Prod.mk.injEq, ite_and, mul_ite, ite_mul, mul_one, one_mul,
    mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.mul_sum, Finset.sum_mul]
  try (split_ifs <;> ring)

theorem padA2_kronE (ψ : Matrix (Ht × Xo) (Lt × Ht) ℂ) (E : Matrix Ut Ut ℂ) :
    padA2 (Mt := Mt) (Ut := Ut) ψ * ((1 : Matrix Mt Mt ℂ) ⊗ₖ (E ⊗ₖ (1 : Matrix (Lt × Ht) (Lt × Ht) ℂ))) =
      ((((1 : Matrix Mt Mt ℂ) ⊗ₖ E) ⊗ₖ (1 : Matrix Ht Ht ℂ)) ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
        padA2 (Mt := Mt) (Ut := Ut) ψ := by
  ext ⟨⟨⟨m, u⟩, h⟩, x⟩ ⟨m', ⟨u', ⟨l', h'⟩⟩⟩
  simp only [padA2, Matrix.submatrix_apply, kroneckerMap_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply, Equiv.trans_apply, Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply,
    Equiv.refl_apply, Prod.map, Equiv.coe_refl, id, Prod.mk.injEq, ite_and, mul_ite, ite_mul, mul_one, one_mul,
    mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.mul_sum, Finset.sum_mul]
  try (split_ifs <;> ring)

/-- **A map of the string applied before `Y` passes to the source of the padding.** -/
theorem padGen_mul_right (C : Matrix Tp ((Mt × Ut') × Ht) ℂ) (ψ : Matrix (Ht × Xo) (Lt × Ht) ℂ)
    (φ : Matrix (Mt × Lt) (Xo × Mt) ℂ) (Y : Matrix (Ut' × Lt) (Lt × Ut') ℂ) (E : Matrix Ut' Ut' ℂ) :
    padGen C ψ φ (Y * ((1 : Matrix Lt Lt ℂ) ⊗ₖ E)) =
      padGen C ψ φ Y * ((1 : Matrix Xo Xo ℂ) ⊗ₖ (((1 : Matrix Mt Mt ℂ) ⊗ₖ E) ⊗ₖ (1 : Matrix Ht Ht ℂ))) := by
  unfold padGen
  rw [padA3_mul_right]
  simp only [Matrix.mul_assoc]
  rw [kronE_padA4]

/-- **A map of the string applied after `Y` passes to the concatenation.** -/
theorem padGen_mul_left (C : Matrix Tp ((Mt × Ut) × Ht) ℂ) (ψ : Matrix (Ht × Xo) (Lt × Ht) ℂ)
    (φ : Matrix (Mt × Lt) (Xo × Mt) ℂ) (Y : Matrix (Ut × Lt) (Lt × Ut) ℂ) (E : Matrix Ut Ut ℂ) :
    padGen C ψ φ ((E ⊗ₖ (1 : Matrix Lt Lt ℂ)) * Y) =
      padGen (C * (((1 : Matrix Mt Mt ℂ) ⊗ₖ E) ⊗ₖ (1 : Matrix Ht Ht ℂ))) ψ φ Y := by
  unfold padGen
  rw [padA3_mul_left]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ (padA2 ψ), padA2_kronE, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one]

/-- The concatenation followed by a map of the padded string. -/
theorem padGen_mul_conc {Tp' : Type} [Fintype Tp'] [DecidableEq Tp'] (A : Matrix Tp' Tp ℂ)
    (C : Matrix Tp ((Mt × Ut) × Ht) ℂ) (ψ : Matrix (Ht × Xo) (Lt × Ht) ℂ) (φ : Matrix (Mt × Lt) (Xo × Mt) ℂ)
    (Y : Matrix (Ut × Lt) (Lt × Ut) ℂ) :
    padGen (A * C) ψ φ Y = (A ⊗ₖ (1 : Matrix Xo Xo ℂ)) * padGen C ψ φ Y := by
  unfold padGen
  rw [← Matrix.one_mul (1 : Matrix Xo Xo ℂ), mul_kronecker_mul, Matrix.one_mul]
  simp only [Matrix.mul_assoc]


/-! ### Projections of the legs pass through the padding -/

theorem legH_padA2 (ψ : Matrix (Ht × Xo) (Lt × Ht) ℂ) (Ph : Matrix Ht Ht ℂ) :
    ((((1 : Matrix Mt Mt ℂ) ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ Ph) ⊗ₖ (1 : Matrix Xo Xo ℂ)) * padA2 (Mt := Mt) (Ut := Ut) ψ =
      padA2 (Mt := Mt) (Ut := Ut) ((Ph ⊗ₖ (1 : Matrix Xo Xo ℂ)) * ψ) := by
  ext ⟨⟨⟨m, u⟩, h⟩, x⟩ ⟨m', ⟨u', ⟨l', h'⟩⟩⟩
  simp only [padA2, padA3, padA4, Matrix.submatrix_apply, kroneckerMap_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply, Equiv.trans_apply,
    Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply, Equiv.refl_apply, Prod.map, Equiv.coe_refl, id, Prod.mk.injEq,
    ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum, Finset.sum_mul]
  try (split_ifs <;> ring)

theorem legM_padA2 (ψ : Matrix (Ht × Xo) (Lt × Ht) ℂ) (Pm : Matrix Mt Mt ℂ) :
    (((Pm ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ (1 : Matrix Ht Ht ℂ)) ⊗ₖ (1 : Matrix Xo Xo ℂ)) * padA2 (Mt := Mt) (Ut := Ut) ψ =
      padA2 (Mt := Mt) (Ut := Ut) ψ * (Pm ⊗ₖ (1 : Matrix (Ut × (Lt × Ht)) (Ut × (Lt × Ht)) ℂ)) := by
  ext ⟨⟨⟨m, u⟩, h⟩, x⟩ ⟨m', ⟨u', ⟨l', h'⟩⟩⟩
  simp only [padA2, padA3, padA4, Matrix.submatrix_apply, kroneckerMap_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply, Equiv.trans_apply,
    Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply, Equiv.refl_apply, Prod.map, Equiv.coe_refl, id, Prod.mk.injEq,
    ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum, Finset.sum_mul]
  try (split_ifs <;> ring)

theorem legM_padA3 (Y : Matrix (Ut × Lt) (Lt × Ut) ℂ) (Pm : Matrix Mt Mt ℂ) :
    (Pm ⊗ₖ (1 : Matrix (Ut × (Lt × Ht)) (Ut × (Lt × Ht)) ℂ)) * padA3 (Mt := Mt) (Ht := Ht) Y =
      padA3 (Mt := Mt) (Ht := Ht) Y * (((Pm ⊗ₖ (1 : Matrix Lt Lt ℂ)) ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ (1 : Matrix Ht Ht ℂ)) := by
  ext ⟨m, ⟨u, ⟨l, h⟩⟩⟩ ⟨⟨⟨m', l'⟩, u'⟩, h'⟩
  simp only [padA2, padA3, padA4, Matrix.submatrix_apply, kroneckerMap_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply, Equiv.trans_apply,
    Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply, Equiv.refl_apply, Prod.map, Equiv.coe_refl, id, Prod.mk.injEq,
    ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum, Finset.sum_mul]
  try (split_ifs <;> ring)

theorem legM_padA4 (φ : Matrix (Mt × Lt) (Xo × Mt) ℂ) (Pm : Matrix Mt Mt ℂ) :
    (((Pm ⊗ₖ (1 : Matrix Lt Lt ℂ)) ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ (1 : Matrix Ht Ht ℂ)) * padA4 (Ut := Ut) (Ht := Ht) φ =
      padA4 (Ut := Ut) (Ht := Ht) ((Pm ⊗ₖ (1 : Matrix Lt Lt ℂ)) * φ) := by
  ext ⟨⟨⟨m, l⟩, u⟩, h⟩ ⟨x, ⟨⟨m', u'⟩, h'⟩⟩
  simp only [padA2, padA3, padA4, Matrix.submatrix_apply, kroneckerMap_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply, Equiv.trans_apply,
    Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply, Equiv.refl_apply, Prod.map, Equiv.coe_refl, id, Prod.mk.injEq,
    ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum, Finset.sum_mul]
  try (split_ifs <;> ring)

theorem padA4_legM (φ : Matrix (Mt × Lt) (Xo × Mt) ℂ) (Pm : Matrix Mt Mt ℂ) :
    padA4 (Ut := Ut) (Ht := Ht) φ *
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ ((Pm ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ (1 : Matrix Ht Ht ℂ))) =
      padA4 (Ut := Ut) (Ht := Ht) (φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Pm)) := by
  ext ⟨⟨⟨m, l⟩, u⟩, h⟩ ⟨x, ⟨⟨m', u'⟩, h'⟩⟩
  simp only [padA2, padA3, padA4, Matrix.submatrix_apply, kroneckerMap_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply, Equiv.trans_apply,
    Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply, Equiv.refl_apply, Prod.map, Equiv.coe_refl, id, Prod.mk.injEq,
    ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum, Finset.sum_mul]
  try (split_ifs <;> ring)

theorem padA4_legH (φ : Matrix (Mt × Lt) (Xo × Mt) ℂ) (Ph : Matrix Ht Ht ℂ) :
    padA4 (Ut := Ut) (Ht := Ht) φ *
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ (((1 : Matrix Mt Mt ℂ) ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ Ph)) =
      (((1 : Matrix (Mt × Lt) (Mt × Lt) ℂ) ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ Ph) * padA4 (Ut := Ut) (Ht := Ht) φ := by
  ext ⟨⟨⟨m, l⟩, u⟩, h⟩ ⟨x, ⟨⟨m', u'⟩, h'⟩⟩
  simp only [padA2, padA3, padA4, Matrix.submatrix_apply, kroneckerMap_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply, Equiv.trans_apply,
    Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply, Equiv.refl_apply, Prod.map, Equiv.coe_refl, id, Prod.mk.injEq,
    ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum, Finset.sum_mul]
  try (split_ifs <;> ring)

theorem padA3_legH (Y : Matrix (Ut × Lt) (Lt × Ut) ℂ) (Ph : Matrix Ht Ht ℂ) :
    padA3 (Mt := Mt) (Ht := Ht) Y * (((1 : Matrix (Mt × Lt) (Mt × Lt) ℂ) ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ Ph) =
      ((1 : Matrix Mt Mt ℂ) ⊗ₖ ((1 : Matrix Ut Ut ℂ) ⊗ₖ ((1 : Matrix Lt Lt ℂ) ⊗ₖ Ph))) *
        padA3 (Mt := Mt) (Ht := Ht) Y := by
  ext ⟨m, ⟨u, ⟨l, h⟩⟩⟩ ⟨⟨⟨m', l'⟩, u'⟩, h'⟩
  simp only [padA2, padA3, padA4, Matrix.submatrix_apply, kroneckerMap_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply, Equiv.trans_apply,
    Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply, Equiv.refl_apply, Prod.map, Equiv.coe_refl, id, Prod.mk.injEq,
    ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum, Finset.sum_mul]
  try (split_ifs <;> ring)

theorem padA2_legH (ψ : Matrix (Ht × Xo) (Lt × Ht) ℂ) (Ph : Matrix Ht Ht ℂ) :
    padA2 (Mt := Mt) (Ut := Ut) ψ * ((1 : Matrix Mt Mt ℂ) ⊗ₖ ((1 : Matrix Ut Ut ℂ) ⊗ₖ ((1 : Matrix Lt Lt ℂ) ⊗ₖ Ph))) =
      padA2 (Mt := Mt) (Ut := Ut) (ψ * ((1 : Matrix Lt Lt ℂ) ⊗ₖ Ph)) := by
  ext ⟨⟨⟨m, u⟩, h⟩, x⟩ ⟨m', ⟨u', ⟨l', h'⟩⟩⟩
  simp only [padA2, padA3, padA4, Matrix.submatrix_apply, kroneckerMap_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply, Equiv.trans_apply,
    Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply, Equiv.refl_apply, Prod.map, Equiv.coe_refl, id, Prod.mk.injEq,
    ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum, Finset.sum_mul]
  try (split_ifs <;> ring)

/-- **The legs cut the concatenation**: if `φ` lands in the leg `Pm` and `ψ` in `Ph`, then the padding only sees
the concatenation on `Pm ⊗ U ⊗ Ph`. -/
theorem padGen_conc_legs (C : Matrix Tp ((Mt × Ut) × Ht) ℂ) (ψ : Matrix (Ht × Xo) (Lt × Ht) ℂ)
    (φ : Matrix (Mt × Lt) (Xo × Mt) ℂ) (Y : Matrix (Ut × Lt) (Lt × Ut) ℂ) (Pm : Matrix Mt Mt ℂ) (Ph : Matrix Ht Ht ℂ)
    (hφ : (Pm ⊗ₖ (1 : Matrix Lt Lt ℂ)) * φ = φ) (hψ : (Ph ⊗ₖ (1 : Matrix Xo Xo ℂ)) * ψ = ψ) :
    padGen (C * ((Pm ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ Ph)) ψ φ Y = padGen C ψ φ Y := by
  have split : ((Pm ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ Ph) =
      ((Pm ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ (1 : Matrix Ht Ht ℂ)) *
        (((1 : Matrix Mt Mt ℂ) ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ Ph) := by
    simp only [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have e2 : (((Pm ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ (1 : Matrix Ht Ht ℂ)) *
        (((1 : Matrix Mt Mt ℂ) ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ Ph)) ⊗ₖ (1 : Matrix Xo Xo ℂ) =
      (((Pm ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ (1 : Matrix Ht Ht ℂ)) ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
        ((((1 : Matrix Mt Mt ℂ) ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ Ph) ⊗ₖ (1 : Matrix Xo Xo ℂ)) := by
    simp only [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have key : (((Pm ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ Ph) ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
      (padA2 (Mt := Mt) (Ut := Ut) ψ * (padA3 (Mt := Mt) (Ht := Ht) Y * padA4 (Ut := Ut) (Ht := Ht) φ)) =
      padA2 (Mt := Mt) (Ut := Ut) ψ * (padA3 (Mt := Mt) (Ht := Ht) Y * padA4 (Ut := Ut) (Ht := Ht) φ) := by
    rw [split, e2, Matrix.mul_assoc, ← Matrix.mul_assoc _ (padA2 ψ), legH_padA2, hψ,
      ← Matrix.mul_assoc _ (padA2 ψ), legM_padA2, Matrix.mul_assoc, ← Matrix.mul_assoc _ (padA3 Y), legM_padA3,
      Matrix.mul_assoc, legM_padA4, hφ]
  have e : (C * ((Pm ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ Ph)) ⊗ₖ (1 : Matrix Xo Xo ℂ) =
      (C ⊗ₖ (1 : Matrix Xo Xo ℂ)) * (((Pm ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ Ph) ⊗ₖ (1 : Matrix Xo Xo ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  unfold padGen
  rw [e]
  simp only [Matrix.mul_assoc]
  rw [key]

/-- **The source of the padding is cut by the legs**: if `φ` and `ψ` are fixed by the legs on their sources. -/
theorem padGen_src_legs (C : Matrix Tp ((Mt × Ut) × Ht) ℂ) (ψ : Matrix (Ht × Xo) (Lt × Ht) ℂ)
    (φ : Matrix (Mt × Lt) (Xo × Mt) ℂ) (Y : Matrix (Ut × Lt) (Lt × Ut) ℂ) (Pm : Matrix Mt Mt ℂ) (Ph : Matrix Ht Ht ℂ)
    (hφ : φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Pm) = φ) (hψ : ψ * ((1 : Matrix Lt Lt ℂ) ⊗ₖ Ph) = ψ) :
    padGen C ψ φ Y * ((1 : Matrix Xo Xo ℂ) ⊗ₖ ((Pm ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ Ph)) = padGen C ψ φ Y := by
  have split : (1 : Matrix Xo Xo ℂ) ⊗ₖ ((Pm ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ Ph) =
      ((1 : Matrix Xo Xo ℂ) ⊗ₖ (((1 : Matrix Mt Mt ℂ) ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ Ph)) *
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ ((Pm ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ (1 : Matrix Ht Ht ℂ))) := by
    simp only [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [split]
  unfold padGen
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (padA4 φ), padA4_legH, Matrix.mul_assoc, padA4_legM, hφ,
    ← Matrix.mul_assoc (padA3 Y), padA3_legH]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (padA2 ψ), padA2_legH, hψ]

theorem oneKron_mul_oneKron_pad {Z Z1 Z2 Z3 : Type} [Fintype Z] [DecidableEq Z] [Fintype Z2]
    (A : Matrix Z1 Z2 ℂ) (B : Matrix Z2 Z3 ℂ) :
    ((1 : Matrix Z Z ℂ) ⊗ₖ A) * ((1 : Matrix Z Z ℂ) ⊗ₖ B) = (1 : Matrix Z Z ℂ) ⊗ₖ (A * B) := by
  rw [← mul_kronecker_mul, Matrix.one_mul]

end Generic

section Lift

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  {K : KindCharts R F q} {n : ℕ} {sort : Fin (n + 2) → Bool}
  {pc : F.Tup sort → ℂ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((F.Tup sort × strType q (padded T)) × Xo) (Xo × (F.Tup sort × strType q (padded T))) ℂ}

/-- **Padding is faithful on the maps of a lift**: two maps `L ⊗ U → U ⊗ L` that carry the left action of
the lift to that of `𝒩 ⊗ T`, are fixed by the product over `𝒩` and have the same padding agree, at a place
whose legs have the traces `m`, `m'` against the actions of the basis, `m m' ≠ 0`. -/
theorem liftMap_eq_of_padGen (Λ : LiftAt K sort pc Xo cX) (m m' : ℂ) (hmm : m * m' ≠ 0)
    (hM : ∀ e, (legMs sort pc * adjRight F sort (K.strCarrier [true]) (Pi.single e 1)).trace = m)
    (hH : ∀ e, (adjLeft (Y := strType q [false]) F sort (Pi.single e 1) * legHs K sort pc).trace = m')
    (T : List Bool) {Y Y' : Matrix ((F.Tup sort × strType q T) × Λ.L) (Λ.L × (F.Tup sort × strType q T)) ℂ}
    (hYl : ∀ η, Y * (Λ.bim.l η ⊗ₖ (1 : Matrix (F.Tup sort × strType q T) _ ℂ)) =
      (adjLeft F sort η ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) * Y)
    (hY'l : ∀ η, Y' * (Λ.bim.l η ⊗ₖ (1 : Matrix (F.Tup sort × strType q T) _ ℂ)) =
      (adjLeft F sort η ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) * Y')
    (hYt : balanceWith sort (adjRight F sort (K.strCarrier T)) Λ.bim.l * Y = Y)
    (hY't : balanceWith sort (adjRight F sort (K.strCarrier T)) Λ.bim.l * Y' = Y')
    (hpad : padGen (padConc K sort T) Λ.ψ Λ.φ Y = padGen (padConc K sort T) Λ.ψ Λ.φ Y') : Y = Y' := by
  have hpad0 : padGen (padConc K sort T) Λ.ψ Λ.φ (Y - Y') = 0 := by
    rw [padGen_sub, hpad, sub_self]
  have key := unpadGen_padGen sort (padConc K sort T) Λ.ψ Λ.φ (Y - Y') (legMs sort pc)
    (adjRight F sort (K.strCarrier [true])) (adjLeft (Y := strType q T) F sort)
    (adjRight F sort (K.strCarrier T)) Λ.bim.l (adjLeft (Y := strType q [false]) F sort)
    (isRightActionOf_adjRight _) (isLeftActionOf_adjLeft (sort := sort))
    (fun η => adjLeft_adjRight_comm F sort _ pc η) (padConc_gram K sort T) (lift_psi_balance Λ T)
    Λ.φ_range
    (fun η => by simp only [Matrix.sub_mul, Matrix.mul_sub, hYl η, hY'l η])
    (by rw [Matrix.mul_sub, hYt, hY't])
    m m' (ptrL_balance sort _ _ (isLeftActionOf_adjLeft (sort := sort)) m hM)
    (by rw [Λ.ψ_source]; exact ptrR_balance sort _ _ Λ.bim.isRightActionOf m' hH)
  rw [hpad0] at key
  have h0 : unpadGen (padConc K sort T) Λ.ψ Λ.φ 0 = 0 := by
    ext i j
    simp [unpadGen]
  rw [h0] at key
  have hz : Y - Y' = 0 := by
    have := congrArg (fun A => (m * m')⁻¹ • A) key
    simp only [smul_zero, smul_smul, inv_mul_cancel₀ hmm, one_smul] at this
    exact this.symm
  exact sub_eq_zero.mp hz

/-- The map `φ` of a lift lands in the leg `M` and is fixed by it on its source; `ψ` lands in the leg `H` and is
fixed by it on its source. -/
theorem lift_legs (Λ : LiftAt K sort pc Xo cX) (hMi : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc)
    (hHi : legHs K sort pc * legHs K sort pc = legHs K sort pc) :
    (legMs (q := q) sort pc ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) * Λ.φ = Λ.φ ∧
      Λ.φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ legMs (q := q) sort pc) = Λ.φ ∧
      (legHs K sort pc ⊗ₖ (1 : Matrix Xo Xo ℂ)) * Λ.ψ = Λ.ψ ∧
      Λ.ψ * ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ legHs K sort pc) = Λ.ψ := by
  have hφφ : Λ.φ * Λ.φᴴ * Λ.φ = Λ.φ := by
    refine fixed_of_partialIsometry Λ.φ ?_
    rw [Λ.φ_source, ← mul_kronecker_mul, Matrix.one_mul, hMi]
  have hψψ : Λ.ψ * Λ.ψᴴ * Λ.ψ = Λ.ψ := by
    have h := fixed_of_partialIsometry Λ.ψᴴ (by
      rw [conjTranspose_conjTranspose, Λ.ψ_range, ← mul_kronecker_mul, Matrix.one_mul, hHi])
    have e := congrArg conjTranspose h
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] using e
  refine ⟨?_, ?_, ?_, ?_⟩
  · conv_lhs => rw [← hφφ]
    rw [show (legMs (q := q) sort pc ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) * (Λ.φ * Λ.φᴴ * Λ.φ) =
        ((legMs (q := q) sort pc ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) * (Λ.φ * Λ.φᴴ)) * Λ.φ by simp only [Matrix.mul_assoc],
      Λ.φ_range, ← Matrix.mul_assoc, ← mul_kronecker_mul, hMi, Matrix.one_mul, ← Λ.φ_range, hφφ]
  · conv_rhs => rw [← hφφ]
    rw [Matrix.mul_assoc, Λ.φ_source]
  · conv_lhs => rw [← hψψ]
    rw [show (legHs K sort pc ⊗ₖ (1 : Matrix Xo Xo ℂ)) * (Λ.ψ * Λ.ψᴴ * Λ.ψ) =
        ((legHs K sort pc ⊗ₖ (1 : Matrix Xo Xo ℂ)) * (Λ.ψ * Λ.ψᴴ)) * Λ.ψ by simp only [Matrix.mul_assoc],
      Λ.ψ_range, ← mul_kronecker_mul, hHi, Matrix.one_mul, ← Λ.ψ_range, hψψ]
  · conv_lhs => rw [← hψψ]
    rw [show Λ.ψ * Λ.ψᴴ * Λ.ψ * ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ legHs K sort pc) =
        Λ.ψ * (Λ.ψᴴ * Λ.ψ * ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ legHs K sort pc)) by simp only [Matrix.mul_assoc],
      Λ.ψ_source, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, hHi, ← Λ.ψ_source, ← Matrix.mul_assoc, hψψ]

/-- **The padded form of the projection rule gives the projection rule** (L4, (15.relrule)): if `E` is an
idempotent of `𝒩 ⊗ T` commuting with the two actions, `E⁺` a map of `T⁺` with `C (M ⊗ E ⊗ H) = E⁺ C (M ⊗ 1 ⊗ H)`
for the concatenation `C` and the legs `M`, `H`, and the passage of `X` through `T⁺` commutes with `E⁺`, then
`R_{X,T}` commutes with `E`. -/
theorem liftPassage_relRule_of_padded (Λ : LiftAt K sort pc Xo cX) (m m' : ℂ) (hmm : m * m' ≠ 0)
    (hM : ∀ e, (legMs (q := q) sort pc * adjRight F sort (K.strCarrier [true]) (Pi.single e 1)).trace = m)
    (hH : ∀ e, (adjLeft (Y := strType q [false]) F sort (Pi.single e 1) * legHs K sort pc).trace = m')
    (hMi : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc)
    (hHi : legHs K sort pc * legHs K sort pc = legHs K sort pc)
    (T : List Bool) {Rm : Matrix ((F.Tup sort × strType q T) × Λ.L) (Λ.L × (F.Tup sort × strType q T)) ℂ}
    (hR : IsLiftPassage Λ T Rm) (E : Matrix (F.Tup sort × strType q T) (F.Tup sort × strType q T) ℂ)
    (hEl : ∀ η, E * adjLeft F sort η = adjLeft F sort η * E)
    (hEr : ∀ η, E * adjRight F sort (K.strCarrier T) η = adjRight F sort (K.strCarrier T) η * E)
    (Ep : Matrix (F.Tup sort × strType q (padded T)) (F.Tup sort × strType q (padded T)) ℂ)
    (hC : padConc K sort T * ((legMs (q := q) sort pc ⊗ₖ E) ⊗ₖ legHs K sort pc) =
      Ep * padConc K sort T * ((legMs (q := q) sort pc ⊗ₖ (1 : Matrix (F.Tup sort × strType q T) (F.Tup sort × strType q T) ℂ)) ⊗ₖ legHs K sort pc))
    (hrule : cX T * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Ep) = (Ep ⊗ₖ (1 : Matrix Xo Xo ℂ)) * cX T) :
    Rm * ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ E) = (E ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) * Rm := by
  obtain ⟨hφL, hφR, hψL, hψR⟩ := lift_legs Λ hMi hHi
  set Pl := (legMs (q := q) sort pc ⊗ₖ (1 : Matrix (F.Tup sort × strType q T) (F.Tup sort × strType q T) ℂ)) ⊗ₖ legHs K sort pc with hPl
  set W := ((1 : Matrix (F.Tup sort × strType q [true]) (F.Tup sort × strType q [true]) ℂ) ⊗ₖ E) ⊗ₖ
    (1 : Matrix (F.Tup sort × strType q [false]) (F.Tup sort × strType q [false]) ℂ) with hW
  have hPW : Pl * W = (legMs (q := q) sort pc ⊗ₖ E) ⊗ₖ legHs K sort pc := by
    simp only [hPl, hW, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hWP : W * Pl = (legMs (q := q) sort pc ⊗ₖ E) ⊗ₖ legHs K sort pc := by
    simp only [hPl, hW, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hsrc := padGen_src_legs (padConc K sort T) Λ.ψ Λ.φ Rm (legMs (q := q) sort pc) (legHs K sort pc) hφR hψR
  have hpad := isLiftPassage_padGen Λ hR
  refine liftMap_eq_of_padGen Λ m m' hmm hM hH T (fun η => ?_) (fun η => ?_) ?_ ?_ ?_
  · have hk : ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ E) * (Λ.bim.l η ⊗ₖ (1 : Matrix (F.Tup sort × strType q T) _ ℂ)) =
        (Λ.bim.l η ⊗ₖ (1 : Matrix (F.Tup sort × strType q T) _ ℂ)) * ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ E) := by
      simp only [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.mul_assoc, hk, ← Matrix.mul_assoc, hR.2.2.1 η]
    exact Matrix.mul_assoc _ _ _
  · rw [Matrix.mul_assoc, hR.2.2.1 η]
    refine (Matrix.mul_assoc _ _ _).symm.trans ?_
    rw [← mul_kronecker_mul, hEl, mul_kronecker_mul]
    exact Matrix.mul_assoc _ _ _
  · rw [← Matrix.mul_assoc, isLiftPassage_target Λ hR]
  · have hb := balanceWith_commute_left (sort := sort) (lX' := Λ.bim.l) hEr
    have ht := isLiftPassage_target Λ hR
    calc balanceWith sort (adjRight F sort (K.strCarrier T)) Λ.bim.l * ((E ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) * Rm)
        = (E ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) * (balanceWith sort (adjRight F sort (K.strCarrier T)) Λ.bim.l * Rm) := by
          rw [← Matrix.mul_assoc, ← hb, Matrix.mul_assoc]
      _ = (E ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) * Rm := by rw [ht]
  · calc padGen (padConc K sort T) Λ.ψ Λ.φ (Rm * ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ E))
        = padGen (padConc K sort T) Λ.ψ Λ.φ Rm * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Pl) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ W) := by
          rw [padGen_mul_right, hsrc]
      _ = cX T * ((1 : Matrix Xo Xo ℂ) ⊗ₖ (padConc K sort T * ((legMs (q := q) sort pc ⊗ₖ E) ⊗ₖ legHs K sort pc))) := by
          rw [Matrix.mul_assoc, oneKron_mul_oneKron_pad, hPW, hpad, Matrix.mul_assoc, oneKron_mul_oneKron_pad]
      _ = (Ep ⊗ₖ (1 : Matrix Xo Xo ℂ)) * (padGen (padConc K sort T) Λ.ψ Λ.φ Rm * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Pl)) := by
          rw [hC, ← oneKron_mul_oneKron_pad, ← oneKron_mul_oneKron_pad]
          simp only [← Matrix.mul_assoc]
          rw [hrule, hpad, ← Matrix.mul_assoc]
      _ = padGen (padConc K sort T) Λ.ψ Λ.φ ((E ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) * Rm) := by
          rw [hsrc, padGen_mul_left]
          conv_rhs => rw [← padGen_conc_legs _ Λ.ψ Λ.φ Rm (legMs (q := q) sort pc) (legHs K sort pc) hφL hψL,
            Matrix.mul_assoc, hWP, hC, Matrix.mul_assoc, padGen_mul_conc,
            padGen_conc_legs _ Λ.ψ Λ.φ Rm (legMs (q := q) sort pc) (legHs K sort pc) hφL hψL]

/-- **The concatenation of the padding is a coisometry**, `C C^* = 1`. -/
theorem padConc_coisometry (T : List Bool) : padConc K sort T * (padConc K sort T)ᴴ = 1 := by
  unfold padConc
  rw [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, Matrix.mul_assoc,
    ← Matrix.mul_assoc (strConcatTo K sort [true] T (true :: T) rfl ⊗ₖ _), ← mul_kronecker_mul,
    strConcatTo_coisometry, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_mul, strConcatTo_coisometry]

/-- **The padding `E⁺ = C (M ⊗ E ⊗ H) C^*`** of a map `E` of `𝒩 ⊗ T`. -/
def padIdem (T : List Bool) (E : Matrix (F.Tup sort × strType q T) (F.Tup sort × strType q T) ℂ) :
    Matrix (F.Tup sort × strType q (padded T)) (F.Tup sort × strType q (padded T)) ℂ :=
  padConc K sort T * ((legMs (q := q) sort pc ⊗ₖ E) ⊗ₖ legHs K sort pc) * (padConc K sort T)ᴴ

/-- **`C (M ⊗ E ⊗ H) = E⁺ C (M ⊗ 1 ⊗ H)`** for a map `E` that commutes with the two actions, at a central
place whose legs are idempotent. -/
theorem padConc_padIdem (T : List Bool) (E : Matrix (F.Tup sort × strType q T) (F.Tup sort × strType q T) ℂ)
    (hEl : ∀ η, E * adjLeft F sort η = adjLeft F sort η * E)
    (hEr : ∀ η, E * adjRight F sort (K.strCarrier T) η = adjRight F sort (K.strCarrier T) η * E)
    (hMi : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc)
    (hHi : legHs K sort pc * legHs K sort pc = legHs K sort pc) :
    padConc K sort T * ((legMs (q := q) sort pc ⊗ₖ E) ⊗ₖ legHs K sort pc) =
      padIdem (K := K) (pc := pc) T E * padConc K sort T *
        ((legMs (q := q) sort pc ⊗ₖ (1 : Matrix (F.Tup sort × strType q T) (F.Tup sort × strType q T) ℂ)) ⊗ₖ
          legHs K sort pc) := by
  set W := (legMs (q := q) sort pc ⊗ₖ E) ⊗ₖ legHs K sort pc with hW
  set b1 := balanceWith sort (adjRight F sort (K.strCarrier [true])) (adjLeft (Y := strType q T) F sort)
  set b2 := balanceWith sort (adjRight F sort (K.strCarrier T)) (adjLeft (Y := strType q [false]) F sort)
  -- `W` commutes with the two balancing projections
  have h1 : W * (b1 ⊗ₖ (1 : Matrix (F.Tup sort × strType q [false]) _ ℂ)) =
      (b1 ⊗ₖ (1 : Matrix (F.Tup sort × strType q [false]) _ ℂ)) * W := by
    have hl := balanceWith_commute_left (sort := sort) (rX := adjRight F sort (K.strCarrier [true]))
      (lX' := adjLeft (Y := strType q T) F sort)
      (A := legMs (q := q) sort pc) (fun η => adjLeft_adjRight_comm F sort (K.strCarrier [true]) pc η)
    have hr := balanceWith_commute_right (sort := sort) (rX := adjRight F sort (K.strCarrier [true]))
      (A := E) hEl
    have hk : legMs (q := q) sort pc ⊗ₖ E =
        (legMs (q := q) sort pc ⊗ₖ (1 : Matrix (F.Tup sort × strType q T) _ ℂ)) *
          ((1 : Matrix (F.Tup sort × strType q [true]) _ ℂ) ⊗ₖ E) := by
      rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    have hc : (legMs (q := q) sort pc ⊗ₖ E) * b1 = b1 * (legMs (q := q) sort pc ⊗ₖ E) := by
      rw [hk, Matrix.mul_assoc, hr, ← Matrix.mul_assoc, hl, Matrix.mul_assoc]
    rw [hW, ← mul_kronecker_mul, ← mul_kronecker_mul, hc, Matrix.mul_one, Matrix.one_mul]
  have hWeq : W = (legMs (q := q) sort pc ⊗ₖ (E ⊗ₖ legHs K sort pc)).submatrix (Equiv.prodAssoc _ _ _)
      (Equiv.prodAssoc _ _ _) := by
    ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
    simp [hW, kroneckerMap_apply, mul_assoc]
  have h2 : W * (((1 : Matrix (F.Tup sort × strType q [true]) _ ℂ) ⊗ₖ b2).submatrix (Equiv.prodAssoc _ _ _)
      (Equiv.prodAssoc _ _ _)) = (((1 : Matrix (F.Tup sort × strType q [true]) _ ℂ) ⊗ₖ b2).submatrix
        (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)) * W := by
    have hl := balanceWith_commute_left (sort := sort) (lX' := adjLeft (Y := strType q [false]) F sort)
      (A := E) hEr
    have hr := balanceWith_commute_right (sort := sort) (rX := adjRight F sort (K.strCarrier T))
      (A := legHs K sort pc) (fun η => (adjLeft_adjRight_comm F sort _ η pc).symm)
    have hk : E ⊗ₖ legHs K sort pc = (E ⊗ₖ (1 : Matrix (F.Tup sort × strType q [false]) _ ℂ)) *
        ((1 : Matrix (F.Tup sort × strType q T) _ ℂ) ⊗ₖ legHs K sort pc) := by
      rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    have hc : (E ⊗ₖ legHs K sort pc) * b2 = b2 * (E ⊗ₖ legHs K sort pc) := by
      rw [hk, Matrix.mul_assoc, hr, ← Matrix.mul_assoc, hl, Matrix.mul_assoc]
    rw [hWeq, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← mul_kronecker_mul, ← mul_kronecker_mul,
      hc, Matrix.mul_one, Matrix.one_mul]
  have hB : W * ((padConc K sort T)ᴴ * padConc K sort T) = ((padConc K sort T)ᴴ * padConc K sort T) * W := by
    rw [padConc_gram, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, h2, Matrix.mul_assoc]
  have hWP : W * ((legMs (q := q) sort pc ⊗ₖ (1 : Matrix (F.Tup sort × strType q T) _ ℂ)) ⊗ₖ legHs K sort pc) = W := by
    rw [hW, ← mul_kronecker_mul, ← mul_kronecker_mul, hMi, hHi, Matrix.mul_one]
  have hCC : padConc K sort T * ((padConc K sort T)ᴴ * padConc K sort T) = padConc K sort T := by
    rw [← Matrix.mul_assoc, padConc_coisometry, Matrix.one_mul]
  rw [padIdem, ← hW]
  symm
  calc padConc K sort T * W * (padConc K sort T)ᴴ * padConc K sort T *
        ((legMs (q := q) sort pc ⊗ₖ (1 : Matrix (F.Tup sort × strType q T) _ ℂ)) ⊗ₖ legHs K sort pc)
      = padConc K sort T * (W * ((padConc K sort T)ᴴ * padConc K sort T)) *
        ((legMs (q := q) sort pc ⊗ₖ (1 : Matrix (F.Tup sort × strType q T) _ ℂ)) ⊗ₖ legHs K sort pc) := by
        simp only [Matrix.mul_assoc]
    _ = padConc K sort T * W *
        ((legMs (q := q) sort pc ⊗ₖ (1 : Matrix (F.Tup sort × strType q T) _ ℂ)) ⊗ₖ legHs K sort pc) := by
        rw [hB, ← Matrix.mul_assoc (padConc K sort T), hCC]
    _ = padConc K sort T * W := by rw [Matrix.mul_assoc, hWP]

/-- **(L4) from the padded projection rule at `E⁺ = C (M ⊗ E ⊗ H) C^*`**. -/
theorem liftPassage_relRule_of_padIdem (Λ : LiftAt K sort pc Xo cX) (m m' : ℂ) (hmm : m * m' ≠ 0)
    (hM : ∀ e, (legMs sort pc * adjRight F sort (K.strCarrier [true]) (Pi.single e 1)).trace = m)
    (hH : ∀ e, (adjLeft (Y := strType q [false]) F sort (Pi.single e 1) * legHs K sort pc).trace = m')
    (hMi : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc)
    (hHi : legHs K sort pc * legHs K sort pc = legHs K sort pc)
    (T : List Bool) {Rm : Matrix ((F.Tup sort × strType q T) × Λ.L) (Λ.L × (F.Tup sort × strType q T)) ℂ}
    (hR : IsLiftPassage Λ T Rm) (E : Matrix (F.Tup sort × strType q T) (F.Tup sort × strType q T) ℂ)
    (hEl : ∀ η, E * adjLeft F sort η = adjLeft F sort η * E)
    (hEr : ∀ η, E * adjRight F sort (K.strCarrier T) η = adjRight F sort (K.strCarrier T) η * E)
    (hrule : cX T * ((1 : Matrix Xo Xo ℂ) ⊗ₖ padIdem (K := K) (pc := pc) T E) =
      (padIdem (K := K) (pc := pc) T E ⊗ₖ (1 : Matrix Xo Xo ℂ)) * cX T) :
    Rm * ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ E) = (E ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) * Rm :=
  liftPassage_relRule_of_padded Λ m m' hmm hM hH hMi hHi T hR E hEl hEr _
    (padConc_padIdem T E hEl hEr hMi hHi) hrule

end Lift

end SymPlGH.Paper.Section15Steps
