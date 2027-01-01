module

public import SymPlGH.Paper.Section15StepsLiftsUnpad

/-!
# Section 15.11, Lemma 15.43 (8b): the factors of a padding against maps of adjacent wires, on the source

For the three factors `padA2 ψ = 1 ⊗ 1 ⊗ ψ`, `padA3 Y = 1 ⊗ Y ⊗ 1`, `padA4 φ = φ ⊗ 1 ⊗ 1` of a padding, maps of
two adjacent wires are carried from the target of a factor to its source, and the Gram matrices of the factors are
maps of adjacent wires.

* `srcUH`, `srcLU`: maps of `U H` and of `L U` on the source `M L U H` of `padA3`.
* `inMU`, `inUH`, `inXM`: maps of `M U`, `U H` and `X M` on the source `X M U H` of `padA4`.
* `onLH_kron_padA3`, `padA3_adjoint_mul`, `srcLU_kron_padA4`, `srcUH_padA4`, `padA4_adjoint_mul'`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {Mt Ut Lt Ht Xo : Type} [Fintype Mt] [DecidableEq Mt] [Fintype Ut] [DecidableEq Ut]
  [Fintype Lt] [DecidableEq Lt] [Fintype Ht] [DecidableEq Ht] [Fintype Xo] [DecidableEq Xo]

/-- A map of `U H` beside `M L`, on the source `M L U H` of `padA3`. -/
def srcUH (B : Matrix (Ut × Ht) (Ut × Ht) ℂ) : Matrix (((Mt × Lt) × Ut) × Ht) (((Mt × Lt) × Ut) × Ht) ℂ :=
  Matrix.of fun x y => (if x.1.1 = y.1.1 then 1 else 0) * B (x.1.2, x.2) (y.1.2, y.2)

/-- A map of `L U` beside `M` and `H`, on the source `M L U H` of `padA3`. -/
def srcLU (B : Matrix (Lt × Ut) (Lt × Ut) ℂ) : Matrix (((Mt × Lt) × Ut) × Ht) (((Mt × Lt) × Ut) × Ht) ℂ :=
  Matrix.of fun x y => (if x.1.1.1 = y.1.1.1 then 1 else 0) * B (x.1.1.2, x.1.2) (y.1.1.2, y.1.2) *
    (if x.2 = y.2 then 1 else 0)

/-- A map of `M U` beside `X` and `H`, on the source `X M U H` of `padA4`. -/
def inMU (B : Matrix (Mt × Ut) (Mt × Ut) ℂ) : Matrix (Xo × ((Mt × Ut) × Ht)) (Xo × ((Mt × Ut) × Ht)) ℂ :=
  Matrix.of fun x y => (if x.1 = y.1 then 1 else 0) * B x.2.1 y.2.1 * (if x.2.2 = y.2.2 then 1 else 0)

/-- A map of `U H` beside `X` and `M`, on the source `X M U H` of `padA4`. -/
def inUH (B : Matrix (Ut × Ht) (Ut × Ht) ℂ) : Matrix (Xo × ((Mt × Ut) × Ht)) (Xo × ((Mt × Ut) × Ht)) ℂ :=
  Matrix.of fun x y => (if x.1 = y.1 ∧ x.2.1.1 = y.2.1.1 then 1 else 0) * B (x.2.1.2, x.2.2) (y.2.1.2, y.2.2)

/-- A map of `X M` beside `U` and `H`, on the source `X M U H` of `padA4`. -/
def inXM (B : Matrix (Xo × Mt) (Xo × Mt) ℂ) : Matrix (Xo × ((Mt × Ut) × Ht)) (Xo × ((Mt × Ut) × Ht)) ℂ :=
  Matrix.of fun x y => B (x.1, x.2.1.1) (y.1, y.2.1.1) * (if x.2.1.2 = y.2.1.2 ∧ x.2.2 = y.2.2 then 1 else 0)

/-- A map `A ⊗ B` of `L H` passes `1 ⊗ Y ⊗ 1` as `A' ⊗ B` of `U H` when `(1 ⊗ A) Y = Y (1 ⊗ A')`. -/
theorem onLH_kron_padA3 (Y : Matrix (Ut × Lt) (Lt × Ut) ℂ) (A : Matrix Lt Lt ℂ) (A' : Matrix Ut Ut ℂ)
    (B : Matrix Ht Ht ℂ) (hY : ((1 : Matrix Ut Ut ℂ) ⊗ₖ A) * Y = Y * ((1 : Matrix Lt Lt ℂ) ⊗ₖ A')) :
    onLH (Mt := Mt) (Ut := Ut) (A ⊗ₖ B) * padA3 Y = padA3 Y * srcUH (Mt := Mt) (Lt := Lt) (A' ⊗ₖ B) := by
  ext ⟨a, u, l, h⟩ ⟨⟨⟨a', l'⟩, u'⟩, h'⟩
  have e := congrFun (congrFun hY (u, l)) (l', u')
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true] at e
  simp only [padA3, onLH, srcUH, Matrix.mul_apply, Matrix.of_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, Equiv.trans_apply,
    Equiv.prodAssoc_symm_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq,
    Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodAssoc_apply, Equiv.refl_apply, Prod.mk.injEq, mul_ite,
    mul_one, mul_zero, ite_mul, one_mul, zero_mul]
  simp only [ite_and, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  split_ifs
  · calc ∑ x, A l x * B h h' * Y (u, x) (l', u') = B h h' * ∑ x, A l x * Y (u, x) (l', u') := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [e, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  · rfl

/-- A map of `H X` beside `M U`, on the target `M U H X` of `padA2`. -/
def tgtHX (B : Matrix (Ht × Xo) (Ht × Xo) ℂ) : Matrix (((Mt × Ut) × Ht) × Xo) (((Mt × Ut) × Ht) × Xo) ℂ :=
  Matrix.of fun x y => (if x.1.1 = y.1.1 then 1 else 0) * B (x.1.2, x.2) (y.1.2, y.2)

theorem padA3_adjoint_mul (Y : Matrix (Ut × Lt) (Lt × Ut) ℂ) :
    (padA3 (Mt := Mt) (Ht := Ht) Y)ᴴ * padA3 Y = srcLU (Yᴴ * Y) := by
  unfold padA3
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one,
    Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul]
  ext ⟨⟨⟨a, l⟩, u⟩, h⟩ ⟨⟨⟨a', l'⟩, u'⟩, h'⟩
  simp only [srcLU, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.one_apply,
    Equiv.prodCongr_apply, Equiv.prodAssoc_apply, Equiv.coe_refl, Prod.map_apply, id_eq]

theorem padA3_mul_adjoint (Y : Matrix (Ut × Lt) (Lt × Ut) ℂ) :
    padA3 (Mt := Mt) (Ht := Ht) Y * (padA3 Y)ᴴ = onUL (Y * Yᴴ) := by
  unfold padA3
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one,
    Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul]
  ext ⟨a, u, l, h⟩ ⟨a', u', l', h'⟩
  simp only [onUL, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.one_apply,
    Equiv.trans_apply, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply, Equiv.prodAssoc_symm_apply,
    Equiv.coe_refl, Prod.map_apply, id_eq, Equiv.refl_apply]

theorem padA2_mul_adjoint (ψ : Matrix (Ht × Xo) (Lt × Ht) ℂ) :
    padA2 (Mt := Mt) (Ut := Ut) ψ * (padA2 ψ)ᴴ = tgtHX (ψ * ψᴴ) := by
  ext ⟨⟨⟨a, u⟩, h⟩, x⟩ ⟨⟨⟨a', u'⟩, h'⟩, x'⟩
  simp only [padA2, tgtHX, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, Equiv.trans_apply,
    Equiv.prodAssoc_symm_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq,
    Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodAssoc_apply, Equiv.refl_apply, Prod.mk.injEq, mul_ite,
    mul_one, mul_zero, ite_mul, one_mul, zero_mul, star_one, star_zero, apply_ite star, star_mul']
  simp only [ite_and, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  by_cases ha : a = a' <;> by_cases hu : u = u' <;> simp [ha, hu]

theorem padA4_adjoint_mul' (φ : Matrix (Mt × Lt) (Xo × Mt) ℂ) :
    (padA4 (Ut := Ut) (Ht := Ht) φ)ᴴ * padA4 φ = inXM (φᴴ * φ) := by
  ext ⟨x, ⟨⟨a, u⟩, h⟩⟩ ⟨x', ⟨⟨a', u'⟩, h'⟩⟩
  simp only [padA4, inXM, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, Equiv.trans_apply,
    Equiv.prodAssoc_symm_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq,
    Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodAssoc_apply, Equiv.refl_apply, Prod.mk.injEq, mul_ite,
    mul_one, mul_zero, ite_mul, one_mul, zero_mul, star_one, star_zero, apply_ite star, star_mul']
  simp only [ite_and, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  by_cases hu : u = u' <;> by_cases hh : h = h' <;> simp [hu, hh, @eq_comm _ h' h, @eq_comm _ u' u]

/-- A map `A ⊗ B` of `L U` passes `φ ⊗ 1 ⊗ 1` as `A' ⊗ B` of `M U` when `(1 ⊗ A) φ = φ (1 ⊗ A')`. -/
theorem srcLU_kron_padA4 (φ : Matrix (Mt × Lt) (Xo × Mt) ℂ) (A : Matrix Lt Lt ℂ) (B : Matrix Ut Ut ℂ)
    (A' : Matrix Mt Mt ℂ) (hφ : ((1 : Matrix Mt Mt ℂ) ⊗ₖ A) * φ = φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ A')) :
    srcLU (Mt := Mt) (Ht := Ht) (A ⊗ₖ B) * padA4 φ = padA4 φ * inMU (Xo := Xo) (Ht := Ht) (A' ⊗ₖ B) := by
  ext ⟨⟨⟨a, l⟩, u⟩, h⟩ ⟨x, ⟨⟨a', u'⟩, h'⟩⟩
  have e := congrFun (congrFun hφ (a, l)) (x, a')
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true] at e
  simp only [padA4, srcLU, inMU, Matrix.mul_apply, Matrix.of_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, Equiv.trans_apply,
    Equiv.prodAssoc_symm_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq,
    Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodAssoc_apply, Equiv.refl_apply, Prod.mk.injEq, mul_ite,
    mul_one, mul_zero, ite_mul, one_mul, zero_mul]
  simp only [ite_and, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  split_ifs
  · calc ∑ x_1, A l x_1 * B u u' * φ (a, x_1) (x, a') = B u u' * ∑ x_1, A l x_1 * φ (a, x_1) (x, a') := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [e, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  · rfl

theorem srcUH_padA4 (φ : Matrix (Mt × Lt) (Xo × Mt) ℂ) (B : Matrix (Ut × Ht) (Ut × Ht) ℂ) :
    srcUH (Mt := Mt) (Lt := Lt) B * padA4 φ = padA4 φ * inUH (Xo := Xo) (Mt := Mt) B := by
  ext ⟨⟨⟨a, l⟩, u⟩, h⟩ ⟨x, ⟨⟨a', u'⟩, h'⟩⟩
  simp only [padA4, srcUH, inUH, Matrix.mul_apply, Matrix.of_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, Equiv.trans_apply,
    Equiv.prodAssoc_symm_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq,
    Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodAssoc_apply, Equiv.refl_apply, Prod.mk.injEq, mul_ite,
    mul_one, mul_zero, ite_mul, one_mul, zero_mul]
  simp only [ite_and, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  ring

/-! ### Linearity, products, and the Kronecker forms -/

theorem onLH_lin {ι : Type} (t : Finset ι) (c : ι → ℂ) (B : ι → Matrix (Lt × Ht) (Lt × Ht) ℂ) :
    onLH (Mt := Mt) (Ut := Ut) (∑ i ∈ t, c i • B i) = ∑ i ∈ t, c i • onLH (Mt := Mt) (Ut := Ut) (B i) := by
  ext x y
  simp only [onLH, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem srcUH_lin {ι : Type} (t : Finset ι) (c : ι → ℂ) (B : ι → Matrix (Ut × Ht) (Ut × Ht) ℂ) :
    srcUH (Mt := Mt) (Lt := Lt) (∑ i ∈ t, c i • B i) = ∑ i ∈ t, c i • srcUH (Mt := Mt) (Lt := Lt) (B i) := by
  ext x y
  simp only [srcUH, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem srcLU_lin {ι : Type} (t : Finset ι) (c : ι → ℂ) (B : ι → Matrix (Lt × Ut) (Lt × Ut) ℂ) :
    srcLU (Mt := Mt) (Ht := Ht) (∑ i ∈ t, c i • B i) = ∑ i ∈ t, c i • srcLU (Mt := Mt) (Ht := Ht) (B i) := by
  ext x y
  simp only [srcLU, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem inMU_lin {ι : Type} (t : Finset ι) (c : ι → ℂ) (B : ι → Matrix (Mt × Ut) (Mt × Ut) ℂ) :
    inMU (Xo := Xo) (Ht := Ht) (∑ i ∈ t, c i • B i) = ∑ i ∈ t, c i • inMU (Xo := Xo) (Ht := Ht) (B i) := by
  ext x y
  simp only [inMU, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem onLH_mul (B B' : Matrix (Lt × Ht) (Lt × Ht) ℂ) :
    onLH (Mt := Mt) (Ut := Ut) B * onLH B' = onLH (B * B') := by
  ext ⟨a, u, l, h⟩ ⟨a', u', l', h'⟩
  simp only [onLH, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Prod.mk.injEq, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, one_mul, ite_and]
  simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]

theorem srcUH_mul (B B' : Matrix (Ut × Ht) (Ut × Ht) ℂ) :
    srcUH (Mt := Mt) (Lt := Lt) B * srcUH B' = srcUH (B * B') := by
  ext ⟨⟨⟨a, l⟩, u⟩, h⟩ ⟨⟨⟨a', l'⟩, u'⟩, h'⟩
  simp only [srcUH, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Prod.mk.injEq, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, one_mul, ite_and]
  simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]

theorem inMU_eq (B : Matrix (Mt × Ut) (Mt × Ut) ℂ) :
    inMU (Xo := Xo) (Ht := Ht) B = (1 : Matrix Xo Xo ℂ) ⊗ₖ (B ⊗ₖ (1 : Matrix Ht Ht ℂ)) := by
  ext ⟨x, ⟨⟨a, u⟩, h⟩⟩ ⟨x', ⟨⟨a', u'⟩, h'⟩⟩
  simp only [inMU, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  ring

theorem inUH_eq (B : Matrix (Ut × Ht) (Ut × Ht) ℂ) :
    inUH (Xo := Xo) (Mt := Mt) B = (1 : Matrix Xo Xo ℂ) ⊗ₖ
      (((1 : Matrix Mt Mt ℂ) ⊗ₖ B).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)) := by
  ext ⟨x, ⟨⟨a, u⟩, h⟩⟩ ⟨x', ⟨⟨a', u'⟩, h'⟩⟩
  simp only [inUH, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.submatrix_apply,
    Equiv.prodAssoc_apply, ite_and]
  by_cases hx : x = x' <;> by_cases ha : a = a' <;> simp [hx, ha]

theorem inXM_eq (A : Matrix Mt Mt ℂ) :
    inXM (Ut := Ut) (Ht := Ht) ((1 : Matrix Xo Xo ℂ) ⊗ₖ A) =
      (1 : Matrix Xo Xo ℂ) ⊗ₖ ((A ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ (1 : Matrix Ht Ht ℂ)) := by
  ext ⟨x, ⟨⟨a, u⟩, h⟩⟩ ⟨x', ⟨⟨a', u'⟩, h'⟩⟩
  simp only [inXM, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_and]
  by_cases hx : x = x' <;> by_cases hu : u = u' <;> by_cases hh : h = h' <;> simp [hx, hu, hh]

end SymPlGH.Paper.Section15Steps
