module

public import SymPlGH.Paper.Section15StepsLiftsTraces

/-!
# Section 15.11, Lemma 15.43(iv): a left inverse of the padding of a passage

Four wires `M`, `U`, `L`, `H` (the leg at the place, a string with lists, the lift, the dual leg) and an
object `X`. A map `Y : U ⊗ L ← L ⊗ U` is padded by `φ : X M → M L` and `ψ : L H → H X` and the
concatenation `C : M U H → T⁺`, as in the last clause of a passage of a lift (`padGen`). This file
recovers `Y` from its padding by a partial trace over the two legs (`unpadGen`):
`unpadGen (padGen Y) = m m' Y` whenever `Y` commutes with the two left actions on `L` and `U`, is
fixed by the product over `𝒩` of `U` and `L`, and the two legs are cancelled by their partial traces
with the constants `m`, `m'`.

* `padA2`, `padA3`, `padA4`, `padGen`: the three factors of the padding and the padding.
* `onMU`, `onUL`, `onLH`, `srcML`: maps of two adjacent wires beside the identity of the others.
* `unpadGen`, `unpadGen_padGen`: the left inverse.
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

variable {Mt Ut Lt Ht Xo Tp : Type} [Fintype Mt] [DecidableEq Mt] [Fintype Ut] [DecidableEq Ut]
  [Fintype Lt] [DecidableEq Lt] [Fintype Ht] [DecidableEq Ht] [Fintype Xo] [DecidableEq Xo]
  [Fintype Tp] [DecidableEq Tp]

/-! ### The padding of a passage -/

/-- `1 ⊗ 1 ⊗ ψ : M U L H → M U H X`. -/
def padA2 (ψ : Matrix (Ht × Xo) (Lt × Ht) ℂ) :
    Matrix (((Mt × Ut) × Ht) × Xo) (Mt × (Ut × (Lt × Ht))) ℂ :=
  ((1 : Matrix Mt Mt ℂ) ⊗ₖ ((1 : Matrix Ut Ut ℂ) ⊗ₖ ψ)).submatrix
    ((Equiv.prodAssoc (Mt × Ut) Ht Xo).trans (Equiv.prodAssoc Mt Ut (Ht × Xo))) id

/-- `1 ⊗ Y ⊗ 1 : M L U H → M U L H`. -/
def padA3 (Y : Matrix (Ut × Lt) (Lt × Ut) ℂ) :
    Matrix (Mt × (Ut × (Lt × Ht))) (((Mt × Lt) × Ut) × Ht) ℂ :=
  (((1 : Matrix Mt Mt ℂ) ⊗ₖ Y) ⊗ₖ (1 : Matrix Ht Ht ℂ)).submatrix
    ((Equiv.prodCongr (Equiv.refl Mt) (Equiv.prodAssoc Ut Lt Ht)).symm.trans
      (Equiv.prodAssoc Mt (Ut × Lt) Ht).symm)
    (Equiv.prodCongr (Equiv.prodAssoc Mt Lt Ut) (Equiv.refl Ht))

/-- `φ ⊗ 1 ⊗ 1 : X M U H → M L U H`. -/
def padA4 (φ : Matrix (Mt × Lt) (Xo × Mt) ℂ) :
    Matrix (((Mt × Lt) × Ut) × Ht) (Xo × ((Mt × Ut) × Ht)) ℂ :=
  ((φ ⊗ₖ (1 : Matrix Ut Ut ℂ)) ⊗ₖ (1 : Matrix Ht Ht ℂ)).submatrix id
    ((Equiv.prodAssoc Xo (Mt × Ut) Ht).symm.trans
      (Equiv.prodCongr (Equiv.prodAssoc Xo Mt Ut).symm (Equiv.refl Ht)))

/-- **The padding of `Y`**: `(C ⊗ 1)(1 ⊗ 1 ⊗ ψ)(1 ⊗ Y ⊗ 1)(φ ⊗ 1 ⊗ 1)`. -/
def padGen (C : Matrix Tp ((Mt × Ut) × Ht) ℂ) (ψ : Matrix (Ht × Xo) (Lt × Ht) ℂ)
    (φ : Matrix (Mt × Lt) (Xo × Mt) ℂ) (Y : Matrix (Ut × Lt) (Lt × Ut) ℂ) :
    Matrix (Tp × Xo) (Xo × ((Mt × Ut) × Ht)) ℂ :=
  (C ⊗ₖ (1 : Matrix Xo Xo ℂ)) * padA2 (Mt := Mt) (Ut := Ut) ψ * padA3 (Mt := Mt) (Ht := Ht) Y * padA4 φ

theorem padGen_sub (C : Matrix Tp ((Mt × Ut) × Ht) ℂ) (ψ : Matrix (Ht × Xo) (Lt × Ht) ℂ)
    (φ : Matrix (Mt × Lt) (Xo × Mt) ℂ) (Y Y' : Matrix (Ut × Lt) (Lt × Ut) ℂ) :
    padGen C ψ φ (Y - Y') = padGen C ψ φ Y - padGen C ψ φ Y' := by
  have h1 : ((1 : Matrix Mt Mt ℂ) ⊗ₖ (Y - Y')) ⊗ₖ (1 : Matrix Ht Ht ℂ) =
      ((1 : Matrix Mt Mt ℂ) ⊗ₖ Y) ⊗ₖ (1 : Matrix Ht Ht ℂ) - ((1 : Matrix Mt Mt ℂ) ⊗ₖ Y') ⊗ₖ (1 : Matrix Ht Ht ℂ) := by
    ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
    simp [mul_sub, sub_mul]
  unfold padGen padA3
  simp only [h1, Matrix.submatrix_sub, Pi.sub_apply, Matrix.mul_sub, Matrix.sub_mul]

/-! ### Maps of two adjacent wires -/

/-- A map of `M U` beside `L H`. -/
def onMU (A : Matrix (Mt × Ut) (Mt × Ut) ℂ) : Matrix (Mt × (Ut × (Lt × Ht))) (Mt × (Ut × (Lt × Ht))) ℂ :=
  Matrix.of fun x y => A (x.1, x.2.1) (y.1, y.2.1) * (if x.2.2 = y.2.2 then 1 else 0)

/-- A map of `U L` beside `M` and `H`. -/
def onUL (B : Matrix (Ut × Lt) (Ut × Lt) ℂ) : Matrix (Mt × (Ut × (Lt × Ht))) (Mt × (Ut × (Lt × Ht))) ℂ :=
  Matrix.of fun x y => (if x.1 = y.1 then 1 else 0) * B (x.2.1, x.2.2.1) (y.2.1, y.2.2.1) *
    (if x.2.2.2 = y.2.2.2 then 1 else 0)

/-- A map of `L H` beside `M U`. -/
def onLH (B : Matrix (Lt × Ht) (Lt × Ht) ℂ) : Matrix (Mt × (Ut × (Lt × Ht))) (Mt × (Ut × (Lt × Ht))) ℂ :=
  Matrix.of fun x y => (if x.1 = y.1 ∧ x.2.1 = y.2.1 then 1 else 0) * B x.2.2 y.2.2

/-- A map of `M L` beside `U H`, on the source. -/
def srcML (A : Matrix (Mt × Lt) (Mt × Lt) ℂ) : Matrix (((Mt × Lt) × Ut) × Ht) (((Mt × Lt) × Ut) × Ht) ℂ :=
  Matrix.of fun x y => A x.1.1 y.1.1 * (if x.1.2 = y.1.2 ∧ x.2 = y.2 then 1 else 0)

theorem onMU_mul (A A' : Matrix (Mt × Ut) (Mt × Ut) ℂ) :
    onMU (Lt := Lt) (Ht := Ht) A * onMU A' = onMU (A * A') := by
  ext ⟨a, u, l, h⟩ ⟨a', u', l', h'⟩
  simp only [onMU, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Prod.mk.injEq, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, one_mul]
  simp only [ite_and, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  by_cases hl : l = l' <;> by_cases hh : h = h' <;> simp [hl, hh]

theorem srcML_mul (A A' : Matrix (Mt × Lt) (Mt × Lt) ℂ) :
    srcML (Ut := Ut) (Ht := Ht) A * srcML A' = srcML (A * A') := by
  ext ⟨⟨⟨a, l⟩, u⟩, h⟩ ⟨⟨⟨a', l'⟩, u'⟩, h'⟩
  simp only [srcML, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, one_mul]
  simp only [ite_and, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  by_cases hu : u = u' <;> by_cases hh : h = h' <;> simp [hu, hh]

/-! ### The factors against the maps of adjacent wires -/

theorem padA4_mul_adjoint (φ : Matrix (Mt × Lt) (Xo × Mt) ℂ) :
    padA4 (Ut := Ut) (Ht := Ht) φ * (padA4 φ)ᴴ = srcML (φ * φᴴ) := by
  unfold padA4
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.mul_one]
  ext ⟨⟨⟨a, l⟩, u⟩, h⟩ ⟨⟨⟨a', l'⟩, u'⟩, h'⟩
  simp only [srcML, Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.one_apply]
  by_cases hu : u = u' <;> by_cases hh : h = h' <;> simp [hu, hh]

theorem padA2_adjoint_mul (ψ : Matrix (Ht × Xo) (Lt × Ht) ℂ) :
    (padA2 (Mt := Mt) (Ut := Ut) ψ)ᴴ * padA2 ψ = onLH (ψᴴ * ψ) := by
  unfold padA2
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.mul_one]
  ext ⟨a, u, l, h⟩ ⟨a', u', l', h'⟩
  simp only [onLH, Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.one_apply]
  by_cases ha : a = a' <;> by_cases hu : u = u' <;> simp [ha, hu]

theorem padA2_onMU (ψ : Matrix (Ht × Xo) (Lt × Ht) ℂ) (A : Matrix (Mt × Ut) (Mt × Ut) ℂ) :
    ((A ⊗ₖ (1 : Matrix Ht Ht ℂ)) ⊗ₖ (1 : Matrix Xo Xo ℂ)) * padA2 ψ = padA2 ψ * onMU (Lt := Lt) (Ht := Ht) A := by
  ext ⟨⟨⟨a, u⟩, h⟩, x⟩ ⟨a', u', l', h'⟩
  simp only [padA2, onMU, Matrix.mul_apply, Matrix.of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Equiv.trans_apply, Equiv.prodAssoc_apply, id_eq, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul, Prod.mk.injEq]
  simp only [ite_and, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  exact mul_comm _ _

theorem padA2_onUL (ψ : Matrix (Ht × Xo) (Lt × Ht) ℂ) (Bh : Matrix (Ut × Ht) (Ut × Ht) ℂ)
    (Bl : Matrix (Ut × Lt) (Ut × Lt) ℂ)
    (hψ : ((Bh ⊗ₖ (1 : Matrix Xo Xo ℂ)).submatrix (Equiv.prodAssoc Ut Ht Xo).symm (Equiv.prodAssoc Ut Ht Xo).symm) *
        ((1 : Matrix Ut Ut ℂ) ⊗ₖ ψ) =
      ((1 : Matrix Ut Ut ℂ) ⊗ₖ ψ) *
        ((Bl ⊗ₖ (1 : Matrix Ht Ht ℂ)).submatrix (Equiv.prodAssoc Ut Lt Ht).symm (Equiv.prodAssoc Ut Lt Ht).symm)) :
    ((((1 : Matrix Mt Mt ℂ) ⊗ₖ Bh).submatrix (Equiv.prodAssoc Mt Ut Ht) (Equiv.prodAssoc Mt Ut Ht)) ⊗ₖ
        (1 : Matrix Xo Xo ℂ)) * padA2 ψ = padA2 ψ * onUL (Mt := Mt) Bl := by
  ext ⟨⟨⟨a, u⟩, h⟩, x⟩ ⟨a', u', l', h'⟩
  have e := congrFun (congrFun hψ (u, (h, x))) (u', (l', h'))
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Equiv.prodAssoc_symm_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Prod.mk.injEq] at e
  simp only [ite_and, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero] at e
  simp only [padA2, onUL, Matrix.mul_apply, Matrix.of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Equiv.trans_apply, Equiv.prodAssoc_apply, id_eq, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul, Prod.mk.injEq]
  simp only [ite_and, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  by_cases ha : a = a' <;> simp [ha, e]

/-- If `B Y = Y`, then `B` beside the other wires fixes `1 ⊗ Y ⊗ 1`. -/
theorem onUL_padA3_of (Bl : Matrix (Ut × Lt) (Ut × Lt) ℂ) (Y : Matrix (Ut × Lt) (Lt × Ut) ℂ)
    (hY : Bl * Y = Y) : onUL (Mt := Mt) (Ht := Ht) Bl * padA3 Y = padA3 Y := by
  ext ⟨a, u, l, h⟩ ⟨⟨⟨a', l'⟩, u'⟩, h'⟩
  have e := congrFun (congrFun hY (u, l)) (l', u')
  simp only [Matrix.mul_apply, Fintype.sum_prod_type] at e
  simp only [padA3, onUL, Matrix.mul_apply, Matrix.of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Equiv.trans_apply, Equiv.prodAssoc_symm_apply, Equiv.prodCongr_apply,
    Equiv.coe_refl, Prod.map_apply, id_eq, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodAssoc_apply,
    Equiv.refl_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
  simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  by_cases ha : a = a' <;> by_cases hh : h = h' <;> simp [ha, hh, e]

/-- A map `A ⊗ B` of `M L` passes `1 ⊗ Y ⊗ 1` as `A ⊗ B'` of `M U` when `Y (B ⊗ 1) = (B' ⊗ 1) Y`. -/
theorem padA3_srcML_kron (Y : Matrix (Ut × Lt) (Lt × Ut) ℂ) (A : Matrix Mt Mt ℂ) (B : Matrix Lt Lt ℂ)
    (B' : Matrix Ut Ut ℂ) (hY : Y * (B ⊗ₖ (1 : Matrix Ut Ut ℂ)) = (B' ⊗ₖ (1 : Matrix Lt Lt ℂ)) * Y) :
    padA3 (Ht := Ht) Y * srcML (A ⊗ₖ B) = onMU (A ⊗ₖ B') * padA3 Y := by
  ext ⟨a, u, l, h⟩ ⟨⟨⟨a', l'⟩, u'⟩, h'⟩
  have e := congrFun (congrFun hY (u, l)) (l', u')
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
    ite_true] at e
  simp only [padA3, onMU, srcML, Matrix.mul_apply, Matrix.of_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, Equiv.trans_apply,
    Equiv.prodAssoc_symm_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq,
    Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodAssoc_apply, Equiv.refl_apply, Prod.mk.injEq, mul_ite,
    mul_one, mul_zero, ite_mul, one_mul, zero_mul]
  simp only [ite_and, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  by_cases hh : h = h'
  · subst hh
    simp only [ite_true]
    calc ∑ x, Y (u, l) (x, u') * (A a a' * B x l') = A a a' * ∑ x, Y (u, l) (x, u') * B x l' := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [e, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  · simp [hh]

theorem onMU_sum {ι : Type} (s : Finset ι) (A : ι → Matrix (Mt × Ut) (Mt × Ut) ℂ) :
    onMU (Lt := Lt) (Ht := Ht) (∑ i ∈ s, A i) = ∑ i ∈ s, onMU (A i) := by
  ext x y
  simp only [onMU, Matrix.of_apply, Matrix.sum_apply, Finset.sum_mul]

theorem onMU_smul (c : ℂ) (A : Matrix (Mt × Ut) (Mt × Ut) ℂ) :
    onMU (Lt := Lt) (Ht := Ht) (c • A) = c • onMU A := by
  ext x y
  simp only [onMU, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]

theorem srcML_sum {ι : Type} (s : Finset ι) (A : ι → Matrix (Mt × Lt) (Mt × Lt) ℂ) :
    srcML (Ut := Ut) (Ht := Ht) (∑ i ∈ s, A i) = ∑ i ∈ s, srcML (A i) := by
  ext x y
  simp only [srcML, Matrix.of_apply, Matrix.sum_apply, Finset.sum_mul]

theorem srcML_smul (c : ℂ) (A : Matrix (Mt × Lt) (Mt × Lt) ℂ) :
    srcML (Ut := Ut) (Ht := Ht) (c • A) = c • srcML A := by
  ext x y
  simp only [srcML, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]

/-- The entries of `onLH B (onMU A) (1 ⊗ Y ⊗ 1)`. -/
theorem onLH_onMU_padA3_apply (B : Matrix (Lt × Ht) (Lt × Ht) ℂ) (A : Matrix (Mt × Ut) (Mt × Ut) ℂ)
    (Y : Matrix (Ut × Lt) (Lt × Ut) ℂ) (a : Mt) (u : Ut) (l : Lt) (h : Ht) (a' : Mt) (l' : Lt) (u' : Ut)
    (h' : Ht) :
    (onLH (Mt := Mt) (Ut := Ut) B * onMU (Lt := Lt) (Ht := Ht) A * padA3 (Mt := Mt) (Ht := Ht) Y)
        (a, (u, (l, h))) (((a', l'), u'), h') =
      ∑ u₂, ∑ l₁, B (l, h) (l₁, h') * A (a, u) (a', u₂) * Y (u₂, l₁) (l', u') := by
  simp only [padA3, onMU, onLH, Matrix.mul_apply, Matrix.of_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, Equiv.trans_apply,
    Equiv.prodAssoc_symm_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq,
    Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodAssoc_apply, Equiv.refl_apply, Prod.mk.injEq, mul_ite,
    mul_one, mul_zero, ite_mul, one_mul, zero_mul]
  simp only [ite_and, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  done

theorem sum_perm4_legs {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] (f : A → B → C → D → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ b, ∑ a, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ b, ∑ a, ∑ c, ∑ d, f a b c d := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, ∑ d, f a b c d := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ d, ∑ a, f a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ b, ∑ d, ∑ a, f a b c d := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- **Tracing out the two legs**: if `∂_M A = m 1` and `∂^H B = m' 1`, the partial trace over `M` and
`H` of `onLH B (onMU A) (1 ⊗ Y ⊗ 1)` is `m m' Y`. -/
theorem ptr_onLH_onMU_padA3 (B : Matrix (Lt × Ht) (Lt × Ht) ℂ) (A : Matrix (Mt × Ut) (Mt × Ut) ℂ)
    (Y : Matrix (Ut × Lt) (Lt × Ut) ℂ) (m m' : ℂ) (hA : ptrL A = m • 1) (hB : ptrR B = m' • 1) :
    (Matrix.of fun (i : Ut × Lt) (j : Lt × Ut) => ∑ a : Mt, ∑ h : Ht,
      (onLH (Mt := Mt) (Ut := Ut) B * onMU (Lt := Lt) (Ht := Ht) A * padA3 (Mt := Mt) (Ht := Ht) Y)
        (a, (i.1, (i.2, h))) (((a, j.1), j.2), h)) = (m * m') • Y := by
  ext ⟨u, l⟩ ⟨l', u'⟩
  simp only [Matrix.of_apply, onLH_onMU_padA3_apply]
  have eA : ∀ u₂, ∑ a, A (a, u) (a, u₂) = m * (if u = u₂ then 1 else 0) := fun u₂ => by
    have := congrFun (congrFun hA u) u₂
    simpa [ptrL, Matrix.one_apply] using this
  have eB : ∀ l₁, ∑ h, B (l, h) (l₁, h) = m' * (if l = l₁ then 1 else 0) := fun l₁ => by
    have := congrFun (congrFun hB l) l₁
    simpa [ptrR, Matrix.one_apply] using this
  calc ∑ a, ∑ h, ∑ u₂, ∑ l₁, B (l, h) (l₁, h) * A (a, u) (a, u₂) * Y (u₂, l₁) (l', u')
      = ∑ u₂, ∑ l₁, ∑ h, ∑ a, B (l, h) (l₁, h) * A (a, u) (a, u₂) * Y (u₂, l₁) (l', u') := sum_perm4_legs _
    _ = ∑ u₂, ∑ l₁, (∑ h, B (l, h) (l₁, h)) * (∑ a, A (a, u) (a, u₂)) * Y (u₂, l₁) (l', u') := by
        refine Finset.sum_congr rfl fun u₂ _ => Finset.sum_congr rfl fun l₁ _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ u₂, ∑ l₁, (m' * (if l = l₁ then 1 else 0)) * (m * (if u = u₂ then 1 else 0)) *
          Y (u₂, l₁) (l', u') :=
        Finset.sum_congr rfl fun u₂ _ => Finset.sum_congr rfl fun l₁ _ => by rw [eA, eB]
    _ = (m * m') * Y (u, l) (l', u') := by
        rw [Finset.sum_eq_single u (fun b _ hb => Finset.sum_eq_zero fun l₁ _ => by simp [Ne.symm hb]) (by simp)]
        rw [Finset.sum_eq_single l (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
        simp only [if_true]
        ring

/-- **The left inverse of the padding** (Lemma 15.43(iv)): compose with `(1 ⊗ 1 ⊗ ψ)^* (C^* ⊗ 1)` on
the left and `(φ ⊗ 1 ⊗ 1)^*` on the right, and trace out the two legs. -/
def unpadGen (C : Matrix Tp ((Mt × Ut) × Ht) ℂ) (ψ : Matrix (Ht × Xo) (Lt × Ht) ℂ)
    (φ : Matrix (Mt × Lt) (Xo × Mt) ℂ) (Z : Matrix (Tp × Xo) (Xo × ((Mt × Ut) × Ht)) ℂ) :
    Matrix (Ut × Lt) (Lt × Ut) ℂ :=
  Matrix.of fun i j => ∑ a : Mt, ∑ h : Ht,
    ((padA2 (Mt := Mt) (Ut := Ut) ψ)ᴴ * (Cᴴ ⊗ₖ (1 : Matrix Xo Xo ℂ)) * Z * (padA4 (Ut := Ut) (Ht := Ht) φ)ᴴ)
      (a, (i.1, (i.2, h))) (((a, j.1), j.2), h)

section Main

variable {F : SymPlGH.Evaluation.Frames.CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool)

/-- **The padding of a passage is undone by `unpadGen`**: `unpadGen (padGen Y) = m m' Y` for a map
`Y : U ⊗ L ← L ⊗ U` that carries the left action on `L` to that on `U` and is fixed by the product
over `𝒩` of `U` and `L`, when the concatenation has the Gram matrix of the two products over `𝒩`,
`ψ` carries the product of `U` with `H` to that of `U` with `L`, `φ φ^*` is the cut product of `M`
with `L`, and the two legs are cancelled by their partial traces with the constants `m` and `m'`. -/
theorem unpadGen_padGen (C : Matrix Tp ((Mt × Ut) × Ht) ℂ) (ψ : Matrix (Ht × Xo) (Lt × Ht) ℂ)
    (φ : Matrix (Mt × Lt) (Xo × Mt) ℂ) (Y : Matrix (Ut × Lt) (Lt × Ut) ℂ) (Pm : Matrix Mt Mt ℂ)
    (rM : (F.Tup sort → ℂ) → Matrix Mt Mt ℂ) (lU rU : (F.Tup sort → ℂ) → Matrix Ut Ut ℂ)
    (Ll : (F.Tup sort → ℂ) → Matrix Lt Lt ℂ) (lH : (F.Tup sort → ℂ) → Matrix Ht Ht ℂ)
    (hrM : IsRightActionOf sort rM) (hlU : IsLeftActionOf sort lU) (hPm : ∀ η, Pm * rM η = rM η * Pm)
    (hGram : Cᴴ * C = (balanceWith sort rM lU ⊗ₖ (1 : Matrix Ht Ht ℂ)) *
      (((1 : Matrix Mt Mt ℂ) ⊗ₖ balanceWith sort rU lH).submatrix (Equiv.prodAssoc Mt Ut Ht)
        (Equiv.prodAssoc Mt Ut Ht)))
    (hψ : ((balanceWith sort rU lH ⊗ₖ (1 : Matrix Xo Xo ℂ)).submatrix (Equiv.prodAssoc Ut Ht Xo).symm
        (Equiv.prodAssoc Ut Ht Xo).symm) * ((1 : Matrix Ut Ut ℂ) ⊗ₖ ψ) =
      ((1 : Matrix Ut Ut ℂ) ⊗ₖ ψ) * ((balanceWith sort rU Ll ⊗ₖ (1 : Matrix Ht Ht ℂ)).submatrix
        (Equiv.prodAssoc Ut Lt Ht).symm (Equiv.prodAssoc Ut Lt Ht).symm))
    (hφ : φ * φᴴ = (Pm ⊗ₖ (1 : Matrix Lt Lt ℂ)) * balanceWith sort rM Ll)
    (hYl : ∀ η, Y * (Ll η ⊗ₖ (1 : Matrix Ut Ut ℂ)) = (lU η ⊗ₖ (1 : Matrix Lt Lt ℂ)) * Y)
    (hYt : balanceWith sort rU Ll * Y = Y) (m m' : ℂ)
    (htrM : ptrL ((Pm ⊗ₖ (1 : Matrix Ut Ut ℂ)) * balanceWith sort rM lU) = m • 1)
    (htrH : ptrR (ψᴴ * ψ) = m' • 1) :
    unpadGen C ψ φ (padGen C ψ φ Y) = (m * m') • Y := by
  set BMU := balanceWith sort rM lU
  -- the product of the concatenation with its adjoint
  have h1 : (padA2 (Mt := Mt) (Ut := Ut) ψ)ᴴ * (Cᴴ ⊗ₖ (1 : Matrix Xo Xo ℂ)) * (C ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
      padA2 ψ = onLH (ψᴴ * ψ) * onMU BMU * onUL (balanceWith sort rU Ll) := by
    have hk : (Cᴴ ⊗ₖ (1 : Matrix Xo Xo ℂ)) * (C ⊗ₖ (1 : Matrix Xo Xo ℂ)) =
        ((BMU ⊗ₖ (1 : Matrix Ht Ht ℂ)) ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
          ((((1 : Matrix Mt Mt ℂ) ⊗ₖ balanceWith sort rU lH).submatrix
            (Equiv.prodAssoc Mt Ut Ht) (Equiv.prodAssoc Mt Ut Ht)) ⊗ₖ (1 : Matrix Xo Xo ℂ)) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, hGram, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    calc (padA2 (Mt := Mt) (Ut := Ut) ψ)ᴴ * (Cᴴ ⊗ₖ (1 : Matrix Xo Xo ℂ)) * (C ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
          padA2 ψ
        = (padA2 (Mt := Mt) (Ut := Ut) ψ)ᴴ * ((BMU ⊗ₖ (1 : Matrix Ht Ht ℂ)) ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
            (((((1 : Matrix Mt Mt ℂ) ⊗ₖ balanceWith sort rU lH).submatrix
              (Equiv.prodAssoc Mt Ut Ht) (Equiv.prodAssoc Mt Ut Ht)) ⊗ₖ (1 : Matrix Xo Xo ℂ)) * padA2 ψ) := by
          rw [Matrix.mul_assoc _ (Cᴴ ⊗ₖ _), hk]; simp only [Matrix.mul_assoc]
      _ = (padA2 (Mt := Mt) (Ut := Ut) ψ)ᴴ * (((BMU ⊗ₖ (1 : Matrix Ht Ht ℂ)) ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
            padA2 ψ) * onUL (balanceWith sort rU Ll) := by
          rw [padA2_onUL ψ _ _ hψ]; simp only [Matrix.mul_assoc]
      _ = (padA2 (Mt := Mt) (Ut := Ut) ψ)ᴴ * padA2 ψ * onMU BMU * onUL (balanceWith sort rU Ll) := by
          rw [padA2_onMU]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [padA2_adjoint_mul]
  -- `1 ⊗ Y ⊗ 1` against the cut product of `M` with `L`
  have hPML : padA3 (Ht := Ht) Y * srcML (Pm ⊗ₖ (1 : Matrix Lt Lt ℂ)) =
      onMU (Pm ⊗ₖ (1 : Matrix Ut Ut ℂ)) * padA3 Y :=
    padA3_srcML_kron Y Pm 1 1 (by rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.mul_one,
      Matrix.one_mul])
  have hBML : padA3 (Ht := Ht) Y * srcML (balanceWith sort rM Ll) = onMU BMU * padA3 Y := by
    simp only [BMU, balanceWith, srcML_sum, srcML_smul, onMU_sum, onMU_smul, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [padA3_srcML_kron Y _ _ _ (hYl _)]
  have hcomm : (Pm ⊗ₖ (1 : Matrix Ut Ut ℂ)) * BMU = BMU * (Pm ⊗ₖ (1 : Matrix Ut Ut ℂ)) :=
    balanceWith_commute_left hPm
  have hidem : BMU * BMU = BMU := balanceWith_idem hrM hlU
  have hW : (padA2 (Mt := Mt) (Ut := Ut) ψ)ᴴ * (Cᴴ ⊗ₖ (1 : Matrix Xo Xo ℂ)) * padGen C ψ φ Y *
      (padA4 (Ut := Ut) (Ht := Ht) φ)ᴴ =
      onLH (Mt := Mt) (Ut := Ut) (ψᴴ * ψ) * onMU (Lt := Lt) (Ht := Ht) ((Pm ⊗ₖ (1 : Matrix Ut Ut ℂ)) * BMU) *
        padA3 (Mt := Mt) (Ht := Ht) Y := by
    have e1 : (padA2 (Mt := Mt) (Ut := Ut) ψ)ᴴ * (Cᴴ ⊗ₖ (1 : Matrix Xo Xo ℂ)) * padGen C ψ φ Y *
        (padA4 (Ut := Ut) (Ht := Ht) φ)ᴴ =
        ((padA2 (Mt := Mt) (Ut := Ut) ψ)ᴴ * (Cᴴ ⊗ₖ (1 : Matrix Xo Xo ℂ)) * (C ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
          padA2 ψ) * padA3 (Mt := Mt) (Ht := Ht) Y * (padA4 (Ut := Ut) (Ht := Ht) φ * (padA4 φ)ᴴ) := by
      unfold padGen; simp only [Matrix.mul_assoc]
    rw [e1, h1, padA4_mul_adjoint]
    have e2 : onLH (Mt := Mt) (Ut := Ut) (ψᴴ * ψ) * onMU (Lt := Lt) (Ht := Ht) BMU *
        onUL (Mt := Mt) (Ht := Ht) (balanceWith sort rU Ll) * padA3 (Mt := Mt) (Ht := Ht) Y *
        srcML (Ut := Ut) (Ht := Ht) (φ * φᴴ) =
        onLH (Mt := Mt) (Ut := Ut) (ψᴴ * ψ) * onMU (Lt := Lt) (Ht := Ht) BMU *
        ((padA3 (Mt := Mt) (Ht := Ht) Y * srcML (Ut := Ut) (Ht := Ht) (Pm ⊗ₖ (1 : Matrix Lt Lt ℂ))) *
          srcML (Ut := Ut) (Ht := Ht) (balanceWith sort rM Ll)) := by
      rw [Matrix.mul_assoc _ (onUL _), onUL_padA3_of _ _ hYt, hφ, ← srcML_mul]
      simp only [Matrix.mul_assoc]
    rw [e2, hPML]
    simp only [Matrix.mul_assoc]
    rw [hBML, ← Matrix.mul_assoc (onMU (Pm ⊗ₖ (1 : Matrix Ut Ut ℂ))) (onMU BMU), onMU_mul,
      ← Matrix.mul_assoc (onMU BMU), onMU_mul, ← Matrix.mul_assoc BMU, ← hcomm, Matrix.mul_assoc, hidem]
  unfold unpadGen
  rw [hW]
  exact ptr_onLH_onMU_padA3 _ _ Y m m' htrM htrH

end Main

end SymPlGH.Paper.Section15Steps
