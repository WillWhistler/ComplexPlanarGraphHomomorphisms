module

public import SymPlGH.Paper.Section15StepsLiftsProductLift
public import SymPlGH.Paper.Section15StepsLiftsRulesPadding

/-!
# Section 15.11, Lemma 15.43 (8b), rule (L2): the passages of the lift of a product

The padding `(1 ⊗ 1 ⊗ ψ)(1 ⊗ Y ⊗ 1)(φ ⊗ 1 ⊗ 1)` of a map `Y : L ⊗ U → U ⊗ L'` is read entrywise (`rawPad`); it is
natural in maps of the lifts and of the objects, and the padding of the passage `(R ⊗ 1)(1 ⊗ R')` of the product
of two lifts, by the paddings of the product, is the passage of `X` after that of `X'` through `M ⊗ U ⊗ H`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Raw

variable {Mt Ut Ht X₁ X₂ L₁ L₂ : Type} [Fintype Mt] [DecidableEq Mt] [Fintype Ut] [DecidableEq Ut] [Fintype Ht]
  [DecidableEq Ht] [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂] [Fintype L₁] [DecidableEq L₁]
  [Fintype L₂] [DecidableEq L₂]

theorem sum_rev_four {A B C' D' R : Type} [Fintype A] [Fintype B] [Fintype C'] [Fintype D'] [AddCommMonoid R]
    (t : A → B → C' → D' → R) :
    ∑ a, ∑ b, ∑ c, ∑ e, t a b c e = ∑ e, ∑ c, ∑ b, ∑ a, t a b c e := by
  let E : (A × B × C' × D') ≃ (D' × C' × B × A) :=
    { toFun := fun v => (v.2.2.2, v.2.2.1, v.2.1, v.1)
      invFun := fun w => (w.2.2.2, w.2.2.1, w.2.1, w.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h1 : ∑ a, ∑ b, ∑ c, ∑ e, t a b c e = ∑ v : A × B × C' × D', t v.1 v.2.1 v.2.2.1 v.2.2.2 := by
    simp only [Fintype.sum_prod_type]
  have h2 : ∑ e, ∑ c, ∑ b, ∑ a, t a b c e = ∑ w : D' × C' × B × A, t w.2.2.2 w.2.2.1 w.2.1 w.1 := by
    simp only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv E _ _ (fun _ => rfl)

theorem sum_swap_pairs {A B C' D' R : Type} [Fintype A] [Fintype B] [Fintype C'] [Fintype D'] [AddCommMonoid R]
    (t : A → B → C' → D' → R) :
    ∑ a, ∑ b, ∑ c, ∑ e, t a b c e = ∑ c, ∑ e, ∑ a, ∑ b, t a b c e := by
  let E : (A × B × C' × D') ≃ (C' × D' × A × B) :=
    { toFun := fun v => (v.2.2.1, v.2.2.2, v.1, v.2.1)
      invFun := fun w => (w.2.2.1, w.2.2.2, w.1, w.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h1 : ∑ a, ∑ b, ∑ c, ∑ e, t a b c e = ∑ v : A × B × C' × D', t v.1 v.2.1 v.2.2.1 v.2.2.2 := by
    simp only [Fintype.sum_prod_type]
  have h2 : ∑ c, ∑ e, ∑ a, ∑ b, t a b c e = ∑ w : C' × D' × A × B, t w.2.2.1 w.2.2.2 w.1 w.2.1 := by
    simp only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv E _ _ (fun _ => rfl)

/-- **The padding of `Y : L₂ ⊗ U → U ⊗ L₁` by `ψ` and `φ`, entrywise**: `X₂ ⊗ M U H → M U H ⊗ X₁`. -/
def rawPad (ψ : Matrix (Ht × X₁) (L₁ × Ht) ℂ) (Y : Matrix (Ut × L₁) (L₂ × Ut) ℂ) (φ : Matrix (Mt × L₂) (X₂ × Mt) ℂ) :
    Matrix (((Mt × Ut) × Ht) × X₁) (X₂ × ((Mt × Ut) × Ht)) ℂ :=
  Matrix.of fun p r => ∑ l₁, ∑ l₂, ψ (p.1.2, p.2) (l₁, r.2.2) * Y (p.1.1.2, l₁) (l₂, r.2.1.2) *
    φ (p.1.1.1, l₂) (r.1, r.2.1.1)

theorem padA_eq_rawPad (ψ : Matrix (Ht × X₁) (L₁ × Ht) ℂ) (Y : Matrix (Ut × L₁) (L₁ × Ut) ℂ)
    (φ : Matrix (Mt × L₁) (X₁ × Mt) ℂ) :
    padA2 (Mt := Mt) (Ut := Ut) ψ * padA3 (Mt := Mt) (Ht := Ht) Y * padA4 (Ut := Ut) (Ht := Ht) φ = rawPad ψ Y φ := by
  ext ⟨⟨⟨m, u⟩, h⟩, x⟩ ⟨x', ⟨⟨m', u'⟩, h'⟩⟩
  simp only [padA2, padA3, padA4, rawPad, Matrix.of_apply, Matrix.mul_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, Equiv.trans_apply, Equiv.prodAssoc_apply,
    Equiv.prodAssoc_symm_apply, Equiv.prodCongr_apply, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.refl_apply,
    Equiv.coe_refl, Prod.map_apply, id, Prod.mk.injEq, ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero,
    zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_comm

theorem rawPad_conj {L₁' L₂' : Type} [Fintype L₁'] [DecidableEq L₁'] [Fintype L₂'] [DecidableEq L₂']
    (ψ : Matrix (Ht × X₁) (L₁ × Ht) ℂ) (A : Matrix L₁ L₁' ℂ) (Z : Matrix (Ut × L₁') (L₂' × Ut) ℂ)
    (B : Matrix L₂' L₂ ℂ) (φ : Matrix (Mt × L₂) (X₂ × Mt) ℂ) :
    rawPad ψ ((1 : Matrix Ut Ut ℂ) ⊗ₖ A * Z * (B ⊗ₖ (1 : Matrix Ut Ut ℂ))) φ =
      rawPad (ψ * (A ⊗ₖ (1 : Matrix Ht Ht ℂ))) Z ((1 : Matrix Mt Mt ℂ) ⊗ₖ B * φ) := by
  ext p r
  simp only [rawPad, Matrix.of_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum,
    Finset.sum_mul]
  rw [sum_rev_four]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

theorem rawPad_objects {X₁' X₂' : Type} [Fintype X₁'] [DecidableEq X₁'] [Fintype X₂'] [DecidableEq X₂']
    (A : Matrix X₁' X₁ ℂ) (ψ : Matrix (Ht × X₁) (L₁ × Ht) ℂ) (Y : Matrix (Ut × L₁) (L₂ × Ut) ℂ)
    (φ : Matrix (Mt × L₂) (X₂ × Mt) ℂ) (B : Matrix X₂ X₂' ℂ) :
    rawPad ((1 : Matrix Ht Ht ℂ) ⊗ₖ A * ψ) Y (φ * (B ⊗ₖ (1 : Matrix Mt Mt ℂ))) =
      (1 : Matrix ((Mt × Ut) × Ht) ((Mt × Ut) × Ht) ℂ) ⊗ₖ A * rawPad ψ Y φ *
        (B ⊗ₖ (1 : Matrix ((Mt × Ut) × Ht) ((Mt × Ut) × Ht) ℂ)) := by
  ext p r
  simp only [rawPad, Matrix.of_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum,
    Finset.sum_mul, Prod.mk.injEq, ite_and]
  rw [sum_swap_pairs]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

end Raw


section Prod

variable {Mt Ut Ht X₁ X₂ X₁' X₂' L₁ L₂ L₁' L₂' : Type} [Fintype Mt] [DecidableEq Mt] [Fintype Ut] [DecidableEq Ut]
  [Fintype Ht] [DecidableEq Ht] [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂] [Fintype X₁']
  [DecidableEq X₁'] [Fintype X₂'] [DecidableEq X₂'] [Fintype L₁] [DecidableEq L₁] [Fintype L₂] [DecidableEq L₂]
  [Fintype L₁'] [DecidableEq L₁'] [Fintype L₂'] [DecidableEq L₂']

/-- `(ψ ⊗ 1)(1 ⊗ ψ')`, entrywise. -/
def psiProd (ψ : Matrix (Ht × X₁) (L₁ × Ht) ℂ) (ψ' : Matrix (Ht × X₁') (L₁' × Ht) ℂ) :
    Matrix (Ht × (X₁ × X₁')) ((L₁ × L₁') × Ht) ℂ :=
  Matrix.of fun p r => ∑ h₁, ψ (p.1, p.2.1) (r.1.1, h₁) * ψ' (h₁, p.2.2) (r.1.2, r.2)

/-- `(φ ⊗ 1)(1 ⊗ φ')`, entrywise. -/
def phiProd (φ : Matrix (Mt × L₂) (X₂ × Mt) ℂ) (φ' : Matrix (Mt × L₂') (X₂' × Mt) ℂ) :
    Matrix (Mt × (L₂ × L₂')) ((X₂ × X₂') × Mt) ℂ :=
  Matrix.of fun p r => ∑ m₁, φ (p.1, p.2.1) (r.1.1, m₁) * φ' (m₁, p.2.2) (r.1.2, r.2)

/-- `(R ⊗ 1)(1 ⊗ R')`, entrywise. -/
def passProd (R : Matrix (Ut × L₁) (L₂ × Ut) ℂ) (R' : Matrix (Ut × L₁') (L₂' × Ut) ℂ) :
    Matrix (Ut × (L₁ × L₁')) ((L₂ × L₂') × Ut) ℂ :=
  Matrix.of fun p r => ∑ u₁, R (p.1, p.2.1) (r.1.1, u₁) * R' (u₁, p.2.2) (r.1.2, r.2)

theorem sum_perm_seven {A B C' E F' G' K R : Type} [Fintype A] [Fintype B] [Fintype C'] [Fintype E] [Fintype F']
    [Fintype G'] [Fintype K] [AddCommMonoid R] (t : A → B → C' → E → F' → G' → K → R) :
    ∑ a, ∑ b, ∑ c, ∑ e, ∑ f, ∑ g, ∑ k, t a b c e f g k =
      ∑ f, ∑ g, ∑ k, ∑ b, ∑ e, ∑ a, ∑ c, t a b c e f g k := by
  let Eq : (A × B × C' × E × F' × G' × K) ≃ (F' × G' × K × B × E × A × C') :=
    { toFun := fun v => (v.2.2.2.2.1, v.2.2.2.2.2.1, v.2.2.2.2.2.2, v.2.1, v.2.2.2.1, v.1, v.2.2.1)
      invFun := fun w => (w.2.2.2.2.2.1, w.2.2.2.1, w.2.2.2.2.2.2, w.2.2.2.2.1, w.1, w.2.1, w.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h1 : ∑ a, ∑ b, ∑ c, ∑ e, ∑ f, ∑ g, ∑ k, t a b c e f g k =
      ∑ v : A × B × C' × E × F' × G' × K, t v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2.1 v.2.2.2.2.2.2 := by
    simp only [Fintype.sum_prod_type]
  have h2 : ∑ f, ∑ g, ∑ k, ∑ b, ∑ e, ∑ a, ∑ c, t a b c e f g k =
      ∑ w : F' × G' × K × B × E × A × C', t w.2.2.2.2.2.1 w.2.2.2.1 w.2.2.2.2.2.2 w.2.2.2.2.1 w.1 w.2.1 w.2.2.1 := by
    simp only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv Eq _ _ (fun _ => rfl)

/-- **The padding of the passage of a product is the passage of `X` after that of `X'`.** -/
theorem rawPad_prod (ψ : Matrix (Ht × X₁) (L₁ × Ht) ℂ) (ψ' : Matrix (Ht × X₁') (L₁' × Ht) ℂ)
    (R : Matrix (Ut × L₁) (L₂ × Ut) ℂ) (R' : Matrix (Ut × L₁') (L₂' × Ut) ℂ)
    (φ : Matrix (Mt × L₂) (X₁ × Mt) ℂ) (φ' : Matrix (Mt × L₂') (X₁' × Mt) ℂ) :
    rawPad (psiProd ψ ψ') (passProd R R') (phiProd φ φ') =
      successiveCablePassage (rawPad ψ R φ) (rawPad ψ' R' φ') := by
  ext ⟨⟨⟨m, u⟩, h⟩, x, x'⟩ ⟨⟨y, y'⟩, ⟨m₀, u₀⟩, h₀⟩
  simp only [rawPad, psiProd, phiProd, passProd, successiveCablePassage, passageBlock, Matrix.of_apply,
    Matrix.mul_apply, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
  rw [sum_perm_seven]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

end Prod


section PassProd

variable {Ut L₁ L₂ L₁' L₂' : Type} [Fintype Ut] [DecidableEq Ut] [Fintype L₁] [DecidableEq L₁] [Fintype L₂]
  [DecidableEq L₂] [Fintype L₁'] [DecidableEq L₁'] [Fintype L₂'] [DecidableEq L₂']

theorem passProd_kron_mul (A : Matrix L₁ L₁ ℂ) (B : Matrix L₁' L₁' ℂ) (R : Matrix (Ut × L₁) (L₂ × Ut) ℂ)
    (R' : Matrix (Ut × L₁') (L₂' × Ut) ℂ) :
    (1 : Matrix Ut Ut ℂ) ⊗ₖ (A ⊗ₖ B) * passProd R R' =
      passProd ((1 : Matrix Ut Ut ℂ) ⊗ₖ A * R) ((1 : Matrix Ut Ut ℂ) ⊗ₖ B * R') := by
  ext ⟨u, l, l'⟩ ⟨⟨k, k'⟩, u₀⟩
  simp only [passProd, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.mul_sum, Finset.sum_mul]
  rw [sum_three_out (A := L₁) (B := L₁') (C := Ut) (R := ℂ), Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem passProd_mid (R : Matrix (Ut × L₁) (L₂ × Ut) ℂ) (C : Matrix Ut Ut ℂ) (R' : Matrix (Ut × L₁') (L₂' × Ut) ℂ) :
    passProd (R * ((1 : Matrix L₂ L₂ ℂ) ⊗ₖ C)) R' = passProd R ((C ⊗ₖ (1 : Matrix L₁' L₁' ℂ)) * R') := by
  ext p r
  simp only [passProd, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, ite_mul, one_mul, zero_mul, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem passProd_sum_smul_right {ι : Type} [Fintype ι] (R : Matrix (Ut × L₁) (L₂ × Ut) ℂ) (c : ι → ℂ)
    (W : ι → Matrix (Ut × L₁') (L₂' × Ut) ℂ) :
    passProd R (∑ i, c i • W i) = ∑ i, c i • passProd R (W i) := by
  ext p r
  simp only [passProd, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem passProd_mul_kron (R : Matrix (Ut × L₁) (L₂ × Ut) ℂ) (R' : Matrix (Ut × L₁') (L₂' × Ut) ℂ)
    (A : Matrix L₂ L₂ ℂ) :
    passProd R R' * ((A ⊗ₖ (1 : Matrix L₂' L₂' ℂ)) ⊗ₖ (1 : Matrix Ut Ut ℂ)) =
      passProd (R * (A ⊗ₖ (1 : Matrix Ut Ut ℂ))) R' := by
  ext p ⟨⟨l, l'⟩, u₀⟩
  simp only [passProd, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem kron_mul_passProd (B : Matrix Ut Ut ℂ) (R : Matrix (Ut × L₁) (L₂ × Ut) ℂ)
    (R' : Matrix (Ut × L₁') (L₂' × Ut) ℂ) :
    (B ⊗ₖ (1 : Matrix (L₁ × L₁') (L₁ × L₁') ℂ)) * passProd R R' =
      passProd ((B ⊗ₖ (1 : Matrix L₁ L₁ ℂ)) * R) R' := by
  ext ⟨u, l, l'⟩ r
  simp only [passProd, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.mul_sum, Finset.sum_mul, Prod.mk.injEq, ite_and]
  simp only [ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- A map of the output `U ⊗ L₁` of `R`, beside `L₁'`. -/
def besideOut (W : Matrix (Ut × L₁) (Ut × L₁) ℂ) : Matrix (Ut × (L₁ × L₁')) (Ut × (L₁ × L₁')) ℂ :=
  Matrix.of fun p r => W (p.1, p.2.1) (r.1, r.2.1) * if p.2.2 = r.2.2 then 1 else 0

theorem besideOut_mul_passProd (W : Matrix (Ut × L₁) (Ut × L₁) ℂ) (R : Matrix (Ut × L₁) (L₂ × Ut) ℂ)
    (R' : Matrix (Ut × L₁') (L₂' × Ut) ℂ) :
    besideOut (L₁' := L₁') W * passProd R R' = passProd (W * R) R' := by
  ext ⟨u, l, l'⟩ r
  simp only [besideOut, passProd, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.mul_sum, Finset.sum_mul]
  rw [sum_three_out (A := Ut) (B := L₁) (C := Ut) (R := ℂ), sum_three_out (A := L₁) (B := Ut) (C := Ut) (R := ℂ)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end PassProd


section Shore

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left} {N : ℕ}
  {sort : Fin (N + 1) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]

theorem padConc_coisometry_shore (T : List Bool) :
    padConc (shoreKindCharts M) sort T * (padConc (shoreKindCharts M) sort T)ᴴ = 1 := by
  unfold padConc
  rw [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, Matrix.mul_assoc,
    ← Matrix.mul_assoc (strConcatTo (shoreKindCharts M) sort [true] T (true :: T) rfl ⊗ₖ _), ← mul_kronecker_mul,
    strConcatTo_coisometry, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_mul, strConcatTo_coisometry]

theorem rawPad_lift {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc)
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (T : List Bool) :
    rawPad Y.Λ.ψ (Y.R T) Y.Λ.φ = liftStringPass (M := M) (sort := sort) cX T := by
  rw [liftStringPass_eq Y hP T, padA_eq_rawPad]

variable {Xo Xo' Xo'' : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Xo'] [DecidableEq Xo'] [Fintype Xo'']
  [DecidableEq Xo'']
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cX' : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo')
    (Xo' × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cX'' : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo'')
    (Xo'' × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {j : Matrix (Xo × Xo') Xo'' ℂ}

theorem prodPass_eq (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (Y' : PlaceLift (M := M) (sort := sort) (pc := pc) Xo' cX') (T : List Bool) :
    (Y.R T ⊗ₖ (1 : Matrix Y'.Λ.L Y'.Λ.L ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id *
        ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Y'.R T).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) =
      passProd (Y.R T) (Y'.R T) := by
  ext ⟨t, l, l'⟩ ⟨⟨k, k'⟩, t₀⟩
  simp only [passProd, Matrix.of_apply, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Prod.mk.injEq, ite_and]

/-- **The padding of the passage of the product, read through `j`, is the passage of `X''`.** -/
theorem rawPad_prod_juxt (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc)
    (hj : JuxtPass cX cX' cX'' j) (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (Y' : PlaceLift (M := M) (sort := sort) (pc := pc) Xo' cX') (T : List Bool) :
    (1 : Matrix ((Gm × (G × strType q T)) × Gh) ((Gm × (G × strType q T)) × Gh) ℂ) ⊗ₖ jᴴ *
        rawPad (prodPsi Y Y') (passProd (Y.R T) (Y'.R T)) (prodPhi Y Y') *
        (j ⊗ₖ (1 : Matrix ((Gm × (G × strType q T)) × Gh) ((Gm × (G × strType q T)) × Gh) ℂ)) =
      liftStringPass (M := M) (sort := sort) cX'' T := by
  have e : rawPad (prodPsi Y Y') (passProd (Y.R T) (Y'.R T)) (prodPhi Y Y') =
      successiveCablePassage (liftStringPass (M := M) (sort := sort) cX T)
        (liftStringPass (M := M) (sort := sort) cX' T) := by
    rw [← rawPad_lift hP Y T, ← rawPad_lift hP Y' T]
    exact rawPad_prod _ _ _ _ _ _
  rw [e]
  unfold liftStringPass
  rw [successiveCablePassage_conjC _ (padConc_coisometry_shore T), hj.2.2 T]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((1 : Matrix ((Gm × (G × strType q T)) × Gh) ((Gm × (G × strType q T)) × Gh) ℂ) ⊗ₖ jᴴ),
    ← kron_one_comm, Matrix.mul_assoc]
  congr 3
  exact (kron_one_comm _ _).symm

theorem prodPass_left (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (Y' : PlaceLift (M := M) (sort := sort) (pc := pc) Xo' cX') (T : List Bool) (η : G → ℂ) :
    passProd (Y.R T) (Y'.R T) * ((Y.Λ.bim.l η ⊗ₖ (1 : Matrix Y'.Λ.L Y'.Λ.L ℂ)) ⊗ₖ
        (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) =
      (adjLeft (Y := strType q T) (shoreFamily M) sort η ⊗ₖ (1 : Matrix (Y.Λ.L × Y'.Λ.L) (Y.Λ.L × Y'.Λ.L) ℂ)) *
        passProd (Y.R T) (Y'.R T) := by
  have hl : Y.R T * (Y.Λ.bim.l η ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) =
      (adjLeft (Y := strType q T) (shoreFamily M) sort η ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Y.R T :=
    (Y.isPass T).2.2.1 η
  rw [passProd_mul_kron, hl, kron_mul_passProd]

theorem balanceWith_beside {A L₁ L₁' : Type} [Fintype A] [DecidableEq A] [Fintype L₁] [DecidableEq L₁]
    [Fintype L₁'] [DecidableEq L₁'] (rA : (G → ℂ) → Matrix A A ℂ) (lB : (G → ℂ) → Matrix L₁ L₁ ℂ) :
    balanceWith sort rA (fun η => lB η ⊗ₖ (1 : Matrix L₁' L₁' ℂ)) =
      besideOut (L₁' := L₁') (balanceWith sort rA lB) := by
  ext ⟨a, l, l'⟩ ⟨a', k, k'⟩
  simp only [balanceWith, besideOut, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => by ring

theorem prodPass_target (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (Y' : PlaceLift (M := M) (sort := sort) (pc := pc) Xo' cX') (T : List Bool) :
    balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T))
        (fun η => Y.Λ.bim.l η ⊗ₖ (1 : Matrix Y'.Λ.L Y'.Λ.L ℂ)) * passProd (Y.R T) (Y'.R T) =
      passProd (Y.R T) (Y'.R T) := by
  rw [balanceWith_beside, besideOut_mul_passProd, isLiftPassage_target_succ Y.Λ (Y.isPass T)]

theorem one_kron_sum_smul {A B ι : Type} [Fintype A] [DecidableEq A] [Fintype B] [Fintype ι] (c : ι → ℂ)
    (W : ι → Matrix B B ℂ) :
    (1 : Matrix A A ℂ) ⊗ₖ (∑ i, c i • W i) = ∑ i, c i • ((1 : Matrix A A ℂ) ⊗ₖ W i) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem prodPass_bal (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (Y' : PlaceLift (M := M) (sort := sort) (pc := pc) Xo' cX') (T : List Bool) :
    (1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ prodBal Y Y' * passProd (Y.R T) (Y'.R T) =
      passProd (Y.R T) (Y'.R T) := by
  have hr : ∀ η, (1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ Y.Λ.bim.r η * Y.R T =
      Y.R T * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) η) :=
    fun η => ((Y.isPass T).2.2.2.1 η).symm
  rw [prodBal, balanceWith, one_kron_sum_smul, Matrix.sum_mul]
  simp only [Matrix.smul_mul, passProd_kron_mul, hr, passProd_mid]
  rw [← passProd_sum_smul_right]
  congr 1
  conv_rhs => rw [← isLiftPassage_target_succ Y'.Λ (Y'.isPass T), balanceWith, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.smul_mul, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

end Shore

end SymPlGH.Paper.Section15Steps
