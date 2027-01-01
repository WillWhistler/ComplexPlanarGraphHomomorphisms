module

public import SymPlGH.Paper.Section15StepsLiftsCrossJuxt
public import SymPlGH.Paper.Section15StepsLiftsSecondWayPass

/-!
# Section 15.11, Lemmas 15.43 (8b) and 15.48 ((10d)): the padding of a passage through a product lift

For a product lift `P₁₂ = P₁ ⊗_𝒩 P₂` (by `U`, with the paddings `φ₁₂ = (φ₁ ⊗ 1)(1 ⊗ φ₂)` and
`ψ₁₂ = (ψ₁ ⊗ 1)(1 ⊗ ψ₂)`, (8b)) and a passage `V = (U^* ⊗ 1)(1 ⊗ u₂)(u₁ ⊗ 1)(1 ⊗ U)` of a wire `Y` through it, the
padding `(1 ⊗ 1 ⊗ ψ₁₂)(1 ⊗ V^* ⊗ 1)(φ₁₂ ⊗ 1 ⊗ 1)` is the passage of `D₁ D₂` through `M ⊗ Y ⊗ H` made of the paddings
of `u₁^*` and `u₂^*`, one letter after the other: the padding of `P ⊗_𝒩 Y` is `D ⊗ Y⁺`.

* `pad3_entry`: the entries of `(1 ⊗ 1 ⊗ ψ)(1 ⊗ Y ⊗ 1)(φ ⊗ 1 ⊗ 1)`.
* `contract_unitary`: the sums over the product lift, contracted through `U`.
* `pad_product_cable`: the padding of the passage through the product, generic.
* `secondPassRaw_append`: at the lifts of the shores.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {Mt Ut Ht L L₁ L₂ X X₁ X₂ : Type} [Fintype Mt] [DecidableEq Mt] [Fintype Ut] [DecidableEq Ut]
  [Fintype Ht] [DecidableEq Ht] [Fintype L] [DecidableEq L] [Fintype L₁] [DecidableEq L₁] [Fintype L₂]
  [DecidableEq L₂] [Fintype X] [DecidableEq X] [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]

theorem pad3_entry (ψ : Matrix (Ht × X) (L × Ht) ℂ) (Y : Matrix (Ut × L) (L × Ut) ℂ) (φ : Matrix (Mt × L) (X × Mt) ℂ)
    (m : Mt) (u : Ut) (h : Ht) (a b : X) (m' : Mt) (u' : Ut) (h' : Ht) :
    (padA2 (Mt := Mt) (Ut := Ut) ψ * padA3 (Mt := Mt) (Ht := Ht) Y * padA4 (Ut := Ut) (Ht := Ht) φ)
        (((m, u), h), a) (b, ((m', u'), h')) =
      ∑ l', ∑ l, ψ (h, a) (l', h') * Y (u, l') (l, u') * φ (m, l) (b, m') := by
  simp only [padA2, padA3, padA4, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Equiv.trans_apply, Equiv.prodAssoc_symm_apply, Equiv.prodCongr_apply,
    Equiv.coe_refl, Prod.map_apply, id_eq, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodAssoc_apply,
    Equiv.refl_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, id]
  simp only [Finset.sum_mul]
  exact Finset.sum_comm

/-- The entries of the adjoint of `(U^* ⊗ 1) F (1 ⊗ U)`. -/
theorem conj_juxt_adjoint_entry (U : Matrix (L₁ × L₂) L ℂ) (F : Matrix ((L₁ × L₂) × Ut) (Ut × (L₁ × L₂)) ℂ)
    (u : Ut) (l' l : L) (u' : Ut) :
    ((Uᴴ ⊗ₖ (1 : Matrix Ut Ut ℂ)) * F * ((1 : Matrix Ut Ut ℂ) ⊗ₖ U))ᴴ (u, l') (l, u') =
      ∑ q, ∑ q', U q l * star (F (q, u') (u, q')) * star (U q' l') := by
  simp only [Matrix.conjTranspose_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, star_sum,
    star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
  exact sum_four_swap_mid _

theorem facPass_entry (u₁ : Matrix (L₁ × Ut) (Ut × L₁) ℂ) (u₂ : Matrix (L₂ × Ut) (Ut × L₂) ℂ) (q : L₁ × L₂) (u' u : Ut)
    (q' : L₁ × L₂) :
    facPass u₁ u₂ (q, u') (u, q') = ∑ y, u₂ (q.2, u') (y, q'.2) * u₁ (q.1, y) (u, q'.1) := by
  obtain ⟨q₁, q₂⟩ := q
  obtain ⟨q₁', q₂'⟩ := q'
  simp only [facPass, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]

theorem sum_seven_perm {A B C' D' E F' G' : Type} [Fintype A] [Fintype B] [Fintype C'] [Fintype D'] [Fintype E]
    [Fintype F'] [Fintype G'] (f : A → B → C' → D' → E → F' → G' → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ k, f a b c d e g k =
      ∑ e, ∑ g, ∑ k, ∑ d, ∑ b, ∑ c, ∑ a, f a b c d e g k := by
  have hL : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ k, f a b c d e g k =
      ∑ x : A × B × C' × D' × E × F' × G', f x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2 := by
    simp only [Fintype.sum_prod_type]
  have hR : ∑ e, ∑ g, ∑ k, ∑ d, ∑ b, ∑ c, ∑ a, f a b c d e g k =
      ∑ y : E × F' × G' × D' × B × C' × A,
        f y.2.2.2.2.2.2 y.2.2.2.2.1 y.2.2.2.2.2.1 y.2.2.2.1 y.1 y.2.1 y.2.2.1 := by
    simp only [Fintype.sum_prod_type]
  rw [hL, hR]
  exact Fintype.sum_equiv
    { toFun := fun x => (x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2, x.2.2.2.1, x.2.1, x.2.2.1, x.1)
      invFun := fun y => (y.2.2.2.2.2.2, y.2.2.2.2.1, y.2.2.2.2.2.1, y.2.2.2.1, y.1, y.2.1, y.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ (fun _ => rfl)

theorem cable_entry {Zt : Type} [Fintype Zt] [DecidableEq Zt] (l : Matrix (Zt × X₁) (X₁ × Zt) ℂ)
    (r : Matrix (Zt × X₂) (X₂ × Zt) ℂ) (z : Zt) (a : X₁ × X₂) (b : X₁ × X₂) (z' : Zt) :
    successiveCablePassage l r (z, a) (b, z') = ∑ z'', l (z, a.1) (b.1, z'') * r (z'', a.2) (b.2, z') := by
  simp [successiveCablePassage, passageBlock, Matrix.mul_apply]

/-- **The sums over a product lift, contracted through `U`.** -/
theorem contract_unitary {Pt Lt : Type} [Fintype Pt] [Fintype Lt] (A : Pt → ℂ) (B : Pt → Pt → ℂ) (C' : Pt → ℂ)
    (U : Matrix Pt Lt ℂ) :
    ∑ l', ∑ l, (∑ p, A p * U p l') * (∑ q, ∑ q', U q l * B q q' * star (U q' l')) * (∑ p₂, star (U p₂ l) * C' p₂) =
      ∑ q, ∑ q', (∑ p, A p * (U * Uᴴ) p q') * B q q' * (∑ p₂, (U * Uᴴ) q p₂ * C' p₂) := by
  have e1 : ∀ q', ∑ p, A p * (U * Uᴴ) p q' = ∑ l', (∑ p, A p * U p l') * star (U q' l') := by
    intro q'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have e2 : ∀ q, ∑ p₂, (U * Uᴴ) q p₂ * C' p₂ = ∑ l, U q l * ∑ p₂, star (U p₂ l) * C' p₂ := by
    intro q
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  calc ∑ l', ∑ l, (∑ p, A p * U p l') * (∑ q, ∑ q', U q l * B q q' * star (U q' l')) *
        (∑ p₂, star (U p₂ l) * C' p₂)
      = ∑ l', ∑ l, ∑ q, ∑ q', ((∑ p, A p * U p l') * star (U q' l')) * B q q' *
          (U q l * ∑ p₂, star (U p₂ l) * C' p₂) := by
        have hd : ∀ (α γ : ℂ) (Xf : Pt → Pt → ℂ), α * (∑ q, ∑ q', Xf q q') * γ = ∑ q, ∑ q', α * Xf q q' * γ := by
          intro α γ Xf
          simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l' _ => Finset.sum_congr rfl fun l _ => ?_
        rw [hd]
        exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => by ring
    _ = ∑ q, ∑ q', ∑ l', ∑ l, ((∑ p, A p * U p l') * star (U q' l')) * B q q' *
          (U q l * ∑ p₂, star (U p₂ l) * C' p₂) := sum_four_swap_mid _
    _ = _ := by
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => ?_
        rw [e1, e2, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l' _ => ?_
        rw [Finset.mul_sum]

/-- **The padding of a passage through a product lift is the passage of the two wires one after the other**
(8b): for `ψ = (ψ₁ ⊗ 1)(1 ⊗ ψ₂)(U ⊗ 1)` and `(1 ⊗ U) φ = (φ₁ ⊗ 1)(1 ⊗ φ₂)` (read through `e`), with the products
over `𝒩` absorbed, the padding of `V^*`, `V = (U^* ⊗ 1)(1 ⊗ u₂)(u₁ ⊗ 1)(1 ⊗ U)`, is the cable of the paddings of
`u₁^*` and `u₂^*`. -/
theorem pad_product_cable (ψ₁ : Matrix (Ht × X₁) (L₁ × Ht) ℂ) (ψ₂ : Matrix (Ht × X₂) (L₂ × Ht) ℂ)
    (ψ : Matrix (Ht × X) (L × Ht) ℂ) (φ₁ : Matrix (Mt × L₁) (X₁ × Mt) ℂ) (φ₂ : Matrix (Mt × L₂) (X₂ × Mt) ℂ)
    (φ : Matrix (Mt × L) (X × Mt) ℂ) (U : Matrix (L₁ × L₂) L ℂ) (e : X ≃ X₁ × X₂)
    (u₁ : Matrix (L₁ × Ut) (Ut × L₁) ℂ) (u₂ : Matrix (L₂ × Ut) (Ut × L₂) ℂ) (hUU : Uᴴ * U = 1)
    (hψ : ∀ (h : Ht) (a : X₁ × X₂) (l' : L) (h' : Ht), ψ (h, e.symm a) (l', h') =
      ∑ p : L₁ × L₂, (∑ h'', ψ₁ (h, a.1) (p.1, h'') * ψ₂ (h'', a.2) (p.2, h')) * U p l')
    (hφ : ∀ (m : Mt) (p : L₁ × L₂) (b : X₁ × X₂) (m' : Mt), ∑ l, U p l * φ (m, l) (e.symm b, m') =
      ∑ m'', φ₁ (m, p.1) (b.1, m'') * φ₂ (m'', p.2) (b.2, m'))
    (habsψ : ∀ (h : Ht) (a : X₁ × X₂) (q : L₁ × L₂) (h' : Ht), ∑ p, (∑ h'', ψ₁ (h, a.1) (p.1, h'') * ψ₂ (h'', a.2) (p.2, h')) * (U * Uᴴ) p q =
      ∑ h'', ψ₁ (h, a.1) (q.1, h'') * ψ₂ (h'', a.2) (q.2, h'))
    (habsφ : ∀ (m : Mt) (q : L₁ × L₂) (b : X₁ × X₂) (m' : Mt), ∑ p, (U * Uᴴ) q p * (∑ m'', φ₁ (m, p.1) (b.1, m'') * φ₂ (m'', p.2) (b.2, m')) =
      ∑ m'', φ₁ (m, q.1) (b.1, m'') * φ₂ (m'', q.2) (b.2, m')) :
    (padA2 (Mt := Mt) (Ut := Ut) ψ *
        padA3 (Mt := Mt) (Ht := Ht) ((Uᴴ ⊗ₖ (1 : Matrix Ut Ut ℂ)) * facPass u₁ u₂ * ((1 : Matrix Ut Ut ℂ) ⊗ₖ U))ᴴ *
        padA4 (Ut := Ut) (Ht := Ht) φ).submatrix (fun z => (z.1, e.symm z.2)) (fun z => (e.symm z.1, z.2)) =
      successiveCablePassage (padA2 (Mt := Mt) (Ut := Ut) ψ₁ * padA3 (Mt := Mt) (Ht := Ht) u₁ᴴ *
          padA4 (Ut := Ut) (Ht := Ht) φ₁)
        (padA2 (Mt := Mt) (Ut := Ut) ψ₂ * padA3 (Mt := Mt) (Ht := Ht) u₂ᴴ * padA4 (Ut := Ut) (Ht := Ht) φ₂) := by
  ext ⟨⟨⟨m, u⟩, h⟩, a⟩ ⟨b, ⟨⟨m', u'⟩, h'⟩⟩
  have hinv : ∀ l, φ (m, l) (e.symm b, m') =
      ∑ p : L₁ × L₂, star (U p l) * ∑ m'', φ₁ (m, p.1) (b.1, m'') * φ₂ (m'', p.2) (b.2, m') := by
    intro l
    have hx : ∀ l₀, ∑ p : L₁ × L₂, star (U p l) * U p l₀ = if l = l₀ then 1 else 0 := by
      intro l₀
      have := congrFun (congrFun hUU l) l₀
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
    simp only [← hφ, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← mul_assoc, ← Finset.sum_mul, hx, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
  rw [Matrix.submatrix_apply, pad3_entry]
  simp only [hψ, conj_juxt_adjoint_entry, hinv]
  rw [contract_unitary]
  simp only [habsψ, habsφ]
  rw [cable_entry]
  conv_rhs => rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [pad3_entry, facPass_entry, Matrix.conjTranspose_apply, star_sum, star_mul']
  simp only [Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [sum_seven_perm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring

theorem psiPad_entry (e : X ≃ X₁ × X₂) (j : Matrix (X₁ × X₂) X ℂ) (hj : ∀ r x, j r x = if e x = r then 1 else 0)
    (ψ : Matrix (Ht × X) (L × Ht) ℂ) (h : Ht) (a : X₁ × X₂) (l' : L) (h' : Ht) :
    (((1 : Matrix Ht Ht ℂ) ⊗ₖ j) * ψ) (h, a) (l', h') = ψ (h, e.symm a) (l', h') := by
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, hj, Fintype.sum_prod_type, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Equiv.apply_eq_iff_eq_symm_apply, mul_ite, mul_one, mul_zero]

theorem psiPad_rhs_entry (ψ₁ : Matrix (Ht × X₁) (L₁ × Ht) ℂ) (ψ₂ : Matrix (Ht × X₂) (L₂ × Ht) ℂ)
    (U : Matrix (L₁ × L₂) L ℂ) (h : Ht) (a : X₁ × X₂) (l' : L) (h' : Ht) :
    ((ψ₁ ⊗ₖ (1 : Matrix X₂ X₂ ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm *
        ((1 : Matrix L₁ L₁ ℂ) ⊗ₖ ψ₂).submatrix id (Equiv.prodAssoc _ _ _) * (U ⊗ₖ (1 : Matrix Ht Ht ℂ))) (h, a) (l', h') =
      ∑ p : L₁ × L₂, (∑ h'', ψ₁ (h, a.1) (p.1, h'') * ψ₂ (h'', a.2) (p.2, h')) * U p l' := by
  obtain ⟨a₁, a₂⟩ := a
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_mul]

theorem psiPair_entry (ψ₁ : Matrix (Ht × X₁) (L₁ × Ht) ℂ) (ψ₂ : Matrix (Ht × X₂) (L₂ × Ht) ℂ) (h : Ht)
    (a : X₁ × X₂) (p : L₁ × L₂) (h' : Ht) :
    ((ψ₁ ⊗ₖ (1 : Matrix X₂ X₂ ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm *
        ((1 : Matrix L₁ L₁ ℂ) ⊗ₖ ψ₂).submatrix id (Equiv.prodAssoc _ _ _)) (h, a) (p, h') =
      ∑ h'', ψ₁ (h, a.1) (p.1, h'') * ψ₂ (h'', a.2) (p.2, h') := by
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨p₁, p₂⟩ := p
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]

theorem right_absorb_entry {R' Lp : Type} [Fintype Lp] [DecidableEq Lp] (Ψ : Matrix R' (Lp × Ht) ℂ)
    (B : Matrix Lp Lp ℂ) (h : Ψ * (B ⊗ₖ (1 : Matrix Ht Ht ℂ)) = Ψ) (r : R') (p₀ : Lp) (h' : Ht) :
    ∑ p, Ψ r (p, h') * B p p₀ = Ψ r (p₀, h') := by
  have e := congrFun (congrFun h r) (p₀, h')
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
  exact e

theorem left_absorb_entry {C'' Lp : Type} [Fintype Lp] [DecidableEq Lp] (Φ : Matrix (Mt × Lp) C'' ℂ)
    (B : Matrix Lp Lp ℂ) (h : ((1 : Matrix Mt Mt ℂ) ⊗ₖ B) * Φ = Φ) (m : Mt) (q : Lp) (c : C'') :
    ∑ p, B q p * Φ (m, p) c = Φ (m, q) c := by
  have e := congrFun (congrFun h (m, q)) c
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero] at e
  exact e

end Generic

section Balance

variable {F : CodeFamily Bool} {N : ℕ} {sort : Fin N → Bool} {A B S Z : Type} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S] [Fintype Z] [DecidableEq Z]

/-- **A product over `𝒩` behind a first wire**, reassociated. -/
theorem one_kron_balance_assoc (r : (F.Tup sort → ℂ) → Matrix A A ℂ) (l : (F.Tup sort → ℂ) → Matrix B B ℂ) :
    (1 : Matrix Z Z ℂ) ⊗ₖ balanceWith sort r l =
      (balanceWith sort (fun η => (1 : Matrix Z Z ℂ) ⊗ₖ r η) l).submatrix (Equiv.prodAssoc Z A B).symm
        (Equiv.prodAssoc Z A B).symm := by
  ext ⟨z, a, b⟩ ⟨z', a', b'⟩
  simp only [balanceWith, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply,
    Equiv.prodAssoc_symm_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **A map that intertwines the right actions carries the product over the list algebra.** -/
theorem balanceWith_carry_left (ρ : Matrix S A ℂ) (r' : (F.Tup sort → ℂ) → Matrix S S ℂ)
    (r : (F.Tup sort → ℂ) → Matrix A A ℂ) (l : (F.Tup sort → ℂ) → Matrix B B ℂ)
    (h : ∀ g, r' (Pi.single g 1) * ρ = ρ * r (Pi.single g 1)) :
    balanceWith sort r' l * (ρ ⊗ₖ (1 : Matrix B B ℂ)) = (ρ ⊗ₖ (1 : Matrix B B ℂ)) * balanceWith sort r l := by
  simp only [balanceWith, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, h]

theorem submatrix_left_mul {A' B' C' D' : Type} [Fintype B'] (Am : Matrix A' B' ℂ) (Bm : Matrix B' C' ℂ)
    (f : D' → A') : (Am * Bm).submatrix f id = Am.submatrix f id * Bm := by
  ext i k
  simp [Matrix.mul_apply]

end Balance

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ} {sort : Fin (N + 1) → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]

/-- **`ψ` vanishes off the product over `𝒩`**: `ψ (r ⊗_𝒩 l_H) = ψ`, at a place. -/
theorem psi_mul_balance (hpc : IsPlace M sort pc) {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Λ : LiftAt (shoreKindCharts M) sort pc Xo cX) :
    Λ.ψ * balanceWith sort Λ.bim.r (adjLeft (Y := strType q [false]) (shoreFamily M) sort) = Λ.ψ := by
  obtain ⟨-, hr, -⟩ := isPlace_facts hpc
  set Bl := balanceWith sort Λ.bim.r (adjLeft (Y := strType q [false]) (shoreFamily M) sort) with hBl
  set Q := (1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ legHs (shoreKindCharts M) sort pc with hQ
  have hidem : Bl * Bl = Bl := balanceWith_idem Λ.bim.isRightActionOf (isLeftActionOf_adjLeft (sort := sort))
  have hQi : Q * Q = Q := by rw [hQ, ← Matrix.mul_kronecker_mul, Matrix.one_mul, (hr _ _).1]
  have hcomm : Q * Bl = Bl * Q := by
    rw [hQ, hBl]
    exact balanceWith_commute_right (fun η => (adjLeft_adjRight_comm (shoreFamily M) sort
      ((shoreKindCharts M).strCarrier [false]) η pc).symm)
  have hsrc : Λ.ψᴴ * Λ.ψ = Bl * Q := Λ.ψ_source
  have hG : (Bl * Q) * (Bl * Q) = Bl * Q := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q, hcomm, Matrix.mul_assoc, hQi, ← Matrix.mul_assoc, hidem]
  have h1 : Λ.ψ * (Bl * Q) = Λ.ψ := mul_balance_of_gram _ _ hsrc hG
  calc Λ.ψ * Bl = Λ.ψ * (Bl * Q) * Bl := by rw [h1]
    _ = Λ.ψ * (Bl * Q) := by
        rw [Matrix.mul_assoc Λ.ψ, Matrix.mul_assoc Bl, hcomm, ← Matrix.mul_assoc Bl Bl Q, hidem]
    _ = Λ.ψ := h1

/-- **The padding `ψ` of a product lift absorbs the product over `𝒩`.** -/
theorem psiPad_absorb (hpc : IsPlace M sort pc) {Xo₁ Xo₂ : Type} [Fintype Xo₁] [DecidableEq Xo₁] [Fintype Xo₂]
    [DecidableEq Xo₂]
    {cX₁ : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo₁) (Xo₁ × (G × strType q (padded T))) ℂ}
    {cX₂ : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo₂) (Xo₂ × (G × strType q (padded T))) ℂ}
    (Λ₁ : LiftAt (shoreKindCharts M) sort pc Xo₁ cX₁) (Λ₂ : LiftAt (shoreKindCharts M) sort pc Xo₂ cX₂) :
    (Λ₁.ψ ⊗ₖ (1 : Matrix Xo₂ Xo₂ ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm *
        ((1 : Matrix Λ₁.L Λ₁.L ℂ) ⊗ₖ Λ₂.ψ).submatrix id (Equiv.prodAssoc _ _ _) *
        (balanceWith sort Λ₁.bim.r Λ₂.bim.l ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      (Λ₁.ψ ⊗ₖ (1 : Matrix Xo₂ Xo₂ ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm *
        ((1 : Matrix Λ₁.L Λ₁.L ℂ) ⊗ₖ Λ₂.ψ).submatrix id (Equiv.prodAssoc _ _ _) := by
  have e1 : balanceWith sort Λ₁.bim.r Λ₂.bim.l ⊗ₖ (1 : Matrix Gh Gh ℂ) =
      (balanceWith sort Λ₁.bim.r (fun η => Λ₂.bim.l η ⊗ₖ (1 : Matrix Gh Gh ℂ))).submatrix
        (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) := by
    rw [← balanceWith_kron_one_assoc, Matrix.submatrix_submatrix]
    simp
  have e2 : ((1 : Matrix Λ₁.L Λ₁.L ℂ) ⊗ₖ Λ₂.ψ) * balanceWith sort Λ₁.bim.r (fun η => Λ₂.bim.l η ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      balanceWith sort Λ₁.bim.r (fun η => adjLeft (Y := strType q [false]) (shoreFamily M) sort η ⊗ₖ
        (1 : Matrix Xo₂ Xo₂ ℂ)) * ((1 : Matrix Λ₁.L Λ₁.L ℂ) ⊗ₖ Λ₂.ψ) :=
    balanceWith_intertwine_right Λ₁.bim.r _ _ Λ₂.ψ fun g => Λ₂.ψ_left _
  have e3 : balanceWith sort Λ₁.bim.r (fun η => adjLeft (Y := strType q [false]) (shoreFamily M) sort η ⊗ₖ
        (1 : Matrix Xo₂ Xo₂ ℂ)) =
      (balanceWith sort Λ₁.bim.r (adjLeft (Y := strType q [false]) (shoreFamily M) sort) ⊗ₖ
        (1 : Matrix Xo₂ Xo₂ ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm :=
    (balanceWith_kron_one_assoc _ _).symm
  rw [e1, Matrix.mul_assoc, Matrix.submatrix_mul_equiv, e2, ← mul_submatrix_id_right, ← Matrix.mul_assoc, e3,
    Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul, psi_mul_balance hpc Λ₁]

/-- **The padding `φ` of a product lift lands in the product over `𝒩`.** -/
theorem phiPad_absorb (hpc : IsPlace M sort pc) {Xo₁ Xo₂ : Type} [Fintype Xo₁] [DecidableEq Xo₁] [Fintype Xo₂]
    [DecidableEq Xo₂]
    {cX₁ : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo₁) (Xo₁ × (G × strType q (padded T))) ℂ}
    {cX₂ : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo₂) (Xo₂ × (G × strType q (padded T))) ℂ}
    (P₁ : PlaceLift (M := M) (sort := sort) (pc := pc) Xo₁ cX₁) (P₂ : PlaceLift (M := M) (sort := sort) (pc := pc) Xo₂ cX₂) :
    ((1 : Matrix Gm Gm ℂ) ⊗ₖ balanceWith sort P₁.Λ.bim.r P₂.Λ.bim.l) *
        ((P₁.Λ.φ ⊗ₖ (1 : Matrix P₂.Λ.L P₂.Λ.L ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id *
          ((1 : Matrix Xo₁ Xo₁ ℂ) ⊗ₖ P₂.Λ.φ).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)) =
      (P₁.Λ.φ ⊗ₖ (1 : Matrix P₂.Λ.L P₂.Λ.L ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id *
        ((1 : Matrix Xo₁ Xo₁ ℂ) ⊗ₖ P₂.Λ.φ).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) := by
  obtain ⟨hl, -, -⟩ := isPlace_facts hpc
  have hP := (hl (strType q [true])).1
  have e1 := one_kron_balance_assoc (Z := Gm) P₁.Λ.bim.r P₂.Λ.bim.l (sort := sort)
  have e2 : balanceWith sort (fun η => (1 : Matrix Gm Gm ℂ) ⊗ₖ P₁.Λ.bim.r η) P₂.Λ.bim.l *
      (P₁.Λ.φ ⊗ₖ (1 : Matrix P₂.Λ.L P₂.Λ.L ℂ)) =
      (P₁.Λ.φ ⊗ₖ (1 : Matrix P₂.Λ.L P₂.Λ.L ℂ)) *
        balanceWith sort (fun η => (1 : Matrix Xo₁ Xo₁ ℂ) ⊗ₖ
          adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) η) P₂.Λ.bim.l :=
    balanceWith_carry_left _ _ _ _ fun g => (P₁.Λ.φ_right _).symm
  have e3 := one_kron_balance_assoc (Z := Xo₁)
    (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true])) P₂.Λ.bim.l (sort := sort)
  have e3' : balanceWith sort (fun η => (1 : Matrix Xo₁ Xo₁ ℂ) ⊗ₖ
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) η) P₂.Λ.bim.l =
      ((1 : Matrix Xo₁ Xo₁ ℂ) ⊗ₖ balanceWith sort
        (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true])) P₂.Λ.bim.l).submatrix
        (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) := by
    rw [e3, Matrix.submatrix_submatrix]; simp
  rw [e1, ← Matrix.mul_assoc, Matrix.submatrix_mul_equiv, e2, submatrix_left_mul, Matrix.mul_assoc, e3',
    Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul, balance_mul_phi P₂ hP]

/-- **(8b) The padding of a passage through a product lift is the passage of the two wires one after the
other**, at the lifts of the shores. -/
theorem secondPassRaw_append (hpc : IsPlace M sort pc) {Xo₁ Xo₂ Xo₁₂ Ut : Type} [Fintype Xo₁] [DecidableEq Xo₁]
    [Fintype Xo₂] [DecidableEq Xo₂] [Fintype Xo₁₂] [DecidableEq Xo₁₂] [Fintype Ut] [DecidableEq Ut]
    {cX₁ : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo₁) (Xo₁ × (G × strType q (padded T))) ℂ}
    {cX₂ : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo₂) (Xo₂ × (G × strType q (padded T))) ℂ}
    {cX₁₂ : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo₁₂) (Xo₁₂ × (G × strType q (padded T))) ℂ}
    (P₁ : PlaceLift (M := M) (sort := sort) (pc := pc) Xo₁ cX₁) (P₂ : PlaceLift (M := M) (sort := sort) (pc := pc) Xo₂ cX₂)
    (P₁₂ : PlaceLift (M := M) (sort := sort) (pc := pc) Xo₁₂ cX₁₂) (e : Xo₁₂ ≃ Xo₁ × Xo₂)
    (j : Matrix (Xo₁ × Xo₂) Xo₁₂ ℂ) (hj : ∀ r x, j r x = if e x = r then 1 else 0)
    (U : Matrix (P₁.Λ.L × P₂.Λ.L) P₁₂.Λ.L ℂ) (hU : IsProductLift P₁ P₂ P₁₂ j U)
    (u₁ : Matrix (P₁.Λ.L × Ut) (Ut × P₁.Λ.L) ℂ) (u₂ : Matrix (P₂.Λ.L × Ut) (Ut × P₂.Λ.L) ℂ) :
    (secondPassRaw P₁₂.Λ ((Uᴴ ⊗ₖ (1 : Matrix Ut Ut ℂ)) * facPass u₁ u₂ * ((1 : Matrix Ut Ut ℂ) ⊗ₖ U))).submatrix
        (fun z => (z.1, e.symm z.2)) (fun z => (e.symm z.1, z.2)) =
      successiveCablePassage (secondPassRaw P₁.Λ u₁) (secondPassRaw P₂.Λ u₂) := by
  obtain ⟨hUU, hUb, -, -, -, hφc, hψc⟩ := hU
  unfold secondPassRaw
  refine pad_product_cable P₁.Λ.ψ P₂.Λ.ψ P₁₂.Λ.ψ P₁.Λ.φ P₂.Λ.φ P₁₂.Λ.φ U e u₁ u₂ hUU ?_ ?_ ?_ ?_
  · intro h a l' h'
    have k := congrFun (congrFun hψc (h, a)) (l', h')
    rw [psiPad_entry e j hj, psiPad_rhs_entry] at k
    exact k
  · intro m p b m'
    have k := congrFun (congrFun hφc (m, p)) (e (e.symm b), m')
    rw [prodPad_entry e j hj U P₁₂.Λ.φ m p (e.symm b) m', prodPad_rhs_entry, e.apply_symm_apply] at k
    exact k
  · intro h a q h'
    have k := right_absorb_entry _ _ (psiPad_absorb hpc P₁.Λ P₂.Λ) (h, a) q h'
    simp only [psiPair_entry] at k
    rw [hUb]
    exact k
  · intro m q b m'
    have k := left_absorb_entry _ _ (phiPad_absorb hpc P₁ P₂) m q (b, m')
    simp only [prodPad_rhs_entry] at k
    rw [hUb]
    exact k

end Shores

end SymPlGH.Paper.Section15Steps
