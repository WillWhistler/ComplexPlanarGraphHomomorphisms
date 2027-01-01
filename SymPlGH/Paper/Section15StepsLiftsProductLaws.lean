module

public import SymPlGH.Core.SupportedFrobeniusProduct
public import SymPlGH.Paper.Section15StepsLiftsProductLift
public import SymPlGH.Paper.Section15StepsLiftsBalance
public import SymPlGH.Paper.Section15StepsLiftsRuleL5Padding
public import SymPlGH.Paper.Section15StepsLiftsCrossJuxt
public import SymPlGH.Paper.Section15StepsLiftsStringLiftBlocks
public import SymPlGH.Paper.Section15StepsLiftsHostSandwich
public import SymPlGH.Paper.Section15StepsLiftsOfMaps
public import SymPlGH.Paper.Section15StepsLiftsUnique
public import SymPlGH.Paper.Section15StepsLiftsWireCross
public import SymPlGH.Paper.Section15StepsLiftsSecondWayString
public import SymPlGH.Paper.Section15StepsListStar
public import SymPlGH.Paper.Section15StepsLiftsPassing

/-!
# Section 15.11, Lemma 15.67: the laws of a product lifted to a place

For lifts `Y` of an object `X` of grade zero and `Y₂` of `X ⊗ X` at a place, with the identification `U` of `Y₂` with
the product `Y ⊗_𝒩 Y` over the lists (rule (L2)) and the lift `m^♮` of a product `m : X ⊗ X → X`, the product
`m̲ = m^♮ U^*` on `Y` has the laws of `m`: lifting respects composition, adjoints and juxtaposition; a lifted map
commutes with the projection `π_= = U U^*` at a junction; and a map out of a lift is determined by its padding
(`cancel_phi`, `cancel_psi`). So

  `m̲ m̲^* = (m m^*)^♮`,   `m̲ (m̲ ⊗ 1) = (m (m ⊗ 1))^♮ π_=^{(3)}`,   `m̲^* m̲ = (m^* m)^♮ π_=`,

and the same with the factors in the other order, with `π_=^{(3)}` the projection onto the part where the three
pairs of labels are equal (the range of `(1 ⊗ U) U₃`, `U₃` the identification for `X ⊗ (X ⊗ X)`). For a lifted vector
`b` of a vector `w`, `π_= (x ⊗ b 𝟙)` is `1 ⊗_𝒩 b` applied to `x` and `π_= (b 𝟙 ⊗ x)` is `b ⊗_𝒩 1` applied to `x`, read
on the paddings: through `φ` on the right (it carries the right action), through `ψ` on the left (it carries the
left action). So `b 𝟙` is a unit for `m̲` when `w` is one for `m`.

* `padProd`, `padProdPsi`: the paddings `(φ₁ ⊗ 1)(1 ⊗ φ₂)` and `(ψ₁ ⊗ 1)(1 ⊗ ψ₂)` of a product of two lifts, with
  their rules (`padProd_one_kron`, `padProd_mul_kron`, `padProd_assoc`, `padProd_multiplyFirstPair`,
  `padProd_rightUnit`, `padProdPsi_leftUnit`).
* `productLift_phi_one`, `productLift_psi_one`, `productLift_adj_left`, `productLift_adj_right`: the identification
  of the lift of a juxtaposition by the identity.
* `liftedProduct_special`, `liftedProduct_assoc`, `liftedProduct_frobenius`, `liftedProduct_rightUnit`,
  `liftedProduct_leftUnit`: **the laws of the lifted product**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Padding

variable {Mt L₁ L₂ L₃ X₁ X₂ X₃ Lo₁ Lo₂ Y₁ Y₂ : Type} [Fintype Mt] [DecidableEq Mt] [Fintype L₁] [DecidableEq L₁]
  [Fintype L₂] [DecidableEq L₂] [Fintype L₃] [DecidableEq L₃] [Fintype X₁] [DecidableEq X₁] [Fintype X₂]
  [DecidableEq X₂] [Fintype X₃] [DecidableEq X₃] [Fintype Lo₁] [DecidableEq Lo₁] [Fintype Lo₂] [DecidableEq Lo₂]
  [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]

/-- **The padding of a product of two lifts**: `(φ₁ ⊗ 1)(1 ⊗ φ₂) : X₁ X₂ M → X₁ M L₂ → M L₁ L₂`. -/
def padProd (φ₁ : Matrix (Mt × L₁) (X₁ × Mt) ℂ) (φ₂ : Matrix (Mt × L₂) (X₂ × Mt) ℂ) :
    Matrix (Mt × (L₁ × L₂)) ((X₁ × X₂) × Mt) ℂ :=
  Matrix.of fun p r => ∑ a, φ₁ (p.1, p.2.1) (r.1.1, a) * φ₂ (a, p.2.2) (r.1.2, r.2)

/-- Maps of the two lifts pass the padding of the product. -/
theorem padProd_one_kron (φ₁ : Matrix (Mt × L₁) (X₁ × Mt) ℂ) (φ₂ : Matrix (Mt × L₂) (X₂ × Mt) ℂ)
    (A : Matrix Lo₁ L₁ ℂ) (B : Matrix Lo₂ L₂ ℂ) :
    (1 : Matrix Mt Mt ℂ) ⊗ₖ (A ⊗ₖ B) * padProd φ₁ φ₂ =
      padProd ((1 : Matrix Mt Mt ℂ) ⊗ₖ A * φ₁) ((1 : Matrix Mt Mt ℂ) ⊗ₖ B * φ₂) := by
  ext ⟨m, a, b⟩ ⟨⟨x₁, x₂⟩, m'⟩
  simp only [padProd, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs => enter [2, y]; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Maps of the two objects pass the padding of the product. -/
theorem padProd_mul_kron (φ₁ : Matrix (Mt × L₁) (X₁ × Mt) ℂ) (φ₂ : Matrix (Mt × L₂) (X₂ × Mt) ℂ)
    (f : Matrix X₁ Y₁ ℂ) (g : Matrix X₂ Y₂ ℂ) :
    padProd φ₁ φ₂ * ((f ⊗ₖ g) ⊗ₖ (1 : Matrix Mt Mt ℂ)) =
      padProd (φ₁ * (f ⊗ₖ (1 : Matrix Mt Mt ℂ))) (φ₂ * (g ⊗ₖ (1 : Matrix Mt Mt ℂ))) := by
  ext ⟨m, a, b⟩ ⟨⟨y₁, y₂⟩, m'⟩
  simp only [padProd, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs => enter [2, y]; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The padding of a product of three lifts is associative.** -/
theorem padProd_assoc (φ₁ : Matrix (Mt × L₁) (X₁ × Mt) ℂ) (φ₂ : Matrix (Mt × L₂) (X₂ × Mt) ℂ)
    (φ₃ : Matrix (Mt × L₃) (X₃ × Mt) ℂ) :
    padProd φ₁ (padProd φ₂ φ₃) = (padProd (padProd φ₁ φ₂) φ₃).submatrix
      (Equiv.prodCongr (Equiv.refl Mt) (Equiv.prodAssoc L₁ L₂ L₃).symm)
      (Equiv.prodCongr (Equiv.prodAssoc X₁ X₂ X₃).symm (Equiv.refl Mt)) := by
  ext ⟨m, a, b, c⟩ ⟨⟨x₁, x₂, x₃⟩, m'⟩
  simp only [padProd, Matrix.of_apply, Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, id,
    Prod.map, Equiv.prodAssoc_symm_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem padProd_one (φ₁ : Matrix (Mt × L₁) (X₁ × Mt) ℂ) : (1 : Matrix Mt Mt ℂ) ⊗ₖ (1 : Matrix L₁ L₁ ℂ) * φ₁ = φ₁ := by
  rw [Matrix.one_kronecker_one, Matrix.one_mul]

theorem padProd_one' (φ₁ : Matrix (Mt × L₁) (X₁ × Mt) ℂ) : φ₁ * ((1 : Matrix X₁ X₁ ℂ) ⊗ₖ (1 : Matrix Mt Mt ℂ)) = φ₁ := by
  rw [Matrix.one_kronecker_one, Matrix.mul_one]

/-- `1 ⊗ N` with the columns of `N` relabelled. -/
theorem one_kron_submatrix_cols {A B C' : Type} (Nx : Matrix A B ℂ) (e : C' ≃ B) :
    (1 : Matrix Mt Mt ℂ) ⊗ₖ Nx.submatrix id e =
      ((1 : Matrix Mt Mt ℂ) ⊗ₖ Nx).submatrix id (Equiv.prodCongr (Equiv.refl Mt) e) := by
  ext ⟨m, a⟩ ⟨m', c⟩
  simp

/-- The padding of `f ⊗ 1` beside a third object, reassociated: `multiplyFirstPair f ⊗ 1`. -/
theorem multiplyFirstPair_kron_one_eq (f : Matrix X₁ (X₁ × X₁) ℂ) :
    ((f ⊗ₖ (1 : Matrix X₁ X₁ ℂ)) ⊗ₖ (1 : Matrix Mt Mt ℂ)).submatrix id
        (Equiv.prodCongr (Equiv.prodAssoc X₁ X₁ X₁).symm (Equiv.refl Mt)) =
      multiplyFirstPair f ⊗ₖ (1 : Matrix Mt Mt ℂ) := by
  ext ⟨⟨a, b⟩, m⟩ ⟨⟨x, y, z⟩, m'⟩
  simp [multiplyFirstPair]

/-- `1 ⊗ (A B) = (1 ⊗ A)(1 ⊗ B)`. -/
theorem one_kron_mul_split {A B C' : Type} [Fintype B] (Ax : Matrix A B ℂ) (Bx : Matrix B C' ℂ) :
    (1 : Matrix Mt Mt ℂ) ⊗ₖ (Ax * Bx) = ((1 : Matrix Mt Mt ℂ) ⊗ₖ Ax) * ((1 : Matrix Mt Mt ℂ) ⊗ₖ Bx) := by
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- **The padding of `multiplyFirstPair`**: if `(1 ⊗ A) φ_Π = φ (f ⊗ 1)`, then
`(1 ⊗ (A ⊗ 1)) (φ ⊗ φ_Π) = φ_Π ((f ⊗ 1) ⊗ 1)`, reassociated. -/
theorem padProd_multiplyFirstPair (φ : Matrix (Mt × L₁) (X₁ × Mt) ℂ) (A : Matrix L₁ (L₁ × L₁) ℂ)
    (f : Matrix X₁ (X₁ × X₁) ℂ)
    (h : (1 : Matrix Mt Mt ℂ) ⊗ₖ A * padProd φ φ = φ * (f ⊗ₖ (1 : Matrix Mt Mt ℂ))) :
    (1 : Matrix Mt Mt ℂ) ⊗ₖ multiplyFirstPair A * padProd φ (padProd φ φ) =
      padProd φ φ * (multiplyFirstPair f ⊗ₖ (1 : Matrix Mt Mt ℂ)) := by
  rw [padProd_assoc, ← multiplyFirstPair_kron_one_eq, mul_submatrix_id_right]
  unfold multiplyFirstPair
  rw [one_kron_submatrix_cols, Matrix.submatrix_mul_equiv, padProd_one_kron, padProd_one, h,
    ← padProd_one' φ, ← padProd_mul_kron, padProd_one']

/-- **The padding of `1 ⊗ A`**: if `(1 ⊗ A) φ_Π = φ (f ⊗ 1)`, then `(1 ⊗ (1 ⊗ A)) (φ ⊗ φ_Π) = φ_Π ((1 ⊗ f) ⊗ 1)`. -/
theorem padProd_one_kron_right (φ : Matrix (Mt × L₁) (X₁ × Mt) ℂ) (A : Matrix Lo₁ (L₁ × L₁) ℂ)
    (f : Matrix X₁ (X₁ × X₁) ℂ) (φ' : Matrix (Mt × Lo₁) (X₁ × Mt) ℂ)
    (h : (1 : Matrix Mt Mt ℂ) ⊗ₖ A * padProd φ φ = φ' * (f ⊗ₖ (1 : Matrix Mt Mt ℂ))) :
    (1 : Matrix Mt Mt ℂ) ⊗ₖ ((1 : Matrix L₁ L₁ ℂ) ⊗ₖ A) * padProd φ (padProd φ φ) =
      padProd φ φ' * (((1 : Matrix X₁ X₁ ℂ) ⊗ₖ f) ⊗ₖ (1 : Matrix Mt Mt ℂ)) := by
  rw [padProd_one_kron, padProd_one, h, padProd_mul_kron, padProd_one']

/-- **The padding of `1 ⊗ B`**, for a map `B` into a product: if `(1 ⊗ B) φ = φ_Π (k ⊗ 1)`, then
`(1 ⊗ (1 ⊗ B)) φ_Π = (φ ⊗ φ_Π) ((1 ⊗ k) ⊗ 1)`. -/
theorem padProd_one_kron_into (φ : Matrix (Mt × L₁) (X₁ × Mt) ℂ) (B : Matrix (L₁ × L₁) L₁ ℂ)
    (k : Matrix (X₁ × X₁) X₁ ℂ)
    (h : (1 : Matrix Mt Mt ℂ) ⊗ₖ B * φ = padProd φ φ * (k ⊗ₖ (1 : Matrix Mt Mt ℂ))) :
    (1 : Matrix Mt Mt ℂ) ⊗ₖ ((1 : Matrix L₁ L₁ ℂ) ⊗ₖ B) * padProd φ φ =
      padProd φ (padProd φ φ) * (((1 : Matrix X₁ X₁ ℂ) ⊗ₖ k) ⊗ₖ (1 : Matrix Mt Mt ℂ)) := by
  rw [padProd_one_kron, padProd_one, h, padProd_mul_kron, padProd_one']

/-- A column beside a map: `(A ⊗ v)(m', l; m) = A(m', m) v(l)`. -/
def padColumn {L : Type} (A : Matrix Mt Mt ℂ) (v : L → ℂ) : Matrix (Mt × L) Mt ℂ :=
  Matrix.of fun q m => A q.1 m * v q.2

/-- The insertion `x ↦ v ⊗ x` of a vector beside the leg. -/
def vecIns {X : Type} (v : X → ℂ) : Matrix (X × Mt) Mt ℂ :=
  Matrix.of fun p m => v p.1 * if p.2 = m then (1 : ℂ) else 0

/-- **The unit on the right, read on the padding**: if `φ (w ⊗ 1) = ∑_p c_p (Z_p ⊗ S_p u)` and
`φ (1 ⊗ Z_p) = (1 ⊗ R_p) φ`, then `(1 ⊗ (∑_p c_p (R_p ⊗ S_p)) (1 ⊗ u)) φ = φ_Π ((1 ⊗ w) ⊗ 1)`. -/
theorem padProd_rightUnit {ι : Type} [Fintype ι] (φ : Matrix (Mt × L₁) (X₁ × Mt) ℂ) (w : X₁ → ℂ) (u : L₁ → ℂ)
    (c : ι → ℂ) (Z : ι → Matrix Mt Mt ℂ) (R S : ι → Matrix L₁ L₁ ℂ)
    (hQ : φ * vecIns w = ∑ p, c p • padColumn (Z p) (S p *ᵥ u))
    (hZ : ∀ p, φ * ((1 : Matrix X₁ X₁ ℂ) ⊗ₖ Z p) = (1 : Matrix Mt Mt ℂ) ⊗ₖ R p * φ) :
    (1 : Matrix Mt Mt ℂ) ⊗ₖ ((∑ p, c p • (R p ⊗ₖ S p)) * insertRightUnit (Matrix.of fun l (_ : Unit) => u l)) * φ =
      padProd φ φ * (insertRightUnit (Matrix.of fun x (_ : Unit) => w x) ⊗ₖ (1 : Matrix Mt Mt ℂ)) := by
  ext ⟨m₁, l₁, l₂⟩ ⟨x, m⟩
  have hQe : ∀ a l, ∑ x', φ (a, l) (x', m) * w x' = ∑ p, c p * (Z p a m * (S p *ᵥ u) l) := by
    intro a l
    have k := congrFun (congrFun hQ (a, l)) m
    simp only [vecIns, padColumn, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at k
    exact k
  have hZe : ∀ p, ∑ a, φ (m₁, l₁) (x, a) * Z p a m = ∑ k, R p l₁ k * φ (m₁, k) (x, m) := by
    intro p
    have k := congrFun (congrFun (hZ p) (m₁, l₁)) (x, m)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul,
      zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero] at k
    exact k
  simp only [padProd, insertRightUnit, Matrix.mul_apply, Matrix.of_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero, id, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have e1 : (∑ x₁, (∑ a, φ (m₁, l₁) (x, a) * φ (a, l₂) (x₁, m)) * w x₁) =
      ∑ p, c p * (S p *ᵥ u) l₂ * ∑ a, φ (m₁, l₁) (x, a) * Z p a m := by
    calc (∑ x₁, (∑ a, φ (m₁, l₁) (x, a) * φ (a, l₂) (x₁, m)) * w x₁)
        = ∑ a, φ (m₁, l₁) (x, a) * ∑ x₁, φ (a, l₂) (x₁, m) * w x₁ := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
          simp only [hQe, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [e1]
  simp only [hZe, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => enter [2, y]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The padding `(ψ₁ ⊗ 1)(1 ⊗ ψ₂) : L₁ L₂ H → L₁ H X₂ → H X₁ X₂` of a product of two lifts.** -/
def padProdPsi (ψ₁ : Matrix (Mt × X₁) (L₁ × Mt) ℂ) (ψ₂ : Matrix (Mt × X₂) (L₂ × Mt) ℂ) :
    Matrix (Mt × (X₁ × X₂)) ((L₁ × L₂) × Mt) ℂ :=
  Matrix.of fun p r => ∑ h, ψ₁ (p.1, p.2.1) (r.1.1, h) * ψ₂ (h, p.2.2) (r.1.2, r.2)

/-- **The unit on the left, read on the padding `ψ`**: if `ψ` carries `R_p` to `Z_p`, fixes `H`, and
`∑_p c_p ψ (S_p u ⊗ Z_p) = w ⊗ H`, then `ψ_Π ((∑_p c_p (S_p ⊗ R_p)) (u ⊗ 1) ⊗ 1) = (1 ⊗ (w ⊗ 1)) ψ`. -/
theorem padProdPsi_leftUnit {ι : Type} [Fintype ι] (ψ : Matrix (Mt × X₁) (L₁ × Mt) ℂ) (w : X₁ → ℂ) (u : L₁ → ℂ)
    (c : ι → ℂ) (Z : ι → Matrix Mt Mt ℂ) (S R : ι → Matrix L₁ L₁ ℂ) (H : Matrix Mt Mt ℂ)
    (hQ : ∀ h x h', ∑ p, c p * ∑ h₁, (∑ l, ψ (h, x) (l, h₁) * (S p *ᵥ u) l) * Z p h₁ h' = w x * H h h')
    (hZ : ∀ p, ψ * (R p ⊗ₖ (1 : Matrix Mt Mt ℂ)) = (Z p ⊗ₖ (1 : Matrix X₁ X₁ ℂ)) * ψ)
    (hH : (H ⊗ₖ (1 : Matrix X₁ X₁ ℂ)) * ψ = ψ) :
    padProdPsi ψ ψ * (((∑ p, c p • (S p ⊗ₖ R p)) * insertLeftUnit (Matrix.of fun l (_ : Unit) => u l)) ⊗ₖ
        (1 : Matrix Mt Mt ℂ)) =
      (1 : Matrix Mt Mt ℂ) ⊗ₖ insertLeftUnit (Matrix.of fun x (_ : Unit) => w x) * ψ := by
  ext ⟨h, x₁, x₂⟩ ⟨l, h₀⟩
  have hZe : ∀ p h₁, ∑ k, ψ (h₁, x₂) (k, h₀) * R p k l = ∑ h', Z p h₁ h' * ψ (h', x₂) (l, h₀) := by
    intro p h₁
    have k := congrFun (congrFun (hZ p) (h₁, x₂)) (l, h₀)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul,
      zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero] at k
    exact k
  have hHe : ∑ h', H h h' * ψ (h', x₂) (l, h₀) = ψ (h, x₂) (l, h₀) := by
    have k := congrFun (congrFun hH (h, x₂)) (l, h₀)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul,
      zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero] at k
    exact k
  simp only [padProdPsi, insertLeftUnit, Matrix.mul_apply, Matrix.of_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero, id, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← hHe, Finset.mul_sum]
  simp only [← mul_assoc, ← hQ]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs => enter [2, v0]; rw [Finset.sum_comm]
  conv_rhs => enter [2, v0, 2, v1]; rw [Finset.sum_comm]
  conv_rhs => enter [2, v0, 2, v1, 2, v2]; rw [Finset.sum_comm]
  have eR : ∀ p h₁ k₁ j, ∑ h', c p * (ψ (h, x₁) (k₁, h₁) * (S p k₁ j * u j) * Z p h₁ h') * ψ (h', x₂) (l, h₀) =
      ∑ k₂, c p * ψ (h, x₁) (k₁, h₁) * S p k₁ j * u j * (ψ (h₁, x₂) (k₂, h₀) * R p k₂ l) := by
    intro p h₁ k₁ j
    rw [← Finset.mul_sum, hZe p h₁, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [eR]
  conv_rhs => enter [2, v0]; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs => enter [2, v0, 2, v1, 2, v2]; rw [Finset.sum_comm]
  conv_rhs => enter [2, v0, 2, v1]; rw [Finset.sum_comm]
  conv_rhs => enter [2, v0]; rw [Finset.sum_comm]
  conv_rhs => enter [2, v0, 2, v1, 2, v2]; rw [Finset.sum_comm]
  conv_rhs => enter [2, v0, 2, v1]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **A product over `𝒩` applied to the insertion of a lifted vector**, as a sum of columns beside maps. -/
theorem balance_colIns {ι G' : Type} [Fintype ι] [Fintype G'] [DecidableEq G'] (c : ι → ℂ) (A : ι → Matrix Mt Mt ℂ)
    (S : ι → Matrix L₁ L₁ ℂ) (bb : Matrix L₁ G' ℂ) (Lg : Matrix Mt Mt ℂ) :
    (∑ p, c p • (A p ⊗ₖ S p)) * ((1 : Matrix Mt Mt ℂ) ⊗ₖ bb) *
        (Matrix.of fun (p : Mt × G') (m : Mt) => if p.1 = m then (1 : ℂ) else 0) * Lg =
      ∑ p, c p • padColumn (A p * Lg) (S p *ᵥ (bb *ᵥ fun _ => 1)) := by
  ext ⟨a, l⟩ m
  simp only [padColumn, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => enter [2, v0, 2, v1]; rw [Finset.sum_comm]
  conv_rhs => enter [2, v0]; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs => enter [2, v0, 2, v1]; rw [Finset.sum_comm]
  conv_rhs => enter [2, v0]; rw [Finset.sum_comm]
  conv_rhs => enter [2, v0, 2, v1]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

/-- **The padding `ψ` applied to a product over `𝒩` and the insertion of a lifted vector**, entry by entry. -/
theorem psi_balance_rowIns_apply {ι G' : Type} [Fintype ι] [Fintype G'] [DecidableEq G']
    (ψ : Matrix (Mt × X₁) (L₁ × Mt) ℂ) (c : ι → ℂ) (S : ι → Matrix L₁ L₁ ℂ) (Z : ι → Matrix Mt Mt ℂ)
    (bb : Matrix L₁ G' ℂ) (h : Mt) (x : X₁) (h' : Mt) :
    (ψ * ((∑ p, c p • (S p ⊗ₖ Z p)) * (bb ⊗ₖ (1 : Matrix Mt Mt ℂ))) *
        (Matrix.of fun (p : G' × Mt) (h'' : Mt) => if p.2 = h'' then (1 : ℂ) else 0)) (h, x) h' =
      ∑ p, c p * ∑ h₁, (∑ l, ψ (h, x) (l, h₁) * (S p *ᵥ (bb *ᵥ fun _ => 1)) l) * Z p h₁ h' := by
  simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => enter [2, v0, 2, v1, 2, v2]; rw [Finset.sum_comm]
  conv_rhs => enter [2, v0, 2, v1]; rw [Finset.sum_comm]
  conv_rhs => enter [2, v0]; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs => enter [2, v0, 2, v1]; rw [Finset.sum_comm]
  conv_rhs => enter [2, v0]; rw [Finset.sum_comm]
  conv_rhs => enter [2, v0, 2, v1]; rw [Finset.sum_comm]
  conv_rhs => enter [2, v0, 2, v1, 2, v2]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem rowIns_mul_apply (w : X₁ → ℂ) (H : Matrix Mt Mt ℂ) (h : Mt) (x : X₁) (h' : Mt) :
    ((Matrix.of fun (p : Mt × X₁) (h'' : Mt) => (if p.1 = h'' then (1 : ℂ) else 0) * w p.2) * H) (h, x) h' =
      w x * H h h' := by
  simp only [Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

end Padding

section Lifts

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ} {sort : Fin (N + 1) → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]

variable {Xo Xo' : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Xo'] [DecidableEq Xo']
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo) (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cX' : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo') (Xo' × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cX₂ : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × (Xo × Xo')) ((Xo × Xo') × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX} {Y' : PlaceLift (M := M) (sort := sort) (pc := pc) Xo' cX'}
  {Y₂ : PlaceLift (M := M) (sort := sort) (pc := pc) (Xo × Xo') cX₂} {U : Matrix (Y.Λ.L × Y'.Λ.L) Y₂.Λ.L ℂ}

/-- The padding of the lift of a juxtaposition by the identity is the padding of the product of the lifts. -/
theorem productLift_phi_one (hU : IsProductLift Y Y' Y₂ (1 : Matrix (Xo × Xo') (Xo × Xo') ℂ) U) :
    (1 : Matrix Gm Gm ℂ) ⊗ₖ U * Y₂.Λ.φ = padProd Y.Λ.φ Y'.Λ.φ := by
  have k := hU.2.2.2.2.2.1
  rw [← prodPhi_eq_kron, Matrix.conjTranspose_one, Matrix.one_kronecker_one, Matrix.mul_one] at k
  exact k

theorem productLift_phi_one_adj (hU : IsProductLift Y Y' Y₂ (1 : Matrix (Xo × Xo') (Xo × Xo') ℂ) U) :
    (1 : Matrix Gm Gm ℂ) ⊗ₖ Uᴴ * padProd Y.Λ.φ Y'.Λ.φ = Y₂.Λ.φ := by
  rw [← productLift_phi_one hU, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hU.1,
    Matrix.one_kronecker_one, Matrix.one_mul]

theorem productLift_psi_one (hU : IsProductLift Y Y' Y₂ (1 : Matrix (Xo × Xo') (Xo × Xo') ℂ) U) :
    Y₂.Λ.ψ = prodPsi Y Y' * (U ⊗ₖ (1 : Matrix Gh Gh ℂ)) := by
  have k := hU.2.2.2.2.2.2
  rw [← prodPsi_eq_kron, Matrix.one_kronecker_one, Matrix.one_mul] at k
  exact k

/-- The adjoint of the identification carries the left action on the first factor. -/
theorem productLift_adj_left (hU : IsProductLift Y Y' Y₂ (1 : Matrix (Xo × Xo') (Xo × Xo') ℂ) U) (η : G → ℂ) :
    Uᴴ * (Y.Λ.bim.l η ⊗ₖ (1 : Matrix Y'.Λ.L Y'.Λ.L ℂ)) = Y₂.Λ.bim.l η * Uᴴ := by
  have hc : (Y.Λ.bim.l η ⊗ₖ (1 : Matrix Y'.Λ.L Y'.Λ.L ℂ)) * balanceWith sort Y.Λ.bim.r Y'.Λ.bim.l =
      balanceWith sort Y.Λ.bim.r Y'.Λ.bim.l * (Y.Λ.bim.l η ⊗ₖ (1 : Matrix Y'.Λ.L Y'.Λ.L ℂ)) :=
    balanceWith_commute_left (fun η' => Y.Λ.bim.comm η η')
  calc Uᴴ * (Y.Λ.bim.l η ⊗ₖ (1 : Matrix Y'.Λ.L Y'.Λ.L ℂ))
      = Uᴴ * (U * Uᴴ) * (Y.Λ.bim.l η ⊗ₖ (1 : Matrix Y'.Λ.L Y'.Λ.L ℂ)) := by
        rw [← Matrix.mul_assoc, hU.1, Matrix.one_mul]
    _ = Uᴴ * ((Y.Λ.bim.l η ⊗ₖ (1 : Matrix Y'.Λ.L Y'.Λ.L ℂ)) * U) * Uᴴ := by
        rw [hU.2.1, Matrix.mul_assoc, ← hc, ← hU.2.1]
        simp only [Matrix.mul_assoc]
    _ = Y₂.Λ.bim.l η * Uᴴ := by
        rw [← hU.2.2.1 η, ← Matrix.mul_assoc, hU.1, Matrix.one_mul]

/-- The adjoint of the identification carries the right action on the second factor. -/
theorem productLift_adj_right (hU : IsProductLift Y Y' Y₂ (1 : Matrix (Xo × Xo') (Xo × Xo') ℂ) U) (η : G → ℂ) :
    Uᴴ * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Y'.Λ.bim.r η) = Y₂.Λ.bim.r η * Uᴴ := by
  have hc : ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Y'.Λ.bim.r η) * balanceWith sort Y.Λ.bim.r Y'.Λ.bim.l =
      balanceWith sort Y.Λ.bim.r Y'.Λ.bim.l * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Y'.Λ.bim.r η) :=
    balanceWith_commute_right (fun η' => (Y'.Λ.bim.comm η' η).symm)
  calc Uᴴ * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Y'.Λ.bim.r η)
      = Uᴴ * (U * Uᴴ) * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Y'.Λ.bim.r η) := by
        rw [← Matrix.mul_assoc, hU.1, Matrix.one_mul]
    _ = Uᴴ * (((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Y'.Λ.bim.r η) * U) * Uᴴ := by
        rw [hU.2.1, Matrix.mul_assoc, ← hc, ← hU.2.1]
        simp only [Matrix.mul_assoc]
    _ = Y₂.Λ.bim.r η * Uᴴ := by
        rw [← hU.2.2.2.1 η, ← Matrix.mul_assoc, hU.1, Matrix.one_mul]

end Lifts

section Bundled

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ} {sort : Fin (N + 1) → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]

variable {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo) (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cX₂ : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × (Xo × Xo)) ((Xo × Xo) × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cX₃ : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × (Xo × (Xo × Xo)))
    ((Xo × (Xo × Xo)) × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX}
  {Y₂ : PlaceLift (M := M) (sort := sort) (pc := pc) (Xo × Xo) cX₂}
  {Y₃ : PlaceLift (M := M) (sort := sort) (pc := pc) (Xo × (Xo × Xo)) cX₃}
  {U : Matrix (Y.Λ.L × Y.Λ.L) Y₂.Λ.L ℂ} {U₃ : Matrix (Y.Λ.L × Y₂.Λ.L) Y₃.Λ.L ℂ}
  {m : Matrix Xo (Xo × Xo) ℂ} {ml : Matrix Y.Λ.L Y₂.Λ.L ℂ}
  (hU : IsProductLift Y Y Y₂ (1 : Matrix (Xo × Xo) (Xo × Xo) ℂ) U) (hml : IsLiftOf Y₂ Y m ml)

include hU hml

/-- **The padding of the bundled product**: `(1 ⊗ m̲) φ_Π = φ (m ⊗ 1)`. -/
theorem liftedProduct_pad :
    (1 : Matrix Gm Gm ℂ) ⊗ₖ (ml * Uᴴ) * padProd Y.Λ.φ Y.Λ.φ = Y.Λ.φ * (m ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
  rw [one_kron_mul_split, Matrix.mul_assoc, productLift_phi_one_adj hU]
  exact hml.2.1.symm

/-- **The padding of the adjoint of the bundled product**: `(1 ⊗ m̲^*) φ = φ_Π (m^* ⊗ 1)`. -/
theorem liftedProduct_pad_adj (hpc : IsPlace M sort pc) :
    (1 : Matrix Gm Gm ℂ) ⊗ₖ (U * mlᴴ) * Y.Λ.φ = padProd Y.Λ.φ Y.Λ.φ * (mᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
  have ha := isLiftOf_adjoint hpc hml
  rw [one_kron_mul_split, Matrix.mul_assoc, ← ha.2.1, ← Matrix.mul_assoc, productLift_phi_one hU]

/-- **The bundled product through `ψ`**: `ψ (m̲ ⊗ 1) = (1 ⊗ m) ψ_Π (π_= ⊗ 1)`. -/
theorem liftedProduct_psi :
    Y.Λ.ψ * ((ml * Uᴴ) ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      (1 : Matrix Gh Gh ℂ) ⊗ₖ m * prodPsi Y Y * (balanceWith sort Y.Λ.bim.r Y.Λ.bim.l ⊗ₖ (1 : Matrix Gh Gh ℂ)) := by
  rw [kron_one_mul_split, ← Matrix.mul_assoc, hml.2.2, Matrix.mul_assoc, productLift_psi_one hU, Matrix.mul_assoc,
    ← kron_one_mul_split, hU.2.1, Matrix.mul_assoc]

/-- The bundled product vanishes off the product over `𝒪`: `m̲ π_= = m̲`. -/
theorem liftedProduct_bal : ml * Uᴴ * balanceWith sort Y.Λ.bim.r Y.Λ.bim.l = ml * Uᴴ := by
  rw [← hU.2.1, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU.1, Matrix.one_mul]

/-- The bundled product carries the left action on the first factor. -/
theorem liftedProduct_left (η : G → ℂ) :
    ml * Uᴴ * (Y.Λ.bim.l η ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) = Y.Λ.bim.l η * (ml * Uᴴ) := by
  rw [Matrix.mul_assoc, productLift_adj_left hU, ← Matrix.mul_assoc, (hml.1 η).1, Matrix.mul_assoc]

/-- The bundled product carries the right action on the second factor. -/
theorem liftedProduct_right (η : G → ℂ) :
    ml * Uᴴ * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Y.Λ.bim.r η) = Y.Λ.bim.r η * (ml * Uᴴ) := by
  rw [Matrix.mul_assoc, productLift_adj_right hU, ← Matrix.mul_assoc, (hml.1 η).2, Matrix.mul_assoc]

/-- The adjoint of the bundled product carries the left action. -/
theorem liftedProduct_adj_left (η : G → ℂ) :
    U * mlᴴ * Y.Λ.bim.l η = (Y.Λ.bim.l η ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * (U * mlᴴ) := by
  obtain ⟨θ, hθ⟩ := listLeft_star (shoreFamily M) sort η
  have l₁ : (Y.Λ.bim.l θ)ᴴ = Y.Λ.bim.l η := by rw [← Y.Λ.bim.l_adj η θ hθ, conjTranspose_conjTranspose]
  have k := congrArg conjTranspose (liftedProduct_left hU hml θ)
  simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose, l₁] at k
  exact k.symm

/-- **The bundled product is special**: `m̲ m̲^* = (m m^*)^♮ = 1`. -/
theorem liftedProduct_special (hpc : IsPlace M sort pc) (h : m * mᴴ = 1) : ml * Uᴴ * (ml * Uᴴ)ᴴ = 1 := by
  have hc := isLiftOf_comp_lift (isLiftOf_adjoint hpc hml) hml
  rw [h] at hc
  have e := isLiftOf_unique hpc hc (isLiftOf_one_lift Y)
  rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU.1, Matrix.one_mul, e]

omit hml in
/-- **A map out of the product of two lifts that vanishes off the product over `𝒪` is determined by its padding.** -/
theorem liftedProduct_cancel_two (hpc : IsPlace M sort pc) {Lo : Type} [Fintype Lo] [DecidableEq Lo]
    {Δ Δ' : Matrix Lo (Y.Λ.L × Y.Λ.L) ℂ} (hΔ : Δ * balanceWith sort Y.Λ.bim.r Y.Λ.bim.l = Δ)
    (hΔ' : Δ' * balanceWith sort Y.Λ.bim.r Y.Λ.bim.l = Δ')
    (h : (1 : Matrix Gm Gm ℂ) ⊗ₖ Δ * padProd Y.Λ.φ Y.Λ.φ = (1 : Matrix Gm Gm ℂ) ⊗ₖ Δ' * padProd Y.Λ.φ Y.Λ.φ) :
    Δ = Δ' := by
  have e : Δ * U = Δ' * U := by
    refine cancel_phi Y₂.Λ.φ (legSize M) (shore_size_ne_zero M) (lift_ptrL_phi hpc Y₂) ?_
    rw [one_kron_mul_split, one_kron_mul_split, Matrix.mul_assoc, Matrix.mul_assoc, productLift_phi_one hU, h]
  rw [← hΔ, ← hΔ', ← hU.2.1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e]

omit hml in
/-- **A map out of the product of three lifts that vanishes off the part where the three pairs of labels are equal
is determined by its padding.** -/
theorem liftedProduct_cancel_three (hpc : IsPlace M sort pc)
    (hU₃ : IsProductLift Y Y₂ Y₃ (1 : Matrix (Xo × (Xo × Xo)) (Xo × (Xo × Xo)) ℂ) U₃) {Lo : Type} [Fintype Lo]
    [DecidableEq Lo] {Δ Δ' : Matrix Lo (Y.Λ.L × (Y.Λ.L × Y.Λ.L)) ℂ}
    (hΔ₁ : Δ * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ balanceWith sort Y.Λ.bim.r Y.Λ.bim.l) = Δ)
    (hΔ₂ : Δ * balanceWith sort Y.Λ.bim.r (fun η => Y.Λ.bim.l η ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) = Δ)
    (hΔ'₁ : Δ' * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ balanceWith sort Y.Λ.bim.r Y.Λ.bim.l) = Δ')
    (hΔ'₂ : Δ' * balanceWith sort Y.Λ.bim.r (fun η => Y.Λ.bim.l η ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) = Δ')
    (h : (1 : Matrix Gm Gm ℂ) ⊗ₖ Δ * padProd Y.Λ.φ (padProd Y.Λ.φ Y.Λ.φ) =
      (1 : Matrix Gm Gm ℂ) ⊗ₖ Δ' * padProd Y.Λ.φ (padProd Y.Λ.φ Y.Λ.φ)) :
    Δ = Δ' := by
  have hW : (1 : Matrix Gm Gm ℂ) ⊗ₖ (((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ U) * U₃) * Y₃.Λ.φ =
      padProd Y.Λ.φ (padProd Y.Λ.φ Y.Λ.φ) := by
    rw [one_kron_mul_split, Matrix.mul_assoc, productLift_phi_one hU₃, padProd_one_kron, padProd_one,
      productLift_phi_one hU]
  have e : Δ * (((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ U) * U₃) = Δ' * (((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ U) * U₃) := by
    refine cancel_phi Y₃.Λ.φ (legSize M) (shore_size_ne_zero M) (lift_ptrL_phi hpc Y₃) ?_
    rw [one_kron_mul_split Δ, one_kron_mul_split Δ', Matrix.mul_assoc, Matrix.mul_assoc, hW, h]
  have hWW : (((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ U) * U₃) * (((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ U) * U₃)ᴴ =
      balanceWith sort Y.Λ.bim.r (fun η => Y.Λ.bim.l η ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) *
        ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ balanceWith sort Y.Λ.bim.r Y.Λ.bim.l) := by
    have hm := balanceWith_map_right (sort := sort) (rX := Y.Λ.bim.r) (lZ := Y₂.Λ.bim.l)
      (lZ' := fun η => Y.Λ.bim.l η ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) (A := U) (fun η => hU.2.2.1 η)
    rw [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, Matrix.mul_assoc, ← Matrix.mul_assoc U₃,
      hU₃.2.1, ← Matrix.mul_assoc, hm, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hU.2.1]
  calc Δ = Δ * (balanceWith sort Y.Λ.bim.r (fun η => Y.Λ.bim.l η ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) *
        ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ balanceWith sort Y.Λ.bim.r Y.Λ.bim.l)) := by
        rw [← Matrix.mul_assoc, hΔ₂, hΔ₁]
    _ = Δ' * (balanceWith sort Y.Λ.bim.r (fun η => Y.Λ.bim.l η ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) *
        ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ balanceWith sort Y.Λ.bim.r Y.Λ.bim.l)) := by
        rw [← hWW, ← Matrix.mul_assoc, e, Matrix.mul_assoc]
    _ = Δ' := by rw [← Matrix.mul_assoc, hΔ'₂, hΔ'₁]

/-- `multiplyFirstPair m̲` vanishes off the part where the first two pairs of labels are equal. -/
theorem liftedProduct_first_bal :
    multiplyFirstPair (ml * Uᴴ) * balanceWith sort Y.Λ.bim.r (fun η => Y.Λ.bim.l η ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) =
      multiplyFirstPair (ml * Uᴴ) := by
  rw [← balanceWith_kron_one_assoc]
  unfold multiplyFirstPair
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, liftedProduct_bal hU hml, Matrix.mul_one]

/-- `multiplyFirstPair m̲` carries the projection where the last two pairs of labels are equal to `π_=`. -/
theorem liftedProduct_first_bal_right :
    multiplyFirstPair (ml * Uᴴ) * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ balanceWith sort Y.Λ.bim.r Y.Λ.bim.l) =
      balanceWith sort Y.Λ.bim.r Y.Λ.bim.l * multiplyFirstPair (ml * Uᴴ) := by
  have k : (1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ balanceWith sort Y.Λ.bim.r Y.Λ.bim.l =
      (balanceWith sort (fun η => (1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Y.Λ.bim.r η) Y.Λ.bim.l).submatrix
        (Equiv.prodAssoc Y.Λ.L Y.Λ.L Y.Λ.L).symm (Equiv.prodAssoc Y.Λ.L Y.Λ.L Y.Λ.L).symm := by
    rw [← one_kron_balanceWith_assoc, Matrix.submatrix_submatrix]
    simp
  have hm := balanceWith_map_left (sort := sort) (rX := fun η => (1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Y.Λ.bim.r η)
    (rX' := Y.Λ.bim.r) (lZ := Y.Λ.bim.l) (A := ml * Uᴴ) (fun η => liftedProduct_right hU hml η)
  rw [k]
  unfold multiplyFirstPair
  rw [Matrix.submatrix_mul_equiv, hm, mul_submatrix_id_right]

/-- `1 ⊗ m̲` carries the projection where the first two pairs of labels are equal to `π_=`. -/
theorem liftedProduct_second_bal :
    (1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ (ml * Uᴴ) *
        balanceWith sort Y.Λ.bim.r (fun η => Y.Λ.bim.l η ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) =
      balanceWith sort Y.Λ.bim.r Y.Λ.bim.l * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ (ml * Uᴴ)) :=
  balanceWith_map_right (fun η => liftedProduct_left hU hml η)

/-- `1 ⊗ m̲^*` carries `π_=` to the projection where the first two pairs of labels are equal. -/
theorem liftedProduct_second_bal_adj :
    (1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ (U * mlᴴ) * balanceWith sort Y.Λ.bim.r Y.Λ.bim.l =
      balanceWith sort Y.Λ.bim.r (fun η => Y.Λ.bim.l η ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) *
        ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ (U * mlᴴ)) :=
  balanceWith_map_right (fun η => liftedProduct_adj_left hU hml η)

/-- **The bundled product is associative**: `m̲ (m̲ ⊗ 1) = (m (m ⊗ 1))^♮ π_=^{(3)} = m̲ (1 ⊗ m̲)`. -/
theorem liftedProduct_assoc (hpc : IsPlace M sort pc)
    (hU₃ : IsProductLift Y Y₂ Y₃ (1 : Matrix (Xo × (Xo × Xo)) (Xo × (Xo × Xo)) ℂ) U₃)
    (h : m * multiplyFirstPair m = m * ((1 : Matrix Xo Xo ℂ) ⊗ₖ m)) :
    ml * Uᴴ * multiplyFirstPair (ml * Uᴴ) = ml * Uᴴ * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ (ml * Uᴴ)) := by
  have hb := liftedProduct_bal hU hml
  refine liftedProduct_cancel_three hU hpc hU₃ ?_ ?_ ?_ ?_ ?_
  · rw [Matrix.mul_assoc, liftedProduct_first_bal_right hU hml, ← Matrix.mul_assoc, hb]
  · rw [Matrix.mul_assoc, liftedProduct_first_bal hU hml]
  · rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hb]
  · rw [Matrix.mul_assoc, liftedProduct_second_bal hU hml, ← Matrix.mul_assoc, hb]
  · have hL : (1 : Matrix Gm Gm ℂ) ⊗ₖ (ml * Uᴴ * multiplyFirstPair (ml * Uᴴ)) *
          padProd Y.Λ.φ (padProd Y.Λ.φ Y.Λ.φ) =
        Y.Λ.φ * ((m * multiplyFirstPair m) ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
      rw [one_kron_mul_split (ml * Uᴴ) (multiplyFirstPair (ml * Uᴴ)), Matrix.mul_assoc,
        padProd_multiplyFirstPair _ _ _ (liftedProduct_pad hU hml), ← Matrix.mul_assoc, liftedProduct_pad hU hml,
        Matrix.mul_assoc, ← kron_one_mul_split]
    have hR : (1 : Matrix Gm Gm ℂ) ⊗ₖ (ml * Uᴴ * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ (ml * Uᴴ))) *
          padProd Y.Λ.φ (padProd Y.Λ.φ Y.Λ.φ) =
        Y.Λ.φ * ((m * ((1 : Matrix Xo Xo ℂ) ⊗ₖ m)) ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
      rw [one_kron_mul_split (ml * Uᴴ) ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ (ml * Uᴴ)), Matrix.mul_assoc,
        padProd_one_kron_right _ _ _ _ (liftedProduct_pad hU hml), ← Matrix.mul_assoc, liftedProduct_pad hU hml,
        Matrix.mul_assoc, ← kron_one_mul_split]
    rw [hL, hR, h]

/-- **The bundled product is Frobenius**: `m̲^* m̲ = (m^* m)^♮ π_= = (m̲ ⊗ 1)(1 ⊗ m̲^*)`. -/
theorem liftedProduct_frobenius (hpc : IsPlace M sort pc)
    (h : mᴴ * m = multiplyFirstPair m * ((1 : Matrix Xo Xo ℂ) ⊗ₖ m)ᴴ) :
    (ml * Uᴴ)ᴴ * (ml * Uᴴ) = multiplyFirstPair (ml * Uᴴ) * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ (ml * Uᴴ))ᴴ := by
  have hb := liftedProduct_bal hU hml
  have e : ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ (ml * Uᴴ))ᴴ = (1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ (U * mlᴴ) := by
    rw [conjTranspose_kronecker, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose]
  have e' : (ml * Uᴴ)ᴴ = U * mlᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
  rw [e, e']
  refine liftedProduct_cancel_two hU hpc ?_ ?_ ?_
  · rw [Matrix.mul_assoc, hb]
  · rw [Matrix.mul_assoc, liftedProduct_second_bal_adj hU hml, ← Matrix.mul_assoc, liftedProduct_first_bal hU hml]
  · have hL : (1 : Matrix Gm Gm ℂ) ⊗ₖ (U * mlᴴ * (ml * Uᴴ)) * padProd Y.Λ.φ Y.Λ.φ =
        padProd Y.Λ.φ Y.Λ.φ * ((mᴴ * m) ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
      rw [one_kron_mul_split (U * mlᴴ) (ml * Uᴴ), Matrix.mul_assoc, liftedProduct_pad hU hml, ← Matrix.mul_assoc,
        liftedProduct_pad_adj hU hml hpc, Matrix.mul_assoc, ← kron_one_mul_split]
    have hR : (1 : Matrix Gm Gm ℂ) ⊗ₖ (multiplyFirstPair (ml * Uᴴ) * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ (U * mlᴴ))) *
          padProd Y.Λ.φ Y.Λ.φ =
        padProd Y.Λ.φ Y.Λ.φ * ((multiplyFirstPair m * ((1 : Matrix Xo Xo ℂ) ⊗ₖ mᴴ)) ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
      rw [one_kron_mul_split (multiplyFirstPair (ml * Uᴴ)) ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ (U * mlᴴ)),
        Matrix.mul_assoc, padProd_one_kron_into _ _ _ (liftedProduct_pad_adj hU hml hpc), ← Matrix.mul_assoc,
        padProd_multiplyFirstPair _ _ _ (liftedProduct_pad hU hml), Matrix.mul_assoc, ← kron_one_mul_split]
    rw [hL, hR, h, conjTranspose_kronecker, conjTranspose_one]

variable {w : Xo → ℂ} {b : Matrix Y.Λ.L (CodeFamily.Tup (shoreFamily M) sort) ℂ}

/-- **The bundled unit is a unit on the right**: `m̲ (x ⊗ u̲) = x`, read on the padding `φ`, which carries the right
action: `π_= (x ⊗ u̲)` is `1 ⊗_𝒪 u^♮` applied to `x`. -/
theorem liftedProduct_rightUnit (hpc : IsPlace M sort pc) (hv : IsLiftedVector Y w b)
    (h : m * insertRightUnit (Matrix.of fun x (_ : Unit) => w x) = 1) :
    ml * Uᴴ * insertRightUnit (Matrix.of fun l (_ : Unit) => (b *ᵥ fun _ => 1) l) = 1 := by
  have hφP : Y.Λ.φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ legMs (q := q) sort pc) = Y.Λ.φ := by
    rw [← Y.Λ.φ_source, ← Matrix.mul_assoc, lift_phi_partial hpc Y]
  have hb := balanceWith_map_right (sort := sort)
    (rX := adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]))
    (lZ := listLeft (shoreFamily M) sort) (lZ' := Y.Λ.bim.l) (A := b) (fun η => (hv.1 η).1)
  have hQ : Y.Λ.φ * vecIns w = ∑ p : G × G,
      coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p •
        padColumn (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) (Pi.single p.1 1) *
          legMs (q := q) sort pc) (Y.Λ.bim.l (Pi.single p.2 1) *ᵥ (b *ᵥ fun _ => 1)) := by
    have k : Y.Λ.φ * vecIns w = ((1 : Matrix Gm Gm ℂ) ⊗ₖ b) *
        balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]))
          (listLeft (shoreFamily M) sort) *
        (Matrix.of fun (p : Gm × G) (m : Gm) => if p.1 = m then (1 : ℂ) else 0) * legMs (q := q) sort pc := hv.2.1
    rw [k, hb]
    exact balance_colIns _ _ _ b _
  have hZ : ∀ p : G × G, Y.Λ.φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ
      (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) (Pi.single p.1 1) *
        legMs (q := q) sort pc)) = (1 : Matrix Gm Gm ℂ) ⊗ₖ Y.Λ.bim.r (Pi.single p.1 1) * Y.Λ.φ := by
    intro p
    have hφr : Y.Λ.φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) (Pi.single p.1 1)) =
        (1 : Matrix Gm Gm ℂ) ⊗ₖ Y.Λ.bim.r (Pi.single p.1 1) * Y.Λ.φ := Y.Λ.φ_right _
    calc Y.Λ.φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ
          (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) (Pi.single p.1 1) *
            legMs (q := q) sort pc))
        = Y.Λ.φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ
            adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) (Pi.single p.1 1)) *
          ((1 : Matrix Xo Xo ℂ) ⊗ₖ legMs (q := q) sort pc) := by rw [one_kron_mul_split, Matrix.mul_assoc]
      _ = (1 : Matrix Gm Gm ℂ) ⊗ₖ Y.Λ.bim.r (Pi.single p.1 1) * Y.Λ.φ *
          ((1 : Matrix Xo Xo ℂ) ⊗ₖ legMs (q := q) sort pc) := by rw [hφr]
      _ = (1 : Matrix Gm Gm ℂ) ⊗ₖ Y.Λ.bim.r (Pi.single p.1 1) *
          (Y.Λ.φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ legMs (q := q) sort pc)) := Matrix.mul_assoc _ _ _
      _ = _ := by rw [hφP]
  have core : (1 : Matrix Gm Gm ℂ) ⊗ₖ (balanceWith sort Y.Λ.bim.r Y.Λ.bim.l *
        insertRightUnit (Matrix.of fun l (_ : Unit) => (b *ᵥ fun _ => 1) l)) * Y.Λ.φ =
      padProd Y.Λ.φ Y.Λ.φ * (insertRightUnit (Matrix.of fun x (_ : Unit) => w x) ⊗ₖ (1 : Matrix Gm Gm ℂ)) :=
    padProd_rightUnit Y.Λ.φ w (b *ᵥ fun _ => 1)
      (fun p => coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p)
      (fun p => adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) (Pi.single p.1 1) *
        legMs (q := q) sort pc) (fun p => Y.Λ.bim.r (Pi.single p.1 1))
      (fun p => Y.Λ.bim.l (Pi.single p.2 1)) hQ hZ
  refine cancel_phi Y.Λ.φ (legSize M) (shore_size_ne_zero M) (lift_ptrL_phi hpc Y) ?_
  rw [← liftedProduct_bal hU hml, Matrix.mul_assoc (ml * Uᴴ), one_kron_mul_split (ml * Uᴴ), Matrix.mul_assoc, core,
    ← Matrix.mul_assoc, liftedProduct_pad hU hml, Matrix.mul_assoc, ← kron_one_mul_split, h,
    Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_mul]

/-- **The bundled unit is a unit on the left**: `m̲ (u̲ ⊗ x) = x`, read on the padding `ψ`, which carries the left
action: `π_= (u̲ ⊗ x)` is `u^♮ ⊗_𝒪 1` applied to `x`. -/
theorem liftedProduct_leftUnit (hpc : IsPlace M sort pc) (hv : IsLiftedVector Y w b)
    (h : m * insertLeftUnit (Matrix.of fun x (_ : Unit) => w x) = 1) :
    ml * Uᴴ * insertLeftUnit (Matrix.of fun l (_ : Unit) => (b *ᵥ fun _ => 1) l) = 1 := by
  have hb := balanceWith_map_left (sort := sort) (rX := listRight (shoreFamily M) sort) (rX' := Y.Λ.bim.r)
    (lZ := adjLeft (Y := strType q [false]) (shoreFamily M) sort) (A := b) (fun η => (hv.1 η).2)
  have hQ : ∀ h₀ x h', ∑ p : G × G, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p *
      ∑ h₁, (∑ l, Y.Λ.ψ (h₀, x) (l, h₁) * (Y.Λ.bim.r (Pi.single p.1 1) *ᵥ (b *ᵥ fun _ => 1)) l) *
        adjLeft (Y := strType q [false]) (shoreFamily M) sort (Pi.single p.2 1) h₁ h' =
      w x * legHs (shoreKindCharts M) sort pc h₀ h' := by
    intro h₀ x h'
    have k : Y.Λ.ψ * (b ⊗ₖ (1 : Matrix Gh Gh ℂ)) *
        balanceWith sort (listRight (shoreFamily M) sort) (adjLeft (Y := strType q [false]) (shoreFamily M) sort) *
        (Matrix.of fun (p : G × Gh) (h'' : Gh) => if p.2 = h'' then (1 : ℂ) else 0) =
        (Matrix.of fun (p : Gh × Xo) (h'' : Gh) => (if p.1 = h'' then (1 : ℂ) else 0) * w p.2) *
          legHs (shoreKindCharts M) sort pc := hv.2.2
    rw [Matrix.mul_assoc Y.Λ.ψ, hb] at k
    have k2 := congrFun (congrFun k (h₀, x)) h'
    exact ((psi_balance_rowIns_apply Y.Λ.ψ
      (fun p => coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p)
      (fun p => Y.Λ.bim.r (Pi.single p.1 1))
      (fun p => adjLeft (Y := strType q [false]) (shoreFamily M) sort (Pi.single p.2 1)) b h₀ x h').symm.trans
      k2).trans (rowIns_mul_apply w (legHs (shoreKindCharts M) sort pc) h₀ x h')
  have hψl : ∀ p : G × G, Y.Λ.ψ * (Y.Λ.bim.l (Pi.single p.2 1) ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      (adjLeft (Y := strType q [false]) (shoreFamily M) sort (Pi.single p.2 1) ⊗ₖ (1 : Matrix Xo Xo ℂ)) * Y.Λ.ψ :=
    fun p => Y.Λ.ψ_left _
  have hH : (legHs (shoreKindCharts M) sort pc ⊗ₖ (1 : Matrix Xo Xo ℂ)) * Y.Λ.ψ = Y.Λ.ψ := by
    rw [← Y.Λ.ψ_range, lift_psi_partial hpc Y]
  have core : prodPsi Y Y * ((balanceWith sort Y.Λ.bim.r Y.Λ.bim.l *
        insertLeftUnit (Matrix.of fun l (_ : Unit) => (b *ᵥ fun _ => 1) l)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      (1 : Matrix Gh Gh ℂ) ⊗ₖ insertLeftUnit (Matrix.of fun x (_ : Unit) => w x) * Y.Λ.ψ :=
    padProdPsi_leftUnit Y.Λ.ψ w (b *ᵥ fun _ => 1)
      (fun p => coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p)
      (fun p => adjLeft (Y := strType q [false]) (shoreFamily M) sort (Pi.single p.2 1))
      (fun p => Y.Λ.bim.r (Pi.single p.1 1))
      (fun p => Y.Λ.bim.l (Pi.single p.2 1)) (legHs (shoreKindCharts M) sort pc) hQ hψl hH
  refine cancel_psi Y.Λ.ψ (legSize M) (shore_size_ne_zero M) (lift_ptrR_psi hpc Y) ?_
  rw [kron_one_mul_split (ml * Uᴴ), ← Matrix.mul_assoc, liftedProduct_psi hU hml, Matrix.mul_assoc,
    ← kron_one_mul_split, Matrix.mul_assoc ((1 : Matrix Gh Gh ℂ) ⊗ₖ m), core, ← Matrix.mul_assoc,
    ← one_kron_mul_split, h, Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_mul]

end Bundled

end SymPlGH.Paper.Section15Steps
