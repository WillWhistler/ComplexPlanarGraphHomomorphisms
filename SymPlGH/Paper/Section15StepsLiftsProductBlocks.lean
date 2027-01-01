module

public import SymPlGH.Paper.Section15StepsLiftsOfMaps

/-!
# Section 15.11, Lemma 15.43 (8b): the blocks of the paddings of a lift

A map `ψ : X^♮ ⊗ H → H ⊗ X` is read as the family of its blocks `ψ_{x l} : H → H`, and a map
`φ : X ⊗ M → M ⊗ X^♮` as the family `φ_{l x} : M → M`; products, adjoints and maps of the other factors act on
the blocks. The paddings of the product of two lifts over `𝒩` (Lemma 15.43, (L2)) have the products of the blocks
as their blocks.

* `psiBlk`, `phiBlk`, with `psiBlk_ext`, `phiBlk_ext`.
* `mul_adj_apply_psi`, `adj_mul_apply_psi`, `mul_adj_apply_phi`, `adj_mul_apply_phi`: the entries of
  `ψ ψ'^*`, `ψ^* ψ'`, `φ φ'^*`, `φ^* φ'` from the blocks.
* `psiBlk_kronL`, `psiBlk_kronR`, `psiBlk_mapL`, `psiBlk_mapX`, and the same for `φ`: maps of the factors.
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

variable {H X X₂ L L₂ : Type} [Fintype H] [DecidableEq H] [Fintype X] [DecidableEq X] [Fintype X₂] [DecidableEq X₂]
  [Fintype L] [DecidableEq L] [Fintype L₂] [DecidableEq L₂]

/-! ### Blocks of a map `X^♮ ⊗ H → H ⊗ X` -/

/-- The block `ψ_{x l} : H → H` of `ψ : X^♮ ⊗ H → H ⊗ X`. -/
def psiBlk (ψ : Matrix (H × X) (L × H) ℂ) (x : X) (l : L) : Matrix H H ℂ := Matrix.of fun h h₀ => ψ (h, x) (l, h₀)

theorem psiBlk_ext {ψ ψ' : Matrix (H × X) (L × H) ℂ} (h : ∀ x l, psiBlk ψ x l = psiBlk ψ' x l) : ψ = ψ' := by
  ext ⟨a, x⟩ ⟨l, b⟩
  exact congrFun (congrFun (h x l) a) b

theorem mul_adj_apply_psi (ψ : Matrix (H × X) (L × H) ℂ) (ψ' : Matrix (H × X₂) (L × H) ℂ) (h : H) (x : X) (h' : H)
    (y : X₂) : (ψ * ψ'ᴴ) (h, x) (h', y) = (∑ l, psiBlk ψ x l * (psiBlk ψ' y l)ᴴ) h h' := by
  simp only [psiBlk, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, Matrix.sum_apply,
    Matrix.of_apply]

theorem adj_mul_apply_psi (ψ : Matrix (H × X) (L × H) ℂ) (ψ' : Matrix (H × X) (L₂ × H) ℂ) (l : L) (h : H) (l' : L₂)
    (h' : H) : (ψᴴ * ψ') (l, h) (l', h') = (∑ x, (psiBlk ψ x l)ᴴ * psiBlk ψ' x l') h h' := by
  simp only [psiBlk, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, Matrix.sum_apply,
    Matrix.of_apply]
  rw [Finset.sum_comm]

theorem psiBlk_kronL (C : Matrix H H ℂ) (ψ : Matrix (H × X) (L × H) ℂ) (x : X) (l : L) :
    psiBlk ((C ⊗ₖ (1 : Matrix X X ℂ)) * ψ) x l = C * psiBlk ψ x l := by
  ext a b
  simp only [psiBlk, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

theorem psiBlk_kronR (ψ : Matrix (H × X) (L × H) ℂ) (C : Matrix H H ℂ) (x : X) (l : L) :
    psiBlk (ψ * ((1 : Matrix L L ℂ) ⊗ₖ C)) x l = psiBlk ψ x l * C := by
  ext a b
  simp only [psiBlk, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_ite, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero]

theorem psiBlk_mapL (ψ : Matrix (H × X) (L × H) ℂ) (A : Matrix L L₂ ℂ) (x : X) (l₂ : L₂) :
    psiBlk (ψ * (A ⊗ₖ (1 : Matrix H H ℂ))) x l₂ = ∑ l, A l l₂ • psiBlk ψ x l := by
  ext a b
  simp only [psiBlk, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_ite, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem psiBlk_mapX (B : Matrix X₂ X ℂ) (ψ : Matrix (H × X) (L × H) ℂ) (x₂ : X₂) (l : L) :
    psiBlk (((1 : Matrix H H ℂ) ⊗ₖ B) * ψ) x₂ l = ∑ x, B x₂ x • psiBlk ψ x l := by
  ext a b
  simp only [psiBlk, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_ite, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero]

/-! ### Blocks of a map `X ⊗ M → M ⊗ X^♮` -/

/-- The block `φ_{l x} : M → M` of `φ : X ⊗ M → M ⊗ X^♮`. -/
def phiBlk (φ : Matrix (H × L) (X × H) ℂ) (l : L) (x : X) : Matrix H H ℂ := Matrix.of fun a a₀ => φ (a, l) (x, a₀)

theorem phiBlk_ext {φ φ' : Matrix (H × L) (X × H) ℂ} (h : ∀ l x, phiBlk φ l x = phiBlk φ' l x) : φ = φ' := by
  ext ⟨a, l⟩ ⟨x, b⟩
  exact congrFun (congrFun (h l x) a) b

theorem mul_adj_apply_phi (φ : Matrix (H × L) (X × H) ℂ) (φ' : Matrix (H × L₂) (X × H) ℂ) (a : H) (l : L) (a' : H)
    (l' : L₂) : (φ * φ'ᴴ) (a, l) (a', l') = (∑ x, phiBlk φ l x * (phiBlk φ' l' x)ᴴ) a a' := by
  simp only [phiBlk, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, Matrix.sum_apply,
    Matrix.of_apply]

theorem adj_mul_apply_phi (φ : Matrix (H × L) (X × H) ℂ) (φ' : Matrix (H × L) (X₂ × H) ℂ) (x : X) (a : H) (x' : X₂)
    (a' : H) : (φᴴ * φ') (x, a) (x', a') = (∑ l, (phiBlk φ l x)ᴴ * phiBlk φ' l x') a a' := by
  simp only [phiBlk, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, Matrix.sum_apply,
    Matrix.of_apply]
  rw [Finset.sum_comm]

theorem phiBlk_kronL (C : Matrix H H ℂ) (φ : Matrix (H × L) (X × H) ℂ) (l : L) (x : X) :
    phiBlk ((C ⊗ₖ (1 : Matrix L L ℂ)) * φ) l x = C * phiBlk φ l x := by
  ext a b
  simp only [phiBlk, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

theorem phiBlk_kronR (φ : Matrix (H × L) (X × H) ℂ) (C : Matrix H H ℂ) (l : L) (x : X) :
    phiBlk (φ * ((1 : Matrix X X ℂ) ⊗ₖ C)) l x = phiBlk φ l x * C := by
  ext a b
  simp only [phiBlk, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_ite, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero]

theorem phiBlk_mapL (B : Matrix L₂ L ℂ) (φ : Matrix (H × L) (X × H) ℂ) (l₂ : L₂) (x : X) :
    phiBlk (((1 : Matrix H H ℂ) ⊗ₖ B) * φ) l₂ x = ∑ l, B l₂ l • phiBlk φ l x := by
  ext a b
  simp only [phiBlk, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_ite, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero]

theorem phiBlk_mapX (φ : Matrix (H × L) (X × H) ℂ) (f : Matrix X X₂ ℂ) (l : L) (x₂ : X₂) :
    phiBlk (φ * (f ⊗ₖ (1 : Matrix H H ℂ))) l x₂ = ∑ x, f x x₂ • phiBlk φ l x := by
  ext a b
  simp only [phiBlk, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_ite, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end SymPlGH.Paper.Section15Steps
