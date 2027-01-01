module

public import SymPlGH.Paper.Section15StepsStringPassagesProofStep

/-!
# Section 15.11, Lemma 15.38 (7g): passages on ranges, letter by letter

A passage of a label wire `D` through the range of a projection `P₁` followed by one through the range
of `P₂` is a passage through the range of `P₁ ⊗ P₂` (the passage of `D` through a product, made letter by
letter, used for `S^p ⊗ 𝒥 ⊗ S'^p` in the induction of Lemma 15.38).

* `adj_mul_eq_iff_blocks`, `mul_adj_eq_iff_blocks`: the two unitarity conditions on the range, read on
  the entries `B(a, b)` of the passage.
* `passageOnRange_successive`: the passage letter by letter is a passage on the range of `P₁ ⊗ P₂`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {D X Y : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **`c^* c = 1 ⊗ P` on the entries**: `∑_d B(d, a)^* B(d, b) = [a = b] P`. -/
theorem adj_mul_eq_iff_blocks (c : Matrix (X × D) (D × X) ℂ) (P : Matrix X X ℂ) :
    cᴴ * c = (1 : Matrix D D ℂ) ⊗ₖ P ↔
      ∀ a b, ∑ d, (passageBlock c d a)ᴴ * passageBlock c d b = if a = b then P else 0 := by
  constructor
  · intro h a b
    ext x y
    have e := congrFun (congrFun h (a, x)) (b, y)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply] at e
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, passageBlock]
    rw [Finset.sum_comm, e]
    split_ifs <;> simp
  · intro h
    ext ⟨a, x⟩ ⟨b, y⟩
    have e := congrFun (congrFun (h a b) x) y
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, passageBlock] at e
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply]
    rw [Finset.sum_comm, e]
    split_ifs <;> simp

/-- **`c c^* = P ⊗ 1` on the entries**: `∑_d B(a, d) B(b, d)^* = [a = b] P`. -/
theorem mul_adj_eq_iff_blocks (c : Matrix (X × D) (D × X) ℂ) (P : Matrix X X ℂ) :
    c * cᴴ = P ⊗ₖ (1 : Matrix D D ℂ) ↔
      ∀ a b, ∑ d, passageBlock c a d * (passageBlock c b d)ᴴ = if a = b then P else 0 := by
  constructor
  · intro h a b
    ext x y
    have e := congrFun (congrFun h (x, a)) (y, b)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply] at e
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, passageBlock]
    rw [e]
    split_ifs <;> simp
  · intro h
    ext ⟨x, a⟩ ⟨y, b⟩
    have e := congrFun (congrFun (h a b) x) y
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, passageBlock] at e
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply]
    rw [e]
    split_ifs <;> simp

theorem sum_kron_left {ι A B A' B' : Type} [Fintype ι] (N : ι → Matrix A B ℂ) (M : Matrix A' B' ℂ) :
    (∑ i, N i) ⊗ₖ M = ∑ i, N i ⊗ₖ M := by
  ext ⟨a, a'⟩ ⟨b, b'⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

variable {P₁ : Matrix X X ℂ} {P₂ : Matrix Y Y ℂ} {c₁ : Matrix (X × D) (D × X) ℂ} {c₂ : Matrix (Y × D) (D × Y) ℂ}

theorem successive_adj_blocks
    (a1 : ∀ a b, ∑ d, (passageBlock c₁ d a)ᴴ * passageBlock c₁ d b = if a = b then P₁ else 0)
    (a2 : ∀ a b, ∑ d, (passageBlock c₂ d a)ᴴ * passageBlock c₂ d b = if a = b then P₂ else 0) (a b : D) :
    ∑ d, (passageBlock (successiveCarrierPassage c₁ c₂) d a)ᴴ * passageBlock (successiveCarrierPassage c₁ c₂) d b =
      if a = b then P₁ ⊗ₖ P₂ else 0 := by
  simp only [passageBlock_successiveCarrierPassage, conjTranspose_sum, conjTranspose_kronecker,
    Matrix.sum_mul, Matrix.mul_sum, ← mul_kronecker_mul]
  calc ∑ d, ∑ h', ∑ h, ((passageBlock c₁ h a)ᴴ * passageBlock c₁ h' b) ⊗ₖ
        ((passageBlock c₂ d h)ᴴ * passageBlock c₂ d h')
      = ∑ h', ∑ h, ((passageBlock c₁ h a)ᴴ * passageBlock c₁ h' b) ⊗ₖ
          ∑ d, (passageBlock c₂ d h)ᴴ * passageBlock c₂ d h' := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h' _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun h _ => (kronecker_sum_right _ _).symm
    _ = ∑ h', ((passageBlock c₁ h' a)ᴴ * passageBlock c₁ h' b) ⊗ₖ P₂ := by
        refine Finset.sum_congr rfl fun h' _ => ?_
        simp only [a2]
        rw [Finset.sum_eq_single h']
        · rw [if_pos rfl]
        · intro h _ hh; rw [if_neg hh, kronecker_zero]
        · simp
    _ = (∑ h', (passageBlock c₁ h' a)ᴴ * passageBlock c₁ h' b) ⊗ₖ P₂ := (sum_kron_left _ _).symm
    _ = _ := by rw [a1]; split_ifs <;> simp

theorem successive_mul_adj_blocks
    (m1 : ∀ a b, ∑ d, passageBlock c₁ a d * (passageBlock c₁ b d)ᴴ = if a = b then P₁ else 0)
    (m2 : ∀ a b, ∑ d, passageBlock c₂ a d * (passageBlock c₂ b d)ᴴ = if a = b then P₂ else 0) (a b : D) :
    ∑ d, passageBlock (successiveCarrierPassage c₁ c₂) a d * (passageBlock (successiveCarrierPassage c₁ c₂) b d)ᴴ =
      if a = b then P₁ ⊗ₖ P₂ else 0 := by
  simp only [passageBlock_successiveCarrierPassage, conjTranspose_sum, conjTranspose_kronecker,
    Matrix.sum_mul, Matrix.mul_sum, ← mul_kronecker_mul]
  calc ∑ d, ∑ h', ∑ h, (passageBlock c₁ h d * (passageBlock c₁ h' d)ᴴ) ⊗ₖ
        (passageBlock c₂ a h * (passageBlock c₂ b h')ᴴ)
      = ∑ h', ∑ h, (∑ d, passageBlock c₁ h d * (passageBlock c₁ h' d)ᴴ) ⊗ₖ
          (passageBlock c₂ a h * (passageBlock c₂ b h')ᴴ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h' _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun h _ => (sum_kron_left _ _).symm
    _ = ∑ h', P₁ ⊗ₖ (passageBlock c₂ a h' * (passageBlock c₂ b h')ᴴ) := by
        refine Finset.sum_congr rfl fun h' _ => ?_
        simp only [m1]
        rw [Finset.sum_eq_single h']
        · rw [if_pos rfl]
        · intro h _ hh; rw [if_neg hh, zero_kronecker]
        · simp
    _ = P₁ ⊗ₖ ∑ h', passageBlock c₂ a h' * (passageBlock c₂ b h')ᴴ := (kronecker_sum_right _ _).symm
    _ = _ := by rw [m2]; split_ifs <;> simp

theorem successive_colProd (c1 : ∀ x a b, passageBlock c₁ a x * passageBlock c₁ b x =
      if a = b then passageBlock c₁ a x else 0)
    (c2 : ∀ x a b, passageBlock c₂ a x * passageBlock c₂ b x = if a = b then passageBlock c₂ a x else 0)
    (x a b : D) :
    passageBlock (successiveCarrierPassage c₁ c₂) a x * passageBlock (successiveCarrierPassage c₁ c₂) b x =
      if a = b then passageBlock (successiveCarrierPassage c₁ c₂) a x else 0 := by
  simp only [passageBlock_successiveCarrierPassage, Matrix.sum_mul, Matrix.mul_sum, ← mul_kronecker_mul]
  rw [Finset.sum_comm]
  have e : ∀ h, ∑ h', (passageBlock c₁ h x * passageBlock c₁ h' x) ⊗ₖ
      (passageBlock c₂ a h * passageBlock c₂ b h') =
      passageBlock c₁ h x ⊗ₖ (passageBlock c₂ a h * passageBlock c₂ b h) := by
    intro h
    rw [Finset.sum_eq_single h]
    · rw [c1, if_pos rfl]
    · intro h' _ hh; rw [c1, if_neg (Ne.symm hh), zero_kronecker]
    · simp
  rw [Finset.sum_congr rfl fun h _ => e h]
  split_ifs with hab
  · subst hab
    exact Finset.sum_congr rfl fun h _ => by rw [c2, if_pos rfl]
  · exact Finset.sum_eq_zero fun h _ => by rw [c2, if_neg hab, kronecker_zero]

/-- **The passage letter by letter is a passage on the range of `P₁ ⊗ P₂`.** -/
theorem passageOnRange_successive (h₁ : PassageOnRange P₁ c₁) (h₂ : PassageOnRange P₂ c₂) :
    PassageOnRange (P₁ ⊗ₖ P₂) (successiveCarrierPassage c₁ c₂) := by
  obtain ⟨a1, m1, r1, c1, s1, t1⟩ := h₁
  obtain ⟨a2, m2, r2, c2, s2, t2⟩ := h₂
  have A := successive_adj_blocks ((adj_mul_eq_iff_blocks _ _).1 a1) ((adj_mul_eq_iff_blocks _ _).1 a2)
  have B := successive_mul_adj_blocks ((mul_adj_eq_iff_blocks _ _).1 m1) ((mul_adj_eq_iff_blocks _ _).1 m2)
  have Cp := successive_colProd c1 c2
  refine ⟨(adj_mul_eq_iff_blocks _ _).2 A, (mul_adj_eq_iff_blocks _ _).2 B, fun a b => ⟨?_, ?_⟩, Cp,
    fun a => ?_, fun x => ?_⟩
  · rw [passageBlock_successiveCarrierPassage, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun h _ => by rw [← mul_kronecker_mul, (r1 h b).1, (r2 a h).1]
  · rw [passageBlock_successiveCarrierPassage, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun h _ => by rw [← mul_kronecker_mul, (r1 h b).2, (r2 a h).2]
  · simp only [passageBlock_successiveCarrierPassage]
    rw [Finset.sum_comm]
    simp only [← sum_kron_left, s1, ← kronecker_sum_right, s2]
  · simp only [passageBlock_successiveCarrierPassage]
    rw [Finset.sum_comm]
    simp only [← kronecker_sum_right, t2, ← sum_kron_left, t1]

end SymPlGH.Paper.Section15Steps
