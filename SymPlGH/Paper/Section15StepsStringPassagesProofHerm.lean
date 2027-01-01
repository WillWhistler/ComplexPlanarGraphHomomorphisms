module

public import SymPlGH.Paper.Section15StepsStringPassagesProofSucc

/-!
# Section 15.11, Lemma 15.38 (7g): the entries of a passage on a range are Hermitian

For a passage `c` on the range of `Q`, the entries `T_i = B(i, b)` of a column satisfy `∑ T_i^* T_i = Q`
and `T_i T_j = [i = j] T_j`, so `T_j^* T_j = T_j` and `T_j` is Hermitian. The adjoint of a map that commutes
with two such passages commutes with them.

* `PassageOnRange.block_herm`: the entries are Hermitian.
* `commutesPass_adjoint_of_herm`: `c' (1 ⊗ f) = (f ⊗ 1) c` gives `c (1 ⊗ f^*) = (f^* ⊗ 1) c'`.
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

/-- **The entries of a passage on a range are Hermitian.** -/
theorem PassageOnRange.block_herm {Q : Matrix X X ℂ} {c : Matrix (X × D) (D × X) ℂ} (h : PassageOnRange Q c)
    (a b : D) : (passageBlock c a b)ᴴ = passageBlock c a b := by
  obtain ⟨h1, -, h3, h4, -, -⟩ := h
  have hs := (adj_mul_eq_iff_blocks c Q).1 h1 b b
  rw [if_pos rfl] at hs
  have e : (passageBlock c a b)ᴴ * passageBlock c a b = passageBlock c a b := by
    calc (passageBlock c a b)ᴴ * passageBlock c a b
        = ∑ i, (passageBlock c i b)ᴴ * (passageBlock c i b * passageBlock c a b) := by
          rw [Finset.sum_eq_single a]
          · rw [h4, if_pos rfl]
          · intro i _ hi; rw [h4, if_neg hi, Matrix.mul_zero]
          · simp
      _ = Q * passageBlock c a b := by
          rw [← hs, Matrix.sum_mul]; simp only [Matrix.mul_assoc]
      _ = passageBlock c a b := (h3 a b).2
  rw [← e, conjTranspose_mul, conjTranspose_conjTranspose]

/-- **The adjoint of a map commuting with two passages with Hermitian entries commutes with them.** -/
theorem commutesPass_adjoint_of_herm {c : Matrix (X × D) (D × X) ℂ} {c' : Matrix (Y × D) (D × Y) ℂ}
    {f : Matrix Y X ℂ} (hc : ∀ a b, (passageBlock c a b)ᴴ = passageBlock c a b)
    (hc' : ∀ a b, (passageBlock c' a b)ᴴ = passageBlock c' a b) (hf : CommutesPass c c' f) :
    CommutesPass c' c fᴴ := by
  rw [commutesPass_iff_block] at hf ⊢
  intro a b
  have e := congrArg conjTranspose (hf a b)
  rw [conjTranspose_mul, conjTranspose_mul, hc, hc'] at e
  exact e.symm

end SymPlGH.Paper.Section15Steps
