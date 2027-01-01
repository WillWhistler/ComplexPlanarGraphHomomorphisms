module

public import SymPlGH.Evaluation.Odd.Fine.MidCutMerge
public import SymPlGH.Core.Matrix.MatrixCablePassage
public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance
public import SymPlGH.Evaluation.Odd.Codes.FrobFrameSlotRight

/-!
# The conjugate of a projection on the pairs by the passage of the frame with the pairs Lemma 13.19, Lemma 15.17

Lemma 13.19 (the passage through a word is the successive passage through its letters; the passage of a
frame with adjoined pairs is the old frame, then the pairs), Lemma 15.17, Lemma 15.16.

For the successive passage `Π = (left, right)` of a frame `U` and then pairs `S` past a carrier `Y`:

* `successive_conj_pairs`: **a matrix `E` on the pairs conjugated by the successive passage is the identity of the
  frame beside `E` conjugated by the passage of the pairs**, when the passage of the frame is an isometry;
* `magic_conj_single`: **for a magic passage of the pairs the conjugate of the projection on one pair `π` is block
  diagonal**, with the blocks of the passage out of `π` (the premise `hconj` of `midCut_merge`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {Y U S : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U] [Fintype S] [DecidableEq S]

/-- **A matrix on the pairs conjugated by the successive passage of the frame and the pairs** is the identity of the
frame beside its conjugate by the passage of the pairs. -/
theorem successive_conj_pairs (left : Matrix (Y × U) (U × Y) ℂ) (right : Matrix (Y × S) (S × Y) ℂ)
    (hl : leftᴴ * left = 1) (E : Matrix S S ℂ) :
    (successiveCablePassage left right)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ ((1 : Matrix U U ℂ) ⊗ₖ E)) *
        successiveCablePassage left right =
      ((1 : Matrix U U ℂ) ⊗ₖ (rightᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ E) * right)).submatrix (Equiv.prodAssoc U S Y)
        (Equiv.prodAssoc U S Y) := by
  have hD : leftᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ (1 : Matrix U U ℂ)) * left =
      (1 : Matrix U U ℂ) ⊗ₖ (1 : Matrix Y Y ℂ) := by
    rw [one_kronecker_one, Matrix.mul_one, hl, one_kronecker_one]
  exact Codes.successiveCablePassage_conj_kronecker left right 1 E hD

/-- **For a magic passage of the pairs, the conjugate of the projection on one pair is block diagonal** with the
blocks of the passage out of that pair. -/
theorem magic_conj_single (right : Matrix (Y × S) (S × Y) ℂ) (hr : CheckerboardBlockProjections right) (π : S) :
    rightᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ Matrix.single π π (1 : ℂ)) * right =
      blockDiagPairs (fun s => passageBlock right π s) := by
  ext ⟨s, y⟩ ⟨s', y'⟩
  have hp := congrFun (congrFun (hr.rowProduct π s s') y) y'
  have hh : ∀ y₁, star (right (y₁, π) (s, y)) = right (y, π) (s, y₁) := fun y₁ => by
    have := congrFun (congrFun (hr.hermitian π s) y) y₁
    simpa [Matrix.IsHermitian, passageBlock, Matrix.conjTranspose_apply] using congrFun (congrFun
      (hr.hermitian π s).eq y) y₁
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.single_apply, blockDiagPairs, Matrix.of_apply, passageBlock] at hp ⊢
  simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, and_self, ite_and]
  have e1 : ∀ (x : Y) (x₁ : S), (∑ x₂ : Y, if π = x₁ then if x₂ = x then star (right (x₂, π) (s, y)) else 0 else 0) =
      if π = x₁ then star (right (x, π) (s, y)) else 0 := by
    intro x x₁
    split_ifs with h
    · simp
    · simp
  simp only [e1]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [hh]
  rw [hp]
  split_ifs <;> rfl

end SymPlGH.Evaluation.Odd.Fine
