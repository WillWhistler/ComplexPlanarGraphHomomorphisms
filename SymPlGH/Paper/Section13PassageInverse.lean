module

public import SymPlGH.Paper.Section13LabelsEntries
public import SymPlGH.Core.Checkerboard.CheckerboardRankOnePassages

/-!
# The inverse of a passage between label wires

A passage `h` of a label wire through a label wire `X` is a passage between label wires when its
inverse `h^* = h^{-1}` is a passage of `X` through the label wire (Section 13.2 of the paper): the
entries of `h^*` are projections whose rows and columns sum to the identity. Then every entry of `h`
fixes the vector `1` of `X` (`passageBlock_ones_of_inverse`). The passage `f̃` that `h^{-1}` induces
on the matrices of the label wire has projections as entries (`inducedPassage_block_hermitian`,
`inducedPassage_block_idempotent`), and the restriction `f` of `T = (h ⊗ 1)(1 ⊗ h) = f̃^*` to the
range of an isometry `B` with `T (B ⊗ 1) = (1 ⊗ B) f` has an inverse `f^*` with projection entries
(`blocks_conjTranspose_of_restriction`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.LabelsEntries

open Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

/-- If the inverse `h^*` of `h` has entries that are projections with the column sums `1`, then
every entry of `h` fixes the vector `1` of `X`: `h` carries the vector `1` of the label wire past
every vector of `X`. -/
theorem passageBlock_ones_of_inverse {h : Matrix (X × I) (I × X) ℂ}
    (inverse : CheckerboardBlockProjections hᴴ) :
    ∀ k i, passageBlock h k i *ᵥ (1 : X → ℂ) = if k = i then 1 else 0 := by
  intro k i
  funext y
  have column := congrFun (congrFun (inverse.columnSum y) i) k
  simp only [Matrix.sum_apply, passageBlock, Matrix.conjTranspose_apply, Matrix.one_apply] at column
  have sum : ∑ z, h (y, k) (i, z) = if k = i then 1 else 0 := by
    have := congrArg star column
    simp only [star_sum, star_star] at this
    rw [this]
    by_cases e : k = i
    · subst e; simp
    · simp [e, Ne.symm e]
  simp only [Matrix.mulVec, dotProduct, passageBlock, Pi.one_apply, mul_one]
  rw [sum]
  by_cases e : k = i <;> simp [e]

/-- The entry of the induced passage at `(a', a)` is `∑_c g_{c a} ⊗ g_{c a'}^T`. -/
theorem inducedPassage_block {Y U : Type} [Fintype Y] [Fintype U] (g : Matrix (Y × U) (U × Y) ℂ)
    (a' a : U) :
    passageBlock (inducedPassage g) a' a = ∑ c, passageBlock g c a ⊗ₖ (passageBlock g c a')ᵀ := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [passageBlock, inducedPassage, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    Matrix.transpose_apply]

theorem inducedPassage_block_hermitian {Y U : Type} [Fintype Y] [DecidableEq Y] [Fintype U]
    [DecidableEq U] {g : Matrix (Y × U) (U × Y) ℂ} (gb : CheckerboardBlockProjections g) (a' a : U) :
    (passageBlock (inducedPassage g) a' a).IsHermitian := by
  have hA : ∀ c x (s t : Y), star (passageBlock g c x s t) = passageBlock g c x t s := by
    intro c x s t
    have := congrFun (congrFun (gb.hermitian c x).eq t) s
    simpa [Matrix.conjTranspose_apply] using this
  rw [inducedPassage_block]
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    Matrix.transpose_apply, star_sum, star_mul', hA]

theorem inducedPassage_block_idempotent {Y U : Type} [Fintype Y] [DecidableEq Y] [Fintype U]
    [DecidableEq U] {g : Matrix (Y × U) (U × Y) ℂ} (gb : CheckerboardBlockProjections g) (a' a : U) :
    IsIdempotentElem (passageBlock (inducedPassage g) a' a) := by
  rw [IsIdempotentElem, inducedPassage_block, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single c]
  · rw [← Matrix.mul_kronecker_mul, ← Matrix.transpose_mul, gb.columnProduct a c c,
      gb.columnProduct a' c c, if_pos rfl, if_pos rfl]
  · intro e _ off
    rw [← Matrix.mul_kronecker_mul, gb.columnProduct a c e, if_neg (Ne.symm off),
      Matrix.zero_kronecker]
  · simp

/-- **The inverse of the restriction is a passage**: if `T (B ⊗ 1) = (1 ⊗ B) f` for an isometry `B`
and a unitary `f`, and the entries of `T^*` are projections, then the entries of `f^*` are
projections whose rows and columns sum to the identity. -/
theorem blocks_conjTranspose_of_restriction {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z]
    [DecidableEq Z] (T : Matrix (X × Y) (Y × X) ℂ) (B : Matrix Y Z ℂ) (f : Matrix (X × Z) (Z × X) ℂ)
    (bIso : Bᴴ * B = 1) (natural : T * (B ⊗ₖ (1 : Matrix X X ℂ)) = ((1 : Matrix X X ℂ) ⊗ₖ B) * f)
    (fIso : fᴴ * f = 1) (fCoiso : f * fᴴ = 1)
    (herm : ∀ x x', (passageBlock Tᴴ x x').IsHermitian)
    (idem : ∀ x x', IsIdempotentElem (passageBlock Tᴴ x x')) :
    CheckerboardBlockProjections fᴴ := by
  have adj := congrArg Matrix.conjTranspose natural
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one] at adj
  have rel : ∀ x x', Bᴴ * passageBlock Tᴴ x x' = passageBlock fᴴ x x' * Bᴴ := by
    intro x x'
    ext z y
    have := congrFun (congrFun adj (z, x)) (x', y)
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
      passageBlock] at this ⊢
    simpa [ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq'] using this
  have form : ∀ x x', passageBlock fᴴ x x' = Bᴴ * passageBlock Tᴴ x x' * B := by
    intro x x'
    rw [rel, Matrix.mul_assoc, bIso, Matrix.mul_one]
  refine checkerboardBlockProjections_of_unitary_blocks fᴴ ?_ ?_ (fun x x' => ?_) (fun x x' => ?_)
  · rw [Matrix.conjTranspose_conjTranspose]; exact fCoiso
  · rw [Matrix.conjTranspose_conjTranspose]; exact fIso
  · rw [form]
    change (Bᴴ * passageBlock Tᴴ x x' * B)ᴴ = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      (herm x x').eq, Matrix.mul_assoc]
  · rw [IsIdempotentElem, form]
    have key : Bᴴ * passageBlock Tᴴ x x' * (B * Bᴴ) = Bᴴ * passageBlock Tᴴ x x' := by
      rw [rel, Matrix.mul_assoc, ← Matrix.mul_assoc Bᴴ B, bIso, Matrix.one_mul]
    calc Bᴴ * passageBlock Tᴴ x x' * B * (Bᴴ * passageBlock Tᴴ x x' * B)
        = (Bᴴ * passageBlock Tᴴ x x' * (B * Bᴴ)) * passageBlock Tᴴ x x' * B := by
          simp only [Matrix.mul_assoc]
      _ = Bᴴ * (passageBlock Tᴴ x x' * passageBlock Tᴴ x x') * B := by
          rw [key]; simp only [Matrix.mul_assoc]
      _ = Bᴴ * passageBlock Tᴴ x x' * B := by rw [(idem x x').eq]

end SymPlGH.Paper.LabelsEntries
