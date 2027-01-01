module

public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance

/-!
# A passage is the same thing as a magic unitary

A passage of a label wire through a wire is a unitary `pass` that carries the vector `1` of the
label wire across (`∑ x, passageBlock pass a x = 1` for every output label `a`) and is natural for
the adjoint of the copying tensor (`MatrixPassNatural (successiveCablePassage pass pass) pass
coordinateCopyᴴ`). The library proves that the entries of a passage are orthogonal projections,
orthogonal along rows and along columns, with row and column sums the identity
(`checkerboardBlockProjections_of_copyNatural`).

This file proves the converse: an array of orthogonal projections whose rows and columns sum to the
identity is a passage (`passage_of_magicEntries`). Projections that sum to the identity are pairwise
orthogonal; orthogonality along rows gives the naturality for the copying tensor, and together with
the column sums it gives unitarity. The two directions together are `passage_iff_magicEntries`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.MagicUnitary

open Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker

variable {C X : Type*} [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X]

/-- Orthogonality along rows (one output label, two input labels) is the naturality of the matrix
for the adjoint of the copying tensor. -/
theorem copyNatural_of_rowProduct (pass : Matrix (X × C) (C × X) ℂ)
    (rowProduct : ∀ a x z, passageBlock pass a x * passageBlock pass a z =
      if x = z then passageBlock pass a x else 0) :
    MatrixPassNatural (successiveCablePassage pass pass) pass (coordinateCopy (C := C))ᴴ := by
  rw [matrixPassNatural_iff_block]
  rintro v ⟨u₁, u₂⟩
  have left : (∑ w : C, (coordinateCopy (C := C))ᴴ w (u₁, u₂) • passageBlock pass v w) =
      if u₁ = u₂ then passageBlock pass v u₁ else 0 := by
    simp only [Matrix.conjTranspose_apply, coordinateCopy, Prod.mk.injEq, apply_ite star,
      star_one, star_zero, ite_smul, one_smul, zero_smul]
    by_cases e : u₁ = u₂
    · subst e
      rw [Finset.sum_eq_single u₁]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
    · simp only [e, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro b _
      have ne : ¬(u₁ = b ∧ u₂ = b) := fun h => e (h.1.trans h.2.symm)
      simp only [ne, ↓reduceIte]
  have right : (∑ w : C × C, (coordinateCopy (C := C))ᴴ v w •
      passageBlock (successiveCablePassage pass pass) w (u₁, u₂)) =
      passageBlock pass v u₁ * passageBlock pass v u₂ := by
    rw [Finset.sum_eq_single (v, v)]
    · simp [Matrix.conjTranspose_apply, coordinateCopy, passageBlock_successiveCablePassage]
    · intro w _ hw
      simp only [Matrix.conjTranspose_apply, coordinateCopy]
      simp only [hw, ↓reduceIte, star_zero, zero_smul]
    · simp
  rw [left, right, rowProduct]

/-- The columns of a magic array give a matrix with orthonormal columns. -/
theorem isometry_of_blocks (pass : Matrix (X × C) (C × X) ℂ)
    (herm : ∀ a x, (passageBlock pass a x).IsHermitian)
    (rowProduct : ∀ a x z, passageBlock pass a x * passageBlock pass a z =
      if x = z then passageBlock pass a x else 0)
    (columnSum : ∀ x, ∑ a, passageBlock pass a x = 1) :
    passᴴ * pass = 1 := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  have entry (b : C) (w : X) : star (pass (w, b) (x, y)) = passageBlock pass b x y w := by
    have h := congrFun (congrFun (herm b x).eq y) w
    simp only [Matrix.conjTranspose_apply] at h
    exact h
  have step : (passᴴ * pass) (x, y) (x', y') =
      (∑ b, passageBlock pass b x * passageBlock pass b x') y y' := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, entry,
      Matrix.sum_apply]
    rw [Finset.sum_comm]
    rfl
  rw [step]
  simp only [rowProduct]
  by_cases e : x = x'
  · subst e
    simp only [↓reduceIte, columnSum, Matrix.one_apply, Prod.mk.injEq, true_and]
  · simp only [e, ↓reduceIte, Finset.sum_const_zero, Matrix.zero_apply, Matrix.one_apply,
      Prod.mk.injEq, false_and]

/-- The rows of a magic array give a matrix with orthonormal rows. -/
theorem coisometry_of_blocks (pass : Matrix (X × C) (C × X) ℂ)
    (herm : ∀ a x, (passageBlock pass a x).IsHermitian)
    (columnProduct : ∀ x a c, passageBlock pass a x * passageBlock pass c x =
      if a = c then passageBlock pass a x else 0)
    (rowSum : ∀ a, ∑ x, passageBlock pass a x = 1) :
    pass * passᴴ = 1 := by
  ext ⟨y, b⟩ ⟨y', b'⟩
  have entry (a : C) (w : X) : star (pass (y', b') (a, w)) = passageBlock pass b' a w y' := by
    have h := congrFun (congrFun (herm b' a).eq w) y'
    simp only [Matrix.conjTranspose_apply] at h
    exact h
  have step : (pass * passᴴ) (y, b) (y', b') =
      (∑ a, passageBlock pass b a * passageBlock pass b' a) y y' := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, entry,
      Matrix.sum_apply]
    rfl
  rw [step]
  simp only [columnProduct]
  by_cases e : b = b'
  · subst e
    simp only [↓reduceIte, rowSum, Matrix.one_apply, Prod.mk.injEq, and_true]
  · simp only [e, ↓reduceIte, Finset.sum_const_zero, Matrix.zero_apply, Matrix.one_apply,
      Prod.mk.injEq, and_false]

/-- **A magic unitary is a passage.** If the entries `passageBlock pass a x` of a matrix
`pass : X ⊗ C → C ⊗ X` are orthogonal projections whose rows and whose columns sum to the identity,
then `pass` is unitary, natural for the adjoint of the copying tensor of the label set `C`, and
carries the vector `1` of the label wire across; that is, `pass` is a passage. -/
theorem passage_of_magicEntries (pass : Matrix (X × C) (C × X) ℂ)
    (herm : ∀ a x, (passageBlock pass a x).IsHermitian)
    (idem : ∀ a x, IsIdempotentElem (passageBlock pass a x))
    (rowSum : ∀ a, ∑ x, passageBlock pass a x = 1)
    (columnSum : ∀ x, ∑ a, passageBlock pass a x = 1) :
    passᴴ * pass = 1 ∧ pass * passᴴ = 1 ∧
      MatrixPassNatural (successiveCablePassage pass pass) pass (coordinateCopy (C := C))ᴴ ∧
      ∀ a, ∑ x, passageBlock pass a x = 1 := by
  have rowProduct (a x z : C) := product_eq_of_projection_sum (fun x => passageBlock pass a x)
    (fun x => herm a x) (fun x => idem a x) (rowSum a) x z
  have columnProduct (x a c : C) := product_eq_of_projection_sum (fun a => passageBlock pass a x)
    (fun a => herm a x) (fun a => idem a x) (columnSum x) a c
  exact ⟨isometry_of_blocks pass herm rowProduct columnSum,
    coisometry_of_blocks pass herm columnProduct rowSum, copyNatural_of_rowProduct pass rowProduct,
    rowSum⟩

/-- **A passage is a magic unitary, and conversely.** A matrix `pass : X ⊗ C → C ⊗ X` is a
unitary that carries the vector `1` of the label wire across and is natural for the adjoint of the
copying tensor if and only if its entries are orthogonal projections whose rows and columns sum to
the identity. -/
theorem passage_iff_magicEntries (pass : Matrix (X × C) (C × X) ℂ) :
    (passᴴ * pass = 1 ∧ pass * passᴴ = 1 ∧
      MatrixPassNatural (successiveCablePassage pass pass) pass (coordinateCopy (C := C))ᴴ ∧
      ∀ a, ∑ x, passageBlock pass a x = 1) ↔
    ((∀ a x, (passageBlock pass a x).IsHermitian) ∧
      (∀ a x, IsIdempotentElem (passageBlock pass a x)) ∧
      (∀ a, ∑ x, passageBlock pass a x = 1) ∧ (∀ x, ∑ a, passageBlock pass a x = 1)) := by
  constructor
  · rintro ⟨iso, coiso, copy, unit⟩
    have blocks := checkerboardBlockProjections_of_copyNatural pass iso coiso copy unit
    exact ⟨blocks.hermitian, blocks.idempotent, blocks.rowSum, blocks.columnSum⟩
  · rintro ⟨herm, idem, rowSum, columnSum⟩
    exact passage_of_magicEntries pass herm idem rowSum columnSum

end SymPlGH.Paper.MagicUnitary
