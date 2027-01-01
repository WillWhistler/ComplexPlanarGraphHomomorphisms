module

public import SymPlGH.Evaluation.Frames.FrameRestrict
public import SymPlGH.Evaluation.Odd.Fine.OpenedBimodule
public import SymPlGH.Evaluation.Odd.Fine.RegularStandard
public import SymPlGH.Evaluation.Odd.Fine.FrobeniusCompress

/-!
# The reference on fewer slots inside the reference on more slots (Sections 13 and 15)

Section 13 (the regular part `K = OA` of the frame, a special dagger Frobenius algebra),
Lemma 15.17.

Let `R` be a slot resolution of the slots `1, …, N` and `R'` one of the slots `0, …, N`. On the
compressed coordinates the restriction of `FrameRestrict` is the map of columns
`restrictCol R' R a = R'.ιᴴ Q'(1 ⊗ R.ι a)` (`restrictCol`). It is multiplicative for the compressed
products (`restrictCol_mul`: the compressed product is the compression of the frame product,
`compMulOf_col`, and the restriction depends only on regular parts and is multiplicative) and sends the
unit to the unit (`restrictCol_unit`). Hence the left multiplications give a unital algebra
homomorphism `restrictAlgHom R' R : R.refAlg →ₐ[ℂ] R'.refAlg` of the references
(`T ↦ L'_(restrictCol (T 1))`): a matrix commuting with the right multiplications is the left
multiplication by its value at the unit (`IntertwinesRightProduct.eq_leftAction`).

It preserves adjoints (`restrictAlgHom_star`, so `restrictStarAlgHom` is a unital star homomorphism).
The compressed left multiplication is the compression of the frame left multiplication
(`leftAction_compMulOf`); the regular projection commutes with frame left multiplications and their
adjoints (`frameLeft_regular_left`, `frameLeft_regular_right`, `regular_comm_adj`); and the adjoint left
multiplication by an element constant in slot `0`, applied to the unit, is constant in slot `0`
(`FrameRestrict.frameLeft_adj_unit_headConst`, from the column sums of the cabled crossings). So both
`ρ(Tᴴ)` and `ρ(T)ᴴ` are the left multiplication by `ι'ᴴ Q' L(1 ⊗ ι c)ᴴ 1`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin ((n + 1) + 2) → σ}
  {k k' : ℕ} (R' : F.SlotResolution sort k') (R : F.SlotResolution (tailSort sort) k)

/-- A column as a vector. -/
abbrev colVec {X : Type} (a : Matrix X Unit ℂ) : X → ℂ := fun i => a i ()

/-- A vector as a column. -/
abbrev vecCol {X : Type} (v : X → ℂ) : Matrix X Unit ℂ := Matrix.of fun i _ => v i

/-- Entries of the left action of `a` applied to `b`. -/
theorem leftAction_mul_col {X : Type} [Fintype X] [DecidableEq X] (m : Matrix X (X × X) ℂ)
    (a b : Matrix X Unit ℂ) (t : X) :
    (frobeniusLeftAction m a * b) t () = ∑ x, ∑ z, m t (x, z) * a x () * b z () := by
  simp only [frobeniusLeftAction, insertLeftUnit, Matrix.mul_apply, Matrix.submatrix_apply,
    kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply, id, Finset.sum_mul, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]

/-- A Kronecker product applied to a product vector is the product of the two applications. -/
theorem kron_mulVec_pair' {A B C D : Type} [Fintype B] [Fintype D] (M : Matrix A B ℂ) (N : Matrix C D ℂ)
    (v : B → ℂ) (u : D → ℂ) :
    (M ⊗ₖ N) *ᵥ (fun p : B × D => v p.1 * u p.2) = fun p => (M *ᵥ v) p.1 * (N *ᵥ u) p.2 := by
  funext p
  simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The compressed product is the compression of the frame product.** -/
theorem compMulOf_col {m : ℕ} {w : Fin (m + 2) → σ} {k₀ : ℕ} (ι : Matrix (F.Tup w) (Fin k₀) ℂ)
    (a b : Matrix (Fin k₀) Unit ℂ) :
    colVec (frobeniusLeftAction (F.compMulOf w ι) a * b) =
      ιᴴ *ᵥ F.frameProd w (ι *ᵥ colVec a) (ι *ᵥ colVec b) := by
  funext t
  change (frobeniusLeftAction (F.compMulOf w ι) a * b) t () = _
  rw [leftAction_mul_col, F.frameProd_eq_mulVec, ← kron_mulVec_pair', Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, ← F.compMul_eq_compMulOf]
  simp only [compMul, mulVec, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

section Star

/-- The identity tensored with `P` composed with inserting the left unit is inserting the left unit
    followed by `P`. -/
theorem one_kron_insertLeftUnit {A : Type} [Fintype A] [DecidableEq A] (P : Matrix A A ℂ) (a : Matrix A Unit ℂ) :
    ((1 : Matrix A A ℂ) ⊗ₖ P) * insertLeftUnit a = insertLeftUnit a * P := by
  ext ⟨x, z⟩ y
  simp [insertLeftUnit, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  exact mul_comm _ _

/-- The left frame action of `w` is the frame multiplication applied to the left unit inserted at
    the column of `w`. -/
theorem frameLeft_eq {M : ℕ} (w' : Fin M → σ) (w : F.Tup w' → ℂ) :
    F.frameLeft w' w = F.frameMul w' * insertLeftUnit (vecCol w) := by
  ext z y
  simp only [frameLeft, Matrix.of_apply, insertLeftUnit, Matrix.mul_apply, Matrix.submatrix_apply,
    kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply, id, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The compressed left multiplication is the compressed frame left multiplication.** -/
theorem leftAction_compMulOf {m : ℕ} {w : Fin (m + 2) → σ} {k₀ : ℕ} (ι : Matrix (F.Tup w) (Fin k₀) ℂ)
    (a : Matrix (Fin k₀) Unit ℂ) :
    frobeniusLeftAction (F.compMulOf w ι) a = ιᴴ * F.frameLeft w (ι *ᵥ colVec a) * ι := by
  rw [← F.compMul_eq_compMulOf, frobeniusLeftAction, compMul, Matrix.mul_assoc, kron_insertLeftUnit,
    frameLeft_eq]
  have : vecCol (ι *ᵥ colVec a) = ι * a := by
    ext i u; cases u; simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
  rw [this]
  simp only [Matrix.mul_assoc]

/-- The frame left action of the regular part of `v` is the regular projection times the frame left
    action of `v`. -/
theorem frameLeft_regular_left {m : ℕ} {w : Fin (m + 2) → σ} {k₀ : ℕ} (S : F.SlotResolution w k₀)
    (v : F.Tup w → ℂ) : F.frameLeft w ((S.ι * S.ιᴴ) *ᵥ v) = S.ι * S.ιᴴ * F.frameLeft w v := by
  rw [frameLeft_eq, frameLeft_eq]
  have : vecCol ((S.ι * S.ιᴴ) *ᵥ v) = (S.ι * S.ιᴴ) * vecCol v := by
    ext i u; cases u; simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
  rw [this, ← kron_one_insertLeftUnit, ← Matrix.mul_assoc, S.frameMul_regular_left, Matrix.mul_assoc]

/-- The frame left action commutes with the regular range projection. -/
theorem frameLeft_regular_right {m : ℕ} {w : Fin (m + 2) → σ} {k₀ : ℕ} (S : F.SlotResolution w k₀)
    (v : F.Tup w → ℂ) : F.frameLeft w v * (S.ι * S.ιᴴ) = S.ι * S.ιᴴ * F.frameLeft w v := by
  rw [frameLeft_eq, Matrix.mul_assoc, ← one_kron_insertLeftUnit, ← Matrix.mul_assoc,
    S.frameMul_regular_right, Matrix.mul_assoc]

/-- The range projection of a slot resolution is self-adjoint. -/
theorem regular_herm {m : ℕ} {w : Fin (m + 2) → σ} {k₀ : ℕ} (S : F.SlotResolution w k₀) :
    (S.ι * S.ιᴴ)ᴴ = S.ι * S.ιᴴ := by
  rw [conjTranspose_mul, conjTranspose_conjTranspose]

/-- The adjoint frame left action commutes with the regular range projection. -/
theorem regular_comm_adj {m : ℕ} {w : Fin (m + 2) → σ} {k₀ : ℕ} (S : F.SlotResolution w k₀)
    (v : F.Tup w → ℂ) : (F.frameLeft w v)ᴴ * (S.ι * S.ιᴴ) = S.ι * S.ιᴴ * (F.frameLeft w v)ᴴ := by
  have h := congrArg conjTranspose (frameLeft_regular_right S v)
  rw [Matrix.conjTranspose_mul (F.frameLeft w v) (S.ι * S.ιᴴ),
    Matrix.conjTranspose_mul (S.ι * S.ιᴴ) (F.frameLeft w v), regular_herm] at h
  exact h.symm

end Star

end SymPlGH.Evaluation.Odd.Fine
