module

public import SymPlGH.Evaluation.Odd.Fine.FrameRightUnits

/-!
# Frame matrices opened from a Kronecker product on the last two slots (Lemma 15.17 of the base change)

Lemma 15.17 (proof: the realization `F_B(U X)` at the last pair of slots, `B` the slots before
them, is diagonal in the points of the slots of `B`).

* `slotOpenMat`: the matrix of all slots opened from a matrix `A` of the points of the last two slots: diagonal in the
  points of the slots before them, with `A` on the last two;
* `pairOpened_slotOpenMat`: `slotOpenMat A ⊗ C` is opened from `A ⊗ C`; `PairOpened.left_unique`: an opened matrix is
  determined by the matrix of the last two slots;
* `slotOpenMat_diagonal`: a diagonal matrix opens to the diagonal matrix of its entries at the points of the
  last two slots; for an indicator it is an orthogonal projection (`openInd_idem`, `openInd_conjTranspose`);
* `compress_proj_kron`: the compression of `Q ⊗ C` by a matrix `ι`, for an orthogonal projection `Q`, is
  `((Q ι) ⊗ 1)ᴴ (1 ⊗ C) ((Q ι) ⊗ 1)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.Evaluation.Frames
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}
  {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb]

/-- **The opening of a matrix of the last two slots to all slots**: diagonal in the points of the slots before the
last two. -/
def slotOpenMat : {n : ℕ} → (sort : Fin (n + 2) → σ) → Matrix (F.Tup (lastTwo sort)) (F.Tup (lastTwo sort)) ℂ →
    Matrix (F.Tup sort) (F.Tup sort) ℂ
  | 0, _, A => A
  | n + 1, sort, A => Matrix.of fun τ τ' =>
      if τ 0 = τ' 0 then slotOpenMat (n := n) (slotTail sort) A (Fin.tail τ) (Fin.tail τ') else 0

/-- **`slotOpenMat A ⊗ C` is opened from `A ⊗ C`.** -/
theorem pairOpened_slotOpenMat (C : Matrix Yb Ya ℂ) {n : ℕ} (sort : Fin (n + 2) → σ)
    (A : Matrix (F.Tup (lastTwo sort)) (F.Tup (lastTwo sort)) ℂ) :
    PairOpened sort (slotOpenMat sort A ⊗ₖ C) (A ⊗ₖ C) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    refine ⟨slotOpenMat (slotTail sort) A ⊗ₖ C, ?_, ih (slotTail sort) A⟩
    intro x ρ y x' ρ' y'
    simp only [Matrix.kroneckerMap_apply, slotOpenMat, Matrix.of_apply, Fin.cons_zero, Fin.tail_cons]
    split_ifs <;> simp

/-- **An opened matrix is determined by its matrix of the last two slots.** -/
theorem PairOpened.left_unique {n : ℕ} {sort : Fin (n + 2) → σ} {M M' : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ}
    {f : Matrix (F.Tup (lastTwo sort) × Yb) (F.Tup (lastTwo sort) × Ya) ℂ}
    (h : PairOpened sort M f) (h' : PairOpened sort M' f) : M = M' := by
  induction n with
  | zero => exact h.trans h'.symm
  | succ n ih =>
    obtain ⟨g, hM, hg⟩ := h
    obtain ⟨g', hM', hg'⟩ := h'
    have e : g = g' := ih hg hg'
    subst e
    ext ⟨τ, y⟩ ⟨τ', y'⟩
    have a := hM (τ 0) (Fin.tail τ) y (τ' 0) (Fin.tail τ') y'
    have b := hM' (τ 0) (Fin.tail τ) y (τ' 0) (Fin.tail τ') y'
    rw [Fin.cons_self_tail, Fin.cons_self_tail] at a b
    rw [a, b]

/-- **A diagonal matrix opens to the diagonal of its entries at the points of the last two slots.** -/
theorem slotOpenMat_diagonal {n : ℕ} (sort : Fin (n + 2) → σ) (d : F.Tup (lastTwo sort) → ℂ) :
    slotOpenMat sort (Matrix.diagonal d) = Matrix.diagonal (fun τ => d (lastPart sort τ)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext τ τ'
    have e := congrFun (congrFun (ih (slotTail sort) d) (Fin.tail τ)) (Fin.tail τ')
    simp only [slotOpenMat, Matrix.of_apply]
    erw [e]
    simp only [Matrix.diagonal_apply]
    by_cases h0 : τ 0 = τ' 0
    · by_cases ht : Fin.tail τ = Fin.tail τ'
      · have e : τ = τ' := by
          rw [← Fin.cons_self_tail τ, ← Fin.cons_self_tail τ', h0, ht]
        subst e
        simp [lastPart]
      · have e : τ ≠ τ' := fun e => ht (e ▸ rfl)
        simp [h0, ht, e]
    · have e : τ ≠ τ' := fun e => h0 (e ▸ rfl)
      simp [h0, e]

/-- The opened indicator of a point of the last two slots. -/
abbrev openInd {n : ℕ} (sort : Fin (n + 2) → σ) (x₀ : F.Tup (lastTwo sort)) : Matrix (F.Tup sort) (F.Tup sort) ℂ :=
  slotOpenMat sort (Matrix.diagonal fun x => if x = x₀ then (1 : ℂ) else 0)

/-- The open indicator of `x₀` is the diagonal matrix selecting the tuples whose last pair is `x₀`. -/
theorem openInd_eq {n : ℕ} (sort : Fin (n + 2) → σ) (x₀ : F.Tup (lastTwo sort)) :
    openInd sort x₀ = Matrix.diagonal (fun τ => if lastPart sort τ = x₀ then (1 : ℂ) else 0) :=
  slotOpenMat_diagonal sort _

/-- The opening indicators are idempotent. -/
theorem openInd_idem {n : ℕ} (sort : Fin (n + 2) → σ) (x₀ : F.Tup (lastTwo sort)) :
    openInd sort x₀ * openInd sort x₀ = openInd sort x₀ := by
  rw [openInd_eq, Matrix.diagonal_mul_diagonal]
  congr 1
  funext τ
  by_cases h : lastPart sort τ = x₀ <;> simp [h]

/-- The opening indicators are self-adjoint. -/
theorem openInd_conjTranspose {n : ℕ} (sort : Fin (n + 2) → σ) (x₀ : F.Tup (lastTwo sort)) :
    (openInd sort x₀)ᴴ = openInd sort x₀ := by
  rw [openInd_eq, Matrix.diagonal_conjTranspose]
  congr 1
  funext τ
  by_cases h : lastPart sort τ = x₀ <;> simp [h]

/-- **The compression of `Q ⊗ C` by a matrix `ι`, for an orthogonal projection `Q`** is the compression of `1 ⊗ C`
by `(Q ι) ⊗ 1`. -/
theorem compress_proj_kron {T K : Type} [Fintype T] [DecidableEq T] [Fintype K] [DecidableEq K]
    (ι : Matrix T K ℂ) {Q : Matrix T T ℂ} (hidem : Q * Q = Q) (hsa : Qᴴ = Q) (C : Matrix Yb Ya ℂ) :
    ιᴴ ⊗ₖ (1 : Matrix Yb Yb ℂ) * (Q ⊗ₖ C) * (ι ⊗ₖ (1 : Matrix Ya Ya ℂ)) =
      ((Q * ι) ⊗ₖ (1 : Matrix Yb Yb ℂ))ᴴ * ((1 : Matrix T T ℂ) ⊗ₖ C) * ((Q * ι) ⊗ₖ (1 : Matrix Ya Ya ℂ)) := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_mul, hsa,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul]
  simp only [Matrix.mul_one, Matrix.one_mul]
  rw [← Matrix.mul_assoc (ιᴴ * Q) Q ι, Matrix.mul_assoc ιᴴ Q Q, hidem]

end SymPlGH.Evaluation.Odd.Fine
