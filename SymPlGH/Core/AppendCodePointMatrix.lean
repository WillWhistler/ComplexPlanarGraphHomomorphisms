module

public import SymPlGH.Core.OneWireCopyPointBasis

/-!
# Appending and reading a code point

A point can be appended after a tuple. Appending it commutes
with placement on the old ports. Reading a copied final port
against a normalized code point gives the diagonal test for
that point.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix Equiv
open scoped Classical Kronecker

variable {C : Type*} [Fintype C] [DecidableEq C] {n : ℕ}

local notation "H" => (Fin (n + 1) → C)
local notation "H₁" => (Fin 1 → C)
local notation "W" => (Fin (n + 2) → C)
local notation "I" => (1 : Matrix H H ℂ)
local notation "I₁" => (1 : Matrix H₁ H₁ ℂ)
local notation "v" => (Fin.appendEquiv (n + 1) 1 : H × H₁ ≃ W)

/-- Leave the tuple unchanged and append the column of the code point. -/
def appendCodePointMatrix (p : Matrix H₁ Unit ℂ) : Matrix W H ℂ :=
  (I ⊗ₖ p).submatrix (Equiv.symm v) (fun x => (x, ()))

/-- Appending a point intertwines an operator with its placement
on the unchanged leading ports. -/
theorem appendCodePointMatrix_intertwine (M : Matrix H H ℂ) (p : Matrix H₁ Unit ℂ) :
    appendWireMatrix M * appendCodePointMatrix p = appendCodePointMatrix p * M := by
  let A := appendWireMatrix M
  let E : Matrix W H ℂ := appendCodePointMatrix p
  let r : H ≃ H × Unit := (Equiv.prodUnique H Unit).symm
  let I₀ : Matrix Unit Unit ℂ := 1
  have place : A.submatrix v v = M ⊗ₖ I₁ := by
    rw [show A = appendWireMatrix M from rfl, appendWireMatrix_eq_localize]
    change (localizeMatrix (Fin.castAddEmb 1) M).submatrix v v = _
    exact localizeMatrix_castAdd_submatrix_append M
  have read : E.submatrix v id = (I ⊗ₖ p).submatrix id r := by
    simp only [E, appendCodePointMatrix, Matrix.submatrix_submatrix, Equiv.symm_comp_self, Function.comp_id]
    rfl
  have left := Matrix.submatrix_mul_equiv A E v v id
  rw [place, read] at left
  have left' := Matrix.submatrix_mul_equiv (M ⊗ₖ I₁) (I ⊗ₖ p) id (Equiv.refl (H × H₁)) r
  simp only [Equiv.coe_refl, Matrix.submatrix_id_id, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul] at left'
  have right := Matrix.submatrix_mul_equiv E M v (Equiv.refl H) id
  simp only [Equiv.coe_refl, Matrix.submatrix_id_id, read] at right
  have right' := Matrix.submatrix_mul_equiv (I ⊗ₖ p) (M ⊗ₖ I₀) id r r
  have readM : (M ⊗ₖ I₀).submatrix r r = M := by
    ext i j
    change M i j * I₀ () () = M i j
    rw [show I₀ () () = 1 from rfl, mul_one]
  simp only [readM, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    show p * I₀ = p from Matrix.mul_one p] at right'
  apply (Matrix.reindex (Equiv.symm v) (Equiv.refl H)).injective
  exact left.symm.trans (left'.trans (right'.symm.trans right))

omit [Fintype C] in
private theorem appendCodePointMatrix_copy_apply (p : Matrix H₁ Unit ℂ) (x y : H) :
    appendCodePointMatrix p (appendLastCopy x) y =
      I x y * p (fun _ => x (Fin.last n)) () := by
  have read : Fin.append x (fun (_ : Fin 1) => x (Fin.last n)) = appendLastCopy x := by
    unfold appendLastCopy
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [show Fin.append x (fun (_ : Fin 1) => x (Fin.last n)) (Fin.last (n + 1)) =
        x (Fin.last n) from Fin.append_right _ _ (0 : Fin 1)]
      simp only [Fin.snoc_last]
    · rw [Fin.snoc_castSucc]
      change Fin.append x (fun (_ : Fin 1) => x (Fin.last n)) (Fin.castAdd 1 i) = x i
      exact Fin.append_left _ _ i
  rw [← read]
  change ((I ⊗ₖ p).submatrix (Equiv.symm v) (fun w => (w, ())))
    (v (x, fun _ => x (Fin.last n))) y = _
  rw [Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rfl

/-- The copied final port is read by a diagonal operator in the
original tuple coordinates. -/
theorem appendCodePointMatrix_copied_eq_diagonal (p : Matrix H₁ Unit ℂ) (a : H₁)
    (basis : ∀ x, p x () = if x = a then 1 else 0) :
    let D : Matrix W H ℂ := copyLastWireMatrix
    (appendCodePointMatrix (n := n) p)ᴴ * D =
      Matrix.diagonal (fun x : H => if (fun _ => x (Fin.last n)) = a then (1 : ℂ) else 0) := by
  ext x y
  rw [mul_copyLastWireMatrix, Matrix.conjTranspose_apply]
  rw [appendCodePointMatrix_copy_apply, basis, Matrix.one_apply, Matrix.diagonal_apply]
  by_cases equal : x = y
  · subst y
    by_cases pos : (fun _ => x (Fin.last n)) = a <;> simp [pos]
  · simp [equal, Ne.symm equal]

/-- Multiplying the COPY by the matching point effect gives a
Hermitian selector of the last coordinate. -/
theorem appendCodePointMatrix_copied_adjoint (p : Matrix H₁ Unit ℂ)
    (point : OneWireCopyPoint p) :
    let D : Matrix W H ℂ := copyLastWireMatrix
    ((appendCodePointMatrix p)ᴴ * D)ᴴ = (appendCodePointMatrix p)ᴴ * D := by
  let E : Matrix W H ℂ := appendCodePointMatrix p
  let D : Matrix W H ℂ := copyLastWireMatrix
  obtain ⟨a, basis⟩ := point.exists_basis
  have read : Eᴴ * D = Matrix.diagonal (fun x : H => if (fun _ => x (Fin.last n)) = a then 1 else 0) :=
    appendCodePointMatrix_copied_eq_diagonal p a basis
  change (Eᴴ * D)ᴴ = Eᴴ * D
  rw [read]
  ext x y
  rw [Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases equal : x = y
  · subst y
    by_cases pos : (fun _ => x (Fin.last n)) = a <;> simp [pos]
  · simp [equal, Ne.symm equal]

end SymPlGH.CopyPartition
