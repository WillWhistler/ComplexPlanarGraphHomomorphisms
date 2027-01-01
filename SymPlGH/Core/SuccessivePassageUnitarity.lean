module

public import SymPlGH.Core.SuccessivePassageMatrixPlacement

/-!
# Unitarity of successive passages

Composition, reindexing and adjoining identity factors
preserve both unitary equations for the placed passages.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Kronecker

/-- Reindexing both ends preserves the two unitary equations. -/
theorem reindexPassage_unitary {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    (e : C ≃ A) (f : D ≃ B) (M : Matrix A B ℂ)
    (source : Mᴴ * M = 1) (target : M * Mᴴ = 1) :
    (M.submatrix e f)ᴴ * M.submatrix e f = 1 ∧ M.submatrix e f * (M.submatrix e f)ᴴ = 1 := by
  constructor <;> rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
  · rw [source, Matrix.submatrix_one_equiv]
  · rw [target, Matrix.submatrix_one_equiv]

variable {U V Y : Type*} [Fintype U] [Fintype V] [Fintype Y]
  [DecidableEq U] [DecidableEq V] [DecidableEq Y]

/-- Both unitary equations pass to the successive cable placement. -/
theorem successiveCablePassage_unitary
    (left : Matrix (Y × U) (U × Y) ℂ) (right : Matrix (Y × V) (V × Y) ℂ)
    (leftSource : leftᴴ * left = 1) (leftTarget : left * leftᴴ = 1)
    (rightSource : rightᴴ * right = 1) (rightTarget : right * rightᴴ = 1) :
    let both := successiveCablePassage left right
    bothᴴ * both = 1 ∧ both * bothᴴ = 1 := by
  let F := left ⊗ₖ (1 : Matrix V V ℂ)
  let G := (1 : Matrix U U ℂ) ⊗ₖ right
  let L := F.submatrix (Equiv.prodAssoc Y U V).symm (Equiv.prodAssoc U Y V).symm
  let R := G.submatrix (Equiv.refl (U × (Y × V))) (Equiv.prodAssoc U V Y)
  have sourceF : Fᴴ * F = 1 := by
    simp only [F, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, leftSource, Matrix.one_kronecker_one]
  have targetF : F * Fᴴ = 1 := by
    simp only [F, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, leftTarget, Matrix.one_kronecker_one]
  have sourceG : Gᴴ * G = 1 := by
    simp only [G, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, rightSource, Matrix.one_kronecker_one]
  have targetG : G * Gᴴ = 1 := by
    simp only [G, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, rightTarget, Matrix.one_kronecker_one]
  have unitL := reindexPassage_unitary (Equiv.prodAssoc Y U V).symm (Equiv.prodAssoc U Y V).symm F
    sourceF targetF
  have unitR := reindexPassage_unitary (Equiv.refl (U × (Y × V))) (Equiv.prodAssoc U V Y) G
    sourceG targetG
  have read : successiveCablePassage left right = L * R := successiveCablePassage_eq_placements left right
  change (successiveCablePassage left right)ᴴ * successiveCablePassage left right = 1 ∧
    successiveCablePassage left right * (successiveCablePassage left right)ᴴ = 1
  rw [read]
  constructor
  · change (L * R)ᴴ * (L * R) = 1
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc Rᴴ, ← Matrix.mul_assoc Lᴴ,
      show Lᴴ * L = 1 from unitL.1, Matrix.one_mul, show Rᴴ * R = 1 from unitR.1]
  · change (L * R) * (L * R)ᴴ = 1
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc L, ← Matrix.mul_assoc R,
      show R * Rᴴ = 1 from unitR.2, Matrix.one_mul, show L * Lᴴ = 1 from unitL.2]

end SymPlGH.CopyPartition
