module

public import SymPlGH.Core.SupportedFrobeniusProduct

/-!
# Adjoints of regular module maps

An operator intertwines right multiplication when it acts
on the first input of the product. The special Frobenius
identities make the supported intertwining operators
closed under adjoint.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix Equiv
open scoped Classical Kronecker

variable {X : Type*} [Fintype X] [DecidableEq X]

local notation "I" => (1 : Matrix X X ℂ)
local notation "I₂" => (I ⊗ₖ I)
local notation "E" => Equiv.symm (Equiv.prodAssoc X X X)

/-- Act as an endomorphism of the right regular module. -/
def IntertwinesRightProduct (m : Matrix X (X × X) ℂ) (T : Matrix X X ℂ) : Prop :=
  T * m = m * (T ⊗ₖ I)

omit [Fintype X] in
private theorem firstPair_adjoint_reindex (m : Matrix X (X × X) ℂ) :
    (multiplyFirstPair m)ᴴ = (mᴴ ⊗ₖ I).submatrix E id := by
  unfold multiplyFirstPair
  rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one]

private theorem firstPair_adjoint_move (m : Matrix X (X × X) ℂ) (D : Matrix X X ℂ)
    (move : mᴴ * D = (D ⊗ₖ I) * mᴴ) :
    (D ⊗ₖ I₂) * (multiplyFirstPair m)ᴴ = (multiplyFirstPair m)ᴴ * (D ⊗ₖ I) := by
  have grouped : D ⊗ₖ I₂ = ((D ⊗ₖ I) ⊗ₖ I).submatrix E E :=
    (Matrix.kronecker_assoc' D I I).symm
  rw [grouped, firstPair_adjoint_reindex, Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← move]
  have right := Matrix.submatrix_mul_equiv (mᴴ ⊗ₖ I) (D ⊗ₖ I) E
    (Equiv.refl (X × X)) id
  simpa only [Equiv.coe_refl, Matrix.submatrix_id_id, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    using right.symm

private theorem firstPair_adjoint_gram (m : Matrix X (X × X) ℂ) (P : Matrix X X ℂ)
    (special : m * mᴴ = P) :
    multiplyFirstPair m * (multiplyFirstPair m)ᴴ = P ⊗ₖ I := by
  rw [firstPair_adjoint_reindex, multiplyFirstPair, Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul, special, Matrix.one_mul, Matrix.submatrix_id_id]

/-- The adjoint of a supported right-module endomorphism is
again a right-module endomorphism. -/
theorem IntertwinesRightProduct.adjoint
    {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ} {P T : Matrix X X ℂ}
    (laws : SpecialDaggerFrobeniusMatrix m η P) (adjP : Pᴴ = P)
    (input : m * (P ⊗ₖ I) = m) (keep : T * P = T)
    (intertwines : IntertwinesRightProduct m T) :
    IntertwinesRightProduct m (Tᴴ) := by
  let D : Matrix X X ℂ := Tᴴ
  let F := multiplyFirstPair m
  have support : P * D = D := by
    simpa only [Matrix.conjTranspose_mul, adjP] using congrArg Matrix.conjTranspose keep
  have move : mᴴ * D = (D ⊗ₖ I) * mᴴ := by
    change T * m = m * (T ⊗ₖ I) at intertwines
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one] using congrArg Matrix.conjTranspose intertwines
  have frobenius : mᴴ * m = (I ⊗ₖ m) * Fᴴ := by
    have read := congrArg Matrix.conjTranspose laws.frobenius
    simpa only [F, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using read
  have commute : (D ⊗ₖ I) * (I ⊗ₖ m) = (I ⊗ₖ m) * (D ⊗ₖ I₂) := by
    rw [Matrix.one_kronecker_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  change D * m = m * (D ⊗ₖ I)
  calc
    _ = (m * mᴴ) * D * m := by rw [laws.special, support]
    _ = m * ((mᴴ * D) * m) := by simp only [Matrix.mul_assoc]
    _ = m * ((D ⊗ₖ I) * (mᴴ * m)) := by rw [move, Matrix.mul_assoc]
    _ = m * ((D ⊗ₖ I) * ((I ⊗ₖ m) * Fᴴ)) := by rw [frobenius]
    _ = (m * (I ⊗ₖ m)) * ((D ⊗ₖ I₂) * Fᴴ) := by
      rw [← Matrix.mul_assoc (D ⊗ₖ I), commute]
      simp only [Matrix.mul_assoc]
    _ = (m * F) * (Fᴴ * (D ⊗ₖ I)) := by
      rw [← laws.assoc, firstPair_adjoint_move m D move]
    _ = m * (F * Fᴴ) * (D ⊗ₖ I) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [firstPair_adjoint_gram m P laws.special, input]

end SymPlGH.CopyPartition
