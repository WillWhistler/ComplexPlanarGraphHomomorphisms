module

public import SymPlGH.Core.FrobeniusRegularLeftAction
public import SymPlGH.Core.AdjointClosedMatrixAlgebraSplit

/-!
# The supported regular matrix algebra

Compress the right-module endomorphisms to orthonormal
coordinates on the support. The compressed identity is now
the usual identity matrix, so these endomorphisms form a
unital subalgebra to which Artin–Wedderburn applies.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Kronecker

variable {X H : Type*} [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H]

local notation "I" => (1 : Matrix X X ℂ)

/-- Extend a map on the support by zero on its orthogonal complement. -/
def extendSupportedOperator (E : Matrix X H ℂ) (T : Matrix H H ℂ) : Matrix X X ℂ :=
  E * T * Eᴴ

omit [Fintype X] [DecidableEq X] in
/-- Extending the identity gives `E * Eᴴ`. -/
theorem extendSupportedOperator_one (E : Matrix X H ℂ) :
    extendSupportedOperator E 1 = E * Eᴴ := by
  simp [extendSupportedOperator]

omit [DecidableEq X] in
/-- Extending supported operators along an isometry is multiplicative. -/
theorem extendSupportedOperator_mul (E : Matrix X H ℂ) (iso : Eᴴ * E = 1)
    (S T : Matrix H H ℂ) :
    extendSupportedOperator E (S * T) =
      extendSupportedOperator E S * extendSupportedOperator E T := by
  unfold extendSupportedOperator
  symm
  calc
    _ = ((E * S) * (Eᴴ * E)) * T * Eᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [iso, Matrix.mul_one, Matrix.mul_assoc E]

omit [Fintype X] [DecidableEq X] [DecidableEq H] in
/-- Extending supported operators is additive. -/
theorem extendSupportedOperator_add (E : Matrix X H ℂ)
    (S T : Matrix H H ℂ) :
    extendSupportedOperator E (S + T) =
      extendSupportedOperator E S + extendSupportedOperator E T := by
  simp only [extendSupportedOperator, Matrix.mul_add, Matrix.add_mul]

omit [Fintype X] [DecidableEq X] [DecidableEq H] in
/-- Extending supported operators is linear over `ℂ`. -/
theorem extendSupportedOperator_smul (E : Matrix X H ℂ)
    (c : ℂ) (T : Matrix H H ℂ) :
    extendSupportedOperator E (c • T) = c • extendSupportedOperator E T := by
  simp only [extendSupportedOperator, Matrix.mul_smul, Matrix.smul_mul]

omit [Fintype X] [DecidableEq X] [DecidableEq H] in
/-- Extending supported operators along an isometry commutes with adjoints. -/
theorem extendSupportedOperator_adjoint (E : Matrix X H ℂ) (T : Matrix H H ℂ) :
    extendSupportedOperator E (Tᴴ) = (extendSupportedOperator E T)ᴴ := by
  simp only [extendSupportedOperator, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

omit [DecidableEq X] in
/-- The extended operator absorbs the support on both sides. -/
theorem extendSupportedOperator_supported (E : Matrix X H ℂ) (P : Matrix X X ℂ)
    (iso : Eᴴ * E = 1) (range : E * Eᴴ = P) (T : Matrix H H ℂ) :
    P * extendSupportedOperator E T = extendSupportedOperator E T ∧
      extendSupportedOperator E T * P = extendSupportedOperator E T := by
  rw [← range, ← extendSupportedOperator_one E]
  rw [← extendSupportedOperator_mul E iso, ← extendSupportedOperator_mul E iso,
    Matrix.one_mul, Matrix.mul_one]
  exact ⟨rfl, rfl⟩

omit [DecidableEq X] [DecidableEq H] in
/-- Compressing a supported operator and extending it again
recovers the original operator. -/
theorem extendSupportedOperator_compress (E : Matrix X H ℂ) (P T : Matrix X X ℂ)
    (range : E * Eᴴ = P) (left : P * T = T) (right : T * P = T) :
    extendSupportedOperator E (Eᴴ * T * E) = T := by
  calc
    _ = (E * Eᴴ) * T * (E * Eᴴ) := by
      simp only [extendSupportedOperator, Matrix.mul_assoc]
    _ = T := by rw [range, left, right]

omit [DecidableEq X] in
/-- Extension by zero is faithful in orthonormal coordinates. -/
theorem extendSupportedOperator_injective (E : Matrix X H ℂ) (iso : Eᴴ * E = 1) :
    Function.Injective (extendSupportedOperator E) := by
  have compress (T : Matrix H H ℂ) : Eᴴ * extendSupportedOperator E T * E = T := by
    calc
      _ = ((Eᴴ * E) * T) * (Eᴴ * E) := by
        simp only [extendSupportedOperator, Matrix.mul_assoc]
      _ = T := by rw [iso, Matrix.one_mul, Matrix.mul_one]
  intro S T eq
  exact (compress S).symm.trans ((congrArg (fun B => Eᴴ * B * E) eq).trans (compress T))

/-- The finite matrix algebra of supported right-module
endomorphisms in orthonormal coordinates. -/
def frobeniusRegularMatrixAlgebra (m : Matrix X (X × X) ℂ)
    (E : Matrix X H ℂ) (P : Matrix X X ℂ)
    (iso : Eᴴ * E = 1) (range : E * Eᴴ = P)
    (output : P * m = m) (input : m * (P ⊗ₖ I) = m) :
    Subalgebra ℂ (Matrix H H ℂ) where
  carrier := {T | IntertwinesRightProduct m (extendSupportedOperator E T)}
  add_mem' := by
    intro S T hs ht
    change IntertwinesRightProduct m (extendSupportedOperator E S) at hs
    change IntertwinesRightProduct m (extendSupportedOperator E T) at ht
    change IntertwinesRightProduct m (extendSupportedOperator E (S + T))
    unfold IntertwinesRightProduct at *
    rw [extendSupportedOperator_add, Matrix.add_mul, Matrix.add_kronecker, Matrix.mul_add, hs, ht]
  mul_mem' := by
    intro S T hs ht
    change IntertwinesRightProduct m (extendSupportedOperator E S) at hs
    change IntertwinesRightProduct m (extendSupportedOperator E T) at ht
    change IntertwinesRightProduct m (extendSupportedOperator E (S * T))
    unfold IntertwinesRightProduct at *
    rw [extendSupportedOperator_mul E iso, Matrix.mul_assoc, ht, ← Matrix.mul_assoc, hs,
      Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  algebraMap_mem' := by
    intro c
    change IntertwinesRightProduct m (extendSupportedOperator E (algebraMap ℂ _ c))
    unfold IntertwinesRightProduct
    rw [Algebra.algebraMap_eq_smul_one, extendSupportedOperator_smul,
      extendSupportedOperator_one, range, Matrix.smul_mul, Matrix.smul_kronecker,
      Matrix.mul_smul, output, input]

/-- The regular matrix algebra is closed under the actual
Hilbert-space adjoint. -/
theorem frobeniusRegularMatrixAlgebra_adjoint_mem {m : Matrix X (X × X) ℂ}
    {η : Matrix X Unit ℂ} (E : Matrix X H ℂ) (P : Matrix X X ℂ)
    (iso : Eᴴ * E = 1) (range : E * Eᴴ = P)
    (output : P * m = m) (input : m * (P ⊗ₖ I) = m)
    (laws : SpecialDaggerFrobeniusMatrix m η P)
    {T : Matrix H H ℂ} (mem : T ∈ frobeniusRegularMatrixAlgebra m E P iso range output input) :
    Tᴴ ∈ frobeniusRegularMatrixAlgebra m E P iso range output input := by
  have adjP : Pᴴ = P := by rw [← range, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  change IntertwinesRightProduct m (extendSupportedOperator E T) at mem
  change IntertwinesRightProduct m (extendSupportedOperator E (Tᴴ))
  rw [extendSupportedOperator_adjoint]
  exact mem.adjoint laws adjP input (extendSupportedOperator_supported E P iso range T).2

/-- The split algebra chart is obtained by semisimplicity of
the derived faithful adjoint-closed matrix representation. -/
theorem frobeniusRegularMatrixAlgebra_split {m : Matrix X (X × X) ℂ}
    {η : Matrix X Unit ℂ} (E : Matrix X H ℂ) (P : Matrix X X ℂ)
    (iso : Eᴴ * E = 1) (range : E * Eᴴ = P)
    (output : P * m = m) (input : m * (P ⊗ₖ I) = m)
    (laws : SpecialDaggerFrobeniusMatrix m η P) :
    ∃ (r : ℕ) (d : Fin r → ℕ), (∀ i, NeZero (d i)) ∧ Nonempty
      (frobeniusRegularMatrixAlgebra m E P iso range output input ≃ₐ[ℂ]
        ∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) ℂ) := by
  let S := frobeniusRegularMatrixAlgebra m E P iso range output input
  refine adjointClosedMatrixRepresentation_split S.val Subtype.val_injective ?_
  intro T
  exact ⟨⟨(T : Matrix H H ℂ)ᴴ,
    frobeniusRegularMatrixAlgebra_adjoint_mem E P iso range output input laws T.property⟩, rfl⟩

end SymPlGH.CopyPartition
