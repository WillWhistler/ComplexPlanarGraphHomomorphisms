module

public import SymPlGH.Evaluation.Odd.Record.LandOfPinnedRange
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Complex.Basic
public import SymPlGH.Evaluation.Odd.Record.LandColumnReadings
/-!
# A block lands on the reader of a refined piece from the agreement of slice and column on its pin parts (Lemma 15.17)

Lemma 15.17 (on the diagonal at the common reference: on an opened copy the centre acts on the letter at each pin by a
multiple of the block of the pin, the copy including the joint spectral choice; the copy resolution).

The landing of a block uses the pin data of the piece only through the agreement, on the part of the reader under each
pin, of the slice `σ_(h')` with the transported column read through the unitary factor `A`:
`(F_t ⊗ 1) (1 ⊗ ((σ_(h') - Aᴴ M_(h', t) A) ⊗ 1)) Θ = 0` (`land_of_pinnedCopy_range_agree`). No scalar per pin is
needed. The agreement holds when the part under the pin is supported on a block `P` on which `A σ P = M A P`
(`pinAgree_of_blockAgree`), and this holds when `P` splits into copies `P E_k` (`∑ E_k = 1`) on each of which slice and
column act by one scalar of the copy (`blockAgree_of_copies`). The right agreement follows from the left one and the
agreement of the right column with the left column extended by the identity (`pinAgreeJ_of_left`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker

variable {r Y₁ Y₂ T H : Type} [Fintype r] [DecidableEq r] [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂]
  [DecidableEq Y₂] [Fintype T] [DecidableEq T] [Fintype H]

/-- **Slice and column agree on a pin part supported on a block where they agree** (Lemma 15.17):
with `Aᴴ A = 1`, if the
part `(F ⊗ 1) Θ` is supported on `P` and `A σ P = M A P`, then `(F ⊗ 1) (1 ⊗ ((σ - Aᴴ M A) ⊗ 1)) Θ = 0`. -/
theorem pinAgree_of_blockAgree (Fp : Matrix r r ℂ) (A σ M P : Matrix Y₁ Y₁ ℂ)
    (Θ : Matrix (r × (Y₁ × Y₂)) (r × (Y₁ × Y₂)) ℂ) (hA : Aᴴ * A = 1)
    (hK : (Fp ⊗ₖ (P ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))) * Θ = (Fp ⊗ₖ (1 : Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ)) * Θ)
    (hP : A * σ * P = M * A * P) :
    (Fp ⊗ₖ (1 : Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ)) *
      (((1 : Matrix r r ℂ) ⊗ₖ ((σ - Aᴴ * M * A) ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))) * Θ) = 0 := by
  have hX : (σ - Aᴴ * M * A) * P = 0 := by
    have e : σ - Aᴴ * M * A = Aᴴ * (A * σ - M * A) := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, hA, Matrix.one_mul, Matrix.mul_assoc]
    rw [e, Matrix.mul_assoc, Matrix.sub_mul, hP, sub_self, Matrix.mul_zero]
  have e1 : (Fp ⊗ₖ (1 : Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ)) *
      ((1 : Matrix r r ℂ) ⊗ₖ ((σ - Aᴴ * M * A) ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))) =
      ((1 : Matrix r r ℂ) ⊗ₖ ((σ - Aᴴ * M * A) ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))) *
        (Fp ⊗ₖ (1 : Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]
  have e2 : ((1 : Matrix r r ℂ) ⊗ₖ ((σ - Aᴴ * M * A) ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))) *
      (Fp ⊗ₖ (P ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))) = 0 := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hX, Matrix.zero_kronecker, Matrix.kronecker_zero]
  rw [← Matrix.mul_assoc, e1, Matrix.mul_assoc, ← hK, ← Matrix.mul_assoc, e2, Matrix.zero_mul]

end SymPlGH.Evaluation.Odd.Record
