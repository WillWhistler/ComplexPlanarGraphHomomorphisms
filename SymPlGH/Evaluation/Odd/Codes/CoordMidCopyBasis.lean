module

public import SymPlGH.Evaluation.Odd.Codes.CoordMidHerm
public import SymPlGH.Evaluation.Odd.Codes.CoordPointActDagger
public import SymPlGH.Evaluation.Odd.Codes.FrobCopyRebase

/-!
# The dagger law of the slices of a commutative code read in its copy basis (Lemmas 15.17 and 13.19)

Lemma 15.17 (the point at `λ` acts by the orthogonal averaging projection),
Section 13 (a commutative special dagger Frobenius algebra has an orthonormal basis of copyable idempotents),
Lemma 13.19 (opened points).

A code need not be COPY in the coordinates in which it is given; it is COPY in a unitary `U` of its code space, the
columns of `U` its copyable orthonormal idempotents (`FrobCode.CopyBasis`, `FrobCode.copyBasis_of_comm` from
`FrobCode.exists_copyRebase`). For a family `Θ` multiplying by the
product of the code, the family `Θ'_a = Σ_h U_(h a) Θ_h` read on the points is idempotent, its Gram traces are those
of `Θ`, and its traces add up to the trace of `Σ_h η_h Θ_h`. So when `Σ_h tr(Θ_hᴴ Θ_h) = tr(Σ_h η_h Θ_h)` the
points act self-adjointly, and `Θ` satisfies the dagger law `Θ_hᴴ = Σ_c cup(h, c) Θ_c`
(`herm_of_copyBasis`, `FrobCode.cup_of_copyBasis`, `coordMidSlice_dagger_of_copyBasis`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition
open SymPlGH.Record.Direct (copyProduct unitColumn)
open scoped Kronecker

variable {H Z : Type} [Fintype H] [DecidableEq H] [Fintype Z] [DecidableEq Z]

/-- **A code is COPY in a unitary of its code space**: a unitary `U` with `Uᴴ m (U ⊗ U)` the COPY product and `Uᴴ η`
the all-ones column. -/
def FrobCode.CopyBasis (K : FrobCode) : Prop :=
  ∃ (k : ℕ) (U : Matrix K.H (Fin k) ℂ), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
    Uᴴ * K.m * (U ⊗ₖ U) = copyProduct (Fin k) ∧ Uᴴ * K.η = unitColumn (Fin k)

variable {k : ℕ} (U : Matrix H (Fin k) ℂ)

variable {W Y₁ Y₂ : Type} [Fintype W] [DecidableEq W] [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]

end SymPlGH.Evaluation.Odd.Codes
