module

public import SymPlGH.Evaluation.Odd.Record.CarriedCancelOpened

/-!
# The marked first marginal from the actions in the middle (Lemma 15.17)

Lemma 15.17 (the comparison reader as the passed partition of the actions of its points
in the middle), Lemma 15.17, (A) (the raw action `ρ_J(x) B^R B^L` at the old junction).

Slices `r_z` on a pair, passed through an isometric first passage `S_Z`, are combinations of passed products
`(Σ_k M_k (S_J(k, y) ⊗ 1)) (Q_p ⊗ 1)` as soon as their actions in the middle are combinations
`Σ_(k, p) G((k, p), ℓ) M_k (Q_p ⊗ 1)` and the coefficients carry the passages with the markers:
`Σ_p Σ_ℓ G((k, p), ℓ) Q_p S_Z(ℓ, z) = Σ_(y, p) F((y, p), z) S_J(k, y) Q_p` (`marginal_of_passedMiddle`).
With one marker summing to the identity this is the passage square of an unmarked map.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open ComplexRecordData (codeBlock)
open scoped Kronecker

variable {Y₁ Y₂ HZ HJ P : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂] [Fintype HZ]
  [DecidableEq HZ] [Fintype HJ] [DecidableEq HJ] [Fintype P] [DecidableEq P]

/-- A combination beside the identity is the combination of the matrices beside the identity. -/
theorem kron_one_sum_smul {ι : Type} [Fintype ι] (c : ι → ℂ) (A : ι → Matrix Y₁ Y₁ ℂ) :
    (∑ i, c i • A i) ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ) = ∑ i, c i • (A i ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]

end SymPlGH.Evaluation.Odd.Record
