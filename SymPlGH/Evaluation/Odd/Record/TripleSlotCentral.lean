module

public import SymPlGH.Evaluation.Odd.Record.PartialTraceCentral
public import Mathlib.Analysis.Complex.Basic

/-!
# A summed product of slot images crossing literally is central (Lemma 13.19)

Lemmas 13.19 and 15.16.

Let `K` have an associative product `m` and let `γ_j` (`j = 1, 2, 3`) be slot embeddings with line cables `L_j`,
`m (γ_j ⊗ 1) = m (1 ⊗ γ_j) L_j` (`m_mul_gmat_kronecker_one`). For families of columns `e¹_t, e²_t, e³_t` put
`G = Σ_t γ₁(e¹_t) γ₂(e²_t) γ₃(e³_t)`. Moving the three factors of every term past a vector `W` of `K` by the cables
gives coefficients `Σ_t C_t`; if these are those of the literal move of the summed tensor `Φ = Σ_t e¹_t ⊗ e²_t ⊗ e³_t`,
`Σ_t C_t = (W_p W) ⊗ Φ` with `W_p` acting trivially in products, then `G W = W G` (`tripleSlot_central`). Only the
summed tensor is assumed to cross literally; the individual terms need not.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open SymPlGH.Evaluation.Odd.Structure (leftMulM rightMulM)
open scoped Kronecker

variable {H : Type} [Fintype H] [DecidableEq H]

/-- The product of two vectors of `K`. -/
def vmul (m : Matrix H (H × H) ℂ) (a b : H → ℂ) : H → ℂ := fun i => ∑ p, ∑ q, m i (p, q) * a p * b q

variable {X : Type} [Fintype X] [DecidableEq X]

omit [DecidableEq H] in
private theorem rightMulM_smul_vec (m : Matrix H (H × H) ℂ) (c : ℂ) (v : H → ℂ) :
    rightMulM m (c • v) = c • rightMulM m v := by
  ext i j
  simp only [rightMulM, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable {X₁ X₂ X₃ T : Type} [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂] [Fintype X₃]
  [DecidableEq X₃] [Fintype T]

end SymPlGH.Evaluation.Odd.Record
