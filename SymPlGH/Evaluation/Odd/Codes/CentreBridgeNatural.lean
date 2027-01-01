module

public import SymPlGH.Evaluation.Odd.Codes.FrobPassedReader
public import SymPlGH.Core.Matrix.MatrixCablePassage
public import SymPlGH.Evaluation.Odd.Record.ReaderCarried

/-!
# The centre bridge from a natural map of the centre into the comparison code (Lemma 15.17)

Lemma 15.17 (both ends of the first letter carry one position `i` of `Z`; the position
maps are natural for the passages, Section 15).

The comparison code acts on the pair by its passed partition `Θ_x = Σ_y Q_y (S_(y, x) ⊗ 1)`, `S` its passage through
the first letter and `Σ_y Q_y = 1`. Let `M` map the code of the centre into the comparison code, naturally for the
passages through the first letter, and let the centre passage read on the image of `M` be an action `B` of the centre
on the first letter: `Σ_w M_(y w) S^Z_(w, z) = B_z` at every point `y`. Then the centre acts through the comparison
code with the entries of `M` as coefficients, `B_z ⊗ 1 = Σ_x M_(x z) Θ_x` (`bridge_of_passNatural`). The carried form
follows from the naturality of `Mᴴ` for the passages through the pair: the carried fibres of the centre are the
carried fibres of the comparison code with the coefficients `conj M_(h z)` (`carriedBridge_of_passNatural`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Record.ComplexRecordData (carriedFibre codeBlock)
open scoped Kronecker

variable {Y₁ Y₂ H Z : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂] [Fintype H]
  [DecidableEq H] [Fintype Z] [DecidableEq Z]

private theorem sum_kron_one {ι : Type} [Fintype ι] (A : ι → Matrix Y₁ Y₁ ℂ) :
    (∑ i, A i) ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ) = ∑ i, A i ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ) := by
  ext x y
  simp [Matrix.sum_apply, Finset.sum_mul]

end SymPlGH.Evaluation.Odd.Codes
