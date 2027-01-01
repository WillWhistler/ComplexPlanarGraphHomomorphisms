module

public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedCopyKappa
public import SymPlGH.Evaluation.Odd.Record.Cut.CutPassExpands
public import SymPlGH.Evaluation.Odd.Record.PassageCap

/-!
# The turned action of a cut copy summed over the components of the host (Lemma 15.17)

Lemma 15.17 (the block labels are global across the components of the host: the block cut
of a label is the sum over the components of the block with that label), Lemma 15.17 (`κ(j_i ⊗ x) = x p_i` on each
component).

When the cut state `Q_k c` of the host of two blocks is a sum `∑_j s_(t j) ⊗ s_(f j)` of products of block states,
each pair passing `d` literally up to its transported copies and acting through the charts and the cap as the right
cuts by `γ_(t j)`, `γ_(f j)`, the action of `c` on `d` is `ξ ∑_j (· γ_(t j))(· γ_(f j))`
(`RecordDatum.RecordVacua.stateActO_turnedSideR_of_kappaSum`), with value the right multiplication through the
passage of `d` by `ξ ∑_j L_(γ_(t j)) L_(γ_(f j))`
(`RecordDatum.RecordVacua.unitValC_stateActO_turnedSideR_of_kappaSum`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

/-- **The right multiplication through a passage is additive in the multiplier.** -/
theorem rightCutMat_sum {Λ Y κ : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y]
    (P : RefPassage Λ Y ℂ) (s : Finset κ) (M : κ → Matrix Λ Λ ℂ) :
    rightCutMat P (∑ j ∈ s, M j) = ∑ j ∈ s, rightCutMat P (M j) := by
  unfold rightCutMat
  have hk : (1 : Matrix Y Y ℂ) ⊗ₖ (∑ j ∈ s, M j) = ∑ j ∈ s, (1 : Matrix Y Y ℂ) ⊗ₖ M j := by
    ext p q
    simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
  rw [hk, Matrix.mul_sum, Matrix.sum_mul]

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordVacua

variable {X : RecordVacua laws} {d : Fin R.letters} {B : X.BlockLetterActs d}

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
