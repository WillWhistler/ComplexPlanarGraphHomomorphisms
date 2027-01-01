module

public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedSideRTwoBlocks
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedCopyLetterForm
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotTwist

/-!
# The turned action of a host of two blocks on `d` on the columns of a copy (Lemma 15.17)

Lemma 15.17 (the copies of the centre and their columns).

The turned action of the host on `d` after the cut of a block, `turnedSideR = ξ (turnedSideRU ∘ (Q_k ⊗ 1))`, acts on a
column `M` of a state (a matrix, not necessarily the value of an opened map) through the cut column `U(Q_k) M`, read at
the coordinates of the two blocks (`RecordVacua.unitValC_turnedSideR_mul_stateExt_kron`). With the copy form
`U(c) = ∑_j C_j (B_j ⊗ 1)` of a state, the Kronecker form of the action of the state is the sum over its columns
(`RecordVacua.unitValC_stateActO_turnedSideR_kron_of_copyForm`): the premise `hU` of the charts of the turned block
actions from the one-block readings of the passed slices and returned states of the cut columns.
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

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **A Kronecker form under a slot twist**: if `U(f) = ∑_i B_i ⊗ P_i`, the twisted map has
`U(otwist g f) = ∑_i α_g B_i α_g⁻¹ ⊗ P_i`; the letter parts are unchanged. -/
theorem unitValC_otwist_kron (g : R.Perms) {u : List (Fin R.letters)} (f : R.OMap u u) {ι : Type} [Fintype ι]
    (Bm : ι → Matrix R.Reg R.Reg ℂ) (Pm : ι → Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) ℂ)
    (hU : R.unitValC laws f = ∑ i, Bm i ⊗ₖ Pm i) :
    R.unitValC laws (otwist laws g f) =
      ∑ i, ((R.slotAction g).map L.complexEmbedding * Bm i * (R.slotAction g⁻¹).map L.complexEmbedding) ⊗ₖ Pm i := by
  have hk : ∀ A : Matrix R.Reg R.Reg L.K,
      (A ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)).map L.complexEmbedding =
        A.map L.complexEmbedding ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) ℂ) := by
    intro A
    ext p q
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, apply_ite L.complexEmbedding]
  have e : R.unitValC laws (otwist laws g f) = (slotTwist g (atUnit (R.regAlgebra laws) f)).map L.complexEmbedding :=
    congrArg (fun M => M.map L.complexEmbedding) (atUnit_otwist laws g f)
  have hU' : (atUnit (R.regAlgebra laws) f).map L.complexEmbedding = ∑ i, Bm i ⊗ₖ Pm i := hU
  rw [e, slotTwist, Matrix.map_mul, Matrix.map_mul, hk, hk, hU', Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

namespace RecordVacua

variable {X : RecordVacua laws} {d : Fin R.letters} {B : X.BlockLetterActs d}

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
