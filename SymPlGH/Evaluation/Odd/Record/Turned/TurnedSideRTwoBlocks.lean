module

public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedSideRCut
public import SymPlGH.Evaluation.Odd.Record.RealizedStructural

/-!
# The turned action of a host of two blocks on `d` on a state of the host, from the readings of one block
(Lemma 15.17)

Lemma 15.17 (the code is brought past `Vᵛ` by its half-passage and acts in the middle by the
`C`-actions, the second block first), Lemma 15.17.

The left action of the host `v ++ v` on a letter `a` is `G_t ∘ (1_v ⊗ G_f)`. A state `c` of the host is not a product
of states of the blocks; its value is read through the passage `c_v` of the reference through the first block. For
every coordinate `y₁` of the first block the reference passed through the first block leaves a state of the second
block, the passed slice `D_(y₁) = (c_v ⊗ 1) U(c)` at `y₁` (`RecordDatum.passedSlice`). When the action of the second
block on these states has a Kronecker form `U(G_f) (D_(y₁) ⊗ 1) = ∑_i B_(y₁ i) ⊗ P_(y₁ i)`, the reference returns
through the first block and leaves the states `c_v⁻¹ (e_(y₁) ⊗ B_(y₁ i))` of the first block
(`RecordDatum.returnedState`) beside the letter parts:
`U(1_v ⊗ G_f) (U(c) ⊗ 1) = ∑_(y₁, i) (c_v⁻¹ (e_(y₁) ⊗ B_(y₁ i)) ⊗ 1) (1_R ⊗ P_(y₁ i))`
(`RecordDatum.unitValC_oid_otensor_mul_stateExt_passed`). The first block then acts on the returned states, and the
action of the host is the sum of the products of the letter parts
(`RecordDatum.unitValC_twoBlocks_mul_stateExt_kron`). For the turned action of the host of a vacuum this gives the
Kronecker form of the action of a cut state (`RecordVacua.unitValC_stateActO_turnedSideR_kron`), the premise `hU` of
the charts of the turned block actions.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Fine
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The loop through a carrier is multiplicative**: `loop(X) loop(Y) = loop(X Y)`. -/
theorem loopC_mul {Y W W' W'' : Type} [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W] [Fintype W']
    [DecidableEq W'] [Fintype W''] [DecidableEq W''] (P : RefPassage R.Reg Y ℂ)
    (Xm : Matrix (R.Reg × W') (R.Reg × W'') ℂ) (Ym : Matrix (R.Reg × W'') (R.Reg × W) ℂ) :
    loopC P Xm * loopC P Ym = loopC P (Xm * Ym) := by
  unfold loopC
  rw [show passFirstInv P W' * onSecond Y Xm * passFirst P W'' *
        (passFirstInv P W'' * onSecond Y Ym * passFirst P W) =
      passFirstInv P W' * onSecond Y Xm * (passFirst P W'' * passFirstInv P W'') * onSecond Y Ym *
        passFirst P W by simp only [Matrix.mul_assoc],
    passFirst_mul_inv, Matrix.mul_one, Matrix.mul_assoc (passFirstInv P W'), onSecond_mul]

section Moves

variable {Z Z₀ T : Type} [Fintype Z] [DecidableEq Z] [Fintype Z₀] [DecidableEq Z₀] [Fintype T] [DecidableEq T]

end Moves

namespace RecordVacua

variable {X : RecordVacua laws} {d : Fin R.letters} {B : X.BlockLetterActs d}

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
