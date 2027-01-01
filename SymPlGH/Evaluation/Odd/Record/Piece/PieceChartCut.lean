module

public import SymPlGH.Evaluation.Odd.Record.Piece.PieceChartComm
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceChartFactors
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedPieceWholeLaw

/-!
# The chart of a central cut commutes with the chart of a map passed by the cut (Lemma 15.17)

Lemma 15.17 (the cut `c₀`), Section 15.

A central element `z` passing the words `h` and `v` (and so `h v`) moves through `h` as itself, so the loop of
`L_z ⊗ 1` through `h` is `L_z ⊗ 1`, and `L_z ⊗ 1` commutes with the chart of every map `h v → v`
(`wordMatChart_comm_rightMul`). Conjugated by a coisometry `U` it stays `L_z ⊗ 1`, so it commutes with the chart
(`RecordDatum.chartCommL_pieceConj_leftMulC`): the cut factor of a slot piece.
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

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **A cut factor of a slot piece splits off**: for a central `L` commuting with the factors `A_t`,
`Σ_t (A_t (L B_t)) ⊗ X_t = (L ⊗ 1) Σ_t (A_t B_t) ⊗ X_t`. -/
theorem sum_kron_leftCut {Wp T : Type} [Fintype Wp] [DecidableEq Wp] [Fintype T] (Lz : Matrix R.Reg R.Reg ℂ)
    (A B : T → Matrix R.Reg R.Reg ℂ) (hA : ∀ t, A t * Lz = Lz * A t) (X : T → Matrix Wp Wp ℂ) :
    ∑ t, (A t * (Lz * B t)) ⊗ₖ X t = (Lz ⊗ₖ (1 : Matrix Wp Wp ℂ)) * ∑ t, (A t * B t) ⊗ₖ X t := by
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_assoc, hA t, Matrix.mul_assoc]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
