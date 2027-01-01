module

public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedTLCharts
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedCopyLetterForm
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedLetterReadings
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedCopyColumnPositions

/-!
# The turned action of the host on `d` on a state cut by a block (Lemma 15.17)

Lemma 15.17.

The left action `turnedSideR = ξ (turnedSideRU ∘ (Q_k ⊗ 1))` of the host on `d`, on a state `c` of the host, is the
uncut action on the cut state `Q_k c`, scaled: `U(A(c)) = ξ U(turnedSideRU) (U(Q_k c) ⊗ 1)`
(`RecordVacua.unitValC_stateActO_turnedSideR`). So the premise `hU` of the charts of the turned block actions reduces
to a Kronecker form of the uncut host action on the cut unit, which at the cell is the copy of the centre at the block.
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

/-- **The value of a scaled map** is the scaled value. -/
theorem unitValC_smul_eq {u v : List (Fin R.letters)} (c : L.K) (f : R.OMap u v) :
    R.unitValC laws (c • f) = L.complexEmbedding c • R.unitValC laws f := by
  ext p q
  simp [unitValC, atUnit_smul]

namespace RecordVacua

variable {laws} {X : RecordVacua laws} {d : Fin R.letters} {B : X.BlockLetterActs d}

/-- **The turned action of the host on `d` on a state cut by a block** (Lemma 15.17):
`U(A(c)) = ξ U(turnedSideRU) (U(Q_k c) ⊗ 1)`. -/
theorem unitValC_stateActO_turnedSideR (hB : B.Obimod) (ξ : L.K) (v : X.V) (k : X.ι v)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) {c : R.OMap [] (X.host v)}
    (hc : R.OBimod laws c) :
    R.unitValC laws (stateActO laws c (X.turnedSideR B ξ v k hH)) =
      L.complexEmbedding ξ • (R.unitValC laws (X.turnedSideRU B v hH) *
        R.stateExt [d] (R.unitValC laws (ocomp laws (X.Q v k) c))) := by
  rw [unitValC_stateActO hc (obimod_turnedSideR hB ξ v k hH)]
  unfold turnedSideR
  rw [unitValC_smul_eq laws, unitValC_ocomp_eq laws, Matrix.smul_mul, Matrix.mul_assoc,
    unitValC_otensor_oid_mul_stateExt, ← unitValC_ocomp_eq laws]

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
