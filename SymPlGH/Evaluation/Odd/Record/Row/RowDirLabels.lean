module

public import SymPlGH.Evaluation.Odd.Record.Row.RowRootDefs

/-!
# A segment of labels appended to the labels of the legs

Lemma 12.9, with the quotient lemma (Lemma 12.4).

The third segment of the labels is the segment of the legs followed by a further segment (the directions of the bent
strips at the transports), then the labels of the root. A label of the further segment is a label of the three
segments after the labels of the first two segments and the labels of the legs (`labelsLab_appended`), and the fibre
of a value of one of its readings is after the fibres of the first two segments, the values of the legs and the values
of its earlier readings (`fibreIdx_appended`); the segment with the further segment is congruent when both are
(`LabelSegment.Congruent.append`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Core

section Appended

variable {Context : Type} {bits : BitEncoding Context} {q r : ℕ} {arity : Context → ℕ}
  (W K Lg Dg Rt : LabelSegment bits q r arity)

/-- **A label of the further segment among the labels of the three segments**: after the labels of the first two
segments and the labels of the legs. -/
theorem labelsLab_appended (x : Context) {j : ℕ} (hj : j < Dg.lenP.run x) (a : Fin (arity x) → Fin q) :
    labelsLab W K ((Lg.append Dg).append Rt) x (W.lenP.run x + K.lenP.run x + (Lg.lenP.run x + j)) a =
      Dg.lab x j a := by
  rw [labelsLab_third, LabelSegment.append_lab_first _ _ x (by rw [LabelSegment.append_lenP_run]; omega),
    LabelSegment.append_lab_second]

/-- **The fibre of a value of a reading of the further segment**: after the fibres of the first two segments, the
values of the legs and the values of the earlier readings of the further segment. -/
theorem fibreIdx_appended (x : Context) {i : ℕ} (hi : i ≤ (Dg.rdsProgram.run x).length) (c : ℕ) :
    fibreIdx (labelsRds W K ((Lg.append Dg).append Rt) x)
        ((W.rdsProgram.run x).length + (K.rdsProgram.run x).length + ((Lg.rdsProgram.run x).length + i)) c =
      (thirdFibreBaseProgram W K).run x + valueCount (Lg.rdsProgram.run x) + valueCount ((Dg.rdsProgram.run x).take i) + c := by
  rw [fibreIdx_third, LabelSegment.append_rdsP_run, LabelSegment.append_rdsP_run]
  have hle : (Lg.rdsProgram.run x).length + i ≤
      (Lg.rdsProgram.run x ++ shiftReadings (Lg.lenP.run x) (Dg.rdsProgram.run x)).length := by
    rw [List.length_append, length_shiftReadings]
    omega
  rw [List.take_append_of_le_length hle, List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left,
    valueCount_append, valueCount_take_shiftReadings]
  omega

end Appended

end SymPlGH.Evaluation.Odd.Record
