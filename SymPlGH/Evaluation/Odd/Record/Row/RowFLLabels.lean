module

public import SymPlGH.Evaluation.Odd.Record.Row.RowDirLabels

/-!
# The third segment of the labels: the legs, the last letters and the directions

Lemmas 12.9 and 15.23, with the quotient lemma (Lemma 12.4).

The third segment of the labels is the segment of the legs, then the segment of the last letters, then the segment
of the directions of the bent strips, then the labels of the root. A label of the last letters is a label of the three
segments after the first two segments and the legs (`labelsLab_last`), a label of the directions after the last
letters too (`labelsLab_dir`), and the fibre of a value of a reading of the last letters is after the fibres of the
first two segments, the values of the legs and the values of the earlier readings of the last letters
(`fibreIdx_last`). The third segment is congruent when its parts are (`LabelSegment.Congruent.append`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Core

section ThirdSegment

variable {Context : Type} {bits : BitEncoding Context} {q r : ℕ} {arity : Context → ℕ}
  (W K Lg Ls Dg Rt : LabelSegment bits q r arity)

/-- **A label of the last letters among the labels of the three segments.** -/
theorem labelsLab_last (x : Context) {j : ℕ} (hj : j < Ls.lenP.run x) (a : Fin (arity x) → Fin q) :
    labelsLab W K ((Lg.append (Ls.append Dg)).append Rt) x (W.lenP.run x + K.lenP.run x + (Lg.lenP.run x + j)) a =
      Ls.lab x j a := by
  rw [labelsLab_appended W K Lg (Ls.append Dg) Rt x (by rw [LabelSegment.append_lenP_run]; omega),
    LabelSegment.append_lab_first _ _ x hj]

/-- **A label of the directions among the labels of the three segments**: after the labels of the last letters. -/
theorem labelsLab_dir (x : Context) {j : ℕ} (hj : j < Dg.lenP.run x) (a : Fin (arity x) → Fin q) :
    labelsLab W K ((Lg.append (Ls.append Dg)).append Rt) x
        (W.lenP.run x + K.lenP.run x + (Lg.lenP.run x + (Ls.lenP.run x + j))) a = Dg.lab x j a := by
  rw [labelsLab_appended W K Lg (Ls.append Dg) Rt x (by rw [LabelSegment.append_lenP_run]; omega),
    LabelSegment.append_lab_second]

/-- **The fibre of a value of a reading of the last letters**: after the fibres of the first two segments, the values
of the legs and the values of the earlier readings of the last letters. -/
theorem fibreIdx_last (x : Context) {i : ℕ} (hi : i ≤ (Ls.rdsProgram.run x).length) (c : ℕ) :
    fibreIdx (labelsRds W K ((Lg.append (Ls.append Dg)).append Rt) x)
        ((W.rdsProgram.run x).length + (K.rdsProgram.run x).length + ((Lg.rdsProgram.run x).length + i)) c =
      (thirdFibreBaseProgram W K).run x + valueCount (Lg.rdsProgram.run x) + valueCount ((Ls.rdsProgram.run x).take i) + c := by
  rw [fibreIdx_appended W K Lg (Ls.append Dg) Rt x
    (by rw [LabelSegment.append_rdsP_run, List.length_append]; omega), LabelSegment.append_rdsP_run,
    List.take_append_of_le_length hi]

/-- **The third segment is congruent** when the legs, the last letters and the directions are. -/
theorem congruent_third {op : Fin q → Fin q → Fin q → Fin q} {D : (x : Context) → (Fin (arity x) → Fin q) → Prop}
    (hL : Lg.Congruent op D) (hS : Ls.Congruent op D) (hD : Dg.Congruent op D) :
    (Lg.append (Ls.append Dg)).Congruent op D :=
  hL.append (hS.append hD)

end ThirdSegment

end SymPlGH.Evaluation.Odd.Record
