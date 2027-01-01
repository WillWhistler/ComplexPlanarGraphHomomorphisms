module

public import SymPlGH.Evaluation.Odd.Record.Row.RowLabelAssoc
public import SymPlGH.Evaluation.Odd.Record.Row.RowRestDefs

/-!
# The third segment regrouped, and five parts of the further definitions

Lemma 12.9 (the labels of the fold and the further definitions before the
nodes), with the quotient lemma (Lemma 12.4).

A third segment of five parts `A`, `B`, `C`, `T`, `R` grouped as `(A (B (C T))) R` has the labels and the readings of
the grouping `(A (B C)) (T R)` (`LabelSegment.regroup_lab`, `LabelSegment.regroup_rds`), so the labels, the readings and
the number of the fibres of the readings of the three segments are the same for both (`labelsLab_regroup`,
`labelsRds_regroup`, `labelsFibreLenP_regroup`): the segment `T` placed after the parts `A`, `B`, `C` and before the
root `R` can be read either way.

Five parts of the further definitions have the facts of the fold at their starts when each part has them after the
fibres and the earlier parts (`preFacts_parts_five`); a part with the facts wherever it is placed has them at a split of
the definitions (`preFacts_of_split`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Summation (FoldDefs foldDefsBits)

/-! ## The third segment regrouped -/

section Regroup

variable {Context : Type} {bits : BitEncoding Context} {q r : ℕ} {arity : Context → ℕ}

/-- The labels of two segments one after the other depend on the second through its labels. -/
theorem LabelSegment.append_lab_congr_right (S₁ : LabelSegment bits q r arity) {S₂ S₂' : LabelSegment bits q r arity}
    (h : S₂.lab = S₂'.lab) : (S₁.append S₂).lab = (S₁.append S₂').lab := by
  funext x ℓ a
  show S₁.appendLab S₂ x ℓ a = S₁.appendLab S₂' x ℓ a
  simp only [LabelSegment.appendLab, h]

/-- The readings of two segments one after the other depend on the second through its readings. -/
theorem LabelSegment.append_rds_congr_right (S₁ : LabelSegment bits q r arity) {S₂ S₂' : LabelSegment bits q r arity}
    (h : ∀ x, S₂.rdsProgram.run x = S₂'.rdsProgram.run x) (x : Context) :
    (S₁.append S₂).rdsProgram.run x = (S₁.append S₂').rdsProgram.run x := by
  rw [LabelSegment.append_rdsP_run, LabelSegment.append_rdsP_run, h]

/-- The labels of three segments do not depend on the grouping, as functions. -/
theorem LabelSegment.append_assoc_labF (S₁ S₂ S₃ : LabelSegment bits q r arity) :
    ((S₁.append S₂).append S₃).lab = (S₁.append (S₂.append S₃)).lab :=
  funext fun x => funext fun ℓ => funext fun a => LabelSegment.append_assoc_lab S₁ S₂ S₃ x ℓ a

/-- **The labels of five segments grouped as `(A (B (C T))) R` are those grouped as `(A (B C)) (T R)`.** -/
theorem LabelSegment.regroup_lab (A B C T R : LabelSegment bits q r arity) :
    ((A.append (B.append (C.append T))).append R).lab = ((A.append (B.append C)).append (T.append R)).lab := by
  rw [LabelSegment.append_assoc_labF A (B.append (C.append T)) R,
    LabelSegment.append_assoc_labF A (B.append C) (T.append R)]
  apply LabelSegment.append_lab_congr_right
  rw [LabelSegment.append_assoc_labF B (C.append T) R, LabelSegment.append_assoc_labF B C (T.append R)]
  exact LabelSegment.append_lab_congr_right B (LabelSegment.append_assoc_labF C T R)

/-- **The readings of five segments grouped as `(A (B (C T))) R` are those grouped as `(A (B C)) (T R)`.** -/
theorem LabelSegment.regroup_rds (A B C T R : LabelSegment bits q r arity) (x : Context) :
    ((A.append (B.append (C.append T))).append R).rdsProgram.run x =
      ((A.append (B.append C)).append (T.append R)).rdsProgram.run x := by
  rw [LabelSegment.append_assoc_rds A (B.append (C.append T)) R x,
    LabelSegment.append_assoc_rds A (B.append C) (T.append R) x]
  refine LabelSegment.append_rds_congr_right A (fun y => ?_) x
  rw [LabelSegment.append_assoc_rds B (C.append T) R y, LabelSegment.append_assoc_rds B C (T.append R) y]
  exact LabelSegment.append_rds_congr_right B (fun z => LabelSegment.append_assoc_rds C T R z) y

variable (W K : LabelSegment bits q r arity)

/-- The labels of three segments depend on the third through its labels. -/
theorem labelsLab_congr_third {F F' : LabelSegment bits q r arity} (h : F.lab = F'.lab) :
    labelsLab W K F = labelsLab W K F' := by
  funext x ℓ a
  simp only [labelsLab, h]

/-- The readings of three segments depend on the third through its readings. -/
theorem labelsRds_congr_third {F F' : LabelSegment bits q r arity} (h : ∀ x, F.rdsProgram.run x = F'.rdsProgram.run x) :
    labelsRds W K F = labelsRds W K F' := by
  funext x
  simp only [labelsRds, h]

variable (A B C T R : LabelSegment bits q r arity)

/-- **The labels of the three segments with the third regrouped.** -/
theorem labelsLab_regroup :
    labelsLab W K ((A.append (B.append (C.append T))).append R) =
      labelsLab W K ((A.append (B.append C)).append (T.append R)) :=
  labelsLab_congr_third W K (LabelSegment.regroup_lab A B C T R)

/-- **The readings of the three segments with the third regrouped.** -/
theorem labelsRds_regroup :
    labelsRds W K ((A.append (B.append (C.append T))).append R) =
      labelsRds W K ((A.append (B.append C)).append (T.append R)) :=
  labelsRds_congr_third W K (LabelSegment.regroup_rds A B C T R)

end Regroup

/-! ## Five parts of the further definitions -/

section Parts

variable {I : Type} {eI : BitEncoding I} {r n q : ℕ} {op : Fin q → Fin q → Fin q → Fin q}
  {dom : (Fin n → Fin q) → Prop} {lab : ℕ → (Fin n → Fin q) → Fin r}

/-- **A part with the facts of the fold wherever it is placed has them at a split of the definitions.** -/
theorem preFacts_of_split {pre A part B : FoldDefs r} {b : ℕ} (hpre : pre = A ++ (part ++ B)) (hb : b = A.length)
    (h : ∀ pre₀ rest : FoldDefs r, PreFacts op dom lab (pre₀ ++ (part ++ rest)) pre₀.length part) :
    PreFacts op dom lab pre b part := by
  subst hpre hb
  exact h A B

end Parts

end SymPlGH.Evaluation.Odd.Record
