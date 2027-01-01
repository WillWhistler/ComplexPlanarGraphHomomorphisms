module

public import SymPlGH.Evaluation.Odd.Record.Row.RowLabelAssoc

/-!
# The grouping of three segments after a first one

The labels and the readings of the segments after the two first segments of the labels depend on the third segment
only through its labels and its readings. So three segments appended after a segment `F` may be grouped either way
(`labelsLab_append_assoc_right`, `labelsRds_append_assoc_right`), by the grouping of three segments
(`LabelSegment.append_assoc_lab`, `LabelSegment.append_assoc_rds`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity.Structured

section AssocRight

variable {Context : Type} {bits : BitEncoding Context} {q r : ℕ} {arity : Context → ℕ}
  (W K F S₁ S₂ S₃ : LabelSegment bits q r arity)

/-- **The labels of three segments after a segment do not depend on their grouping.** -/
theorem labelsLab_append_assoc_right :
    labelsLab W K (F.append ((S₁.append S₂).append S₃)) = labelsLab W K (F.append (S₁.append (S₂.append S₃))) := by
  have hlab : ∀ (x : Context) (ℓ : ℕ) (a : Fin (arity x) → Fin q),
      (F.append ((S₁.append S₂).append S₃)).lab x ℓ a = (F.append (S₁.append (S₂.append S₃))).lab x ℓ a := by
    intro x ℓ a
    show F.appendLab ((S₁.append S₂).append S₃) x ℓ a = F.appendLab (S₁.append (S₂.append S₃)) x ℓ a
    unfold LabelSegment.appendLab
    split_ifs
    · rfl
    · exact LabelSegment.append_assoc_lab S₁ S₂ S₃ x _ a
  funext x ℓ a
  unfold labelsLab
  rw [hlab]

/-- **The readings of three segments after a segment do not depend on their grouping.** -/
theorem labelsRds_append_assoc_right :
    labelsRds W K (F.append ((S₁.append S₂).append S₃)) = labelsRds W K (F.append (S₁.append (S₂.append S₃))) := by
  funext x
  unfold labelsRds
  rw [LabelSegment.append_rdsP_run (S₁ := F) (S₂ := (S₁.append S₂).append S₃),
    LabelSegment.append_rdsP_run (S₁ := F) (S₂ := S₁.append (S₂.append S₃)), LabelSegment.append_assoc_rds S₁ S₂ S₃]

end AssocRight

end SymPlGH.Evaluation.Odd.Record
