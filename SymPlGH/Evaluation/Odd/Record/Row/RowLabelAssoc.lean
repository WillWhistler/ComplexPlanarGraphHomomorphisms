module

public import SymPlGH.Evaluation.Odd.Record.Row.RowRootDefs

/-!
# Three segments of labels one after the other, grouped either way

Lemma 12.9 (the labels of the fold), with the quotient lemma (Lemma 12.4).

Three segments of labels one after the other have the same labels and the same readings whichever two of them are put
together first (`LabelSegment.append_assoc_lab`, `LabelSegment.append_assoc_rds`), so the labels and the readings of
three segments with such a third segment are the same (`labelsLab_append_assoc`, `labelsRds_append_assoc`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity.Structured

section Assoc

variable {Context : Type} {bits : BitEncoding Context} {q r : ℕ} {arity : Context → ℕ}
  (S₁ S₂ S₃ : LabelSegment bits q r arity)

/-- **The labels of three segments do not depend on the grouping.** -/
theorem LabelSegment.append_assoc_lab (x : Context) (ℓ : ℕ) (a : Fin (arity x) → Fin q) :
    ((S₁.append S₂).append S₃).lab x ℓ a = (S₁.append (S₂.append S₃)).lab x ℓ a := by
  by_cases h₁ : ℓ < S₁.lenP.run x
  · have h₁₂ : ℓ < (S₁.append S₂).lenP.run x := by rw [LabelSegment.append_lenP_run]; omega
    rw [LabelSegment.append_lab_first _ _ x h₁₂, LabelSegment.append_lab_first _ _ x h₁,
      LabelSegment.append_lab_first _ _ x h₁]
  · obtain ⟨m, rfl⟩ : ∃ m, ℓ = S₁.lenP.run x + m := ⟨ℓ - S₁.lenP.run x, by omega⟩
    rw [LabelSegment.append_lab_second]
    by_cases h₂ : m < S₂.lenP.run x
    · have h₁₂ : S₁.lenP.run x + m < (S₁.append S₂).lenP.run x := by rw [LabelSegment.append_lenP_run]; omega
      rw [LabelSegment.append_lab_first _ _ x h₁₂, LabelSegment.append_lab_second,
        LabelSegment.append_lab_first _ _ x h₂]
    · obtain ⟨k, rfl⟩ : ∃ k, m = S₂.lenP.run x + k := ⟨m - S₂.lenP.run x, by omega⟩
      have e : S₁.lenP.run x + (S₂.lenP.run x + k) = (S₁.append S₂).lenP.run x + k := by
        rw [LabelSegment.append_lenP_run]; omega
      rw [e, LabelSegment.append_lab_second, LabelSegment.append_lab_second]

/-- **The readings of three segments do not depend on the grouping.** -/
theorem LabelSegment.append_assoc_rds (x : Context) :
    ((S₁.append S₂).append S₃).rdsProgram.run x = (S₁.append (S₂.append S₃)).rdsProgram.run x := by
  rw [LabelSegment.append_rdsP_run, LabelSegment.append_rdsP_run, LabelSegment.append_rdsP_run,
    LabelSegment.append_rdsP_run, LabelSegment.append_lenP_run, List.append_assoc]
  congr 1
  unfold shiftReadings
  rw [List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun lv _ => ?_
  simp only [Function.comp_apply, Prod.mk.injEq, and_true]
  omega

variable (W K : LabelSegment bits q r arity)

/-- **The labels of three segments with a third segment of three parts do not depend on its grouping.** -/
theorem labelsLab_append_assoc :
    labelsLab W K ((S₁.append S₂).append S₃) = labelsLab W K (S₁.append (S₂.append S₃)) := by
  funext x ℓ a
  unfold labelsLab
  rw [LabelSegment.append_assoc_lab]

/-- **The readings of three segments with a third segment of three parts do not depend on its grouping.** -/
theorem labelsRds_append_assoc :
    labelsRds W K ((S₁.append S₂).append S₃) = labelsRds W K (S₁.append (S₂.append S₃)) := by
  funext x
  unfold labelsRds
  rw [LabelSegment.append_assoc_rds]

end Assoc

end SymPlGH.Evaluation.Odd.Record
