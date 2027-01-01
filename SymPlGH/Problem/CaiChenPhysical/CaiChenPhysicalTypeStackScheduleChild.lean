module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackPending

/-!
# One source-paid child scheduling action

The controller consumes a pending next value and pushes a fresh child
exactly when that value exists. The supplied `Fin d` default is used
only by the total physical option-default machine; the Boolean
constructor tag selects the unchanged stack when the option is empty.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Complexity.Structured

abbrev F_caiChenPhysicalTypeStackScheduleChild (d : ℕ) := finBitEncoding d
abbrev CaiChenPhysicalTypeStackScheduleChild.Stack (d : ℕ) := physicalTypeStackEncoding d
open CaiChenPhysicalTypeStackScheduleChild
abbrev Output_caiChenPhysicalTypeStackScheduleChild (d : ℕ) :=
  prodBitEncoding (optionBitEncoding (F_caiChenPhysicalTypeStackScheduleChild d))
    (Stack d)

/-- Consume one pending domain value and push its child frame if
present. A missing pending value leaves the physical stack as it was. -/
noncomputable def physicalTypeStackScheduleChildProgram
    (d : ℕ) (default : Fin d) :
    Program
      (List (PhysicalTypeStackFrame d))
      (Option (Fin d) ×
        List (PhysicalTypeStackFrame d))
      (Stack d) (Output_caiChenPhysicalTypeStackScheduleChild d) := by
  let S := Stack d
  let O := optionBitEncoding (F_caiChenPhysicalTypeStackScheduleChild d)
  let consumed :=
    physicalTypeStackPendingProgram d
  let valueOption : Program _
      (Option (Fin d)) S O :=
    (projectFirst O S).comp consumed
  let parentStack : Program _
      (List (PhysicalTypeStackFrame d))
      S S :=
    (projectSecond O S).comp consumed
  let hasValue : Program _ Bool S
      boolBitEncoding :=
    (optionIsSome (F_caiChenPhysicalTypeStackScheduleChild d)).comp
      valueOption
  let value : Program _ (Fin d) S (F_caiChenPhysicalTypeStackScheduleChild d) :=
    (optionGetD (F_caiChenPhysicalTypeStackScheduleChild d) default).comp
      valueOption
  let pushed : Program _
      (List (PhysicalTypeStackFrame d))
      S S :=
    (physicalTypeStackPushProgram d).comp
      (parentStack.fanout value)
  let selected : Program _
      (List (PhysicalTypeStackFrame d))
      S S :=
    (selectByBool S).comp
      (hasValue.fanout
        (pushed.fanout parentStack))
  exact valueOption.fanout selected

/-- The schedule program consumes a pending value of the top frame and pushes the corresponding
    child frame. -/
@[simp] theorem physicalTypeStackScheduleChildProgram_run
    (d : ℕ) (default : Fin d)
    (stack : List (PhysicalTypeStackFrame d)) :
    (physicalTypeStackScheduleChildProgram
      d default).run stack =
      match stack with
      | [] => (none, [])
      | frame :: rest =>
          match frame.2.2.1 with
          | [] => (none, frame :: rest)
          | value :: remaining =>
              (some value,
                freshPhysicalTypeChild
                  frame.2.1 value ::
                (frame.1,
                  (frame.2.1,
                    (remaining,
                      frame.2.2.2))) :: rest) := by
  cases stack with
  | nil =>
      simp [physicalTypeStackScheduleChildProgram]
  | cons frame rest =>
      cases h : frame.2.2.1 with
      | nil =>
          simp [physicalTypeStackScheduleChildProgram,
            physicalTypeStackPendingProgram_run,
            h, physicalTypeStackFrameAfterPending]
          rcases frame with
            ⟨entered, pre, pending, returned⟩
          simp at h
          subst pending
          rfl
      | cons value remaining =>
          simp [physicalTypeStackScheduleChildProgram,
            physicalTypeStackPendingProgram_run,
            physicalTypeStackPushProgram_run,
            physicalTypeStackFrameAfterPending,
            freshPhysicalTypeChild, h]

/-- The combined consume-and-push action preserves the physical
stack envelope when a present parent has another coordinate and the
stack has one available depth level. If no pending value exists, the
stack is unchanged. -/
theorem physicalTypeStackScheduleChildProgram_preserves_bounded
    (d n : ℕ) (default : Fin d)
    (stack : List (PhysicalTypeStackFrame d))
    (hstack : IsBoundedPhysicalTypeStack
      d n stack)
    (hdepth : stack.length ≤ n)
    (hprefix : ∀ frame rest,
      stack = frame :: rest →
        frame.2.1.length < n) :
    IsBoundedPhysicalTypeStack d n
      ((physicalTypeStackScheduleChildProgram
        d default).run stack).2 := by
  cases stack with
  | nil =>
      simp [physicalTypeStackScheduleChildProgram_run,
        IsBoundedPhysicalTypeStack]
  | cons top rest =>
      cases hpending : top.2.2.1 with
      | nil =>
          simpa [physicalTypeStackScheduleChildProgram_run,
            hpending] using hstack
      | cons value remaining =>
          have htop := hstack.2 top
            (by simp)
          obtain ⟨htopPre, htopPending,
            htopCount, htopChildren⟩ := htop
          have hremaining : remaining.Nodup := by
            have hdrop :
                (top.2.2.1.drop 1).Nodup :=
              List.Pairwise.drop (i := 1)
                htopPending
            simpa [hpending] using hdrop
          rw [physicalTypeStackScheduleChildProgram_run]
          simp only [hpending]
          constructor
          · simp only [List.length_cons] at *
            omega
          · intro frame hframe
            rcases List.mem_cons.mp hframe with
              hchild | hparentOrRest
            · subst frame
              simp [freshPhysicalTypeChild,
                hprefix top rest rfl]
            · rcases List.mem_cons.mp
                hparentOrRest with
                hparent | hrest
              · subst frame
                exact ⟨htopPre, hremaining,
                  htopCount, htopChildren⟩
              · exact hstack.2 frame
                  (by simp [hrest])

end SymPlGH.Problem.CaiChen
