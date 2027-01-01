module

public import SymPlGH.Bridge.SingleRightDynamicGuardedMachine
public import SymPlGH.Bridge.SingleRightDynamicMarkerFold

/-!
# Agreement of the encoded and semantic dynamic states

The costed guarded step and the marker fold use the same physical
first-foreign insertion. Their proof certificates may differ, but the
encoded host and gadget words agree at every prefix.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity.TM2ThreadedListFold

variable {d : ℕ} {width : ℕ} (P : Presentation d)
  (short : Statement.Signature P.K d)
  (hwidth : short.arity = width)
  (host : ClosedPalettePlaneCode (P.palette.extend [] [short]))
  (gadget : AdjoinedGadgetRealization P [] [short] width
    (true, P.palette.right.length))

/-- One encoded guarded step is the physical semantic step on the
same host and actual gadget. -/
theorem singleRightDynamicStateOfHost_step :
    (singleRightDynamicStateOfHost P short hwidth host gadget).step =
      singleRightDynamicStateOfHost P short hwidth
        (singleRightDynamicGuardedStep P short hwidth gadget host)
        gadget := by
  apply Subtype.ext
  apply Prod.ext
  · by_cases hpositive : 0 < foreignVertexCount P.palette host.code
    · simp [SingleRightDynamicState.step,
        singleRightDynamicGuardedStep,
        singleRightDynamicStateOfHost, hpositive]
      change (singleRightPositiveInsertionProgram P).run
          ((singleRightDynamicStateOfHost P short hwidth host gadget).toPositive
            hpositive) =
        (singleRightPositiveInsertionProgram P).run
          (singleRightOneStepInput P short hwidth host gadget hpositive)
      congr 1
    · simp [SingleRightDynamicState.step,
        singleRightDynamicGuardedStep, hpositive]
  · by_cases hpositive : 0 < foreignVertexCount P.palette host.code
    · simp [SingleRightDynamicState.step, hpositive]
    · simp [SingleRightDynamicState.step, hpositive]

/-- The complete encoded state after any marker prefix is the state
of the semantic marker fold's physical host. -/
theorem singleRightDynamicStateOfHost_after
    (markers : List Unit) :
    stateAfter
      (fun pair : SingleRightDynamicState P width × Unit => pair.1.step)
      (singleRightDynamicStateOfHost P short hwidth host gadget)
      markers =
    singleRightDynamicStateOfHost P short hwidth
      (singleRightStateAfter P short hwidth gadget host markers)
      gadget := by
  induction markers generalizing host with
  | nil => rfl
  | cons marker rest ih =>
      change stateAfter
        (fun pair : SingleRightDynamicState P width × Unit => pair.1.step)
        (singleRightDynamicStateOfHost P short hwidth host gadget).step
        rest = _
      rw [singleRightDynamicStateOfHost_step]
      exact ih (singleRightDynamicGuardedStep P short hwidth gadget host)

end SymPlGH.Bridge
