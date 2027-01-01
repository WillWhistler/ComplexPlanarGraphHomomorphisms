module

public import SymPlGH.Diagram.RawGlueFoldMachineStep

/-!
# Adjacent middle-pair closure on raw diagrams

For a vertical product the boundary has four blocks: surviving left ports,
left interface, right interface, surviving right ports. Closing the adjacent
middle pair leaves the same layout with both interface blocks shortened.
The two indices are `outer + remaining - 1` and `outer + remaining`.
-/

@[expose] public section

namespace SymPlGH.Diagram.RawShapeCode

open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- Raw nested closure of the adjacent middle pairs. -/
def verticalFold (outer : ℕ) : ℕ → RawShapeCode → RawShapeCode
  | 0, code => code
  | remaining + 1, code =>
      verticalFold outer remaining
        (code.gluePair (outer + remaining)
          (outer + remaining + 1))

/-- The vertical fold with zero steps is the identity. -/
@[simp] theorem verticalFold_zero (outer : ℕ) (code : RawShapeCode) :
    verticalFold outer 0 code = code := rfl

/-- The vertical fold with `remaining + 1` steps glues the pair at `outer + remaining` and then
    folds the remaining steps. -/
@[simp] theorem verticalFold_succ
    (outer remaining : ℕ) (code : RawShapeCode) :
    verticalFold outer (remaining + 1) code =
      verticalFold outer remaining
        (code.gluePair (outer + remaining)
          (outer + remaining + 1)) := rfl

/-- One pair glue, or identity once the remaining-pair counter is zero.
The physical list entry is a driver token and is otherwise ignored. -/
def verticalFoldMachineStep
    (input : GlueFoldMachineState × ℕ) :
    GlueFoldMachineState :=
  let outer := input.1.1.1
  let remaining := input.1.1.2
  let code := input.1.2
  if remaining = 0 then
    input.1
  else
    let next := remaining - 1
    ((outer, next),
      code.gluePair (outer + next) (outer + remaining))

/-- The adjacent middle-pair step is one standard two-tape machine. -/
noncomputable def verticalFoldMachineStepProgram :
    Program (GlueFoldMachineState × ℕ)
      GlueFoldMachineState
      (prodBitEncoding glueFoldMachineStateEncoding
        natBitEncoding)
      glueFoldMachineStateEncoding := by
  let state :=
    projectFirst glueFoldMachineStateEncoding natBitEncoding
  let counts :=
    (projectFirst
      (prodBitEncoding natBitEncoding natBitEncoding)
      bitEncoding).comp state
  let code :=
    (projectSecond
      (prodBitEncoding natBitEncoding natBitEncoding)
      bitEncoding).comp state
  let outer :=
    (projectFirst natBitEncoding natBitEncoding).comp counts
  let remaining :=
    (projectSecond natBitEncoding natBitEncoding).comp counts
  let next :=
    subtract.comp
      (remaining.fanout
        (constant _ natBitEncoding 1))
  let firstBoundary := add.comp (outer.fanout next)
  let secondBoundary := add.comp (outer.fanout remaining)
  let glued :=
    gluePairProgram.comp
      (code.fanout
        (firstBoundary.fanout secondBoundary))
  let candidate := (outer.fanout next).fanout glued
  let positive :=
    lessThan.comp
      ((constant _ natBitEncoding 0).fanout remaining)
  exact
    ((selectByBool glueFoldMachineStateEncoding).comp
      (positive.fanout (candidate.fanout state))).transport
        verticalFoldMachineStep
        (fun input => by
          rcases input with ⟨⟨⟨o, n⟩, c⟩, entry⟩
          by_cases hn : n = 0
          · simp [verticalFoldMachineStep, state, counts,
              code, outer, remaining, next, firstBoundary,
              secondBoundary, glued, candidate, positive, hn]
          · have hpositive : 0 < n := Nat.pos_of_ne_zero hn
            simp [verticalFoldMachineStep, state, counts,
              code, outer, remaining, next, firstBoundary,
              secondBoundary, glued, candidate, positive,
              hn, hpositive]; rfl)

/-- `verticalFoldMachineStepProgram` computes `verticalFoldMachineStep`. -/
@[simp] theorem verticalFoldMachineStepProgram_run
    (state : GlueFoldMachineState) (entry : ℕ) :
    verticalFoldMachineStepProgram.run (state, entry) =
      verticalFoldMachineStep (state, entry) := rfl

/-- A physically present driver with enough entries runs the complete
adjacent-pair fold; any later entries act as identity steps. -/
theorem verticalFoldMachineStep_full
    (outer remaining : ℕ) (code : RawShapeCode)
    (entries : List ℕ)
    (henough : remaining ≤ entries.length) :
    stateAfter verticalFoldMachineStep
        ((outer, remaining), code) entries =
      ((outer, 0), verticalFold outer remaining code) := by
  induction remaining generalizing code entries with
  | zero =>
      induction entries with
      | nil => rfl
      | cons entry rest induction =>
          change stateAfter verticalFoldMachineStep
              (verticalFoldMachineStep
                (((outer, 0), code), entry)) rest =
            ((outer, 0), verticalFold outer 0 code)
          simpa [verticalFoldMachineStep] using induction
  | succ n induction =>
      cases entries with
      | nil => simp at henough
      | cons entry rest =>
          have hrest : n ≤ rest.length := by simpa using henough
          let nextCode :=
            code.gluePair (outer + n) (outer + n + 1)
          have hstep := induction nextCode rest hrest
          change stateAfter verticalFoldMachineStep
              (verticalFoldMachineStep
                (((outer, n + 1), code), entry)) rest =
            ((outer, 0), verticalFold outer (n + 1) code)
          simpa [verticalFoldMachineStep, nextCode,
            Nat.add_assoc] using hstep

end SymPlGH.Diagram.RawShapeCode
