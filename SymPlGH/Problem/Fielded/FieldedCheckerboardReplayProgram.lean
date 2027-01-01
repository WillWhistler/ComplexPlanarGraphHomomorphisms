module

public import SymPlGH.Problem.Fielded.FieldedCheckerboardChronologicalEdit
public import SymPlGH.Complexity.Structured.CappedThreadFold
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget
public import SymPlGH.Complexity.Structured.FiniteProgramSelection

/-!
# Compile the numbered checkerboard replay

One mutable recipe state follows the physical trace emitted from the
original input. The transition invariant is indexed by the actual
old and successor core rows. The polynomial allowance bounds the
encoded recipe, never its expanded word.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.TwoSorted
open SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

abbrev Input_fieldedCheckerboardReplayProgram := FieldedEvenEdgefulInput R
abbrev FieldedCheckerboardReplayProgram.InputBits := fieldedEvenEdgefulInputBits R
open FieldedCheckerboardReplayProgram
abbrev FieldedCheckerboardReplayProgram.Step := fieldedCheckerboardStepBits
abbrev FieldedCheckerboardReplayProgram.source (input : Input_fieldedCheckerboardReplayProgram R) := publicBlockFaceMap input.val.val.graph
abbrev FieldedCheckerboardReplayProgram.print (input : Input_fieldedCheckerboardReplayProgram R) := (fieldedEvenCheckerboardTraceProgram R).run input

section Dispatch

variable {State : Type} (bits : BitEncoding State)

abbrev FieldedCheckerboardReplayProgram.Start := prodBitEncoding numericCheckerboardScheduleStateBits physicalCornerTurnRowsBits
abbrev FieldedCheckerboardReplayProgram.Move := numericCheckerboardPhysicalMoveBits
abbrev FieldedCheckerboardReplayProgram.End := prodBitEncoding (optionBitEncoding Move) numericCheckerboardScheduleStateBits

/-- Use the tag in the actual numeric row to select its fixed
physical move program. A terminal row copies its current recipe. -/
def fieldedCheckerboardMoveProgram
    (move : Fin 5 → Program (State × FieldedCheckerboardStep) State (prodBitEncoding bits Step) bits)
    (reset : State) : Program (State × FieldedCheckerboardStep) State (prodBitEncoding bits Step) bits := by
  let input := prodBitEncoding bits Step
  let row := projectSecond bits Step
  let selection := (projectFirst (optionBitEncoding Move) numericCheckerboardScheduleStateBits).comp
    ((projectSecond Start End).comp row)
  let tag := (projectFirst (finBitEncoding 5) (prodBitEncoding natBitEncoding natBitEncoding)).comp
    ((optionGetD Move (0,0,0)).comp selection)
  let execute := (selectFiniteProgram (finBitEncoding 5) input bits move reset).comp
    (tag.fanout (Program.identity input))
  exact (selectByBool bits).comp (((optionIsSome Move).comp selection).fanout
    (execute.fanout (projectFirst bits Step)))

/-- On a row printed with tag `tag`, the checkerboard move program runs the move program of that
    tag. -/
theorem fieldedCheckerboardMoveProgram_run
    (move : Fin 5 → Program (State × FieldedCheckerboardStep) State (prodBitEncoding bits Step) bits)
    (reset current : State) (row : FieldedCheckerboardStep) (tag : Fin 5) (dense original : ℕ)
    (printed : row.2.1 = some (tag,dense,original)) :
    (fieldedCheckerboardMoveProgram bits move reset).run (current,row) = (move tag).run (current,row) := by
  simp only [fieldedCheckerboardMoveProgram,Program.comp_run,Program.fanout_run,projectSecond_run,
    projectFirst_run,optionIsSome_run,selectByBool_run,selectFiniteProgram_run,
    Program.identity_run,printed,Option.isSome_some,ite_true]
  change (move (row.2.1.getD (0,0,0)).1).run (current,row) = _
  rw [printed]
  rfl

/-- At a cut step, the move program runs the move of the step's kind. -/
theorem fieldedCheckerboardMoveProgram_run_cut
    (move : Fin 5 → Program (State × FieldedCheckerboardStep) State (prodBitEncoding bits Step) bits)
    (reset current : State) {source : MapCode} {well : source.WellFormed} {row : FieldedCheckerboardStep}
    (C : FieldedCheckerboardCutRead source well row) :
    (fieldedCheckerboardMoveProgram bits move reset).run (current,row) =
      (move C.physicalTag).run (current,row) :=
  fieldedCheckerboardMoveProgram_run bits move reset current row _ _ _ C.selected

end Dispatch

variable {State : Type} (bits : BitEncoding State)
  (advance : Program (State × FieldedCheckerboardStep) State (prodBitEncoding bits Step) bits)

private abbrev prefixAt (input : Input_fieldedCheckerboardReplayProgram R) (clock : ℕ) :=
  fieldedEvenCheckerboardSchedulePrefix R input (List.replicate clock ())

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram
  numericCheckerboardScheduleAdvance

/-- Induction on the actual trace position. The invariant can refer
to the current placed cut as well as to the encoded state. -/
theorem fieldedEvenCheckerboardReplay_atClock
    (input : Input_fieldedCheckerboardReplayProgram R) (plane : (source R input).IsPlane) (initial : State)
    (invariant : ℕ → State → Prop) (start : invariant 0 initial)
    (localStep : ∀ clock (active : clock < (print R input).length),
      let row := (print R input).get ⟨clock,active⟩
      ∀ _C : FieldedCheckerboardCutRead (source R input) plane.1 row,
      ∀ current, invariant clock current → invariant (clock+1) (advance.run (current,row)))
    (clock : ℕ) (within : clock ≤ (print R input).length) :
    invariant clock (stateAfter advance.run initial ((print R input).take clock)) := by
  induction clock with
  | zero => exact start
  | succ clock ih =>
    have active : clock < (print R input).length := within
    let row := (print R input).get ⟨clock,active⟩
    obtain ⟨C⟩ := fieldedEvenCheckerboardTraceProgram_cut R input plane clock active
    have cut : (print R input).take (clock+1) = (print R input).take clock ++ [row] :=
      List.take_succ_eq_append_getElem active
    rw [cut,stateAfter_append_singleton]
    exact localStep clock active C _ (ih active.le)

variable {Context : Type} (contextBits : BitEncoding Context)
  (original : Program Context (Input_fieldedCheckerboardReplayProgram R) contextBits (InputBits R))
  (seedRecipe : Program Context State contextBits bits)

/-- Execute one costed step for each row of the physical trace.
The original graph and the initial recipe are read from the same
input, including when its domain carries a connectedness certificate. -/
def fieldedCheckerboardReplayProgram (reset : State) (coefficient degree : ℕ) :
    Program Context State contextBits bits :=
  let budget := physicalMonomialBudget contextBits coefficient degree
  let rows := (fieldedEvenCheckerboardTraceProgram R).comp original
  let fold := cappedThreadFold bits Step advance reset
  (projectSecond unaryNatBitEncoding bits).comp (fold.comp ((budget.fanout seedRecipe).fanout rows))

/-- If the encoded prefixes fit the allowance, the capped program returns
the last state of the same chronological fold. -/
theorem fieldedCheckerboardReplayProgram_run_of_prefixBound
    (reset : State) (coefficient degree : ℕ) (context : Context)
    (bounded : ∀ clock, clock ≤ (print R (original.run context)).length →
      bits.size (stateAfter advance.run (seedRecipe.run context)
        ((print R (original.run context)).take clock)) ≤ coefficient*(contextBits.size context+1)^degree) :
    (fieldedCheckerboardReplayProgram R bits advance contextBits original seedRecipe reset coefficient degree).run
      context = stateAfter advance.run (seedRecipe.run context) (print R (original.run context)) := by
  let input := original.run context
  let budget := coefficient*(contextBits.size context+1)^degree
  have prefixBound : ∀ used tail, print R input = used ++ tail →
      bits.size (stateAfter advance.run (seedRecipe.run context) used) ≤ budget := by
    intro used tail split
    have fit : used.length ≤ (print R input).length := by rw [split,List.length_append]; omega
    have cap := bounded used.length fit
    change bits.size (stateAfter advance.run (seedRecipe.run context)
      ((print R input).take used.length)) ≤ budget at cap
    simpa only [split,List.take_append_of_le_length le_rfl,List.take_length] using cap
  change (((cappedThreadFold bits Step advance reset).run
    (((physicalMonomialBudget contextBits coefficient degree).run context,seedRecipe.run context),
      print R input)).2) = _
  rw [physicalMonomialBudget_run]
  rw [cappedThreadFold_run_of_prefixBound bits Step advance reset (seedRecipe.run context)
    budget (print R input) prefixBound]
  rfl

set_option Elab.async false in
/-- One charge bound for each actual move pays for every prefix of
the compiled replay, including its final read. -/
theorem fieldedCheckerboardReplayProgram_of_stepCharges
    (reset : State) (coefficient degree : ℕ) (context : Context)
    (plane : (source R (original.run context)).IsPlane) (invariant : ℕ → State → Prop) (charge : ℕ)
    (initial : invariant 0 (seedRecipe.run context))
    (step : ∀ clock (active : clock < (print R (original.run context)).length),
      ∀ _C : FieldedCheckerboardCutRead (source R (original.run context)) plane.1
        ((print R (original.run context)).get ⟨clock,active⟩),
      ∀ current, invariant clock current →
        invariant (clock+1) (advance.run (current,(print R (original.run context)).get ⟨clock,active⟩)) ∧
        bits.size (advance.run (current,(print R (original.run context)).get ⟨clock,active⟩)) ≤
          bits.size current + charge)
    (cap : bits.size (seedRecipe.run context) + (print R (original.run context)).length*charge ≤
      coefficient*(contextBits.size context+1)^degree) :
    invariant (print R (original.run context)).length
      ((fieldedCheckerboardReplayProgram R bits advance contextBits original seedRecipe reset coefficient degree).run
        context) := by
  let input := original.run context
  let seed := seedRecipe.run context
  let paid (clock : ℕ) (current : State) :=
    invariant clock current ∧ bits.size current ≤ bits.size seed + clock*charge
  have start : paid 0 seed := ⟨initial,by simp⟩
  have move (clock : ℕ) (active : clock < (print R input).length) :
      let row := (print R input).get ⟨clock,active⟩
      ∀ _C : FieldedCheckerboardCutRead (source R input) plane.1 row,
      ∀ current, paid clock current → paid (clock+1) (advance.run (current,row)) := by
    intro row C current entered
    have transition : invariant (clock+1) (advance.run (current,row)) ∧
        bits.size (advance.run (current,row)) ≤ bits.size current + charge := step clock active C current entered.1
    refine ⟨transition.1,transition.2.trans ?_⟩
    rw [Nat.add_mul,Nat.one_mul,← Nat.add_assoc]
    exact Nat.add_le_add_right entered.2 charge
  have reaches := fieldedEvenCheckerboardReplay_atClock R bits advance input plane seed paid start move
  have fits (clock : ℕ) (within : clock ≤ (print R input).length) :
      bits.size (stateAfter advance.run seed ((print R input).take clock)) ≤
        coefficient*(contextBits.size context+1)^degree :=
    (reaches clock within).2.trans ((Nat.add_le_add_left (Nat.mul_le_mul_right charge within) _).trans cap)
  have result := fieldedCheckerboardReplayProgram_run_of_prefixBound R bits advance contextBits original seedRecipe
    reset coefficient degree context fits
  have done : invariant (print R input).length (stateAfter advance.run seed (print R input)) := by
    simpa only [List.take_length] using (reaches (print R input).length le_rfl).1
  exact Eq.mpr (congrArg (invariant (print R input).length) result) done

end SymPlGH.Record
