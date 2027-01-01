module

public import SymPlGH.Complexity.Structured.ProofErasedSubtype
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.OptionSome
public import SymPlGH.Complexity.Structured.ProductRouting
public import SymPlGH.Complexity.Structured.Constant

/-!
# Fixed certified fallback for a guarded computation

The guard selects an input word before it reaches the certified
client. The client sees its original word on every passing input.
A rejected input uses a fixed certified word and reports absence.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Complexity.Structured.Program

variable {Input Output : Type} {input : BitEncoding Input} {output : BitEncoding Output}
  {valid : Input → Prop}

/-- Use the cheap guard to supply the certified client with one
of two valid words. The proof is erased in the program's output. -/
def guardedCertifiedInput (guard : Program Input Bool input boolBitEncoding)
    (sound : ∀ x, guard.run x = true → valid x) (fallback : {x : Input // valid x}) :
    Program Input {x : Input // valid x} input (input.restrict valid) :=
  (((selectByBool input).comp (guard.fanout
    ((Program.identity input).fanout (constant input input fallback.val))))).certifyOutput (by
      intro x
      cases step : guard.run x
      · simpa only [comp_run,fanout_run,selectByBool_run,step,Bool.false_eq_true,ite_false,identity_run,
          constant_run] using fallback.property
      · simpa only [comp_run,fanout_run,selectByBool_run,step,ite_true,identity_run,
          constant_run] using sound x step)

/-- The guarded input is the original input when the guard passes, and the fixed fallback
    otherwise. -/
@[simp] theorem guardedCertifiedInput_run_val (guard : Program Input Bool input boolBitEncoding)
    (sound : ∀ x, guard.run x = true → valid x) (fallback : {x : Input // valid x}) (x : Input) :
    ((guardedCertifiedInput guard sound fallback).run x).val =
      if guard.run x then x else fallback.val := by
  simp only [guardedCertifiedInput,certifyOutput_run_val,comp_run,fanout_run,selectByBool_run,identity_run,constant_run]

/-- A client on the certified domain becomes a total optional
program on the original encoded input. If no word can pass, a
constant program handles the empty domain without a seed. -/
theorem exists_guardedCertifiedProgram
    (guard : Program Input Bool input boolBitEncoding)
    (sound : ∀ x, guard.run x = true → valid x) (result : Input → Output → Prop)
    (client : ∀ _ : {x : Input // valid x},
      ∃ work : Program {x : Input // valid x} Output (input.restrict valid) output,
        ∀ x, result x.val (work.run x)) :
    ∃ work : Program Input (Option Output) input (optionBitEncoding output),
      (∀ x, guard.run x = false → work.run x = none) ∧
      (∀ x, guard.run x = true → ∃ y, work.run x = some y ∧ result x y) := by
  by_cases live : ∃ x, guard.run x = true
  · obtain ⟨first,passes⟩ := live
    let seed : {x : Input // valid x} := ⟨first,sound first passes⟩
    obtain ⟨work,read⟩ := client seed
    let prepare := guardedCertifiedInput guard sound seed
    let present := (optionSome output).comp (work.comp prepare)
    let empty := constant input (optionBitEncoding output) none
    let total := (selectByBool (optionBitEncoding output)).comp (guard.fanout (present.fanout empty))
    refine ⟨total,?_,?_⟩
    · intro x failed
      simp only [total,comp_run,fanout_run,selectByBool_run,failed,Bool.false_eq_true,ite_false,
        empty,constant_run]
    · intro x passed
      have same : (prepare.run x).val = x := by simp only [prepare,guardedCertifiedInput_run_val,passed,ite_true]
      let answer := work.run (prepare.run x)
      have correct := Eq.mp (congrArg (fun input => result input answer) same) (read (prepare.run x))
      refine ⟨answer,?_,correct⟩
      simp only [total,comp_run,fanout_run,selectByBool_run,passed,ite_true,present,optionSome_run,answer]
  · exact ⟨constant input (optionBitEncoding output) none,fun _ _ => rfl,
      fun x pass => (live ⟨x,pass⟩).elim⟩

end SymPlGH.Complexity.Structured.Program
