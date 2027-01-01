module

public import SymPlGH.Complexity.Structured.ThreadedListFold
public import SymPlGH.Complexity.Structured.Finite
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Standard-TM2 conjunction over a framed Boolean list

The accumulator is one bit at every prefix, so the generic threaded
list host has an unconditional constant-size state bound.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Complexity.TM2ThreadedListFold

abbrev FramedListAllBool.B := boolBitEncoding
open FramedListAllBool
abbrev FramedListAllBool.BL := listBitEncoding B

/-- The polynomial-time program sending `(first, second)` to `(first && second)`. -/
noncomputable def andBoolProgram :
    Program (Bool × Bool) Bool (prodBitEncoding B B) B :=
  ofFiniteDomain (prodBitEncoding B B) B
    (fun pair => pair.1 && pair.2)

/-- The program computes the conjunction of two Booleans. -/
@[simp] theorem andBoolProgram_run (first second : Bool) :
    andBoolProgram.run (first, second) = (first && second) := rfl

theorem andBool_prefixBound :
    IntermediateStateSizeBound B B andBoolProgram.run
      (SymPlGH.Complexity.monomialMajorant 1 1) := by
  intro initial entries consumed remaining _
  simp only [boolBitEncoding_size,
    SymPlGH.Complexity.monomialMajorant_eval,
    pow_one]
  omega

/-- Physical conjunction over a complete framed Boolean list. -/
noncomputable def allBoolFramedListProgram :
    Program (List Bool) Bool BL B := by
  let initial : Program (List Bool) Bool BL B :=
    constant BL B true
  let entries : Program (List Bool) (List Bool) BL BL :=
    Program.identity BL
  exact (threadedListFold B B andBoolProgram 1 1
    andBool_prefixBound).comp (initial.fanout entries)

/-- The program computes the conjunction of a Boolean list as a left fold starting from `true`. -/
@[simp] theorem allBoolFramedListProgram_run
    (values : List Bool) :
    allBoolFramedListProgram.run values =
      values.foldl (fun accumulator value =>
        accumulator && value) true := rfl

/-- The conjunction program returns true exactly when every entry of the list is true. -/
theorem allBoolFramedListProgram_eq_true_iff
    (values : List Bool) :
    allBoolFramedListProgram.run values = true ↔
      ∀ value ∈ values, value = true := by
  rw [allBoolFramedListProgram_run]
  have hfalse (xs : List Bool) :
      xs.foldl (fun accumulator value => accumulator && value)
        false = false := by
    induction xs with
    | nil => rfl
    | cons value xs ih => simpa using ih
  induction values with
  | nil => simp
  | cons value values ih =>
      simp only [List.foldl_cons, Bool.true_and,
        List.forall_mem_cons]
      cases value <;> simp [ih, hfalse]

end SymPlGH.Complexity.Structured
