module

public import SymPlGH.Complexity.Structured.FramedListAllBool

/-!
# Standard-TM2 disjunction over a framed Boolean list

The accumulator is one bit at every prefix, so the threaded
list host gives a constant-size state bound. The physical list frame
pays for the number of scanned entries.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Complexity.TM2ThreadedListFold

abbrev FramedListAnyBool.B := boolBitEncoding
open FramedListAnyBool
abbrev FramedListAnyBool.BL := listBitEncoding B

/-- The polynomial-time program sending `(first, second)` to `(first || second)`. -/
noncomputable def orBoolProgram :
    Program (Bool × Bool) Bool (prodBitEncoding B B) B :=
  ofFiniteDomain (prodBitEncoding B B) B
    (fun pair => pair.1 || pair.2)

/-- The program computes the disjunction of two Booleans. -/
@[simp] theorem orBoolProgram_run (first second : Bool) :
    orBoolProgram.run (first, second) = (first || second) := rfl

theorem orBool_prefixBound :
    IntermediateStateSizeBound B B orBoolProgram.run
      (SymPlGH.Complexity.monomialMajorant 1 1) := by
  intro initial entries consumed remaining _
  simp only [boolBitEncoding_size,
    SymPlGH.Complexity.monomialMajorant_eval,
    pow_one]
  omega

/-- Physical disjunction over a complete framed Boolean list. -/
noncomputable def anyBoolFramedListProgram :
    Program (List Bool) Bool BL B := by
  let initial : Program (List Bool) Bool BL B :=
    constant BL B false
  let entries : Program (List Bool) (List Bool) BL BL :=
    Program.identity BL
  exact (threadedListFold B B orBoolProgram 1 1
    orBool_prefixBound).comp (initial.fanout entries)

/-- The program computes the disjunction of a Boolean list as a left fold starting from `false`. -/
@[simp] theorem anyBoolFramedListProgram_run
    (values : List Bool) :
    anyBoolFramedListProgram.run values =
      values.foldl (fun accumulator value =>
        accumulator || value) false := rfl

/-- The disjunction program returns true exactly when some entry of the list is true. -/
theorem anyBoolFramedListProgram_eq_true_iff
    (values : List Bool) :
    anyBoolFramedListProgram.run values = true ↔
      ∃ value ∈ values, value = true := by
  rw [anyBoolFramedListProgram_run]
  have htrue (xs : List Bool) :
      xs.foldl (fun accumulator value => accumulator || value)
        true = true := by
    induction xs with
    | nil => rfl
    | cons value xs ih => simpa using ih
  induction values with
  | nil => simp
  | cons value values ih =>
      cases value
      · simpa [List.foldl_cons] using ih
      · simp [List.foldl_cons, htrue]

end SymPlGH.Complexity.Structured
