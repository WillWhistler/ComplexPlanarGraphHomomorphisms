module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackFinalize

/-!
# Source-paid pop and return for hit and terminal branches

A cached hit and a terminal miss both finish their current call
without visiting children. They pop the top frame and append the
returned type row to the caller's frame. The same physical operation
is also the final part of nonterminal finalization.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Complexity.Structured

abbrev Row_caiChenPhysicalTypeStackPopReturn (d : ℕ) :=
  listBitEncoding (finBitEncoding d)
abbrev CaiChenPhysicalTypeStackPopReturn.Stack (d : ℕ) :=
  physicalTypeStackEncoding d
open CaiChenPhysicalTypeStackPopReturn
abbrev CaiChenPhysicalTypeStackPopReturn.Frame (d : ℕ) :=
  physicalTypeStackFrameEncoding d
abbrev Input_caiChenPhysicalTypeStackPopReturn (d : ℕ) :=
  prodBitEncoding (Stack d) (Row_caiChenPhysicalTypeStackPopReturn d)

/-- Pop one current call and return its type row to the next parent.
The root call leaves the stack empty. -/
noncomputable def physicalTypeStackPopReturnProgram
    (d : ℕ) :
    Program
      (List (PhysicalTypeStackFrame d) ×
        List (Fin d))
      (List (PhysicalTypeStackFrame d))
      (Input_caiChenPhysicalTypeStackPopReturn d) (Stack d) := by
  let In := Input_caiChenPhysicalTypeStackPopReturn d
  let S := Stack d
  let R := Row_caiChenPhysicalTypeStackPopReturn d
  let stack : Program _ _ In S :=
    projectFirst S R
  let row : Program _ _ In R :=
    projectSecond S R
  let rest : Program _ _ In S :=
    (dropFirstFramedList (Frame d)).comp
      stack
  exact (physicalTypeStackReturnProgram d).comp
    (rest.fanout row)

/-- The pop-return program pops the top frame and returns the row to its parent. -/
@[simp] theorem physicalTypeStackPopReturnProgram_run
    (d : ℕ)
    (stack : List (PhysicalTypeStackFrame d))
    (row : List (Fin d)) :
    (physicalTypeStackPopReturnProgram d).run
      (stack, row) =
      (physicalTypeStackReturnProgram d).run
        (stack.drop 1, row) := by
  simp [physicalTypeStackPopReturnProgram]

/-- Popping a current call and returning a duplicate-free row keeps
the stack bound when the next parent has room for one more child row. -/
theorem physicalTypeStackPopReturnProgram_preserves_bounded
    (d n : ℕ)
    (stack : List (PhysicalTypeStackFrame d))
    (row : List (Fin d))
    (hstack : IsBoundedPhysicalTypeStack
      d n stack)
    (hrow : row.Nodup)
    (hroom : ∀ parent tail,
      stack.drop 1 = parent :: tail →
        parent.2.2.2.length < d) :
    IsBoundedPhysicalTypeStack d n
      ((physicalTypeStackPopReturnProgram
        d).run (stack, row)) := by
  have hrest : IsBoundedPhysicalTypeStack
      d n (stack.drop 1) := by
    cases stack with
    | nil =>
        simp [IsBoundedPhysicalTypeStack]
    | cons frame rest =>
        change IsBoundedPhysicalTypeStack
          d n rest
        constructor
        · have hdepth := hstack.1
          simp only [List.length_cons] at hdepth
          omega
        · intro parent hparent
          exact hstack.2 parent
            (by simp [hparent])
  rw [physicalTypeStackPopReturnProgram_run]
  exact physicalTypeStackReturnProgram_preserves_bounded
    d n (stack.drop 1) row
      hrest hrow hroom

end SymPlGH.Problem.CaiChen
