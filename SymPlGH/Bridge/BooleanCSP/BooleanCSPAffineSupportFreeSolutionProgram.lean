module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPAffineSupportEliminationProgram
public import SymPlGH.Algorithm.Pfaffian.BooleanParityBasisFreeBackSubstituteMachine
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Costed affine-support solutions from free-column parameters

A supplied framed Boolean parameter row selects one assignment from
the source-paid triangular support system. The program is total on
all input words. Its semantic theorem uses the exact free-column
length for the basis returned by elimination. Enumerating every free
parameter row is not part of this machine.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.Structured

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)
    {ι : P.K}
    (tables : FixedLanguageAffineSupportPhaseTables P language ι)

abbrev B_booleanCSPAffineSupportFreeSolutionProgram := boolBitEncoding
abbrev LB_booleanCSPAffineSupportFreeSolutionProgram := listBitEncoding B_booleanCSPAffineSupportFreeSolutionProgram
abbrev R_booleanCSPAffineSupportFreeSolutionProgram := prodBitEncoding LB_booleanCSPAffineSupportFreeSolutionProgram B_booleanCSPAffineSupportFreeSolutionProgram
abbrev O_booleanCSPAffineSupportFreeSolutionProgram := optionBitEncoding R_booleanCSPAffineSupportFreeSolutionProgram
abbrev BS_booleanCSPAffineSupportFreeSolutionProgram := listBitEncoding O_booleanCSPAffineSupportFreeSolutionProgram
private abbrev OB := optionBitEncoding BS_booleanCSPAffineSupportFreeSolutionProgram
abbrev OV_booleanCSPAffineSupportFreeSolutionProgram := optionBitEncoding LB_booleanCSPAffineSupportFreeSolutionProgram
abbrev C_booleanCSPAffineSupportFreeSolutionProgram := RawInstance.complexityBitEncoding
abbrev I_booleanCSPAffineSupportFreeSolutionProgram := prodBitEncoding C_booleanCSPAffineSupportFreeSolutionProgram LB_booleanCSPAffineSupportFreeSolutionProgram

/-- Print the solution selected by a framed free-column row, or return
`none` when the fixed support equations are inconsistent. -/
noncomputable def fixedAffineSupportFreeSolutionProgram :
    Program (RawInstance × List Bool) (Option (List Bool)) I_booleanCSPAffineSupportFreeSolutionProgram OV_booleanCSPAffineSupportFreeSolutionProgram := by
  let code := projectFirst C_booleanCSPAffineSupportFreeSolutionProgram LB_booleanCSPAffineSupportFreeSolutionProgram
  let free := projectSecond C_booleanCSPAffineSupportFreeSolutionProgram LB_booleanCSPAffineSupportFreeSolutionProgram
  let eliminated :=
    (fixedAffineSupportEliminationProgram P language tables).comp code
  let present := (optionIsSomeProgram BS_booleanCSPAffineSupportFreeSolutionProgram).comp eliminated
  let basis := (optionGetD BS_booleanCSPAffineSupportFreeSolutionProgram []).comp eliminated
  let assignment := boolBasisBackSubstituteFreeProgram.comp
    (basis.fanout free)
  let selected := (optionSome LB_booleanCSPAffineSupportFreeSolutionProgram).comp assignment
  let absent := constant I_booleanCSPAffineSupportFreeSolutionProgram OV_booleanCSPAffineSupportFreeSolutionProgram none
  exact (selectByBool OV_booleanCSPAffineSupportFreeSolutionProgram).comp
    (present.fanout (selected.fanout absent))

/-- The free solution program back-substitutes the free values into the eliminated basis. -/
@[simp] theorem fixedAffineSupportFreeSolutionProgram_run
    (code : RawInstance) (free : List Bool) :
    (fixedAffineSupportFreeSolutionProgram
      P language tables).run (code, free) =
      ((fixedAffineSupportEliminationProgram
        P language tables).run code).map
          (fun basis =>
            boolBasisBackSubstituteFreeProgram.run (basis, free)) := by
  change (if (fixedAffineSupportEliminationProgram
      P language tables).run code |>.isSome then
        some (boolBasisBackSubstituteFreeProgram.run
          (((fixedAffineSupportEliminationProgram
            P language tables).run code).getD [], free))
      else none) = _
  cases h : (fixedAffineSupportEliminationProgram
      P language tables).run code <;>
    simp

private theorem emptyBasis_satisfied
    (width : ℕ) (values : List Bool)
    (hvalues : values.length = width) :
    boolBasisSatisfied (List.replicate width none) values := by
  induction width generalizing values with
  | zero =>
      cases values with
      | nil => trivial
      | cons value tail => simp at hvalues
  | succ width ih =>
      cases values with
      | nil => simp at hvalues
      | cons value tail =>
          have htail : tail.length = width := by simpa using hvalues
          exact ih tail htail

/-- An inconsistent eliminated system has no assignment satisfying
all local affine support equations. This is a support-feasibility
statement; local scalar weights may still vanish on feasible points. -/
theorem fixedAffineSupportEliminationProgram_none_no_support
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (hresult : (fixedAffineSupportEliminationProgram
      P language tables).run code = none) :
    ¬∃ assignment : Fin code.variableCount → Fin 2,
      ∀ constraint : Fin code.constraints.length,
        ∀ row ∈ tables.supportRows
          (code.labelAt hwell constraint),
          BoolParityRow.Satisfied row
            (List.ofFn fun port => decide
              (assignment
                (code.variableAt hwell constraint port) = 1)) := by
  rintro ⟨assignment, hsupport⟩
  let rows := (fixedAffineSupportAllRowsProgram
    P language tables).run code
  let bits := List.ofFn fun vertex : Fin code.variableCount =>
    decide (assignment vertex = 1)
  have hbitsLength : bits.length = code.variableCount := by
    simp [bits]
  have hrows : ∀ row ∈ rows,
      BoolParityRow.Satisfied row bits :=
    (fixedAffineSupportAllRows_satisfied_iff
      P language tables code hwell assignment).mpr hsupport
  have hbresult : boolBasisAddRows
      (List.replicate code.variableCount none) rows = none := by
    rw [← fixedAffineSupportEliminationProgram_checked
      P language tables code hwell]
    exact hresult
  have hrowWidth : ∀ row ∈ rows,
      row.1.length = code.variableCount := by
    intro row hrow
    exact fixedAffineSupportAllRowsProgram_width
      P language tables code row hrow
  have hshape : boolBasisWellShaped
      (List.replicate code.variableCount none) := by
    induction code.variableCount with
    | zero => trivial
    | succ width ih =>
        change boolBasisWellShaped
          (none :: List.replicate width none)
        exact ih
  have hspec := boolBasisAddRows_spec
    (List.replicate code.variableCount none) rows
    hshape (by simpa using hrowWidth)
  rw [hbresult] at hspec
  exact hspec bits (by simpa using hbitsLength)
    ⟨emptyBasis_satisfied code.variableCount bits hbitsLength,
      hrows⟩

end SymPlGH.Bridge
