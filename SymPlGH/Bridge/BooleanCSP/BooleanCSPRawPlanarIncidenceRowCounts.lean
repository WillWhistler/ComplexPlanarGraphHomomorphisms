module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceSource

/-!
# Physical source row counts for fully encoded Boolean CSP incidence

The geometry-only code stores one left row per declared CSP variable
and one right row per source constraint occurrence. These equalities
make the original row positions retained by the component printer
valid indices into the CSP source tables.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- A raw planar incidence source has one left row per variable and one right row per constraint. -/
theorem FixedLanguageRawPlanarIncidenceSource.rowCounts
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P language) :
    input.val.2.left.length = input.val.1.variableCount ∧
      input.val.2.right.length = input.val.1.constraints.length := by
  rw [input.code_eq_embedding P language]
  simp [BooleanCSPIncidenceCodeOrder.rawCode,
    RawInstance.denoteWeighted]

end SymPlGH.Bridge
