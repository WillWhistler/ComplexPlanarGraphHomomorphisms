module

public import SymPlGH.Problem.CSPFreeVariableFactor
public import SymPlGH.Bridge.Group.GroupActualAnnularVariableLabelWiring
public import SymPlGH.Complexity.Structured.VariableLabelActiveReindex
public import SymPlGH.Statement.FieldPowerProgram
public import SymPlGH.Complexity.Structured.UnaryBoundedSubtraction
public import SymPlGH.Complexity.Structured.UnaryConversion
public import Mathlib.Data.List.NodupEquivFin

/-!
# Unused free labels in numeric annular incidence rows

The all-present annular wiring works on labels represented in the
incidence row. Summing assignments to the original bound also sums
independent choices for every omitted label. This file computes the
exact scalar factor and prints it in a supplied exact field
presentation. It makes no claim that an omitted label has an actual
physical gadget or that a complete annular query printer exists.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

abbrev N_groupActualAnnularFreeVariableFactor := natBitEncoding
abbrev L_groupActualAnnularFreeVariableFactor := listBitEncoding N_groupActualAnnularFreeVariableFactor
abbrev U_groupActualAnnularFreeVariableFactor := unaryNatBitEncoding
abbrev I_groupActualAnnularFreeVariableFactor := prodBitEncoding L_groupActualAnnularFreeVariableFactor U_groupActualAnnularFreeVariableFactor

/-- Truncated subtraction of two unary counts is source paid by the
first count's physical markers. -/
noncomputable def freeVariableCountUnaryProgram :
    Program (ℕ × ℕ) ℕ
      (prodBitEncoding U_groupActualAnnularFreeVariableFactor U_groupActualAnnularFreeVariableFactor) U_groupActualAnnularFreeVariableFactor := by
  let Input := prodBitEncoding U_groupActualAnnularFreeVariableFactor U_groupActualAnnularFreeVariableFactor
  let bound : Program (ℕ × ℕ) ℕ Input U_groupActualAnnularFreeVariableFactor :=
    projectFirst U_groupActualAnnularFreeVariableFactor U_groupActualAnnularFreeVariableFactor
  let active : Program (ℕ × ℕ) ℕ Input N_groupActualAnnularFreeVariableFactor :=
    unaryToBinary.comp (projectSecond U_groupActualAnnularFreeVariableFactor U_groupActualAnnularFreeVariableFactor)
  exact boundedUnarySubtract.comp (active.fanout bound)

/-- The free variable count is the bound minus the active count. -/
@[simp] theorem freeVariableCountUnaryProgram_run
    (bound activeCount : ℕ) :
    freeVariableCountUnaryProgram.run
      (bound, activeCount) = bound - activeCount := by
  simp [freeVariableCountUnaryProgram]

/-- The exact scalar `d^(bound-activeCount)` in the supplied field
presentation. The exponent is paid by the unary variable bound; the
base is a fixed element of the presentation. -/
noncomputable def freeVariableScalarProgram
    {d : ℕ} (P : Presentation d) :
    Program (ℕ × ℕ) P.K
      (prodBitEncoding U_groupActualAnnularFreeVariableFactor U_groupActualAnnularFreeVariableFactor) P.bitEncoding := by
  let Input := prodBitEncoding U_groupActualAnnularFreeVariableFactor U_groupActualAnnularFreeVariableFactor
  let base : Program (ℕ × ℕ) P.K Input P.bitEncoding :=
    constant Input P.bitEncoding (d : P.K)
  let markers := unaryMarkers.comp freeVariableCountUnaryProgram
  exact P.fieldPowerMarkersProgram.comp (base.fanout markers)

/-- The free variable scalar is `d` to the number of free variables. -/
@[simp] theorem freeVariableScalarProgram_run
    {d : ℕ} (P : Presentation d)
    (bound activeCount : ℕ) :
    (freeVariableScalarProgram P).run
      (bound, activeCount) =
        (d : P.K) ^ (bound - activeCount) := by
  simp [freeVariableScalarProgram,
    unaryMarkers]

/-- Compute the free-variable factor directly from a source numeric
incidence row and its unary variable bound. -/
noncomputable def numericIncidenceFreeScalarProgram
    {d : ℕ} (P : Presentation d) :
    Program (List ℕ × ℕ) P.K I_groupActualAnnularFreeVariableFactor P.bitEncoding := by
  let bound : Program (List ℕ × ℕ) ℕ I_groupActualAnnularFreeVariableFactor U_groupActualAnnularFreeVariableFactor :=
    projectSecond L_groupActualAnnularFreeVariableFactor U_groupActualAnnularFreeVariableFactor
  let active := variableLabelActiveCountUnaryProgram
  exact (freeVariableScalarProgram P).comp
    (bound.fanout active)

/-- The incidence free scalar is `d` to the number of inactive variables. -/
@[simp] theorem numericIncidenceFreeScalarProgram_run
    {d : ℕ} (P : Presentation d)
    (row : List ℕ) (bound : ℕ) :
    (numericIncidenceFreeScalarProgram P).run
      (row, bound) =
        (d : P.K) ^
          (bound - variableLabelActiveCountUnaryProgram.run
            (row, bound)) := by
  simp [numericIncidenceFreeScalarProgram]

end SymPlGH.Bridge
