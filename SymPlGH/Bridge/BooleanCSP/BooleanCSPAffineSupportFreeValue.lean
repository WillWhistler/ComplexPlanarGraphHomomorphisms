module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPAffineSupportRawValue
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPAffineSupportEliminationProgram
public import SymPlGH.Algorithm.Pfaffian.BooleanParityRowSystemFinTwoFreeSum
public import Mathlib.Algebra.Module.Pi

/-!
# Affine-support CSP value in free Boolean coordinates

Successful source-paid elimination gives a triangular basis for the
printed support equations. The exact CSP value can then be summed
over its free columns without double-counting. The global phase is
still semantic at this stage; a source-paid Gaussian packet is a
separate construction.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Core
open scoped Classical BigOperators

local instance (priority := high) affineSupportFreeAdd (ι : Type*) :
    AddCommMonoid (ι → ZMod 2) :=
  (Pi.addCommGroup : AddCommGroup (ι → ZMod 2)).toAddCommMonoid
local instance (priority := high) affineSupportFreeModule (ι : Type*) :
    Module (ZMod 2) (ι → ZMod 2) :=
  Pi.Function.module ι (ZMod 2) (ZMod 2)

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)

private theorem finTwoEquiv_symm_isOne (bit : Bool) :
    decide (finTwoEquiv.symm bit = (1 : Fin 2)) = bit := by
  cases bit <;> decide

/-- The supported CSP assignment selected by an exact-length free
Boolean parameter vector. Its elimination certificate is erased from
the source word. -/
noncomputable def FixedLanguageAffineSupportPhaseTables.freeAssignment
    {ι : P.K}
    (tables : FixedLanguageAffineSupportPhaseTables P language ι)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (basis : BoolParityBasis)
    (hresult : (fixedAffineSupportEliminationProgram
      P language tables).run code = some basis)
    (free : Fin (boolBasisFreeCount basis) → Bool) :
    Fin code.variableCount → Fin 2 := by
  let rows := (fixedAffineSupportAllRowsProgram
    P language tables).run code
  have hwidth : ∀ row ∈ rows,
      row.1.length = code.variableCount :=
    fixedAffineSupportAllRowsProgram_width
      P language tables code
  have hbasis : boolBasisAddRows
      (List.replicate code.variableCount none) rows = some basis := by
    rw [← fixedAffineSupportEliminationProgram_checked
      P language tables code hwell]
    exact hresult
  exact fun vertex => finTwoEquiv.symm
    ((boolBasisAddRowsFreeAssignmentEquiv
      code.variableCount rows hwidth basis hbasis free).val vertex)

/-- The selected CSP assignment has exactly the Boolean word printed
by back substitution, including every isolated variable. -/
theorem FixedLanguageAffineSupportPhaseTables.freeAssignment_bits
    {ι : P.K}
    (tables : FixedLanguageAffineSupportPhaseTables P language ι)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (basis : BoolParityBasis)
    (hresult : (fixedAffineSupportEliminationProgram
      P language tables).run code = some basis)
    (free : Fin (boolBasisFreeCount basis) → Bool) :
    List.ofFn (fun vertex : Fin code.variableCount =>
      decide (tables.freeAssignment P language code hwell
        basis hresult free vertex = 1)) =
      boolBasisBackSubstituteFree basis (List.ofFn free) := by
  have hpoint (vertex : Fin code.variableCount) :
      tables.freeAssignment P language code hwell
        basis hresult free vertex =
      finTwoEquiv.symm
        ((boolBasisAddRowsFreeAssignmentEquiv
          code.variableCount
          ((fixedAffineSupportAllRowsProgram P language tables).run code)
          (fixedAffineSupportAllRowsProgram_width
            P language tables code)
          basis
          (by
            rw [← fixedAffineSupportEliminationProgram_checked
              P language tables code hwell]
            exact hresult) free).val vertex) := rfl
  simp_rw [hpoint]
  simp_rw [finTwoEquiv_symm_isOne]
  exact boolBasisAddRows_freeAssignmentEquiv_apply_list
    code.variableCount
    ((fixedAffineSupportAllRowsProgram P language tables).run code)
    (fixedAffineSupportAllRowsProgram_width P language tables code)
    basis (by
      rw [← fixedAffineSupportEliminationProgram_checked
        P language tables code hwell]
      exact hresult) free

/-- Exact checked-source value after successful affine-support
elimination, indexed by the physically printed free-column basis. -/
theorem FixedLanguageAffineSupportPhaseTables.raw_partitionFunction_free
    {ι : P.K}
    (tables : FixedLanguageAffineSupportPhaseTables P language ι)
    (hι : ι ^ 2 = -1)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (basis : BoolParityBasis)
    (hresult : (fixedAffineSupportEliminationProgram
      P language tables).run code = some basis) :
    (code.denoteWeighted language hwell).partitionFunction =
      (∏ c : Fin code.constraints.length,
        tables.scalar (code.labelAt hwell c)) *
        ∑ free : Fin (boolBasisFreeCount basis) → Bool,
          fourthPhase ι
            (tables.globalPhase P language code hwell
              (fun vertex =>
                if tables.freeAssignment P language code hwell
                    basis hresult free vertex = 1
                then 1 else 0)) := by
  let rows := (fixedAffineSupportAllRowsProgram
    P language tables).run code
  have hwidth : ∀ row ∈ rows,
      row.1.length = code.variableCount :=
    fixedAffineSupportAllRowsProgram_width
      P language tables code
  have hbasis : boolBasisAddRows
      (List.replicate code.variableCount none) rows = some basis := by
    rw [← fixedAffineSupportEliminationProgram_checked
      P language tables code hwell]
    exact hresult
  rw [tables.raw_partitionFunction P language hι code hwell]
  congr 1
  change (∑ assignment : Fin code.variableCount → Fin 2,
    if ∀ row ∈ rows,
        BoolParityRow.Satisfied row
          (List.ofFn fun vertex => decide (assignment vertex = 1))
    then fourthPhase ι
      (tables.globalPhase P language code hwell
        (fun vertex => if assignment vertex = 1 then 1 else 0))
    else 0) = _
  simp only [FixedLanguageAffineSupportPhaseTables.freeAssignment]
  exact boolBasisAddRows_sum_finTwo_over_free
    code.variableCount rows hwidth basis hbasis
    (fun assignment =>
      fourthPhase ι
        (tables.globalPhase P language code hwell
          (fun vertex => if assignment vertex = 1 then 1 else 0)))

end SymPlGH.Bridge
