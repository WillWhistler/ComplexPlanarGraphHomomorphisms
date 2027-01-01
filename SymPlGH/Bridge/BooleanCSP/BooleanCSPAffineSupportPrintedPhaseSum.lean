module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPAffineSupportPrintedAffineMap
public import Mathlib.Algebra.Module.Pi

/-!
# Reindexing the printed support-coset phase sum

The physical generator count equals the free-column count of the
checked triangular basis. This equivalence reindexes the complete
phase sum without enumerating assignments in the source program.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Core
open FiniteNetworkCyclicSmith
open scoped Classical BigOperators

local instance (priority := high) affinePrintedPhaseAdd (ι : Type*) :
    AddCommMonoid (ι → ZMod 2) :=
  (Pi.addCommGroup : AddCommGroup (ι → ZMod 2)).toAddCommMonoid
local instance (priority := high) affinePrintedPhaseModule (ι : Type*) :
    Module (ZMod 2) (ι → ZMod 2) :=
  Pi.Function.module ι (ZMod 2) (ZMod 2)

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)
    {ι : P.K}
    (tables : FixedLanguageAffineSupportPhaseTables P language ι)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (basis : BoolParityBasis)
    (hresult : (fixedAffineSupportEliminationProgram
      P language tables).run code = some basis)

/-- The phase sum over physically printed generators is the same
sum over semantic free coordinates. -/
theorem FixedLanguageAffineSupportPhaseTables.printedPhaseSum_eq :
    (∑ free : Fin (booleanCosetOfBasis basis).2.length → ZMod 2,
      fourthPhase ι
        (tables.globalPhase P language code hwell
          (booleanWordVector code.variableCount
              (booleanCosetOfBasis basis).1 +
            booleanWordGeneratorLinearMap code.variableCount
              (booleanCosetOfBasis basis).2 free))) =
    ∑ free : Fin (boolBasisFreeCount basis) → ZMod 2,
      fourthPhase ι
        (tables.globalPhase P language code hwell
          (tables.freeOffset P language code hwell basis hresult +
            tables.freeLinearMap P language code hwell basis hresult
              free)) := by
  let e : Fin (booleanCosetOfBasis basis).2.length ≃
      Fin (boolBasisFreeCount basis) :=
    finCongr (booleanCosetOfBasis_generators_length basis)
  let assignments :
      (Fin (booleanCosetOfBasis basis).2.length → ZMod 2) ≃
      (Fin (boolBasisFreeCount basis) → ZMod 2) :=
    Equiv.arrowCongr e (Equiv.refl (ZMod 2))
  apply Fintype.sum_equiv assignments
  intro free
  have hassign : assignments free =
      fun coordinate => free (e.symm coordinate) := by
    funext coordinate
    simp [assignments, Equiv.arrowCongr, Function.comp_def]
  rw [tables.printedOffset_eq P language code hwell basis hresult,
    tables.printedLinearMap_eq P language code hwell basis hresult
      free, hassign]

end SymPlGH.Bridge
