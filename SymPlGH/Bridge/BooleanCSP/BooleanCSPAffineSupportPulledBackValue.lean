module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPAffineSupportFieldCoordinates
public import SymPlGH.Core.Boolean.BooleanModFourQuadraticAffinePullback
public import Mathlib.Algebra.Module.Pi

/-!
# Quadratic value on the free support coordinates

After source-paid affine-support elimination, the checked CSP value
is a constant scalar and fourth-root phase times a quadratic sum on
the free field-two coordinates. The support basis and phase packet
are still semantic objects here; the source-paid packet printer is a
separate theorem.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Problem.Matching
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Core
open FiniteNetworkCyclicSmith
open scoped Classical BigOperators

local instance (priority := high) affineSupportPullbackAdd (ι : Type*) :
    AddCommMonoid (ι → ZMod 2) :=
  (Pi.addCommGroup : AddCommGroup (ι → ZMod 2)).toAddCommMonoid
local instance (priority := high) affineSupportPullbackModule (ι : Type*) :
    Module (ZMod 2) (ι → ZMod 2) :=
  Pi.Function.module ι (ZMod 2) (ZMod 2)

/-- The exact two-element field encoding used by the free-coordinate
sum. -/
def boolZModTwoEquiv : Bool ≃ ZMod 2 where
  toFun := boolParityValue
  invFun := boolOfZModTwo
  left_inv := boolOfZModTwo_boolParityValue
  right_inv := boolParityValue_boolOfZModTwo

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)

/-- The finite Boolean free-coordinate sum is exactly the affine
field-two pullback sum. -/
theorem FixedLanguageAffineSupportPhaseTables.freePhaseSum_field
    {ι : P.K}
    (tables : FixedLanguageAffineSupportPhaseTables P language ι)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (basis : BoolParityBasis)
    (hresult : (fixedAffineSupportEliminationProgram
      P language tables).run code = some basis) :
    (∑ free : Fin (boolBasisFreeCount basis) → Bool,
      fourthPhase ι
        (tables.globalPhase P language code hwell
          (fun vertex =>
            if tables.freeAssignment P language code hwell
                basis hresult free vertex = 1
            then 1 else 0))) =
    ∑ free : Fin (boolBasisFreeCount basis) → ZMod 2,
      fourthPhase ι
        (tables.globalPhase P language code hwell
          (tables.freeOffset P language code hwell basis hresult +
            tables.freeLinearMap P language code hwell basis hresult
              free)) := by
  classical
  let e :
      (Fin (boolBasisFreeCount basis) → Bool) ≃
        (Fin (boolBasisFreeCount basis) → ZMod 2) :=
    Equiv.piCongrRight fun _ => boolZModTwoEquiv
  apply Fintype.sum_equiv e
  intro bits
  have hbits :
      (fun coordinate => boolOfZModTwo (e bits coordinate)) =
        bits := by
    funext coordinate
    exact boolOfZModTwo_boolParityValue (bits coordinate)
  have hcoord := tables.freeAssignment_affine P language code hwell
    basis hresult (e bits)
  rw [hbits] at hcoord
  exact congrArg
    (fun assignment =>
      fourthPhase ι
        (tables.globalPhase P language code hwell assignment))
    hcoord

end SymPlGH.Bridge
