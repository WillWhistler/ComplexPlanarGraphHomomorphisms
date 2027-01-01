module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPAffinePhaseRawValue
public import SymPlGH.Algorithm.Pfaffian.BooleanParityBasisFreeBackSubstituteMachine
public import Mathlib.Algebra.Module.Pi

/-!
# Fixed local affine supports with quadratic phases

For one fixed Boolean language, each signature has an explicit finite
Boolean parity system defining its support and a quadratic mod-four
phase on the entire local Boolean cube. The equation lists are fixed
palette data; only source labels, scopes and declared variable counts
vary in the physically encoded CSP instance.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Core
open SymPlGH.Algorithm.Pfaffian
open LinearMap (BilinForm)
open scoped Classical

local instance (priority := high) (n : ℕ) :
    AddCommMonoid (Fin n → ZMod 2) :=
  (Pi.addCommGroup : AddCommGroup (Fin n → ZMod 2)).toAddCommMonoid

local instance (priority := high) (n : ℕ) :
    Module (ZMod 2) (Fin n → ZMod 2) :=
  Pi.Function.module (Fin n) (ZMod 2) (ZMod 2)

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)

/-- A fixed finite system of local affine support equations and one
quadratic phase for each signature of a Boolean weighted language. -/
structure FixedLanguageAffineSupportPhaseTables (ι : P.K) where
  supportRows : (label : Fin language.signatureCount) →
    List BoolParityRow
  supportWidth : ∀ label, ∀ row ∈ supportRows label,
    row.1.length = language.arity label
  scalar : Fin language.signatureCount → P.K
  polar : (label : Fin language.signatureCount) →
    BilinForm (ZMod 2) (Fin (language.arity label) → ZMod 2)
  phase : (label : Fin language.signatureCount) →
    BooleanModFourQuadratic (polar label)
  exact : ∀ label assignment,
    language.signature label assignment =
      if ∀ row ∈ supportRows label,
          BoolParityRow.Satisfied row
            (List.ofFn fun port => decide (assignment port = 1))
      then scalar label * fourthPhase ι
        (phase label
          (fun port => if assignment port = 1 then 1 else 0))
      else 0

/-- The physical constant table of support equations, in palette-label
order. Its encoded bytes belong to the fixed problem description. -/
noncomputable def FixedLanguageAffineSupportPhaseTables.supportRowTable
    {ι : P.K}
    (tables : FixedLanguageAffineSupportPhaseTables P language ι) :
    List (List BoolParityRow) :=
  List.ofFn tables.supportRows

end SymPlGH.Bridge
