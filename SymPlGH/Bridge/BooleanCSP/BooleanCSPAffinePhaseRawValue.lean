module

public import SymPlGH.Problem.BooleanCSPAffinePhaseFactorization
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceAffinePhaseFP
public import Mathlib.Algebra.Module.Pi

/-!
# Global affine phase of a checked numeric Boolean CSP

A fixed table of local scalar and quadratic phases determines a single
quadratic phase on the declared variables of every checked numeric
instance. The statement includes repeated scope variables, nullary
constraints, and variables absent from all scopes.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Core
open LinearMap (BilinForm)
open scoped Classical BigOperators

local instance (priority := high) (ι : Type*) :
    AddCommMonoid (ι → ZMod 2) :=
  (Pi.addCommGroup : AddCommGroup (ι → ZMod 2)).toAddCommMonoid

local instance (priority := high) (ι : Type*) :
    Module (ZMod 2) (ι → ZMod 2) :=
  Pi.Function.module ι (ZMod 2) (ZMod 2)

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)

/-- A fixed list of quadratic descriptions for every language label. -/
structure FixedLanguageAffinePhaseTables (ι : P.K) where
  scalar : Fin language.signatureCount → P.K
  polar : (label : Fin language.signatureCount) →
    BilinForm (ZMod 2) (Fin (language.arity label) → ZMod 2)
  phase : (label : Fin language.signatureCount) →
    BooleanModFourQuadratic (polar label)
  exact : ∀ label assignment,
    language.signature label assignment =
      scalar label * fourthPhase ι
        (phase label
          (fun port => if assignment port = 1 then 1 else 0))

/-- The local data pulled back to each physical constraint occurrence. -/
noncomputable def FixedLanguageAffinePhaseTables.globalPhase
    {ι : P.K} (tables : FixedLanguageAffinePhaseTables P language ι)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily) :
    BooleanModFourQuadratic
      (∑ c : Fin code.constraints.length,
        BooleanModFourQuadratic.pullbackPolar
          (tables.polar (code.labelAt hwell c))
          ((code.denoteWeighted language hwell).localBitLinearMap c)) :=
  (code.denoteWeighted language hwell).globalAffinePhase
    (fun c => tables.polar (code.labelAt hwell c))
    (fun c => tables.phase (code.labelAt hwell c))

/-- Exact source value in terms of the global phase on declared variables. -/
theorem FixedLanguageAffinePhaseTables.raw_partitionFunction
    {ι : P.K} (tables : FixedLanguageAffinePhaseTables P language ι)
    (hι : ι ^ 2 = -1)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily) :
    (code.denoteWeighted language hwell).partitionFunction =
      (∏ c : Fin code.constraints.length,
        tables.scalar (code.labelAt hwell c)) *
        ∑ assignment : Fin code.variableCount → Fin 2,
          fourthPhase ι
            (tables.globalPhase P language code hwell
              (fun v => if assignment v = 1 then 1 else 0)) := by
  apply (code.denoteWeighted language hwell).partitionFunction_affinePhase
    ι hι
    (fun c => tables.scalar (code.labelAt hwell c))
    (fun c => tables.polar (code.labelAt hwell c))
    (fun c => tables.phase (code.labelAt hwell c))
  intro c assignment
  exact tables.exact (code.labelAt hwell c)
    ((code.denoteWeighted language hwell).localAssignment assignment c)

end SymPlGH.Bridge
