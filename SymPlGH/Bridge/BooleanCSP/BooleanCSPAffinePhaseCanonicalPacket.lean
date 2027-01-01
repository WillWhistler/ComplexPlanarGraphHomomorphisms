module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPAffinePhaseRawValue
public import SymPlGH.Core.Boolean.BooleanAssignmentPivotCoordinates
public import Mathlib.Algebra.Module.Pi

/-!
# Canonical semantic table for a Boolean CSP affine phase

The global quadratic phase has a canonical coordinate basis indexed by
the declared source variables. Its polar entries and unary phase tags
therefore determine a physical matrix/phase packet. This file proves
the packet's exact semantic representation; printing it with a
source-paid machine is a separate step.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Core
open SymPlGH.Complexity.Structured
open LinearMap (BilinForm)
open scoped Classical BigOperators

/-- Coordinate vectors of the declared Boolean variables. -/
def affineCanonicalBasis (n : ℕ) (i : Fin n) : Fin n → ZMod 2 :=
  Pi.single i 1

local instance (priority := high) (ι : Type*) :
    AddCommMonoid (ι → ZMod 2) :=
  (Pi.addCommGroup : AddCommGroup (ι → ZMod 2)).toAddCommMonoid

local instance (priority := high) (ι : Type*) :
    Module (ZMod 2) (ι → ZMod 2) :=
  Pi.Function.module ι (ZMod 2) (ZMod 2)

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)

/-- The semantic full-phase packet determined by a fixed language's
local quadratic tables and one checked numeric instance. -/
noncomputable def FixedLanguageAffinePhaseTables.canonicalPacket
    {ι : P.K} (tables : FixedLanguageAffinePhaseTables P language ι)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily) :
    P.K × BooleanFullPhaseBranchInput :=
  let C := ∑ c : Fin code.constraints.length,
    BooleanModFourQuadratic.pullbackPolar
      (tables.polar (code.labelAt hwell c))
      ((code.denoteWeighted language hwell).localBitLinearMap c)
  let Q := tables.globalPhase P language code hwell
  (∏ c : Fin code.constraints.length,
    tables.scalar (code.labelAt hwell c),
   (booleanMatrixOfFn
      (fun i j => boolOfF2 (C (affineCanonicalBasis code.variableCount i)
        (affineCanonicalBasis code.variableCount j))),
    List.ofFn
      (fun i => phaseFin4 (Q (affineCanonicalBasis code.variableCount i)))))

end SymPlGH.Bridge
