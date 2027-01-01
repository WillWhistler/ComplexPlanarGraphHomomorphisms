module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceFiniteFrameFP
public import SymPlGH.Bridge.Boolean.BooleanFullPhaseFixedFieldEvaluator
public import SymPlGH.Bridge.Challenge.ChallengeValueMachine
public import Mathlib.Algebra.Module.Pi

/-!
# Represented full-support affine phases on encoded planar CSPs

Cai–Fu's affine class includes signatures with affine support and
mod-four quadratic phase. This module treats the full-support slice:
each local signature is a scalar times a represented mod-four quadratic
phase on Boolean inputs. A fixed-language compiler must print one
global quadratic table and scalar from the numeric CSP word. Under an
explicit exact representation certificate, the Gaussian
eliminator supplies the standard-TM2 evaluator on the complete encoded
planar-incidence source.

The source-to-table compiler and its representation certificate remain
explicit resources; local affine membership alone is not substituted
for either one.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Core
open SymPlGH.Complexity.Structured
open LinearMap (BilinForm)

local instance (priority := high) (n : ℕ) :
    AddCommMonoid (Fin n → ZMod 2) :=
  (Pi.addCommGroup : AddCommGroup (Fin n → ZMod 2)).toAddCommMonoid

local instance (priority := high) (n : ℕ) :
    Module (ZMod 2) (Fin n → ZMod 2) :=
  Pi.Function.module (Fin n) (ZMod 2) (ZMod 2)

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)

/-- The full-support part of the affine phase form: the scalar is
arbitrary, and the polar of each phase is even. A zero scalar permits
the zero signature. The distinguished fourth root belongs to the fixed
number-field presentation. -/
def FixedLanguageFullSupportAffinePhase (ι : P.K) : Prop :=
  ∀ label : Fin language.signatureCount,
    ∃ (scalar : P.K)
      (C : BilinForm (ZMod 2)
        (Fin (language.arity label) → ZMod 2))
      (Q : BooleanModFourQuadratic C),
      ∀ assignment : Fin (language.arity label) → Fin 2,
        language.signature label assignment =
          scalar * fourthPhase ι
            (Q (fun port => if assignment port = 1 then 1 else 0))

/-- A fixed language's source-paid compiler of its global full-phase
table. The representation theorem records exactly what is needed to
justify the backend Gaussian sum. The local affine membership and the
global assembly remain separate visible obligations. -/
structure FixedLanguageAffinePhaseCompiler (ι : P.K) where
  root : ι ^ 2 = -1
  member : FixedLanguageFullSupportAffinePhase P language ι
  packetProgram : Program RawInstance
    (P.K × BooleanFullPhaseBranchInput)
    RawInstance.complexityBitEncoding
    (prodBitEncoding P.bitEncoding booleanFullPhaseBranchInputEncoding)
  represented : ∀ (code : RawInstance)
      (hwell : code.WellFormed language.toIndexedArityFamily),
    ∃ (C : BilinForm (ZMod 2)
        (Fin code.variableCount → ZMod 2))
      (Q : BooleanModFourQuadratic C)
      (basis : Fin code.variableCount →
        (Fin code.variableCount → ZMod 2))
      (matrix : Fin code.variableCount → Fin code.variableCount → Bool)
      (phases : Fin code.variableCount → Fin 4),
      (packetProgram.run code).2 =
        (booleanMatrixOfFn matrix, List.ofFn phases) ∧
      (∀ i j, boolToF2 (matrix i j) = C (basis i) (basis j)) ∧
      (∀ i, ((phases i).val : ZMod 4) = Q (basis i)) ∧
      (code.denoteWeighted language hwell).partitionFunction =
        (packetProgram.run code).1 *
          BooleanModFourQuadratic.coordinateValue Q ι basis

end SymPlGH.Bridge
