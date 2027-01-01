module

public import SymPlGH.Problem.Binary.BinaryUnaryCSPWriter
public import SymPlGH.Problem.CaiChen.CaiChenTypedRuntimePacketConcrete
public import SymPlGH.Problem.PaperBOAlgorithm
public import SymPlGH.Bridge.Challenge.ChallengeValueMachine

/-!
# Finite-frame evaluation of a finite degree-weight palette

The checked mixed-to-CSP query compiler feeds the fixed-language
Cai–Chen evaluator. A supplied finite-frame proof, an inhabited colour
domain, and a polynomial-time degree-label selector give an exact
algorithm for the derived degree-weighted planar GH problem.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem
open SymPlGH.Problem.CaiChen
open SymPlGH.Problem.CSP

variable {q labels : ℕ} {P : Presentation q}
  {weight : Fin q → ℕ → P.field.K}
  (D : FiniteDegreeWeightPalette P weight labels)

abbrev BinaryUnaryCSPFiniteFrame.mixedInputBits (labels : ℕ) :=
  SymPlGH.BitEncoding.restrict
    MixedCode.encoding.toFinEncoding
    (MixedCode.PlanarValid 1 labels)
open BinaryUnaryCSPFiniteFrame

/-- E2 evaluates the checked CSP word printed from any promised
mixed input. The source promise includes planar validity, although
the CSP evaluator itself accepts every well-formed instance. -/
noncomputable def FiniteDegreeWeightPalette.finiteFrameMixedProgram
    (hfinite : (binaryUnaryLanguage D).FiniteFrameAt (q * q))
    (fallback : Fin q) :
    Program {g : MixedCode // g.PlanarValid 1 labels} P.field.K
      (mixedInputBits labels)
      (P.field.toMatrixValuePresentation q).bitEncoding := by
  exact (finiteFrameCheckedPartitionProgram
    (P.field.toMatrixValuePresentation q)
    (binaryUnaryLanguage D) hfinite fallback).comp
      (mixedToBinaryUnaryCheckedProgram D)

/-- The physical evaluator's output is exactly the original mixed
partition sum, not a normalized or promise-relaxed value. -/
theorem FiniteDegreeWeightPalette.finiteFrameMixedProgram_exact
    (hfinite : (binaryUnaryLanguage D).FiniteFrameAt (q * q))
    (fallback : Fin q)
    (input : {g : MixedCode // g.PlanarValid 1 labels}) :
    (D.finiteFrameMixedProgram hfinite fallback).run input =
      input.val.evaluate input.property.1
        (fun _ : Fin 1 => P.interaction.table)
        D.unary (fun _ => 1) := by
  change (finiteFrameCheckedPartitionProgram
      (P.field.toMatrixValuePresentation q)
      (binaryUnaryLanguage D) hfinite fallback).run
        (mixedToBinaryUnaryChecked D input) = _
  have heval := finiteFrameCheckedPartitionProgram_exact
    (P.field.toMatrixValuePresentation q)
    (binaryUnaryLanguage D) hfinite fallback
    (mixedToBinaryUnaryChecked D input)
  exact heval.trans (mixedToBinaryUnaryRaw_partition D
    input.val input.property.1)

end SymPlGH.GHStatement
