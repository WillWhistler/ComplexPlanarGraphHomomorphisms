module

public import SymPlGH.Problem.EdgeScaledFiniteQuery
public import SymPlGH.Problem.CommonMomentFactorProgram
public import PlanarHom.ConditionalMachines

/-!
# One-query public GH reduction with zero-aware scalar recovery

The query is the same public plane graph. Recovery computes two exact
fixed-field scalars from the source graph and returns zero if the
denominator scalar vanishes; otherwise it divides and multiplies the
oracle answer. The scalar programs are explicit hypotheses and the
one-query reduction is a physical standard-TM2 program.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact
open scoped Classical

abbrev recoveryInputBits (F : ExactFieldPresentation) :=
  BitEncoding.ofLocal (SymPlGH.prodBitEncoding
    publicInputBits.toFinEncoding
    (numberFieldEncoding F.planarHomBasis).toFinEncoding)

theorem fp_zeroAwareScalarRecover
    (F : ExactFieldPresentation)
    (s t : PlaneGraphInput → F.K)
    (hs : FP publicInputBits
      (numberFieldEncoding F.planarHomBasis) s)
    (ht : FP publicInputBits
      (numberFieldEncoding F.planarHomBasis) t) :
    FP (recoveryInputBits F)
      (numberFieldEncoding F.planarHomBasis)
      (fun pair : PlaneGraphInput × F.K =>
        if t pair.1 = 0 then 0
        else s pair.1 / t pair.1 * pair.2) := by
  classical
  let E := numberFieldEncoding F.planarHomBasis
  let I := recoveryInputBits F
  have hgraph : FP I publicInputBits
      (Prod.fst : PlaneGraphInput × F.K → PlaneGraphInput) :=
    (FP.ofLocalProgram
      (projectFirst publicInputBits.toFinEncoding E.toFinEncoding)).transportOutput
        (fun _ => rfl)
  have hanswer : FP I E
      (Prod.snd : PlaneGraphInput × F.K → F.K) :=
    (FP.ofLocalProgram
      (projectSecond publicInputBits.toFinEncoding E.toFinEncoding)).transportOutput
        (fun _ => rfl)
  have hsPair : FP I E (fun pair : PlaneGraphInput × F.K => s pair.1) :=
    hgraph.comp hs
  have htPair : FP I E (fun pair : PlaneGraphInput × F.K => t pair.1) :=
    hgraph.comp ht
  have hzero : FP I BitEncoding.bool
      (fun pair : PlaneGraphInput × F.K => decide (t pair.1 = 0)) :=
    (htPair.pair (fp_const I E (0 : F.K))).comp
      (PlanarHom.FixedFieldArithmetic.fp_equality F.planarHomBasis)
  have hratio : FP I E
      (fun pair : PlaneGraphInput × F.K => s pair.1 / t pair.1) :=
    (hsPair.pair htPair).comp
      (PlanarHom.FixedFieldArithmetic.fp_division F.planarHomBasis)
  have hmul : FP I E
      (fun pair : PlaneGraphInput × F.K =>
        s pair.1 / t pair.1 * pair.2) :=
    (hratio.pair hanswer).comp
      (PlanarHom.FixedFieldArithmetic.fp_multiplication F.planarHomBasis)
  exact hzero.ite (fp_const I E (0 : F.K)) hmul

/-- Zero-aware scalar recovery also transports an actual polynomial-time
evaluator on the public bitized graph input. -/
theorem fp_zeroAwareScalarValue
    (F : ExactFieldPresentation)
    (s t source target : PlaneGraphInput → F.K)
    (hs : FP publicInputBits
      (numberFieldEncoding F.planarHomBasis) s)
    (ht : FP publicInputBits
      (numberFieldEncoding F.planarHomBasis) t)
    (hvalue : ∀ input,
      source input = if t input = 0 then 0
        else s input / t input * target input)
    (htarget : FP publicInputBits
      (numberFieldEncoding F.planarHomBasis) target) :
    FP publicInputBits
      (numberFieldEncoding F.planarHomBasis) source := by
  classical
  let E := numberFieldEncoding F.planarHomBasis
  have hzero : FP publicInputBits BitEncoding.bool
      (fun input => decide (t input = 0)) :=
    (ht.pair (fp_const publicInputBits E (0 : F.K))).comp
      (PlanarHom.FixedFieldArithmetic.fp_equality F.planarHomBasis)
  have hratio : FP publicInputBits E
      (fun input => s input / t input) :=
    (hs.pair ht).comp
      (PlanarHom.FixedFieldArithmetic.fp_division F.planarHomBasis)
  have hmul : FP publicInputBits E
      (fun input => s input / t input * target input) :=
    (hratio.pair htarget).comp
      (PlanarHom.FixedFieldArithmetic.fp_multiplication F.planarHomBasis)
  exact (hzero.ite (fp_const publicInputBits E (0 : F.K)) hmul).congr
    (fun input => (hvalue input).symm)

/-- A physical one-query reduction for any exact zero-aware scalar
value equation, with both scalar programs charged to the input graph. -/
def zeroAwareScalarProgramRecovery
    (F : ExactFieldPresentation)
    (s t : PlaneGraphInput → F.K)
    (hs : FP publicInputBits
      (numberFieldEncoding F.planarHomBasis) s)
    (ht : FP publicInputBits
      (numberFieldEncoding F.planarHomBasis) t)
    (source target : PlaneGraphInput → F.K)
    (hvalue : ∀ input,
      source input = if t input = 0 then 0
        else s input / t input * target input) :
    ProgramRecovery publicInputBits.toFinEncoding
      publicInputBits.toFinEncoding
      (numberFieldEncoding F.planarHomBasis).toFinEncoding
      (numberFieldEncoding F.planarHomBasis).toFinEncoding
      source target := by
  let E := numberFieldEncoding F.planarHomBasis
  let query := Program.identity publicInputBits.toFinEncoding
  let recover := Program.ofPolytime
    (SymPlGH.prodBitEncoding
      publicInputBits.toFinEncoding E.toFinEncoding)
    E.toFinEncoding
    (fun pair : PlaneGraphInput × F.K =>
      if t pair.1 = 0 then 0
      else s pair.1 / t pair.1 * pair.2)
    (fp_zeroAwareScalarRecover F s t hs ht)
  exact {
    transformProgram := query
    recoverProgram := recover
    correct := fun input => (hvalue input).symm
  }

/-- The one-query structured finite reduction between public GH values related by computable
    scalars, recovering the value also when the scalar vanishes. -/
def zeroAwareScalarStructuredFiniteQuery
    (F : ExactFieldPresentation)
    (s t : PlaneGraphInput → F.K)
    (hs : FP publicInputBits
      (numberFieldEncoding F.planarHomBasis) s)
    (ht : FP publicInputBits
      (numberFieldEncoding F.planarHomBasis) t)
    (source target : PlaneGraphInput → F.K)
    (hvalue : ∀ input,
      source input = if t input = 0 then 0
        else s input / t input * target input) :
    StructuredFiniteQuery publicInputBits.toFinEncoding
      publicInputBits.toFinEncoding
      (numberFieldEncoding F.planarHomBasis).toFinEncoding
      (numberFieldEncoding F.planarHomBasis).toFinEncoding
      source target :=
  (zeroAwareScalarProgramRecovery F s t hs ht source target hvalue).toStructuredFiniteQuery 0

end SymPlGH.GHStatement
