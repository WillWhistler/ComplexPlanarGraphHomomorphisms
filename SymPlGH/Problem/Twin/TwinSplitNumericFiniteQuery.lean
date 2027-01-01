module

public import SymPlGH.Problem.Twin.TwinSplitNumericEdgeAlignment
public import PlanarHom.FisherExpansionCodeSemantics
public import SymPlGH.Problem.Twin.TwinSplitNumberedGraph
public import SymPlGH.Statement.FiniteGraphCode
public import SymPlGH.Statement.EncodingSize
public import SymPlGH.Statement.PlanarCountingEncodingProperties
public import SymPlGH.Problem.Planar.PlanarHomMixedComparison
public import PlanarHom.MixedEvaluationSemantics
public import PlanarHom.MixedEvaluationProblem
public import SymPlGH.Problem.Planar.PlanarHomFieldPresentation
public import SymPlGH.Problem.GraphMatrix.GraphMatrixActiveIsolateUnaryProgram
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery
public import PlanarHom.FixedPowerMachines
public import PlanarHom.FixedFieldArithmeticMachines
public import PlanarHom.LocalProgramBridge
public import PlanarHom.SourceUnaryRecode

/-!
# Costed twin-splitting query and isolate recovery

The public graph word prints one numeric mixed-code query over the fixed
three-table language. A source-paid unary isolate count and fixed-field
arithmetic recover the original value from its exact answer. Planarity of
the printed query is certified separately by the computed-path drawing.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact
open SymPlGH.Problem.GraphMatrix

abbrev TwinSplitNumericFiniteQuery.FieldBits (F : ExactFieldPresentation) :=
  (numberFieldEncoding F.planarHomBasis).toFinEncoding
open TwinSplitNumericFiniteQuery

abbrev TwinSplitNumericFiniteQuery.SourceBits := publicInputBits.toFinEncoding

/-- The public isolate count in unary, paid for by the source graph's
unary vertex header. -/
def publicActiveIsolateCountUnaryProgram :
    Program PlaneGraphInput ℕ SourceBits
      SymPlGH.unaryNatBitEncoding := by
  let raw := printedIsolateCountUnaryProgram.comp
    publicLocalGraphCodeProgram
  exact raw.transport publicActiveIsolateCountProgram.run (by
    intro input
    simp [raw, publicActiveIsolateCountProgram,
      publicLocalGraphCodeProgram])

/-- Running `publicActiveIsolateCountUnaryProgram` on `input` returns
    `publicActiveIsolateCountProgram.run input`. -/
@[simp] theorem publicActiveIsolateCountUnaryProgram_run
    (input : PlaneGraphInput) :
    publicActiveIsolateCountUnaryProgram.run input =
      publicActiveIsolateCountProgram.run input := rfl

/-- One standard polynomial-time exact-field program restores the
factor for deleted isolates and multiplies it by the oracle answer. -/
def twinNumericRecoveryProgram (F : ExactFieldPresentation)
    (m : ℕ) :
    Program (PlaneGraphInput × F.K) F.K
      (SymPlGH.prodBitEncoding SourceBits (FieldBits F))
      (FieldBits F) := by
  let I := BitEncoding.ofLocal
    (SymPlGH.prodBitEncoding SourceBits (FieldBits F))
  let E := numberFieldEncoding F.planarHomBasis
  have hsource : FP I (BitEncoding.ofLocal SourceBits)
      (Prod.fst : PlaneGraphInput × F.K → PlaneGraphInput) :=
    FP.ofLocalProgram (projectFirst SourceBits (FieldBits F))
  have hcount : FP (BitEncoding.ofLocal SourceBits)
      BitEncoding.unaryNat publicActiveIsolateCountProgram.run :=
    (FP.ofLocalProgram publicActiveIsolateCountUnaryProgram).comp
      PlanarHom.SourceUnaryRecode.fp_recode
  have hpower : FP I E
      (fun pair : PlaneGraphInput × F.K =>
        (m : F.K) ^ publicActiveIsolateCountProgram.run pair.1) :=
    (hsource.comp hcount).comp
      (PlanarHom.FixedPowerMachines.fp_power F.planarHomBasis (m : F.K))
  have hanswer : FP I E
      (Prod.snd : PlaneGraphInput × F.K → F.K) :=
    (FP.ofLocalProgram
      (projectSecond SourceBits (FieldBits F))).transportOutput
        (by intro _; rfl)
  have hmul : FP I E
      (fun pair : PlaneGraphInput × F.K =>
        (m : F.K) ^ publicActiveIsolateCountProgram.run pair.1 * pair.2) :=
    (hpower.pair hanswer).comp
      (PlanarHom.FixedFieldArithmetic.fp_multiplication F.planarHomBasis)
  exact Program.ofPolytime _ _ _ hmul

/-- The recovery program multiplies the answer by `m` to the number of isolated vertices. -/
@[simp] theorem twinNumericRecoveryProgram_run
    (F : ExactFieldPresentation) (m : ℕ)
    (input : PlaneGraphInput) (answer : F.K) :
    (twinNumericRecoveryProgram F m).run (input, answer) =
      (m : F.K) ^ publicActiveIsolateCountProgram.run input * answer := rfl

end SymPlGH.GHStatement
