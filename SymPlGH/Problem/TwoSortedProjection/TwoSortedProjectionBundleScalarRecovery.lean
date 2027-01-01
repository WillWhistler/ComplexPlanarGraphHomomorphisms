module

public import SymPlGH.Problem.TwoSortedProjection.TwoSortedProjectionBundleFiniteQuery
public import SymPlGH.Problem.GraphMatrix.GraphMatrixScalarWeight
public import SymPlGH.Problem.GraphMatrix.GraphMatrixIndependentSetSourceNodesProgram
public import PlanarHom.FixedPowerMachines
public import PlanarHom.FixedFieldArithmeticMachines
public import PlanarHom.SourceUnaryRecode
public import PlanarHom.LocalProgramBridge

/-!
# Exact-field scalar recovery for the marked root bundle

The physical root bundle has one derived matrix entry per source edge.
A fixed nonzero normalization scalar is therefore raised to the number
of edge occurrences in the original checked graph word. The recovery
machine counts those occurrences in unary and performs the exact-field
power and multiplication in polynomial time.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact
open SymPlGH.Problem.GraphMatrix
open PlanarHom.Complexity

abbrev ScalarFieldBits (field : ExactFieldPresentation) :=
  (numberFieldEncoding field.planarHomBasis).toFinEncoding

abbrev ScalarPairBits (field : ExactFieldPresentation) :=
  prodBitEncoding rootBundlePlaneSourceBits (ScalarFieldBits field)

/-- The checked graph word pays for every exponent in the exact answer
correction, including loop and repeated-edge occurrences. -/
def rootBundleScalarRecoveryProgram
    (field : ExactFieldPresentation) (scalar : field.K) :
    Program (RootBundlePlaneSource × field.K) field.K
      (ScalarPairBits field) (ScalarFieldBits field) := by
  let E := numberFieldEncoding field.planarHomBasis
  let I := BitEncoding.ofLocal (ScalarPairBits field)
  let source : Program (RootBundlePlaneSource × field.K) Code
      (ScalarPairBits field) bitEncoding :=
    (Program.eraseSubtype bitEncoding
      (fun source : Code => source.toPlanarHomMultiGraph.Planar)).comp
      (projectFirst rootBundlePlaneSourceBits (ScalarFieldBits field))
  have hsource : FP I (BitEncoding.ofLocal bitEncoding)
      source.run := FP.ofLocalProgram source
  have hcount : FP (BitEncoding.ofLocal bitEncoding)
      BitEncoding.unaryNat
      independentSetSourceEdgeCountProgram.run :=
    (FP.ofLocalProgram independentSetSourceEdgeCountProgram).comp
      PlanarHom.SourceUnaryRecode.fp_recode
  have hpower : FP I E
      (fun pair : RootBundlePlaneSource × field.K =>
        scalar⁻¹ ^ pair.1.val.val.constraints.length) := by
    convert (hsource.comp hcount).comp
      (PlanarHom.FixedPowerMachines.fp_power
        field.planarHomBasis scalar⁻¹) using 1
    funext pair
    rfl
  have hanswer : FP I E
      (Prod.snd : RootBundlePlaneSource × field.K → field.K) := by
    exact (FP.ofLocalProgram
      (projectSecond rootBundlePlaneSourceBits
        (ScalarFieldBits field))).transportOutput (by intro _; rfl)
  have hmul : FP I E
      (fun pair : RootBundlePlaneSource × field.K =>
        scalar⁻¹ ^ pair.1.val.val.constraints.length * pair.2) :=
    (hpower.pair hanswer).comp
      (PlanarHom.FixedFieldArithmetic.fp_multiplication
        field.planarHomBasis)
  exact Program.ofPolytime (ScalarPairBits field) (ScalarFieldBits field)
    (fun pair => scalar⁻¹ ^ pair.1.val.val.constraints.length * pair.2)
    hmul

/-- The recovery program multiplies the answer by the inverse scalar to the number of constraints. -/
@[simp] theorem rootBundleScalarRecoveryProgram_run
    (field : ExactFieldPresentation) (scalar : field.K)
    (source : RootBundlePlaneSource) (answer : field.K) :
    (rootBundleScalarRecoveryProgram field scalar).run
      (source, answer) =
        scalar⁻¹ ^ source.val.val.constraints.length * answer := by
  unfold rootBundleScalarRecoveryProgram
  simp [Program.ofPolytime]

end SymPlGH.TwoSorted
