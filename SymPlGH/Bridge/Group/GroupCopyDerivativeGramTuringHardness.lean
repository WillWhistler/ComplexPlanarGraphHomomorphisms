module

public import SymPlGH.Bridge.Group.GroupCopyDerivativeTranslateFromReorder
public import SymPlGH.Bridge.Group.GroupCopyAmplitudeGramInterleaveFromSwap
public import SymPlGH.Bridge.Group.GroupCopyCableShuffleFromSwap
public import SymPlGH.Bridge.PaletteActual.PaletteActualPermutationRouteItemCount
public import SymPlGH.Bridge.Group.GroupCopyDerivativeForwardFromMap
public import SymPlGH.Bridge.Group.GroupCopyAmplitudeGramActual
public import SymPlGH.Bridge.Palette.PaletteRectangularHorizontal
public import SymPlGH.Bridge.Group.GroupCopyCableShuffle
public import SymPlGH.Core.Finite.FiniteGroupCopyMarkGraphMatrices
public import SymPlGH.Bridge.Group.GroupCopyScaledSeedRecovery
public import SymPlGH.Bridge.Group.GroupCopyConstantSwapRouting
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedTotalReduction
public import SymPlGH.Bridge.StructuredChallengeFiniteQuery
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery
public import SymPlGH.Problem.Counting.CountingOneInThreeHardness
public import SymPlGH.Problem.GraphMatrix.GraphMatrixCableRawProgram
public import SymPlGH.Problem.GraphMatrixComponent.GraphMatrixComponentHardnessTransfer
public import SymPlGH.Problem.GraphMatrix.GraphMatrixPresentationDomain
public import SymPlGH.Reduction.StructuredFiniteQueryPostprocess
public import SymPlGH.Bridge.Challenge.ChallengeHolantOutputSize
public import SymPlGH.Reduction.StructuredAdaptiveGuardedBoundsDerived

/-!
# Adaptive graph hardness through the physical derivative Gram

The nonnegative graph theorem cited supplies Turing
hardness, whereas `IsSharpPHard` demands a nonadaptive truth-table
source. These predicates keep the two strengths separate. The
physical graph-to-Holant finite query and guarded adaptive replay
compiler are proved. The fixed-palette common-denominator theorem
supplies the polynomial answer-size bound needed by that compiler.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Reduction.Exact

/-- A fixed graph matrix is hard through polynomially many adaptive
exact oracle batches. Each next batch can depend on preceding graph
answers. This is the reduction strength cited for the general
nonnegative graph-matrix theorem. -/
def GraphMatrixStructuredTuringHard
    {d : ℕ} (P : Presentation d)
    (M : Fin d → Fin d → P.K) : Prop :=
  ∀ problem : CountingProblem,
    Nonempty (StructuredAdaptiveFiniteQuery
      bitstringEncoding bitEncoding natBitEncoding P.bitEncoding
      problem.count (value M))

end SymPlGH.Problem.GraphMatrix

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.GraphMatrix
open SymPlGH.Reduction.Exact
open SymPlGH.Complexity
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget

end SymPlGH.Bridge
