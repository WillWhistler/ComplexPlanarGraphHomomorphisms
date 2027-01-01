module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSparseCrossRectangularSwap
public import SymPlGH.Bridge.Group.GroupCopyConstantSwapRouting
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuEvenDiagonalActualCopyHardness
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedTotalReduction
public import SymPlGH.Bridge.StructuredChallengeFiniteQuery
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery
public import SymPlGH.Problem.Counting.CountingOneInThreeHardness
public import SymPlGH.Bridge.Challenge.ChallengeValueMachine
public import SymPlGH.Reduction.StructuredFiniteQuery
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Problem.Nonplanar.NonplanarCSPPurificationReverseReduction
public import SymPlGH.Problem.Nonplanar.NonplanarOpenCSPHardness
public import SymPlGH.Problem.Nonplanar.NonplanarCSPCoordinateOutputSize
public import SymPlGH.Reduction.StructuredAdaptiveGuardedBoundsDerived
public import SymPlGH.Problem.CheckedCSPEncodingComparison
public import SymPlGH.Bridge.Group.GroupCopyScaledSeedRecovery
public import SymPlGH.Bridge.Group.GroupCopyScaledMarkDiagonal
public import SymPlGH.Problem.Nonplanar.NonplanarCSPTablewiseScaleProgram

/-!
# Literal right-palette seeds from an actual copy and sparse crossing

An original right table is an actual ordered mark. A physical one-strand
copy and constant-weight swap turn every such mark into a projectively
scaled diagonal seed. The fixed seed lookup and tablewise scale recovery
then pay for every constraint occurrence, including repeated variables.
The branching copy is an explicit actual resource.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH SymPlGH.Statement SymPlGH.Problem
open SymPlGH.Diagram SymPlGH.Diagram.OrderedGadget

variable {K : Type} [Field K] {palette : Palette K 2}

/-- Copy each literal right-palette table at its own declared arity.
The chosen scalar is a unit, and the fixed-label seed compiler prints
these finitely many actual gadgets at standard TM2 cost. -/
noncomputable def caiFuRightPaletteCopiedMarks
    (one : ActualOneStrandCopy palette)
    (swapScalar : Kˣ)
    (hswap : weightedSwapMatrix (fun _ _ => (swapScalar : K)) ∈
      actualRectangularValues palette 2 2) :
    (label : Fin (languageOfList palette.right).signatureCount) →
      ActualCopiedMarkDiagonalScaled palette
        ((languageOfList palette.right).signature label) := by
  intro label
  exact Classical.choose
    (exists_actualCopiedMarkDiagonalScaled_of_oneStrand_and_swap
      palette one swapScalar hswap
      (ActualMarkEffect.ofRightPaletteCorolla palette label))

end SymPlGH.Bridge
