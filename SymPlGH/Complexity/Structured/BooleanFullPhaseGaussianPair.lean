module

public import SymPlGH.Complexity.Structured.BooleanFullPhaseElimination
public import SymPlGH.Complexity.Structured.GaussianPairBlockProduct
public import SymPlGH.Complexity.Structured.GaussianPairArithmetic

/-!
# Costed Gaussian-pair output of physical full-phase elimination

The physical elimination program emits extracted block tags and a
residual unary phase row. Two source-paid block-product programs and
one Gaussian-integer multiplication produce the exact signed pair.
The algebraic equality to a represented quadratic sum is proved in
the bridge module.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- Evaluate both the extracted blocks and all remaining unary
phase tags from the physical elimination output. -/
noncomputable def booleanFullPhaseGaussianPair
    (table : BooleanFullPhaseBranchInput) : GaussianPair :=
  let output := booleanFullPhaseElimination table
  gaussianPairMul
    (gaussianBlockProduct output.2.1 output.2.2)
    (gaussianBlockProduct output.1.2 [])

/-- Standard TM2 with input-paid elimination, binary Gaussian block
products, and one binary Gaussian-pair multiplication. -/
noncomputable def booleanFullPhaseGaussianPairProgram :
    Program BooleanFullPhaseBranchInput GaussianPair
      booleanFullPhaseBranchInputEncoding
      gaussianPairEncoding := by
  let M := booleanMatrixEncoding
  let F := listBitEncoding phase4BitEncoding
  let T := booleanFullPhaseBranchInputEncoding
  let A := gaussianBlockInputEncoding
  let S := booleanFullPhaseElimStateEncoding
  let G := listBitEncoding
    (prodBitEncoding phase4BitEncoding phase4BitEncoding)
  let accumulated : Program _ _ S A :=
    projectSecond T A
  let terminalPhases : Program _ _ S F :=
    (projectSecond M F).comp (projectFirst T A)
  let emptyPairs : Program _ _ S G :=
    constant S G []
  let terminal : Program _ _ S A :=
    terminalPhases.fanout emptyPairs
  let left : Program _ _ S gaussianPairEncoding :=
    gaussianBlockProductProgram.comp accumulated
  let right : Program _ _ S gaussianPairEncoding :=
    gaussianBlockProductProgram.comp terminal
  exact (gaussianPairMultiplicationProgram.comp
    (left.fanout right)).comp
      booleanFullPhaseEliminationProgram

/-- The program computes the Gaussian integer pair of the full elimination. -/
@[simp] theorem booleanFullPhaseGaussianPairProgram_run
    (table : BooleanFullPhaseBranchInput) :
    booleanFullPhaseGaussianPairProgram.run table =
      booleanFullPhaseGaussianPair table := rfl

end SymPlGH.Complexity.Structured
