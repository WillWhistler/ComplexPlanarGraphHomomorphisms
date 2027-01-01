module

public import SymPlGH.Bridge.Group.GroupCopyDerivativeGramTuringHardness
public import SymPlGH.Problem.GraphMatrixComponent.GraphMatrixComponentHardnessTransfer
public import SymPlGH.Problem.GraphMatrix.GraphMatrixOutputSize

/-!
# Adaptive graph hardness on connected inputs

The exact component printer writes one connected query per component
and multiplies their values. The graph-matrix answer bound pays for
guarded adaptive replay when this printer is substituted into a
Turing reduction.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

/-- A fixed matrix is hard via adaptive standard-TM2 queries whose
graph inputs are positive and connected. -/
def ConnectedGraphMatrixStructuredTuringHard
    {d : ℕ} (P : Presentation d)
    (M : Fin d → Fin d → P.K) : Prop :=
  ∀ problem : CountingProblem,
    Nonempty (StructuredAdaptiveFiniteQuery
      bitstringEncoding connectedPositiveBitEncoding
      natBitEncoding P.bitEncoding
      problem.count (fun input : ConnectedPositiveCode => value M input.val.val))

/-- A fixed presented graph matrix has polynomial output length on
all checked public graph words. -/
theorem graphMatrixValue_polynomialOutputSize
    {d : ℕ} (P : Presentation d)
    (M : Fin d → Fin d → P.K) :
    PolynomialOutputSize bitEncoding P.bitEncoding (value M) := by
  let C := 4 * graphAnswerLengthConstant P M
  let S := 4 * graphAnswerLengthSlope P M
  refine ⟨C + S + 1, 1, ?_⟩
  intro code
  have h := graphAnswerBitLength_le_affine P M code
  change P.bitEncoding.size (value M code) ≤
    C + S * bitEncoding.size code at h
  calc
    P.bitEncoding.size (value M code) ≤
        C + S * bitEncoding.size code := h
    _ ≤ (C + S + 1) * (bitEncoding.size code + 1) ^ 1 := by
      simp only [pow_one]
      nlinarith [Nat.zero_le (bitEncoding.size code), Nat.zero_le C]

/-- Erasing the connectedness and positivity certificates preserves
the exact public graph encoding and the fixed-matrix output bound. -/
theorem connectedGraphMatrixValue_polynomialOutputSize
    {d : ℕ} (P : Presentation d)
    (M : Fin d → Fin d → P.K) :
    PolynomialOutputSize connectedPositiveBitEncoding P.bitEncoding
      (fun input : ConnectedPositiveCode => value M input.val.val) := by
  obtain ⟨constant, exponent, hbound⟩ :=
    graphMatrixValue_polynomialOutputSize P M
  exact ⟨constant, exponent, fun input => hbound input.val.val⟩

/-- Adaptive hardness of unrestricted graph evaluation transfers to
connected positive inputs through the checked component printer and
fixed-field product recovery. -/
theorem connectedGraphMatrixStructuredTuringHard_of_full
    {d : ℕ} (P : Presentation d)
    (M : Fin d → Fin d → P.K)
    (hfull : GraphMatrixStructuredTuringHard P M) :
    ConnectedGraphMatrixStructuredTuringHard P M := by
  intro problem
  obtain ⟨outer⟩ := hfull problem
  let inner := connectedComponentStructuredFiniteQuery P M
  let bounds := guardedAdaptiveCompositionBoundsOfOracleOutputSize
    outer inner [] (connectedGraphMatrixValue_polynomialOutputSize P M)
  exact ⟨bounds.compile outer inner⟩

end SymPlGH.Problem.GraphMatrix
