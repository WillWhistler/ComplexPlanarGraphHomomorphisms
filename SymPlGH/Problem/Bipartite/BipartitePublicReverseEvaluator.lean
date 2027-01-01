module

public import SymPlGH.Problem.Bipartite.BipartitePublicReverseAll
public import SymPlGH.Reduction.StructuredFiniteQueryEvaluator
public import SymPlGH.Bridge.Challenge.ChallengeAlphabetDecodeMachine

/-!
# Tractable transfer from bare blocks to symmetric-block GH

The full public reverse reduction executes an exact fixed-field
evaluator for bare two-sorted blocks on its ordered query list. The
outer input and final value are converted between the bitized compiler
encoding and the literal public challenge encoding by checked TM2s.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

noncomputable section

/-- An exact costed evaluator for bare `T(B)` yields a costed evaluator
for symmetric-block GH on all public plane multigraphs. -/
def publicBlockEvaluatorProgram
    {leftColours rightColours : ℕ}
    (P : SymPlGH.TwoSorted.Presentation
      leftColours rightColours)
    (bareEvaluator : Program
      SymPlGH.TwoSorted.PlaneInput P.field.K
      SymPlGH.TwoSorted.publicInputBits
      (SymPlGH.Bridge.valueBitEncoding
        P.field.toValueCodecPresentation)) :
    Program PlaneGraphInput P.field.K
      publicInputBits.toFinEncoding
      (SymPlGH.Bridge.valueBitEncoding
        P.field.toValueCodecPresentation) :=
  (publicBlockReverseFiniteQuery P).evaluatorProgram
    bareEvaluator

/-- Given a correct evaluator for bare block instances, the public block evaluator computes the
    symmetric-block GH value. -/
theorem publicBlockEvaluatorProgram_correct
    {leftColours rightColours : ℕ}
    (P : SymPlGH.TwoSorted.Presentation
      leftColours rightColours)
    (bareEvaluator : Program
      SymPlGH.TwoSorted.PlaneInput P.field.K
      SymPlGH.TwoSorted.publicInputBits
      (SymPlGH.Bridge.valueBitEncoding
        P.field.toValueCodecPresentation))
    (hbare : ∀ input, bareEvaluator.run input =
      SymPlGH.TwoSorted.bareValue P input)
    (input : PlaneGraphInput) :
    (publicBlockEvaluatorProgram P bareEvaluator).run input =
      value P.symmetricBlockPresentation input := by
  exact (publicBlockReverseFiniteQuery P).evaluatorProgram_correct
    bareEvaluator hbare input

/-- The exact bare-block program transfers to the literal public
GH polynomial-time algorithm predicate, including both alphabet
conversions and the fixed rational-coordinate output word. -/
theorem hasPolynomialTimeAlgorithm_of_bareBlockEvaluator
    {leftColours rightColours : ℕ}
    (P : SymPlGH.TwoSorted.Presentation
      leftColours rightColours)
    (bareEvaluator : Program
      SymPlGH.TwoSorted.PlaneInput P.field.K
      SymPlGH.TwoSorted.publicInputBits
      (SymPlGH.Bridge.valueBitEncoding
        P.field.toValueCodecPresentation))
    (hbare : ∀ input, bareEvaluator.run input =
      SymPlGH.TwoSorted.bareValue P input) :
    HasPolynomialTimeAlgorithm
      P.symmetricBlockPresentation := by
  have hinput : Nonempty (Turing.TM2ComputableInPolyTime
      encodePlaneGraphInput publicInputBits.encode
      (id : PlaneGraphInput → PlaneGraphInput)) :=
    ⟨SymPlGH.Bridge.AlphabetMachine.bitizeOutputWitness
      encodePlaneGraphInput encodePlaneGraphInput_injective⟩
  have houtput : Nonempty (Turing.TM2ComputableInPolyTime
      (SymPlGH.Bridge.valueBitEncoding
        P.field.toValueCodecPresentation).encode
      (encodeValue P.field)
      (id : P.field.K → P.field.K)) :=
    ⟨SymPlGH.Bridge.AlphabetDecodeMachine.unbitizeInputWitness
      (encodeValue P.field) (encodeValue_injective P.field)⟩
  let evaluator := publicBlockEvaluatorProgram P bareEvaluator
  have hmiddle : Nonempty (Turing.TM2ComputableInPolyTime
      publicInputBits.encode
      (SymPlGH.Bridge.valueBitEncoding
        P.field.toValueCodecPresentation).encode
      evaluator.run) := evaluator.polytime
  have hraw := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    (SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
      hinput hmiddle) houtput
  have hfunction :
      (id ∘ evaluator.run ∘ id) =
        value P.symmetricBlockPresentation := by
    funext input
    exact publicBlockEvaluatorProgram_correct P bareEvaluator
      hbare input
  change Nonempty (Turing.TM2ComputableInPolyTime
    encodePlaneGraphInput (encodeValue P.field)
    (value P.symmetricBlockPresentation))
  exact hfunction ▸ hraw

end
end SymPlGH.GHStatement
