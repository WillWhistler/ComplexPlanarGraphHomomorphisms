module

public import SymPlGH.Problem.Potts.PottsCanvasPublicQueryMachine
public import SymPlGH.Problem.Potts.PottsPublicRecoveryMachine
public import SymPlGH.Problem.ResponseBatchSize
public import SymPlGH.Problem.VerifierPairCodecEndpoint

/-!
# Positive rational Potts GH hardness in the public challenge interface

The two-stage planar interpolation produces the literal public GH query
batch for each accepting-path source. The physical public recovery
machine reconstructs its count from the exact answer list. Both
transcript lengths are charged in the challenge's encodings.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open SymPlGH.Complexity

theorem pottsCountingSource_queryLengthBound
    (M : PlanarHom.SingleTapeNondeterministic.PolynomialMachine) :
    ∃ bound : Polynomial ℕ, ∀ bits : List Bool,
      (encodeList encodePlaneGraphInput
        (pottsCountingSourceQueries M bits)).length ≤
        bound.eval (encodeBits bits).length := by
  obtain ⟨machine⟩ := pottsCountingSourceQueries_polytime M
  refine ⟨Polynomial.X + machine.time *
    Polynomial.C (TM2OutputSize.machinePushBudget machine.tm), ?_⟩
  intro bits
  simpa only [Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_C] using
    TM2OutputSize.witness_output_length_le machine bits

/-- Every challenge counting problem has a nonadaptive, polynomially
charged reduction to the positive rational Potts GH interaction. -/
noncomputable def positivePottsTruthTableReduction
    (q : ℕ) (hq : 3 ≤ q)
    (problem : CountingProblem) :
    TruthTableReduction encodePlaneGraphInput
      (encodeValue rationalExactField)
      (value (rationalPositivePottsPresentation q))
      problem.count := by
  let sharp := problem.planar_hom_certificate_sharp_p.singleTapeSharpP
  let M := Classical.choose sharp
  have hM := Classical.choose_spec sharp
  let queries := pottsCountingSourceQueries M
  let recover := (pottsSourceRecoveryCore q M).run
  have hqueryBound := pottsCountingSource_queryLengthBound M
  refine {
    queries := queries
    recover := recover
    queriesPolynomialTime := pottsCountingSourceQueries_polytime M
    recoveryPolynomialTime := pottsSourcePublicRecovery_polytime q M
    queryLengthBound := hqueryBound
    responseLengthBound := ?_
    correct := ?_
  }
  · exact responseLengthBound_of_queryLengthBound
      (rationalPositivePottsPresentation q) queries hqueryBound
  · intro bits
    exact (pottsSourceRecoveryCore_correct q hq M bits).trans
      (hM bits).symm

/-- The positive rational Potts point is a public, exact, planar GH
`#P`-hard branch for every integer number of colors at least three. -/
theorem rationalPositivePotts_isTuringHard
    (q : ℕ) (hq : 3 ≤ q) :
    IsTuringHard (rationalPositivePottsPresentation q) := by
  intro problem
  exact Or.inl ⟨positivePottsTruthTableReduction q hq problem⟩

end SymPlGH.GHStatement
