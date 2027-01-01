module

public import SymPlGH.Problem.TruthTableAdaptiveRecovery

/-!
# Nonadaptive GH reductions as one-round adaptive reductions

The sole query batch is printed before any oracle answer. The adaptive
history after one round contains exactly the truth-table answer list.
Public query and response bounds gain only constant framing symbols.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open SymPlGH
open PlanarHom.Complexity

variable {q : ℕ} (P : Presentation q)
variable {source : List Bool → ℕ}

/-- An exact public truth-table reduction is an exact one-round public
adaptive reduction to the same GH oracle. -/
def TruthTableReduction.toGHAdaptiveOracleReduction
    (initial : TruthTableReduction
      encodePlaneGraphInput (encodeValue P.field)
      (value P) source) :
    AdaptiveOracleReduction
      encodePlaneGraphInput (encodeValue P.field)
      (value P) source where
  next := truthTableNext P initial
  recover := truthTableRecover P initial
  roundPolynomial := 1
  nextPolynomialTime :=
    TruthTableReduction.ghAdaptiveNext_polytime P initial
  recoveryPolynomialTime :=
    TruthTableReduction.ghAdaptiveRecovery_polytime P initial
  queryLengthBound := by
    obtain ⟨oldBound, hold⟩ := initial.queryLengthBound
    refine ⟨oldBound + 1, ?_⟩
    intro input round _
    have h := hold input
    simp only [truthTableNext, encodeOption, List.length_cons]
    have hsource : (encodeBits input).length = input.length := by
      simp [encodeBits]
    rw [hsource] at h
    simpa only [Polynomial.eval_add, Polynomial.eval_one] using
      Nat.add_le_add_right h 1
  responseLengthBound := by
    obtain ⟨oldBound, hold⟩ := initial.responseLengthBound
    refine ⟨oldBound + 3, ?_⟩
    intro input round hround
    have hsource : (encodeBits input).length = input.length := by
      simp [encodeBits]
    have h := hold input
    rw [hsource] at h
    have hround' : round ≤ 1 := by
      simpa using hround
    interval_cases round
    · simp [adaptiveAnswerTrace, encodeList,
        Polynomial.eval_add, Polynomial.eval_ofNat]
    · have htrace : adaptiveAnswerTrace
          (truthTableNext P initial) (value P) input 1 =
            [(initial.queries input).map (value P)] := rfl
      rw [htrace]
      have hlength :
          (encodeList (encodeList (encodeValue P.field))
            [(initial.queries input).map (value P)]).length =
            (encodeList (encodeValue P.field)
              ((initial.queries input).map (value P))).length + 3 := by
        simp [encodeList]
      rw [hlength]
      simpa only [Polynomial.eval_add, Polynomial.eval_ofNat]
        using Nat.add_le_add_right h 3
  correct := by
    intro input
    have htrace : adaptiveAnswerTrace
        (truthTableNext P initial) (value P) input 1 =
          [(initial.queries input).map (value P)] := rfl
    simpa only [Polynomial.eval_one, htrace,
      truthTableRecover, List.headD_cons] using initial.correct input

/-- The disjunctive public Turing-hardness branch may be witnessed by an
adaptive reduction for every counting problem. -/
theorem ghAdaptiveHard_of_isTuringHard
    (hard : IsTuringHard P) :
    ∀ problem : CountingProblem,
      Nonempty (AdaptiveOracleReduction
        encodePlaneGraphInput (encodeValue P.field)
        (value P) problem.count) := by
  intro problem
  rcases hard problem with htable | hadaptive
  · obtain ⟨table⟩ := htable
    exact ⟨TruthTableReduction.toGHAdaptiveOracleReduction P table⟩
  · exact hadaptive

/-- GH challenge Turing hardness is equivalent to a family of fixed-field
structured adaptive reductions over all counting problems. -/
theorem isTuringHard_iff_structuredGHAdaptive :
    IsTuringHard P ↔
      ∀ problem : CountingProblem,
        Nonempty (SymPlGH.Reduction.Exact.StructuredAdaptiveFiniteQuery
          bitstringEncoding publicInputBits.toFinEncoding
          natBitEncoding
          (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
          problem.count (value P)) := by
  constructor
  · intro hard problem
    obtain ⟨adaptive⟩ := ghAdaptiveHard_of_isTuringHard P hard problem
    exact ⟨AdaptiveOracleReduction.toGHStructured P adaptive⟩
  · intro reductions
    exact isTuringHard_of_structuredGHAdaptive P reductions

end SymPlGH.GHStatement
