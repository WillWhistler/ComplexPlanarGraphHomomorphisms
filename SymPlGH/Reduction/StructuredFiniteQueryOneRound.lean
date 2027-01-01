module

public import SymPlGH.Reduction.StructuredAdaptiveGuardedBoundsDerived
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.OptionSome

/-!
# A costed finite query as one adaptive round

A finite query prints its complete batch from the source input. The one-round
adaptive scheduler sends that batch and reads the first answer row. Its
programs and transcript bounds are derived from the finite-query
programs and a polynomial output-size bound for the oracle.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Reduction.Exact

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {Source Query SourceValue Answer : Type}
variable {sourceEncoding : BitEncoding Source}
variable {queryEncoding : BitEncoding Query}
variable {sourceValueEncoding : BitEncoding SourceValue}
variable {answerEncoding : BitEncoding Answer}
variable {source : Source → SourceValue}
variable {oracle : Query → Answer}

/-- Print the finite-query batch as a present one-round request. -/
noncomputable def oneRoundNextProgram
    (reduction : StructuredFiniteQuery
      sourceEncoding queryEncoding sourceValueEncoding answerEncoding
      source oracle) :
    Program (Source × List (List Answer)) (Option (List Query))
      (prodBitEncoding sourceEncoding
        (listBitEncoding (listBitEncoding answerEncoding)))
      (optionBitEncoding (listBitEncoding queryEncoding)) :=
  (optionSome (listBitEncoding queryEncoding)).comp
    (reduction.queryProgram.comp
      (projectFirst sourceEncoding
        (listBitEncoding (listBitEncoding answerEncoding))))

/-- The first answer row is recovered by a physical framed-list selector. -/
noncomputable def oneRoundRecoveryProgram
    (reduction : StructuredFiniteQuery
      sourceEncoding queryEncoding sourceValueEncoding answerEncoding
      source oracle) :
    Program (Source × List (List Answer)) SourceValue
      (prodBitEncoding sourceEncoding
        (listBitEncoding (listBitEncoding answerEncoding)))
      sourceValueEncoding := by
  let A := listBitEncoding answerEncoding
  let H := listBitEncoding A
  let history := projectSecond sourceEncoding H
  let indexAndHistory :=
    (constant H natBitEncoding 0).fanout (Program.identity H)
  let first := (selectFramedListGetD A []).comp indexAndHistory
  let sourcePart := projectFirst sourceEncoding H
  exact reduction.recoveryProgram.comp
    (sourcePart.fanout (first.comp history))

/-- The finite-query semantics, machines and polynomial oracle answer-size
bound supply a complete one-round structured adaptive reduction. -/
def StructuredFiniteQuery.toOneRoundAdaptive
    (reduction : StructuredFiniteQuery
      sourceEncoding queryEncoding sourceValueEncoding answerEncoding
      source oracle)
    (oracleSize : PolynomialOutputSize
      queryEncoding answerEncoding oracle) :
    StructuredAdaptiveFiniteQuery
      sourceEncoding queryEncoding sourceValueEncoding answerEncoding
      source oracle where
  next := fun pair => some (reduction.queries pair.1)
  recover := fun pair => reduction.recover pair.1
    (pair.2[0]?.getD [])
  rounds := fun _ => 1
  correct := by
    intro input
    simpa only [adaptiveAnswerTrace, List.nil_append,
      List.getElem?_cons_zero,
      Option.getD_some] using reduction.correct input
  roundPolynomial := 1
  rounds_eq := by intro input; simp
  nextProgram := oneRoundNextProgram reduction
  nextProgram_run := by
    intro pair
    simp [oneRoundNextProgram, reduction.queryProgram_run]
  recoveryProgram := oneRoundRecoveryProgram reduction
  recoveryProgram_run := by
    intro pair
    rcases pair with ⟨input, batches⟩
    simp [oneRoundRecoveryProgram,
      reduction.recoveryProgram_run]
  queryBitBound := by
    let one := (optionSome (listBitEncoding queryEncoding)).comp
      reduction.queryProgram
    obtain ⟨bound, hbound⟩ :=
      PolynomialOutputSize.exists_polynomial_majorant one.outputSize
    refine ⟨bound, ?_⟩
    intro input rounds _
    simpa only [one, Program.comp_run, optionSome_run,
      reduction.queryProgram_run] using hbound input
  responseBitBound := by
    have hanswers := oracleSize.listMap.comp
      reduction.queryProgram.outputSize
    obtain ⟨bound, hbound⟩ :=
      PolynomialOutputSize.exists_polynomial_majorant hanswers
    refine ⟨2 * bound + 4, ?_⟩
    intro input rounds hround
    have hround' : rounds ≤ 1 := by simpa using hround
    interval_cases rounds
    · simp [adaptiveAnswerTrace, listBitEncoding_size,
        listEncodingTokenCount]
    · have hlist :
          (listBitEncoding answerEncoding).size
              ((reduction.queries input).map oracle) ≤
            bound.eval (sourceEncoding.size input) := by
        simpa only [Function.comp_def,
          reduction.queryProgram_run] using hbound input
      have hsize := nestedListBitEncoding_size_append_one
        answerEncoding [] ((reduction.queries input).map oracle)
      simp only [List.nil_append] at hsize
      have hempty :
          (listBitEncoding (listBitEncoding answerEncoding)).size [] = 2 := rfl
      rw [hempty] at hsize
      simp only [adaptiveAnswerTrace, List.nil_append]
      rw [hsize]
      simp only [Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_ofNat]
      omega

end SymPlGH.Reduction.Exact
