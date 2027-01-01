module

public import SymPlGH.Bridge.Compact.CompactCanonicalCappedAllRoundsProgram
public import SymPlGH.Bridge.Compact.CompactCanonicalRoundUpdateProgram
public import SymPlGH.Bridge.Compact.CompactSuppliedReplayInputBudget
public import SymPlGH.Bridge.Compact.CompactCandidatePrefixPositions
public import SymPlGH.Core.ExactPivotCompactInsert
public import SymPlGH.Core.Finite.FiniteGeneratorFeatureRound
public import SymPlGH.Core.BoundedMonomialMatrixAction
public import SymPlGH.Core.ExactPivotSearch
public import SymPlGH.Bridge.Compact.CompactCanonicalTranscriptFunction
public import SymPlGH.Bridge.Compact.CompactCanonicalCapPolynomial
public import SymPlGH.Bridge.Compact.CompactSuppliedRoundRawPrefixSize
public import SymPlGH.Bridge.Compact.CompactCanonicalCandidateThreadFoldSemantics
public import SymPlGH.Complexity.PolynomialGrowthAlgebra
public import SymPlGH.Bridge.Compact.CompactCanonicalSeedProgram
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget

/-!
# One standard-TM2 compact builder from unary degree

This program prints the empty-word seed packet, prints an outer
monomial cap from the complete unary degree word, runs all adaptive
candidate rounds under the cap, and returns the final raw accepted
state. The cap constants are fixed parameters of the finite
presented palette. Exactness on a supplied action table is proved
after the definition; no table-recognition claim is involved.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- The polynomial-time program sending `degree` to the final component of the capped all-rounds
    run started from the seed for `degree`, with cap `outerConstant * (unaryNatBitEncoding.size
    degree + 1) ^ outerExponent`. -/
noncomputable def canonicalCompactFullBuilderProgram
    {d : ℕ} (P : Presentation d)
    [BEq P.K] [LawfulBEq P.K] [DecidableEq P.K]
    {X A : Type} [Fintype X] [DecidableEq X]
    [Fintype A] [DecidableEq A] [BEq A] [LawfulBEq A]
    (aEncoding : BitEncoding A)
    (generators : A → Matrix X X P.K)
    (seedConstant seedExponent
      candidateConstant candidateExponent
      roundConstant roundExponent
      outerConstant outerExponent : ℕ) :
    Program ℕ (RawCompactAcceptedState (List A) P.K)
      unaryNatBitEncoding
      (rawCompactAcceptedStateEncoding
        (listBitEncoding aEncoding) P.bitEncoding) := by
  let Raw := rawCompactAcceptedStateEncoding
    (listBitEncoding aEncoding) P.bitEncoding
  let Entry := rawCompactTranscriptEntryEncoding
    (listBitEncoding aEncoding) P.bitEncoding
  let State := canonicalCompactRoundSourceEncoding P aEncoding
  let Capped := cappedThreadStateEncoding State
  let seed : Program ℕ _ unaryNatBitEncoding
      (prodBitEncoding Raw Entry) :=
    canonicalCompactSeedProgram P aEncoding generators
      seedConstant seedExponent
  let seedRaw : Program ℕ _ unaryNatBitEncoding Raw :=
    (projectFirst Raw Entry).comp seed
  let state : Program ℕ _ unaryNatBitEncoding State :=
    (Program.identity unaryNatBitEncoding).fanout seedRaw
  let cap : Program ℕ ℕ unaryNatBitEncoding
      unaryNatBitEncoding :=
    physicalMonomialBudget unaryNatBitEncoding
      outerConstant outerExponent
  let capped : Program ℕ _ unaryNatBitEncoding Capped :=
    (canonicalCompactCappedAllRoundsProgram P aEncoding
      generators candidateConstant candidateExponent
      roundConstant roundExponent).comp (cap.fanout state)
  let uncapped : Program ℕ _ unaryNatBitEncoding State :=
    (projectSecond unaryNatBitEncoding State).comp capped
  exact (projectSecond unaryNatBitEncoding Raw).comp uncapped

/-- The full builder program computes the canonical full builder output. -/
@[simp] theorem canonicalCompactFullBuilderProgram_run
    {d : ℕ} (P : Presentation d)
    [BEq P.K] [LawfulBEq P.K] [DecidableEq P.K]
    {X A : Type} [Fintype X] [DecidableEq X]
    [Fintype A] [DecidableEq A] [BEq A] [LawfulBEq A]
    (aEncoding : BitEncoding A)
    (generators : A → Matrix X X P.K)
    (seedConstant seedExponent
      candidateConstant candidateExponent
      roundConstant roundExponent
      outerConstant outerExponent degree : ℕ) :
    (canonicalCompactFullBuilderProgram P aEncoding generators
      seedConstant seedExponent candidateConstant
      candidateExponent roundConstant roundExponent
      outerConstant outerExponent).run degree =
      let seed := (canonicalCompactSeedProgram P aEncoding
        generators seedConstant seedExponent).run degree
      let cap := outerConstant *
        (unaryNatBitEncoding.size degree + 1) ^ outerExponent
      ((canonicalCompactCappedAllRoundsProgram P aEncoding
        generators candidateConstant candidateExponent
        roundConstant roundExponent).run
          (cap, (degree, seed.1))).2.2 := by
  change
    ((canonicalCompactCappedAllRoundsProgram P aEncoding
      generators candidateConstant candidateExponent
      roundConstant roundExponent).run
        ((physicalMonomialBudget unaryNatBitEncoding
          outerConstant outerExponent).run degree,
         (degree,
          ((canonicalCompactSeedProgram P aEncoding generators
            seedConstant seedExponent).run degree).1))).2.2 = _
  rw [physicalMonomialBudget_run]

end SymPlGH.Bridge
