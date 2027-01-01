module

public import SymPlGH.Bridge.Compact.CompactCanonicalGeneratedCandidateProgram
public import SymPlGH.Core.ExactPivotCompactInsert
public import SymPlGH.Bridge.Compact.CompactCandidatePrefixPositions
public import SymPlGH.Core.Finite.FiniteGeneratorFeatureRound
public import SymPlGH.Core.BoundedMonomialMatrixAction
public import SymPlGH.Core.ExactPivotSearch
public import SymPlGH.Bridge.CoordinateOrderedPivotFoldCorrect
public import SymPlGH.Complexity.PolynomialBound
public import SymPlGH.Bridge.Compact.CompactActualPivotFoldPrefix
public import SymPlGH.Bridge.Compact.CompactGeneratedPivotFoldTime
public import SymPlGH.Bridge.PositiveWordTestedFeatureSquareSize
public import SymPlGH.Bridge.Compact.CompactCanonicalCapPolynomial
/-!
# Costed empty-word seed insertion from unary degree

The physical candidate machine receives the empty raw compact state
and the empty generator word, both printed by constant structured
programs. A fixed monomial cap in the complete generated-source
candidate word covers its sole initial witnessed state. The program
returns the exact algebraic seed state and canonical seed transcript
entry for any correct supplied action table.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- The program inserting the empty-word seed from the unary degree. -/
noncomputable def canonicalCompactSeedProgram
    {d : ℕ} (P : Presentation d)
    [BEq P.K] [LawfulBEq P.K] [DecidableEq P.K]
    {X A : Type} [Fintype X] [DecidableEq X]
    [Fintype A] [DecidableEq A] [BEq A] [LawfulBEq A]
    (aEncoding : BitEncoding A)
    (generators : A → Matrix X X P.K)
    (boundConstant exponent : ℕ) :
    Program ℕ
      (RawCompactAcceptedState (List A) P.K ×
        RawCompactTranscriptEntry (List A) P.K)
      unaryNatBitEncoding
      (prodBitEncoding
        (rawCompactAcceptedStateEncoding
          (listBitEncoding aEncoding) P.bitEncoding)
        (rawCompactTranscriptEntryEncoding
          (listBitEncoding aEncoding) P.bitEncoding)) := by
  let U := unaryNatBitEncoding
  let State := rawCompactAcceptedStateEncoding
    (listBitEncoding aEncoding) P.bitEncoding
  let Word := listBitEncoding aEncoding
  let empty : Program _ _ U State :=
    constant U State (([], ([], [])) :
      RawCompactAcceptedState (List A) P.K)
  let word : Program _ _ U Word :=
    constant U Word []
  exact (canonicalCompactGeneratedCandidateProgram P aEncoding
    generators boundConstant exponent).comp
      ((Program.identity U).fanout (empty.fanout word))

/-- The seed program computes the canonical compact seed. -/
@[simp] theorem canonicalCompactSeedProgram_run
    {d : ℕ} (P : Presentation d)
    [BEq P.K] [LawfulBEq P.K] [DecidableEq P.K]
    {X A : Type} [Fintype X] [DecidableEq X]
    [Fintype A] [DecidableEq A] [BEq A] [LawfulBEq A]
    (aEncoding : BitEncoding A)
    (generators : A → Matrix X X P.K)
    (boundConstant exponent degree : ℕ) :
    (canonicalCompactSeedProgram P aEncoding generators
      boundConstant exponent).run degree =
      (canonicalCompactGeneratedCandidateProgram P aEncoding
        generators boundConstant exponent).run
          (degree, (([], ([], [])), ([] : List A))) := by
  rfl

end SymPlGH.Bridge
