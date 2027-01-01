module

public import SymPlGH.Problem.Nonplanar.NonplanarCSPCandidatePairs
public import SymPlGH.Bridge.Challenge.ChallengeFieldListSum
public import SymPlGH.Complexity.Structured.FramedListLookup

/-!
# Weighted class sum after interpolation

Given distinct source/target pairs, target candidate nodes, and a list
of recovered class counts in node order, look up the count for each
target, multiply by its source value, and sum the terms. Missing keys
or short count rows return zero. Every stage is a standard
polynomial-time TM2 program over the fixed presented field.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped Classical
open SymPlGH.Statement
open SymPlGH.Bridge
open SymPlGH.Complexity.Structured

/-- The final weighted sum from concrete candidate and count lists. -/
noncomputable def postInterpolationWeightedSumProgram
    {d : ℕ} (P : Presentation d) :
    Program
      ((List P.K × List P.K) × List (P.K × P.K)) P.K
      (prodBitEncoding
        (prodBitEncoding
          (listBitEncoding (valueBitEncoding P))
          (listBitEncoding (valueBitEncoding P)))
        (listBitEncoding
          (prodBitEncoding (valueBitEncoding P)
            (valueBitEncoding P))))
      (valueBitEncoding P) := by
  classical
  let V := valueBitEncoding P
  let listV := listBitEncoding V
  let pairV := prodBitEncoding V V
  let context := prodBitEncoding listV listV
  let input := prodBitEncoding context pairV
  let rows : Program ((List P.K × List P.K) × (P.K × P.K))
      (List P.K × List P.K) input context :=
    projectFirst context pairV
  let pair : Program ((List P.K × List P.K) × (P.K × P.K))
      (P.K × P.K) input pairV :=
    projectSecond context pairV
  let source : Program ((List P.K × List P.K) × (P.K × P.K))
      P.K input V :=
    (projectFirst V V).comp pair
  let target : Program ((List P.K × List P.K) × (P.K × P.K))
      P.K input V :=
    (projectSecond V V).comp pair
  let count := (firstValueForKey V V 0).comp
    (target.fanout rows)
  let term := (bitizedFieldMultiplicationProgram P).comp
    (source.fanout count)
  exact (bitizedFieldListSumProgram P).comp
    (retainedWordRow term)

/-- The weighted sum program sums, over the pairs, the first entry times the answer at the position
    of the second entry among the nodes (zero if absent). -/
@[simp] theorem postInterpolationWeightedSumProgram_run
    {d : ℕ} (P : Presentation d)
    (nodes answers : List P.K)
    (pairs : List (P.K × P.K)) :
    (postInterpolationWeightedSumProgram P).run
        ((nodes, answers), pairs) =
      (pairs.map fun pair =>
        pair.1 * answers[nodes.idxOf pair.2]?.getD 0).sum := by
  classical
  simp [postInterpolationWeightedSumProgram]

end SymPlGH.Problem
