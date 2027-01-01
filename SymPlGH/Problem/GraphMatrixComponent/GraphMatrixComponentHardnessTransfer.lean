module

public import SymPlGH.Problem.GraphMatrixComponent.GraphMatrixComponentPublicRecovery
public import SymPlGH.Bridge.Challenge.ChallengeArithmeticEncoding
public import SymPlGH.Reduction.EncodedFiniteQuery
public import Mathlib.Tactic
public import SymPlGH.Reduction.StructuredFiniteQueryComposition

/-!
# Hardness transfer from arbitrary to connected graph inputs

The source theorem for a fixed nonnegative graph matrix is naturally
stated on arbitrary graphs. The checked component printer and exact
field product turn that source into one on positive connected graphs.
This theorem names the fixed-matrix hardness premise explicitly; it
does not assume or prove the Bulatov–Grohe classification.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

/-- An exact fixed-matrix hard source on the checked public graph
input type, with standard polynomial-time structured reductions. -/
def GraphMatrixStructuredSharpPComplete
    {d : ℕ} (P : Presentation d)
    (M : Fin d → Fin d → P.K) : Prop :=
  ∀ problem : CountingProblem,
    Nonempty (StructuredFiniteQuery
      bitstringEncoding bitEncoding
      natBitEncoding P.bitEncoding
      problem.count (value M))

end SymPlGH.Problem.GraphMatrix
