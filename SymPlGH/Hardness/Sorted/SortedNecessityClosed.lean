module

public import SymPlGH.Hardness.Sorted.ThreadFrameInputs
public import SymPlGH.Hardness.Sorted.PumpOne
public import SymPlGH.Hardness.Sorted.Necessity
public import SymPlGH.Structure.Rectangular.SortedUnaryTest

/-!
# Necessity on sorted sheets

Section 28 with, and.
A nonhard sorted sheet has no actual neutral pump (`sortedNoPump`, the
proposition of Theorem 28.1), from the per-gadget clause of Theorems 28.6 and 29.2
(`ThreadClauseProof.threadClause`). With the unary test of Theorem 26.1
(`Structure.Rectangular.unaryTestOfNonhard`) a nonhard sorted sheet has
finite raw type (`sortedNecessity`).
-/

@[expose] public section

namespace SymPlGH.Hardness.Sorted

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement

/-- **The pump exclusion** (Theorem 28.1, proposition): a nonhard
sorted sheet has no actual neutral pump on the row shore at the full period
of any of its lifts. -/
theorem sortedNoPump : SortedNoPump :=
  sortedNoPump_of_threadClause ThreadClauseProof.threadClause

/-- **Necessity on sorted sheets** (Theorem 29.1): a nonhard
sorted sheet has finite raw type. -/
theorem sortedNecessity : ∀ {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K),
    (EdgeProblem.sorted F B).IsSheet →
    ¬ IsTuringHard (EdgeProblem.sorted F B).member.2 → EdgeProblem.FRT (.sorted F B) :=
  sortedNecessity_of_unaryTest SymPlGH.Structure.Rectangular.unaryTestOfNonhard sortedNoPump

end SymPlGH.Hardness.Sorted
