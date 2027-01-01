module

public import SymPlGH.Structure.Fields
public import SymPlGH.Structure.Rectangular.ProfileNecessity
public import SymPlGH.Structure.Rectangular.RankTest
public import SymPlGH.Structure.Lift.SortedReduction
public import SymPlGH.Structure.Cross.OrdinaryTranslation
public import SymPlGH.Structure.Sheet.ForwardTheorem
public import SymPlGH.Structure.Sheet.ReverseSorted

/-!
# The two structure fields

Theorem B: the fields `ordinaryStructure` and
`sortedStructure` of `Frontier`, from the lift reduction (Lemma 20.5), both
zero-sheet transfers (Corollary 4.6 and Theorem 25.5), the rank test (Theorem 19.7), the necessity of the
profile law (Theorem 20.2) and the grid structure (Theorem 24.2).
-/

@[expose] public section

namespace SymPlGH.Assembly

open PlanarCounting.Statement SymPlGH.GHStatement

/-- Theorem B, ordinary mode: a nonempty zero-free
symmetric matrix is hard or has a sheet with transfers both ways. -/
theorem ordinaryStructure : ∀ {q : ℕ} (P : Presentation q), Nonempty (Fin q) →
    (∀ i j, P.interaction.table i j ≠ 0) →
    IsTuringHard P ∨ ∃ S : EdgeProblem, S.IsSheet ∧
      (HasPolynomialTimeAlgorithm S.member.2 → HasPolynomialTimeAlgorithm P) ∧
      (IsTuringHard S.member.2 → IsTuringHard P) :=
  ordinaryStructure_of liftReduction zeroSheetForward zeroSheetReverse rectangularRank
    SymPlGH.Structure.Rectangular.profileNecessity gridStructure

/-- Theorem B, sorted mode: the same for a zero-free
rectangular edge. -/
theorem sortedStructure : ∀ {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K),
    0 < l → 0 < r → (∀ i j, B i j ≠ 0) →
    IsTuringHard (EdgeProblem.sorted F B).member.2 ∨ ∃ S : EdgeProblem, S.IsSheet ∧
      (HasPolynomialTimeAlgorithm S.member.2 →
        HasPolynomialTimeAlgorithm (EdgeProblem.sorted F B).member.2) ∧
      (IsTuringHard S.member.2 → IsTuringHard (EdgeProblem.sorted F B).member.2) :=
  sortedStructure_of liftReduction zeroSheetForward zeroSheetReverse rectangularRank
    SymPlGH.Structure.Rectangular.profileNecessity gridStructure

end SymPlGH.Assembly
