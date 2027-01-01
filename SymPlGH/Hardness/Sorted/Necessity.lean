module

public import SymPlGH.FiniteType.ReturnExport

/-!
# Sorted necessity from the neutral entrance and the pump exclusion

Section 28. For a sorted sheet take the full period
`P.period` of a lift `P` (`SymPlGH.FiniteType.SheetAlgebra`). Under
nonhardness, failure of physical FRT gives an actual neutral pump on the
row shore at that period (Corollary 26.8, stated as
`SortedNeutralPump`, proved from `UnaryTestOfNonhard` by
`sortedNeutralPump_of_unaryTest`). Theorem 28.1 excludes such a pump at
exactly this period (`SortedNoPump`). Hence nonhardness implies FRT:
`sortedNecessity_of` has the type of `Frontier.sortedNecessity` at
`FRT := EdgeProblem.FRT`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement

/-- **The pump exclusion** (Theorem 28.1, proposition): a nonhard
sorted sheet has no actual neutral pump on the row shore at the full
period of any of its lifts. -/
def SortedNoPump : Prop :=
  ∀ {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    (P : PeriodicLift fun x y => F.complexEmbedding (B x y)),
    ¬ IsTuringHard (EdgeProblem.sorted F B).member.2 → ¬ HasActualSortedPump F B P.period

/-- **Sorted necessity** (for Theorem 29.1), with the type of
`Frontier.sortedNecessity` at `FRT := EdgeProblem.FRT`. -/
theorem sortedNecessity_of (entry : SortedNeutralPump) (noPump : SortedNoPump) :
    ∀ {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K),
      (EdgeProblem.sorted F B).IsSheet →
      ¬ IsTuringHard (EdgeProblem.sorted F B).member.2 → EdgeProblem.FRT (.sorted F B) := by
  intro l r F B sheet notHard
  obtain ⟨P⟩ := sheet
  by_contra infinite
  exact noPump F B P notHard (entry F B P notHard infinite)

/-- Sorted necessity from the unary test of Theorem 26.1 (`UnaryTestOfNonhard`)
and the pump exclusion. -/
theorem sortedNecessity_of_unaryTest (unaryTest : UnaryTestOfNonhard) (noPump : SortedNoPump) :
    ∀ {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K),
      (EdgeProblem.sorted F B).IsSheet →
      ¬ IsTuringHard (EdgeProblem.sorted F B).member.2 → EdgeProblem.FRT (.sorted F B) :=
  sortedNecessity_of (sortedNeutralPump_of_unaryTest unaryTest) noPump

end SymPlGH.Hardness.Sorted
