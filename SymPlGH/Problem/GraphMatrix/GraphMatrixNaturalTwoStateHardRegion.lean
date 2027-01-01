module

public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveTwoStateSharpHardness
public import SymPlGH.Problem.GraphMatrix.GraphMatrixOneZeroTwoStateSharpHardness

/-!
# Hard region of a natural symmetric two-state graph matrix

The positive and one-zero-diagonal charts combine into one support
criterion. A positive off-diagonal entry connects the two states;
one positive diagonal gives a nonbipartite support component. The
nonzero determinant condition excludes the rank-one case.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Reduction.Exact
open SymPlGH.Statement

/-- Sharp hardness in the checked ordinary graph-matrix model for a
fixed symmetric natural two-state table. -/
def NaturalTwoStateStructuredSharpPHard
    (a b c : ℕ) : Prop :=
  ∀ problem : CountingProblem,
    Nonempty (StructuredFiniteQuery
      bitstringEncoding bitEncoding
      natBitEncoding natBitEncoding
      problem.count (value (positiveTwoStateMatrix a b c)))

/-- A connected nonbipartite two-state support with nonzero
determinant has a costed source-only nonadaptive hardness reduction.
The statement covers full positive support and exactly one zero
diagonal; loops, repeated edges and isolates remain valid inputs. -/
theorem naturalTwoStateStructuredSharpPHard_of_hardRegion
    (a b c : ℕ) (hb : 0 < b)
    (hdiag : 0 < a ∨ 0 < c)
    (hrank : a * c ≠ b * b) :
    NaturalTwoStateStructuredSharpPHard a b c := by
  by_cases ha0 : a = 0
  · have hc : 0 < c := by
      rcases hdiag with ha | hc
      · omega
      · exact hc
    exact one_zero_two_state_structured_sharp_p_hard
      a b c hb (Or.inl ⟨ha0, hc⟩)
  · have ha : 0 < a := Nat.pos_of_ne_zero ha0
    by_cases hc0 : c = 0
    · exact one_zero_two_state_structured_sharp_p_hard
        a b c hb (Or.inr ⟨hc0, ha⟩)
    · have hc : 0 < c := Nat.pos_of_ne_zero hc0
      exact positive_two_state_structured_sharp_p_hard
        a b c ha hb hc hrank

end SymPlGH.Problem.GraphMatrix
