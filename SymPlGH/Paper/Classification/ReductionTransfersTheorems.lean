module

public import SymPlGH.Paper.Classification.ReductionTransfers
public import SymPlGH.Paper.Classification.Theorems

/-!
# The transfers of Theorem B (3)

By Theorem B (3) the problems of a block in normal form and of a Hadamard part
of it reduce to each other; by Section 2.3 each of the two problems is then in
FP if the other is, and `#P`-hard if the other is.
-/

@[expose] public section

namespace SymPlGH.Classification

open PlanarCounting.Statement SymPlGH.GHStatement

/-- **Theorem B (3), last sentence.** For every normal form of a block and
every Hadamard part `D` of it, each of the problems of the block and of `D`
is in FP if the other is, and `#P`-hard if the other is. For a bipartite block
the problems are those of the symmetric matrices `double B` and `double D`. -/
theorem theoremB3_transfers :
    (∀ (q : ℕ) (P : Presentation q), 0 < q → (∀ x y, P.denotation.table x y ≠ 0) →
      ∀ (F : NormalForm P.denotation.table) (n : ℕ) (Q : Presentation n),
        Nonempty (HadamardPart F Q.denotation.table) →
        (HasPolynomialTimeAlgorithm P ↔ HasPolynomialTimeAlgorithm Q) ∧
          (IsTuringHard P ↔ IsTuringHard Q)) ∧
    (∀ (l r : ℕ) (B : Fin l → Fin r → Qbar) (P : Presentation (l + r)),
      0 < l → 0 < r → (∀ x y, B x y ≠ 0) → P.denotation.table = double B →
      ∀ (F : BipartiteNormalForm B) (l' r' : ℕ) (D : Fin l' → Fin r' → Qbar)
        (Q : Presentation (l' + r')),
        Q.denotation.table = double D → Nonempty (BipartiteHadamardPart F D) →
        (HasPolynomialTimeAlgorithm P ↔ HasPolynomialTimeAlgorithm Q) ∧
          (IsTuringHard P ↔ IsTuringHard Q)) := by
  refine ⟨fun q P hq hz F n Q hS => ?_, fun l r B P hl hr hz h F l' r' D Q hQ hS => ?_⟩
  · obtain ⟨forward, backward⟩ := theorem_b3.1 q P hq hz F n Q hS
    exact Reduces.transfers_of_each_other forward backward
  · obtain ⟨forward, backward⟩ := theorem_b3.2 l r B P hl hr hz h F l' r' D Q hQ hS
    exact Reduces.transfers_of_each_other forward backward

end SymPlGH.Classification
