module

public import SymPlGH.Evaluation.Parity.Moments
public import SymPlGH.Hardness.Ordinary.OrderOne
public import SymPlGH.Problem.Projecting.ProjectingSpiderUnitary

/-!
# The reverse FRT implication of Lemma 45.1 and Theorem 16.8

Lemma 45.1 and Theorem 16.8: for the reverse implication of finite type, take connected
ordinary gadgets with two distinct marks of degree `L`. Either an inner odd
degree gives zero or the graph is Eulerian. The same construction gives its
open class tensor since the marked sectors are on the white exterior. Pull
back at both marks, where `β_x^L = 1`. Sorted finite type therefore gives
finitely many physical rays at this test, which suffices by Theorem 7.1.

`AllEvenSortedReverse`: at an ordinary lift with core diagonal one, order at
least two and all odd moments vanishing, a sorted sheet
`B(x, α) = μ β_x² G(i(x), α)` with `G` unitary, of column sums one and
satisfying the triangle law of the core, has FRT only if the ordinary sheet
has. The nonzero scalar `μ` is the external scalar of the sorted matrix: it
contains the factor `√n` of `Λ = √n G` and the scalar of the presentation,
which a code of the ordinary sheet determines only up to a root of unity.
-/

@[expose] public section

namespace SymPlGH.Decision.Branch

open SymPlGH.Assembly SymPlGH.Hardness.Ordinary SymPlGH.Evaluation.Parity
open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.ProjectingSpider
open scoped Matrix BigOperators

/-- **Sorted FRT gives ordinary FRT in the all-even case** (for Theorem 16.8). -/
def AllEvenSortedReverse : Prop :=
  ∀ {q : ℕ} (P : Presentation q) (L : OrdLift P), (∀ a, L.core a a = 1) → 2 ≤ L.order →
    OddMomentsVanish L →
    ∀ (G : Matrix (Fin L.order) (Fin L.order) ℂ) (μ : ℂ) (F : ExactFieldPresentation)
      (B : Fin q → Fin L.order → F.K),
      μ ≠ 0 → Gᴴ * G = 1 → (∀ r, ∑ c, G c r = 1) → TriangleLaw L.core G →
      (∀ x α, F.complexEmbedding (B x α) = μ * L.rowPhase x ^ 2 * G (L.rowClass x) α) →
      (EdgeProblem.sorted F B).IsSheet → (EdgeProblem.sorted F B).FRT →
      (EdgeProblem.ordinary P).FRT

end SymPlGH.Decision.Branch
