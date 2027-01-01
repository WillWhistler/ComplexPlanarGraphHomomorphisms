module

public import SymPlGH.Evaluation.Parity.Export
public import SymPlGH.Paper.Witnesses.PinnedInputs

/-!
# Pinned evaluation of ordinary sheets with all odd moments zero: the statement

Pinned one-face evaluation of ordinary sheets with all odd moments zero, for the one-face theorem of
Section 48. Let `M` be an ordinary sheet
at finite raw type whose normalized lift `D(x, y) = c β_x β_y H(i x, i y)` (core diagonal one) has
order at least two and all odd moments zero. Its sorted sheet of Section 16 is
given by a unitary `G` with column sums one and the triangle identities, `Λ = √n G`, and the
sorted edge `B(x, α) = β_x² Λ(i x, α)` over an exact field, as produced by
`exists_sortedSheet`.

The claim: if the sorted sheet has pinned one-face evaluation, then so has `M`. The proof draws
paths just inside the prescribed face through every selected pin corner, pairing the pins of
odd degree, applies the Eulerian replacement of Section 16 with that face white, keeps
the physical colour at every pin, and corrects the pinned degrees by powers of `β`.
-/

@[expose] public section

namespace SymPlGH.Paper.Witnesses

open SymPlGH.Assembly SymPlGH.Hardness.Ordinary SymPlGH.Evaluation.Parity
open SymPlGH.ProjectingSpider SymPlGH.GHStatement PlanarCounting.Statement
open scoped Matrix BigOperators

/-- **Pinned evaluation of an ordinary sheet with all odd moments zero** (Section 48):
for an ordinary sheet at finite raw type whose normalized lift `L` has order at least two and
vanishing odd moments, and for any sorted sheet `B(x, α) = β_x² Λ(i x, α)` of Section 16 built from a unitary `G`
with unit column sums and the triangle identities, `Λ = √n G`, pinned one-face evaluation of the sorted sheet
gives pinned one-face evaluation of the ordinary sheet. -/
def PinnedEvenMomentsTransfer : Prop :=
  ∀ {q : ℕ} (P : Presentation q) (L : OrdLift P), (∀ a, L.core a a = 1) → 2 ≤ L.order →
    OddMomentsVanish L → (EdgeProblem.ordinary P).FRT →
    ∀ (G Λ : Matrix (Fin L.order) (Fin L.order) ℂ) (F : ExactFieldPresentation)
      (B : Fin q → Fin L.order → F.K),
      Λ = (Real.sqrt L.order : ℂ) • G → Gᴴ * G = 1 → (∀ r, ∑ c, G c r = 1) →
      TriangleLaw L.core G →
      (∀ x α, F.complexEmbedding (B x α) = L.rowPhase x ^ 2 * Λ (L.rowClass x) α) →
      PinnedSheetEvaluation (EdgeProblem.sorted F B) →
      PinnedSheetEvaluation (EdgeProblem.ordinary P)

end SymPlGH.Paper.Witnesses
