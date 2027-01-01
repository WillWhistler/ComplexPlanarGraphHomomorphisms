module

public import SymPlGH.Paper.Section16BothWaysClauses

/-!
# Theorem 16.8 (finite type passes in both directions), as printed

The closing sentence of Theorem 16.8 has two clauses, both under the vanishing of the moments of
`D` at odd degrees: `D` has finite type if and only if the slices of `H` commute and the condition
on `B` of (b) holds for a dual; and, when the slices commute, that condition holds for one dual if
and only if it holds for every dual. A dual is a matrix in the star–triangle relation with `H`;
one exists when the slices commute (Lemma 16.4).

* `finiteType_bothWays_clauses_full`: **Theorem 16.8**, (a), (b) and the closing sentence, with
  "for one dual" and "for every dual" as an existential and a universal statement over the duals.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.FiniteTypeBothWays

open SymPlGH.Paper.StarTriangle
open SymPlGH.Assembly SymPlGH.Hardness.Ordinary SymPlGH.Evaluation.Parity SymPlGH.FiniteType
open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.ProjectingSpider
open scoped Matrix BigOperators

variable {q : ℕ} {P : Presentation q} (L : OrdLift P)

/-- **Theorem 16.8 (finite type passes in both directions)**, as printed. Let the factor `H` have
order at least two and unit diagonal, and for a dual `Λ` of `H` (a matrix in the star–triangle
relation with `H`) let `B(x, α) = θ_x² Λ(a_x, α)`.

* (a) If `D` has finite type, then the slices of `H` commute, and for every dual `Λ` the matrix
  `B` is, as a bipartite matrix, a twinned Hadamard matrix of finite type.
* (b) Let the moments of `D` vanish at odd degrees. If `Λ` is a dual for which `B` is, as a
  bipartite matrix, a twinned Hadamard matrix of finite type, then `D` has finite type.

So, when the moments of `D` vanish at odd degrees, `D` has finite type if and only if the slices of
`H` commute and the condition on `B` of (b) holds for a dual; and when the slices commute, that
condition holds for one dual if and only if it holds for every dual. -/
theorem finiteType_bothWays_clauses_full (hdiag : ∀ a, L.core a a = 1) (h2 : 2 ≤ L.order) :
    ((EdgeProblem.ordinary P).FRT →
      (∀ a b, Commute (slice L.core a) (slice L.core b)) ∧
      ∀ Λ : Matrix (Fin L.order) (Fin L.order) ℂ, StarTriangleRel L.core Λ →
        DualCondition L Λ ∧
        ∀ (F : ExactFieldPresentation) (B : Fin q → Fin L.order → F.K),
          (∀ x α, F.complexEmbedding (B x α) = L.rowPhase x ^ 2 * Λ (L.rowClass x) α) →
          (EdgeProblem.sorted F B).IsSheet ∧ (EdgeProblem.sorted F B).FRT) ∧
    (OddMomentsVanish L → ∀ Λ : Matrix (Fin L.order) (Fin L.order) ℂ,
      StarTriangleRel L.core Λ → DualCondition L Λ → (EdgeProblem.ordinary P).FRT) ∧
    (OddMomentsVanish L →
      ((EdgeProblem.ordinary P).FRT ↔
        (∀ a b, Commute (slice L.core a) (slice L.core b)) ∧
          ∃ Λ, StarTriangleRel L.core Λ ∧ DualCondition L Λ) ∧
      ((∀ a b, Commute (slice L.core a) (slice L.core b)) →
        ((∃ Λ, StarTriangleRel L.core Λ ∧ DualCondition L Λ) ↔
          ∀ Λ : Matrix (Fin L.order) (Fin L.order) ℂ,
            StarTriangleRel L.core Λ → DualCondition L Λ))) := by
  obtain ⟨ha, hb, hiff, hpair⟩ := finiteType_bothWays_clauses_core L hdiag h2
  refine ⟨ha, hb, fun hodd => ⟨hiff hodd, fun hcomm => ⟨?_, fun hall => ?_⟩⟩⟩
  · rintro ⟨Λ, hrel, hc⟩ Λ' hrel'
    exact (hpair hodd Λ Λ' hrel hrel').mp hc
  · obtain ⟨Λ, hrel⟩ := (starTriangle L.core h2 (triangleDataOfLift L hdiag).symmetric
      (triangleDataOfLift L hdiag).diagonal_one
      (fun a b => norm_of_mul_star ((triangleDataOfLift L hdiag).entry_unit a b))
      (triangleDataOfLift L hdiag).row_hadamard).1.mp hcomm
    exact ⟨Λ, hrel, hall Λ hrel⟩

end SymPlGH.Paper.FiniteTypeBothWays
