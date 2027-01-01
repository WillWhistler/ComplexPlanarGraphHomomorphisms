module

public import SymPlGH.Paper.FiniteTypeBothWays

/-!
# Finite type passes in both directions, with the slices (Theorem 16.8)

Theorem 16.8 of the paper as printed: let the moments of `D` vanish at odd
degrees. Then `D` has finite type if and only if the slices of `H` commute and,
for a dual `Λ` of `H`, the matrix `B(x, α) = θ_x² Λ(a_x, α)` is, as a bipartite
matrix, a twinned Hadamard matrix of finite type; and the condition on `B`
holds for one dual if and only if it holds for every dual.

Here `B` is read in an exact presentation, and the condition on `B` for a dual
`Λ` is `SortedCondition L Λ`: some exact presentation of `B` is a twinned
Hadamard matrix of the bipartite kind (`IsSheet`) of finite type. By
`finiteType_bothWays` the same then holds for every exact presentation of `B`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.FiniteTypeBothWays

open SymPlGH.Paper.StarTriangle
open SymPlGH.Assembly SymPlGH.Hardness.Ordinary SymPlGH.Evaluation.Parity SymPlGH.FiniteType
open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.ProjectingSpider
open scoped Matrix BigOperators

variable {q : ℕ} {P : Presentation q} (L : OrdLift P)

/-- The condition on `B(x, α) = θ_x² Λ(a_x, α)` for a dual `Λ`: an exact
presentation of `B` is a twinned Hadamard matrix of the bipartite kind of
finite type. -/
def SortedCondition (Λ : Matrix (Fin L.order) (Fin L.order) ℂ) : Prop :=
  ∃ (F : ExactFieldPresentation) (B : Fin q → Fin L.order → F.K),
    (∀ x α, F.complexEmbedding (B x α) = L.rowPhase x ^ 2 * Λ (L.rowClass x) α) ∧
    (EdgeProblem.sorted F B).IsSheet ∧ (EdgeProblem.sorted F B).FRT

/-- At finite type the printed slices of the factor commute (Lemma 16.3). -/
theorem slices_commute_of_frt (hdiag : ∀ a, L.core a a = 1)
    (frt : (EdgeProblem.ordinary P).FRT) (a b : Fin L.order) :
    Commute (slice L.core a) (slice L.core b) := by
  have symm : ∀ a b, L.core a b = L.core b a := (triangleDataOfLift L hdiag).symmetric
  have h := commute_of_ordinaryFRT L hdiag frt a b
  change Commute (triangleSlice L.core (rootOrder L.order) a)
    (triangleSlice L.core (rootOrder L.order) b) at h
  rwa [triangleSlice_eq_map_star L.core symm a, triangleSlice_eq_map_star L.core symm b,
    commute_map_star_iff] at h

/-- **Theorem 16.8** (finite type passes in both directions). Let the moments of
the ordinary sheet `D` vanish at odd degrees, its factor `H` have order at least
two and unit diagonal. Then `D` has finite type if and only if the slices of `H`
commute and, for a dual `Λ` of `H`, the matrix `B(x, α) = θ_x² Λ(a_x, α)` is a
twinned Hadamard matrix of the bipartite kind of finite type; equally, if and
only if the slices commute and this holds for every dual; and the condition on
`B` holds for one dual if and only if it holds for every dual. -/
theorem finiteType_iff_slices_dual (hdiag : ∀ a, L.core a a = 1) (h2 : 2 ≤ L.order)
    (hodd : OddMomentsVanish L) :
    ((EdgeProblem.ordinary P).FRT ↔
      (∀ a b, Commute (slice L.core a) (slice L.core b)) ∧
        ∃ Λ, IsDual L.core Λ ∧ SortedCondition L Λ) ∧
    ((EdgeProblem.ordinary P).FRT ↔
      (∀ a b, Commute (slice L.core a) (slice L.core b)) ∧
        ∀ Λ, IsDual L.core Λ → SortedCondition L Λ) ∧
    (∀ Λ Λ', IsDual L.core Λ → IsDual L.core Λ' →
      (SortedCondition L Λ ↔ SortedCondition L Λ')) := by
  have symm : ∀ a b, L.core a b = L.core b a := (triangleDataOfLift L hdiag).symmetric
  have unit : ∀ a b, ‖L.core a b‖ = 1 := fun a b =>
    norm_of_mul_star ((triangleDataOfLift L hdiag).entry_unit a b)
  have each : ∀ Λ, IsDual L.core Λ → ((EdgeProblem.ordinary P).FRT ↔ SortedCondition L Λ) :=
    fun Λ hΛ => (finiteType_bothWays L hdiag h2 hodd Λ hΛ).1
  have dual_of : (∀ a b, Commute (slice L.core a) (slice L.core b)) → ∃ Λ, IsDual L.core Λ :=
    (starTriangle L.core h2 symm hdiag unit L.hadamard).2
  refine ⟨⟨fun frt => ?_, fun ⟨_, Λ, hΛ, hc⟩ => (each Λ hΛ).mpr hc⟩,
    ⟨fun frt => ⟨slices_commute_of_frt L hdiag frt, fun Λ hΛ => (each Λ hΛ).mp frt⟩,
      fun ⟨hc, hall⟩ => ?_⟩,
    fun Λ Λ' hΛ hΛ' => (each Λ hΛ).symm.trans (each Λ' hΛ')⟩
  · have hc := slices_commute_of_frt L hdiag frt
    obtain ⟨Λ, hΛ⟩ := dual_of hc
    exact ⟨hc, Λ, hΛ, (each Λ hΛ).mp frt⟩
  · obtain ⟨Λ, hΛ⟩ := dual_of hc
    exact (each Λ hΛ).mpr (hall Λ hΛ)

end SymPlGH.Paper.FiniteTypeBothWays
