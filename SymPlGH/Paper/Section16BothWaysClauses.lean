module

public import SymPlGH.Paper.FiniteTypeBothWays
public import SymPlGH.Paper.FacesRingOfFourBowties
public import SymPlGH.Paper.Section16StarTriangleClauses

/-!
# Theorem 16.8 (finite type passes in both directions) with its clauses

A dual of the factor `H` is a matrix in the star–triangle relation (`StarTriangleRel`), with no
condition on its sums (by Lemma 16.4(b) they are `√m`). For a dual `Λ` let `B(x, α) = θ_x² Λ(a_x, α)`.

* (a) `bothWays_a`: if `D` has finite type, the slices of `H` commute, and for every dual `Λ` the matrix
  `B` is, as a bipartite matrix, a twinned Hadamard matrix of finite type (it has an exact
  presentation, and every exact presentation is a sheet of finite type). The vanishing of the odd
  moments is not used.
* (b) `bothWays_b`: if the odd moments vanish and for a dual `Λ` some exact presentation of `B` is a
  sheet of finite type, then `D` has finite type.
* `finiteType_bothWays_clauses`: (a), (b), the equivalence (finite type of `D` if and only if the
  slices commute and the condition on `B` holds for a dual), and the condition holds for one dual if
  and only if it holds for every dual.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.FiniteTypeBothWays

open SymPlGH.Paper.StarTriangle
open SymPlGH.Assembly SymPlGH.Hardness.Ordinary SymPlGH.Evaluation.Parity SymPlGH.FiniteType
open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.ProjectingSpider
open scoped Matrix BigOperators

variable {q : ℕ} {P : Presentation q} (L : OrdLift P)

/-- The condition of Theorem 16.8(b) on a dual `Λ`: `B(x, α) = θ_x² Λ(a_x, α)` has an exact
presentation that is a twinned Hadamard matrix of the bipartite kind, of finite type. -/
def DualCondition (Λ : Matrix (Fin L.order) (Fin L.order) ℂ) : Prop :=
  ∃ (F : ExactFieldPresentation) (B : Fin q → Fin L.order → F.K),
    (∀ x α, F.complexEmbedding (B x α) = L.rowPhase x ^ 2 * Λ (L.rowClass x) α) ∧
    (EdgeProblem.sorted F B).IsSheet ∧ (EdgeProblem.sorted F B).FRT

/-- A matrix in the star–triangle relation with the factor of the sheet is a dual with row and column
sums `√m`. -/
theorem isDual_of_rel (hdiag : ∀ a, L.core a a = 1) {Λ : Matrix (Fin L.order) (Fin L.order) ℂ}
    (hΛ : StarTriangleRel L.core Λ) : IsDual L.core Λ :=
  let T := triangleDataOfLift L hdiag
  hΛ.isDual T.symmetric T.diagonal_one (fun a b => norm_of_mul_star (T.entry_unit a b))
    T.row_hadamard L.order_pos

/-- **Theorem 16.8(a)**, without the vanishing of the odd moments: if `D` has finite type, then the
slices of `H` commute, and for every dual `Λ` of `H` the matrix `B` is, as a bipartite matrix, a
twinned Hadamard matrix of finite type: it has an exact presentation that is a sheet of finite type,
and every exact presentation of it is one. -/
theorem bothWays_a (hdiag : ∀ a, L.core a a = 1) (h2 : 2 ≤ L.order)
    (frt : (EdgeProblem.ordinary P).FRT) :
    (∀ a b, Commute (slice L.core a) (slice L.core b)) ∧
    ∀ Λ : Matrix (Fin L.order) (Fin L.order) ℂ, StarTriangleRel L.core Λ →
      DualCondition L Λ ∧
      ∀ (F : ExactFieldPresentation) (B : Fin q → Fin L.order → F.K),
        (∀ x α, F.complexEmbedding (B x α) = L.rowPhase x ^ 2 * Λ (L.rowClass x) α) →
        (EdgeProblem.sorted F B).IsSheet ∧ (EdgeProblem.sorted F B).FRT := by
  refine ⟨fun a b => ?_, fun Λ hrel => ?_⟩
  · have h := Faces.slices_commute_of_ordinaryFRT L hdiag frt a b
    have e : ∀ c, (triangleDataOfLift L hdiag).U c = (slice L.core c).map star := fun c =>
      triangleSlice_eq_map_star L.core (triangleDataOfLift L hdiag).symmetric c
    rw [e, e] at h
    exact (commute_map_star_iff _ _).mp h
  · have hΛ := isDual_of_rel L hdiag hrel
    have hGu : (unitaryOf L Λ)ᴴ * unitaryOf L Λ = 1 := hΛ.1.unitary L.order_pos
    have tri : TriangleLaw L.core (unitaryOf L Λ) := hΛ.1.triangleLaw L.order_pos
    have hcol : ∀ r, ∑ c, unitaryOf L Λ c r = 1 := hΛ.colSum_one L.order_pos
    have each : ∀ (F : ExactFieldPresentation) (B : Fin q → Fin L.order → F.K),
        (∀ x α, F.complexEmbedding (B x α) = L.rowPhase x ^ 2 * Λ (L.rowClass x) α) →
        (EdgeProblem.sorted F B).IsSheet ∧ (EdgeProblem.sorted F B).FRT := fun F B hB =>
      ⟨sorted_isSheet L hdiag h2 frt hΛ F B hB,
        allEvenSortedFRT L hdiag h2 frt (unitaryOf L Λ) Λ (dual_eq_smul L Λ) hGu hcol tri F B hB⟩
    refine ⟨?_, each⟩
    let E : Fin q → Fin L.order → ℂ := fun x α => L.rowPhase x ^ 2 * Λ (L.rowClass x) α
    have hEalg : ∀ x α, IsAlgebraic ℚ (E x α) := fun x α =>
      (isAlgebraic_of_torsion (by
        obtain ⟨k, hk, h⟩ := L.rowPhase_torsion x
        exact ⟨k, hk, by rw [← pow_mul, mul_comm, pow_mul, h, one_pow]⟩)).mul
        (dual_isAlgebraic L hdiag h2 frt hΛ _ _)
    obtain ⟨F, B, hBE⟩ := exists_rectPresentation E hEalg
    exact ⟨F, B, hBE, each F B hBE⟩

/-- **Theorem 16.8(b)**: if the odd moments vanish and `Λ` is a dual of `H` for which `B` has an
exact presentation that is a twinned Hadamard matrix of finite type, then `D` has finite type. -/
theorem bothWays_b (hdiag : ∀ a, L.core a a = 1) (h2 : 2 ≤ L.order) (hodd : OddMomentsVanish L)
    {Λ : Matrix (Fin L.order) (Fin L.order) ℂ} (hrel : StarTriangleRel L.core Λ)
    (hc : DualCondition L Λ) : (EdgeProblem.ordinary P).FRT := by
  have hΛ := isDual_of_rel L hdiag hrel
  obtain ⟨F, B, hB, hsheet, sfrt⟩ := hc
  exact ((finiteType_bothWays L hdiag h2 hodd Λ hΛ).2 F B hB).mpr ⟨hsheet, sfrt⟩

/-- **Theorem 16.8 with its clauses.** Let the factor have order at least two and unit diagonal, and
let a dual be any matrix in the star–triangle relation with it. (a) If `D` has finite type, the
slices commute and for every dual the matrix `B` is a twinned Hadamard matrix of finite type (no
hypothesis on the moments). (b) If the odd moments vanish and `B` is a twinned Hadamard matrix of
finite type for a dual, then `D` has finite type. So, when the odd moments vanish, `D` has finite type
if and only if the slices commute and the condition on `B` holds for a dual; and the condition holds
for one dual if and only if it holds for every dual. -/
theorem finiteType_bothWays_clauses_core (hdiag : ∀ a, L.core a a = 1) (h2 : 2 ≤ L.order) :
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
          ∃ Λ, StarTriangleRel L.core Λ ∧ DualCondition L Λ)) ∧
    (OddMomentsVanish L → ∀ Λ Λ' : Matrix (Fin L.order) (Fin L.order) ℂ,
      StarTriangleRel L.core Λ → StarTriangleRel L.core Λ' →
        (DualCondition L Λ ↔ DualCondition L Λ')) := by
  have T := triangleDataOfLift L hdiag
  refine ⟨bothWays_a L hdiag h2, fun hodd Λ hrel hc => bothWays_b L hdiag h2 hodd hrel hc,
    fun hodd => ⟨fun frt => ?_, fun ⟨_, Λ, hrel, hc⟩ => bothWays_b L hdiag h2 hodd hrel hc⟩,
    fun hodd Λ Λ' hrel hrel' => ⟨fun hc => ?_, fun hc => ?_⟩⟩
  · obtain ⟨hcomm, hall⟩ := bothWays_a L hdiag h2 frt
    obtain ⟨Λ, hrel⟩ := (starTriangle L.core h2 (triangleDataOfLift L hdiag).symmetric
      (triangleDataOfLift L hdiag).diagonal_one
      (fun a b => norm_of_mul_star ((triangleDataOfLift L hdiag).entry_unit a b))
      (triangleDataOfLift L hdiag).row_hadamard).1.mp hcomm
    exact ⟨hcomm, Λ, hrel, (hall Λ hrel).1⟩
  · exact ((bothWays_a L hdiag h2 (bothWays_b L hdiag h2 hodd hrel hc)).2 Λ' hrel').1
  · exact ((bothWays_a L hdiag h2 (bothWays_b L hdiag h2 hodd hrel' hc)).2 Λ hrel).1

end SymPlGH.Paper.FiniteTypeBothWays
