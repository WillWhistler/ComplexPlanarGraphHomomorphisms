module

public import SymPlGH.Paper.Section16BothWaysFull
public import SymPlGH.Paper.Choices.Sheets

/-!
# Theorem 16.8: one dual or every dual, with no hypothesis on the moments

When the slices of `H` commute, the condition of Theorem 16.8(b) on `B(x, α) = θ_x² Λ(a_x, α)`
holds for one dual if and only if it holds for every dual, whatever the moments: two duals differ by
a permutation of their columns (Lemma 16.4(c)), and renumbering the colours on the right of `B`
changes neither its being a twinned Hadamard matrix nor its finite type.

* `dualCondition_perm`: the condition passes to a dual with permuted columns.
* `dualCondition_iff_of_rel`: the condition holds for one dual if and only if for another.
* `finiteType_bothWays_clauses_full'`: **Theorem 16.8** in full, the last clause without the
  vanishing of the moments.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.FiniteTypeBothWays

open SymPlGH.Paper.StarTriangle
open SymPlGH.Assembly SymPlGH.Hardness.Ordinary SymPlGH.Evaluation.Parity SymPlGH.FiniteType
open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.ProjectingSpider
open scoped Matrix BigOperators

variable {q : ℕ} {P : Presentation q} (L : OrdLift P)

/-- A periodic lift of a bipartite matrix gives one of the matrix with its columns renumbered. -/
def periodicLiftPermCols {l r : ℕ} {D : Fin l → Fin r → ℂ} (Lb : PeriodicLift D)
    (σ : Equiv.Perm (Fin r)) : PeriodicLift fun x y => D x (σ y) where
  order := Lb.order
  order_pos := Lb.order_pos
  rowClass := Lb.rowClass
  colClass := Lb.colClass ∘ σ
  rowSize := Lb.rowSize
  colSize := Lb.colSize
  rowSize_pos := Lb.rowSize_pos
  colSize_pos := Lb.colSize_pos
  row_card := Lb.row_card
  col_card b := by
    rw [← Lb.col_card b]
    exact Fintype.card_congr (σ.subtypeEquiv fun _ => Iff.rfl)
  scale := Lb.scale
  scale_ne_zero := Lb.scale_ne_zero
  rowPhase := Lb.rowPhase
  colPhase := Lb.colPhase ∘ σ
  core := Lb.core
  rowPhase_torsion := Lb.rowPhase_torsion
  colPhase_torsion y := Lb.colPhase_torsion (σ y)
  core_torsion := Lb.core_torsion
  hadamard := Lb.hadamard
  entry x y := Lb.entry x (σ y)

/-- The condition of Theorem 16.8(b) passes to a dual whose columns are those of `Λ` permuted. -/
theorem dualCondition_perm {Λ Λ' : Matrix (Fin L.order) (Fin L.order) ℂ} (σ : Equiv.Perm (Fin L.order))
    (hσ : ∀ a β, Λ' a β = Λ a (σ β)) (hc : DualCondition L Λ) : DualCondition L Λ' := by
  obtain ⟨F, B, hB, ⟨Lb⟩, frt⟩ := hc
  refine ⟨F, fun x β => B x (σ β), fun x β => by rw [hB, hσ], ⟨periodicLiftPermCols Lb σ⟩, ?_⟩
  change SortedFRT (Matrix.of fun x β => B x (σ β))
  have e : (Matrix.of fun x β => B x (σ β)) = (Matrix.of B).submatrix (Equiv.refl _) σ := rfl
  rw [e, SymPlGH.Paper.Choices.sortedFRT_submatrix_iff]
  exact frt

/-- **Two duals carry the condition together** (by Lemma 16.4(c)): no hypothesis on the moments. -/
theorem dualCondition_iff_of_rel
    {Λ Λ' : Matrix (Fin L.order) (Fin L.order) ℂ} (hrel : StarTriangleRel L.core Λ)
    (hrel' : StarTriangleRel L.core Λ') : DualCondition L Λ ↔ DualCondition L Λ' := by
  have perm : ∀ {D D' : Matrix (Fin L.order) (Fin L.order) ℂ}, StarTriangleRel L.core D →
      StarTriangleRel L.core D' → ∃ σ : Equiv.Perm (Fin L.order), ∀ a β, D' a β = D a (σ β) :=
    fun h h' => StarTriangleRel.eq_perm_columns L.order_pos h h'
  constructor
  · intro hc
    obtain ⟨σ, hσ⟩ := perm hrel hrel'
    exact dualCondition_perm L σ hσ hc
  · intro hc
    obtain ⟨σ, hσ⟩ := perm hrel' hrel
    exact dualCondition_perm L σ hσ hc

/-- **Theorem 16.8 (finite type passes in both directions)**, in full: as
`finiteType_bothWays_clauses_full`, and in addition, with no hypothesis on the moments, when the
slices of `H` commute the condition on `B` of (b) holds for one dual if and only if it holds for
every dual. -/
theorem finiteType_bothWays_clauses_full' (hdiag : ∀ a, L.core a a = 1) (h2 : 2 ≤ L.order) :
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
            StarTriangleRel L.core Λ → DualCondition L Λ))) ∧
    ((∀ a b, Commute (slice L.core a) (slice L.core b)) →
      ((∃ Λ, StarTriangleRel L.core Λ ∧ DualCondition L Λ) ↔
        ∀ Λ : Matrix (Fin L.order) (Fin L.order) ℂ,
          StarTriangleRel L.core Λ → DualCondition L Λ)) := by
  refine ⟨(finiteType_bothWays_clauses_full L hdiag h2).1, (finiteType_bothWays_clauses_full L hdiag h2).2.1,
    (finiteType_bothWays_clauses_full L hdiag h2).2.2, fun hcomm => ⟨?_, fun hall => ?_⟩⟩
  · rintro ⟨Λ, hrel, hc⟩ Λ' hrel'
    exact (dualCondition_iff_of_rel L hrel hrel').mp hc
  · obtain ⟨Λ, hrel⟩ := (starTriangle L.core h2 (triangleDataOfLift L hdiag).symmetric
      (triangleDataOfLift L hdiag).diagonal_one
      (fun a b => norm_of_mul_star ((triangleDataOfLift L hdiag).entry_unit a b))
      (triangleDataOfLift L hdiag).row_hadamard).1.mp hcomm
    exact ⟨Λ, hrel, hall Λ hrel⟩

/-- **Theorem 16.8 (finite type passes in both directions).** The printed statement: `finiteType_bothWays_clauses_full'`. -/
alias finiteType_bothWays_clauses := finiteType_bothWays_clauses_full'

end SymPlGH.Paper.FiniteTypeBothWays
