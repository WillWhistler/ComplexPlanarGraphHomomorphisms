module

public import SymPlGH.Problem.Degree.DegreeWeighted

/-!
# Triangle systems have even vertex degrees

Every triangle contributes two edge ends at each of its three corners.
The statement allows repeated corners, so an edge may be a loop and
several triangle edges may have the same endpoints.
-/

@[expose] public section

namespace SymPlGH.ProjectingSpider

open PlanarCounting.Statement

variable {V T : Type} [Fintype T]

/-- An edge occurrence for each oriented side of each triangle. -/
def triangleGraph (corner : T → Fin 3 → V) :
    MultiGraph V (T × Fin 3) where
  src edge := corner edge.1 edge.2
  dst edge := corner edge.1 (edge.2 + 1)

/-- All degrees of a finite triangle system are even, including at
vertices identified across corners and at loops. -/
theorem triangleGraph_degree_even
    (corner : T → Fin 3 → V) (v : V) :
    Even ((triangleGraph corner).degree v) := by
  classical
  have hstep (t : T) :
      (∑ e : Fin 3, if corner t e = v then 1 else 0) =
      (∑ e : Fin 3, if corner t (e + 1) = v then 1 else 0) := by
    have h01 : (0 : Fin 3) + 1 = 1 := by decide
    have h12 : (1 : Fin 3) + 1 = 2 := by decide
    have h20 : (2 : Fin 3) + 1 = 0 := by decide
    simp only [Fin.sum_univ_three, h01, h12, h20]
    omega
  unfold MultiGraph.degree triangleGraph
  rw [Finset.card_filter, Finset.card_filter]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  change Even ((∑ t : T, ∑ e : Fin 3,
    if corner t e = v then 1 else 0) +
    (∑ t : T, ∑ e : Fin 3,
      if corner t (e + 1) = v then 1 else 0))
  have hs :
      (∑ t : T, ∑ e : Fin 3,
        if corner t (e + 1) = v then 1 else 0) =
      (∑ t : T, ∑ e : Fin 3,
        if corner t e = v then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro t _
    exact (hstep t).symm
  rw [hs]
  simpa only [two_mul] using
    (even_two_mul (∑ t : T, ∑ e : Fin 3,
      if corner t e = v then 1 else 0))

end SymPlGH.ProjectingSpider
