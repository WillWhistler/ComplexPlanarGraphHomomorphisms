module

public import SymPlGH.Problem.Projecting.ProjectingSpiderAlgebra
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Eliminating one shore of a finite bipartite interaction

The spider compiler starts with a finite bipartite
graph. Summing the colour of each column vertex produces one spider
factor whose legs are its incident edge occurrences. The calculation
is independent of a drawing, so it also covers parallel edges and
isolated vertices. A plane graph compiler can use this equality after
it has constructed the physical triangle chains.
-/

@[expose] public section

namespace SymPlGH.ProjectingSpider

open scoped BigOperators Classical

noncomputable section

variable {K : Type} [CommSemiring K] {q : ℕ}
variable {L R E : Type} [Fintype L] [Fintype R] [Fintype E]

/-- Endpoint maps retain edge occurrences, even if several have the
same two endpoints. -/
structure Incidence (L R E : Type) where
  left : E → L
  right : E → R

variable (I : Incidence L R E) (B : BasisPair K q)

/-- The incident edge occurrences at one right vertex. -/
def Incidence.rightFibre (I : Incidence L R E) (r : R) : Finset E :=
  Finset.univ.filter (fun e => I.right e = r)

/-- A spider factor before an ordering of its legs is chosen. -/
def Incidence.spiderAt (g : R → Fin q → K)
    (x : L → Fin q) (r : R) : K :=
  ∑ c : Fin q,
    g r c * ∏ e ∈ I.rightFibre r, B.forward (x (I.left e)) c

/-- The bipartite value with one common scalar on each edge. -/
def Incidence.blockValue (scale : K)
    (φ : L → Fin q → K) (g : R → Fin q → K) : K :=
  ∑ x : L → Fin q,
    ∑ y : R → Fin q,
      (∏ e : E, scale * B.forward (x (I.left e)) (y (I.right e))) *
        (∏ v : L, φ v (x v)) *
          (∏ r : R, g r (y r))

omit [Fintype L] [Fintype R] in
/-- The spider at a right vertex is the spider of its weight on the left colours of its fibre. -/
theorem Incidence.spiderAt_eq_spider
    (g : R → Fin q → K) (x : L → Fin q) (r : R) :
    I.spiderAt B g x r =
      B.spider (g r)
        ((I.rightFibre r).toList.map (fun e => x (I.left e))) := by
  classical
  unfold Incidence.spiderAt BasisPair.spider
  apply Finset.sum_congr rfl
  intro c _
  congr 1
  simp only [List.map_map]
  exact (Finset.prod_map_toList (I.rightFibre r)
    (fun e => B.forward (x (I.left e)) c)).symm

omit [Fintype L] in
/-- Summing the edge product times right weights over right colourings gives the product of the
    spiders at the right vertices. -/
theorem Incidence.sum_right_eq_prod_spiders
    (g : R → Fin q → K) (x : L → Fin q) :
    (∑ y : R → Fin q,
      (∏ e : E, B.forward (x (I.left e)) (y (I.right e))) *
        (∏ r : R, g r (y r))) =
      ∏ r : R, I.spiderAt B g x r := by
  classical
  calc
    _ = ∑ y : R → Fin q,
        ∏ r : R,
          g r (y r) *
            (∏ e ∈ I.rightFibre r,
              B.forward (x (I.left e)) (y r)) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.prod_mul_distrib]
      have hfibre :
          (∏ r : R, ∏ e ∈ I.rightFibre r,
            B.forward (x (I.left e)) (y r)) =
          ∏ e : E,
            B.forward (x (I.left e)) (y (I.right e)) := by
        calc
          _ = ∏ r : R, ∏ e ∈ I.rightFibre r,
              B.forward (x (I.left e)) (y (I.right e)) := by
            apply Finset.prod_congr rfl
            intro r _
            apply Finset.prod_congr rfl
            intro e he
            rw [(Finset.mem_filter.mp he).2]
          _ = _ := by
            simpa [Incidence.rightFibre] using
              (Finset.prod_fiberwise (Finset.univ)
                I.right (fun e : E =>
                  B.forward (x (I.left e)) (y (I.right e))))
      rw [hfibre]
      ring
    _ = _ := by
      exact (Fintype.prod_sum (f := fun r (c : Fin q) =>
        g r c * (∏ e ∈ I.rightFibre r,
          B.forward (x (I.left e)) c))).symm

end
end SymPlGH.ProjectingSpider
