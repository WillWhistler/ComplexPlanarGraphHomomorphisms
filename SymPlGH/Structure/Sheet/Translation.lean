module

public import SymPlGH.Structure.Sheet.ForwardSorted
public import SymPlGH.Problem.TwoSorted.TwoSortedOneShoreDegreeFactor
public import SymPlGH.Problem.Degree.DegreeWeighted

/-!
# The translation formula of a sheet

Corollary 4.6 and Theorem 25.5: summing twins on each shore, the value
of the restriction to row word `0` and column word `b` is the value of the
restriction to the two zero words times `(∏_j κ_j^{b_j})^{|E|}` and the sign
`(-1)^{b · b_R(deg w)}` at every right vertex `w`. The factor depends on the
input graph only through its left and right degrees, so it is a product of
one local scalar over the left vertices and one over the right vertices.

`sortedSum_translate` is the identity for any colour types with core labels
and phases, a constant `κ` on the translated block and right moments related
by a factor `ε(d)` at every degree; zero moments are allowed.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Structure

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted
open scoped BigOperators Classical

/-- The product of a local scalar over the right vertices, read at their
degrees. -/
def rightDegreeProduct {K : Type} [CommMonoid K] (scalar : ℕ → K) (graph : PlaneInput) : K :=
  ∏ w : Fin graph.val.rightVertices, scalar (graph.val.rightDegree w)

variable {K : Type} [Field K]

/-- Corollary 4.6 and Theorem 25.5, the translation formula: with core labels, phases and a
core on each shore, the block whose right colours carry moments `ε(d)`
times those of the comparison block and whose entries carry one more
constant factor `κ` has value `κ^{|E|} ∏_w ε(deg w)` times the value of the
comparison block. -/
theorem sortedSum_translate {X Y Y' : Type} [Fintype X] [Fintype Y] [Fintype Y'] {m : ℕ}
    (input : PlaneInput) (labelX : X → Fin m) (labelY : Y → Fin m) (labelY' : Y' → Fin m)
    (phaseX : X → K) (phaseY : Y → K) (phaseY' : Y' → K) (scale κ : K)
    (core : Fin m → Fin m → K) (ε : ℕ → K)
    (moments : ∀ a d, ∑ y ∈ Finset.univ.filter (fun y => labelY' y = a), phaseY' y ^ d =
      ε d * ∑ y ∈ Finset.univ.filter (fun y => labelY y = a), phaseY y ^ d) :
    Grid.sortedSum input (fun x y => scale * κ * phaseX x * phaseY' y * core (labelX x) (labelY' y)) =
      leftDegreeProduct (fun d => κ ^ d) input * rightDegreeProduct ε input *
        Grid.sortedSum input (fun x y => scale * phaseX x * phaseY y * core (labelX x) (labelY y)) := by
  let G := Grid.sortedGraph input
  let V := Fin input.val.leftVertices ⊕ Fin input.val.rightVertices
  have expand : ∀ {Z : Type} [Fintype Z] (labelZ : Z → Fin m) (phaseZ : Z → K) (c : K),
      Grid.sortedSum input (fun x y => c * phaseX x * phaseZ y * core (labelX x) (labelZ y)) =
        ∑ a : V → Fin m, (∏ e, c * core (a (G.src e)) (a (G.dst e))) *
          ∏ v, (∑ z ∈ Finset.univ.filter (fun z => Grid.shoreRec labelX labelZ v z = a v),
            Grid.shoreRec phaseX phaseZ v z ^ G.degree v) := by
    intro Z _ labelZ phaseZ c
    have pi : Grid.sortedSum input (fun x y => c * phaseX x * phaseZ y * core (labelX x) (labelZ y)) =
        ∑ σ : (∀ v, Grid.ShoreColours X Z v), ∏ e, c *
          Grid.shoreRec phaseX phaseZ _ (σ (G.src e)) * Grid.shoreRec phaseX phaseZ _ (σ (G.dst e)) *
          core (Grid.shoreRec labelX labelZ _ (σ (G.src e)))
            (Grid.shoreRec labelX labelZ _ (σ (G.dst e))) := by
      rw [← Grid.sortedSum_eq_pi]
      unfold Grid.sortedSum
      rfl
    rw [pi]
    exact Grid.coreSum_eq G (Grid.shoreRec labelX labelZ) (Grid.shoreRec phaseX phaseZ) c core
      (fun v a l => ∑ z ∈ Finset.univ.filter (fun z => Grid.shoreRec labelX labelZ v z = a),
        Grid.shoreRec phaseX phaseZ v z ^ l) (fun _ _ _ => rfl)
  have scaled : (fun x y => scale * κ * phaseX x * phaseY' y * core (labelX x) (labelY' y)) =
      (fun x y => (scale * κ) * phaseX x * phaseY' y * core (labelX x) (labelY' y)) := rfl
  rw [scaled, expand labelY' phaseY' (scale * κ), expand labelY phaseY scale, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have edges : (∏ e, scale * κ * core (a (G.src e)) (a (G.dst e))) =
      leftDegreeProduct (fun d => κ ^ d) input * ∏ e, scale * core (a (G.src e)) (a (G.dst e)) := by
    have degree := MultiGraph.prod_pow_degree G (Sum.elim (fun _ => κ) (fun _ => (1 : K)))
    rw [Fintype.prod_sum_type] at degree
    simp only [Sum.elim_inl, Sum.elim_inr, one_pow, Finset.prod_const_one, mul_one] at degree
    have left : leftDegreeProduct (fun d => κ ^ d) input =
        ∏ i : Fin input.val.leftVertices, κ ^ G.degree (Sum.inl i : V) := by
      unfold leftDegreeProduct
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [sortedGraph_degree_inl]
    have ends : ∀ e, Sum.elim (fun _ => κ) (fun _ => (1 : K)) (G.src e) *
        Sum.elim (fun _ => κ) (fun _ => (1 : K)) (G.dst e) = κ := fun _ => mul_one κ
    simp only [ends] at degree
    rw [left, degree, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun e _ => by ring
  have vertices : (∏ v, ∑ z ∈ Finset.univ.filter
        (fun z => Grid.shoreRec labelX labelY' v z = a v),
        Grid.shoreRec phaseX phaseY' v z ^ G.degree v) =
      rightDegreeProduct ε input * ∏ v, ∑ z ∈ Finset.univ.filter
        (fun z => Grid.shoreRec labelX labelY v z = a v),
        Grid.shoreRec phaseX phaseY v z ^ G.degree v := by
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
    have right : rightDegreeProduct ε input =
        ∏ j : Fin input.val.rightVertices, ε (G.degree (Sum.inr j : V)) := by
      unfold rightDegreeProduct
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [sortedGraph_degree_inr]
    rw [right]
    have each : ∀ j : Fin input.val.rightVertices,
        (∑ z ∈ Finset.univ.filter (fun z => Grid.shoreRec labelX labelY' (Sum.inr j : V) z =
          a (Sum.inr j : V)), Grid.shoreRec phaseX phaseY' (Sum.inr j : V) z ^ G.degree (Sum.inr j : V)) =
        ε (G.degree (Sum.inr j : V)) *
          ∑ z ∈ Finset.univ.filter (fun z => Grid.shoreRec labelX labelY (Sum.inr j : V) z =
            a (Sum.inr j : V)), Grid.shoreRec phaseX phaseY (Sum.inr j : V) z ^ G.degree (Sum.inr j : V) :=
      fun j => moments (a (Sum.inr j : V)) (G.degree (Sum.inr j : V))
    simp only [each, Finset.prod_mul_distrib]
    have same : ∀ i : Fin input.val.leftVertices,
        (∑ z ∈ Finset.univ.filter (fun z => Grid.shoreRec labelX labelY' (Sum.inl i : V) z =
          a (Sum.inl i : V)), Grid.shoreRec phaseX phaseY' (Sum.inl i : V) z ^ G.degree (Sum.inl i : V)) =
        ∑ z ∈ Finset.univ.filter (fun z => Grid.shoreRec labelX labelY (Sum.inl i : V) z =
          a (Sum.inl i : V)), Grid.shoreRec phaseX phaseY (Sum.inl i : V) z ^ G.degree (Sum.inl i : V) :=
      fun i => rfl
    simp only [same]
    ring
  rw [edges, vertices]
  ring

end SymPlGH.Structure
