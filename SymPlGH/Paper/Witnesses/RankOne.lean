module

public import SymPlGH.Paper.Witnesses.Defs
public import SymPlGH.Problem.Degree.DegreeWeighted

/-!
# Pinned values of a rank-one matrix

Section 48, the case of a Hadamard factor of order one. When the matrix has rank one,
`M(x, y) = c · v_x · v_y`, the pinned value of a plane input is a product of
local factors: the edge scalar `c` to the power `|E|`, at every free vertex
its twin moment `∑ₓ v_x^{deg w}`, and at a pinned vertex the single power
`v_x^{deg w}` of its prescribed colour. Two different colours prescribed at
one vertex give zero.

* `pinnedValue_rankOne`: the closed form, with the local factor at `w` the
  sum of `v_x^{deg w}` over the colours `x` compatible with every pin at `w`.
* `rankOneLocalFactor_free`, `rankOneLocalFactor_pinned`,
  `rankOneLocalFactor_conflict`: the three cases of the local factor.
-/

@[expose] public section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement
open scoped BigOperators

variable {q : ℕ}

/-- The graph of a pinned plane input, as the statement's multigraph. -/
abbrev PinnedFaceInput.multigraph (input : PinnedFaceInput q) :
    MultiGraph (Fin input.graph.vertices) (Fin input.graph.edges.length) :=
  input.graph.toGraph input.valid

/-- A colour `x` is compatible with the pins at a vertex `w` when every pin at
`w` prescribes `x`. Every colour is compatible at a free vertex. -/
def PinnedFaceInput.Allowed (input : PinnedFaceInput q) (w : Fin input.graph.vertices)
    (x : Fin q) : Prop :=
  ∀ p ∈ input.pins, p.1 = w → p.2 = x

open scoped Classical in
/-- The local factor at a vertex `w` of degree `d` for the vector `v`: the sum
of `v_x ^ d` over the colours compatible with the pins at `w`. -/
noncomputable def rankOneLocalFactor {K : Type} [CommSemiring K] (input : PinnedFaceInput q)
    (v : Fin q → K) (w : Fin input.graph.vertices) (d : ℕ) : K :=
  ∑ x ∈ Finset.univ.filter (fun x => input.Allowed w x), v x ^ d

/-- At a free vertex the local factor is the twin moment `∑ₓ v_x ^ d`. -/
theorem rankOneLocalFactor_free {K : Type} [CommSemiring K] (input : PinnedFaceInput q)
    (v : Fin q → K) (w : Fin input.graph.vertices) (d : ℕ) (free : ∀ p ∈ input.pins, p.1 ≠ w) :
    rankOneLocalFactor input v w d = ∑ x, v x ^ d := by
  classical
  unfold rankOneLocalFactor
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  intro p hp hw
  exact absurd hw (free p hp)

/-- At a vertex pinned to the colour `x` by every pin at it, and by at least
one, the local factor is the single power `v_x ^ d`. -/
theorem rankOneLocalFactor_pinned {K : Type} [CommSemiring K] (input : PinnedFaceInput q)
    (v : Fin q → K) (w : Fin input.graph.vertices) (d : ℕ) (x : Fin q)
    (pinned : (w, x) ∈ input.pins) (consistent : ∀ p ∈ input.pins, p.1 = w → p.2 = x) :
    rankOneLocalFactor input v w d = v x ^ d := by
  classical
  unfold rankOneLocalFactor
  have hs : Finset.univ.filter (fun y => input.Allowed w y) = {x} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hy
      exact (hy (w, x) pinned rfl).symm
    · rintro rfl
      exact consistent
  rw [hs, Finset.sum_singleton]

/-- At a vertex carrying two different prescribed colours the local factor is
zero. -/
theorem rankOneLocalFactor_conflict {K : Type} [CommSemiring K] (input : PinnedFaceInput q)
    (v : Fin q → K) (w : Fin input.graph.vertices) (d : ℕ) (x y : Fin q)
    (hx : (w, x) ∈ input.pins) (hy : (w, y) ∈ input.pins) (hxy : x ≠ y) :
    rankOneLocalFactor input v w d = 0 := by
  classical
  unfold rankOneLocalFactor
  apply Finset.sum_eq_zero
  intro z hz
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
  exact absurd ((hz _ hx rfl).trans (hz _ hy rfl).symm) hxy

open scoped Classical in
/-- The pin indicator of a colouring is the product over the vertices of the
compatibility indicators. -/
theorem pinIndicator_eq_prod {K : Type} [CommSemiring K] (input : PinnedFaceInput q)
    (σ : Fin input.graph.vertices → Fin q) :
    (if ∀ p ∈ input.pins, σ p.1 = p.2 then (1 : K) else 0) =
      ∏ w, if input.Allowed w (σ w) then (1 : K) else 0 := by
  rw [Finset.prod_boole]
  congr 1
  apply propext
  constructor
  · intro h w _ p hp hw
    rw [← h p hp, hw]
  · intro h p hp
    exact (h p.1 (Finset.mem_univ _) p hp rfl).symm

/-- **Rank one with pins** (Section 48). If `M(x, y) = c · v_x · v_y`,
the pinned value of a plane input is `c ^ |E|` times the product over the
vertices `w` of the sum of `v_x ^ {deg w}` over the colours `x` compatible
with the pins at `w`. -/
theorem pinnedValue_rankOne (P : Presentation q) (c : P.field.K) (v : Fin q → P.field.K)
    (rankOne : ∀ x y, P.interaction.table x y = c * v x * v y) (input : PinnedFaceInput q) :
    pinnedValue P input =
      c ^ input.graph.edges.length *
        ∏ w, rankOneLocalFactor input v w (input.multigraph.degree w) := by
  classical
  let G := input.multigraph
  have hterm (σ : Fin input.graph.vertices → Fin q) :
      (if ∀ p ∈ input.pins, σ p.1 = p.2 then
          ∏ e : Fin input.graph.edges.length,
            P.interaction.table (σ ((codeGraph input.graph input.valid).src e))
              (σ ((codeGraph input.graph input.valid).dst e))
        else 0) =
        c ^ input.graph.edges.length *
          ∏ w, (if input.Allowed w (σ w) then (1 : P.field.K) else 0) * v (σ w) ^ G.degree w := by
    have hedges : (∏ e : Fin input.graph.edges.length,
          P.interaction.table (σ ((codeGraph input.graph input.valid).src e))
            (σ ((codeGraph input.graph input.valid).dst e))) =
        c ^ input.graph.edges.length * ∏ w, v (σ w) ^ G.degree w := by
      rw [MultiGraph.prod_pow_degree G (fun w => v (σ w))]
      have hc : c ^ input.graph.edges.length = ∏ _e : Fin input.graph.edges.length, c := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hc, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun e _ => ?_
      rw [rankOne, mul_assoc]
      rfl
    have hsplit : (if ∀ p ∈ input.pins, σ p.1 = p.2 then
          ∏ e : Fin input.graph.edges.length,
            P.interaction.table (σ ((codeGraph input.graph input.valid).src e))
              (σ ((codeGraph input.graph input.valid).dst e))
        else 0) =
        (if ∀ p ∈ input.pins, σ p.1 = p.2 then (1 : P.field.K) else 0) *
          ∏ e : Fin input.graph.edges.length,
            P.interaction.table (σ ((codeGraph input.graph input.valid).src e))
              (σ ((codeGraph input.graph input.valid).dst e)) := by
      split_ifs <;> simp
    rw [hsplit, hedges, pinIndicator_eq_prod, Finset.prod_mul_distrib]
    ring
  unfold pinnedValue
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  congr 1
  have hlocal : (∏ w, rankOneLocalFactor input v w (G.degree w)) =
      ∏ w, ∑ x, (if input.Allowed w x then (1 : P.field.K) else 0) * v x ^ G.degree w := by
    refine Finset.prod_congr rfl fun w _ => ?_
    unfold rankOneLocalFactor
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  rw [hlocal, Fintype.prod_sum]

end SymPlGH.Paper.Witnesses
