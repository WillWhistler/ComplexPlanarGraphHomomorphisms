module

public import SymPlGH.Statement.GHDefs

/-!
# Degree-weighted planar graph homomorphisms

The incidence degree counts source and destination ends separately, so a loop
contributes two. The weighted value is `degreeWeightedGraphValue` below.
The selector identity below is the algebraic part.
-/

@[expose] public section

namespace PlanarCounting.Statement

namespace MultiGraph

/-- Number of incident edge ends. A loop contributes two. -/
noncomputable def degree {V E : Type} [Fintype E]
    (G : MultiGraph V E) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun e => G.src e = v)).card +
    (Finset.univ.filter (fun e => G.dst e = v)).card

/-- Regroup the two endpoint factors of every edge by vertex. -/
theorem prod_pow_degree {V E R : Type} [Fintype V] [Fintype E]
    [CommSemiring R] (G : MultiGraph V E) (f : V → R) :
    (∏ v, f v ^ G.degree v) =
      ∏ e, f (G.src e) * f (G.dst e) := by
  classical
  simp only [degree, pow_add, Finset.prod_mul_distrib]
  congr 1
  · simpa only [Finset.prod_const] using
      (Finset.prod_fiberwise' (Finset.univ : Finset E) G.src f)
  · simpa only [Finset.prod_const] using
      (Finset.prod_fiberwise' (Finset.univ : Finset E) G.dst f)

end MultiGraph

end PlanarCounting.Statement

namespace SymPlGH.GHStatement

open PlanarCounting.Statement

/-- The degree-weighted value: an edge matrix and a colour/degree-dependent vertex
weight on a checked finite multigraph. -/
noncomputable def degreeWeightedGraphValue {q : ℕ}
    (P : Presentation q) (g : GraphCode) (h : g.Valid)
    (weight : Fin q → ℕ → P.field.K) : P.field.K := by
  classical
  let G := g.toGraph h
  exact ∑ σ : Fin g.vertices → Fin q,
    (∏ e : Fin g.edges.length,
      P.interaction.table (σ (G.src e)) (σ (G.dst e))) *
    (∏ v : Fin g.vertices, weight (σ v) (G.degree v))

/-- The unweighted graph value before restricting to a plane input. -/
noncomputable def graphValue {q : ℕ}
    (P : Presentation q) (g : GraphCode) (h : g.Valid) : P.field.K := by
  classical
  let G := g.toGraph h
  exact ∑ σ : Fin g.vertices → Fin q,
    ∏ e : Fin g.edges.length,
      P.interaction.table (σ (G.src e)) (σ (G.dst e))

/-- The graph value of a plane input is its public value. -/
theorem graphValue_eq_publicValue {q : ℕ}
    (P : Presentation q) (input : PlaneGraphInput) :
    graphValue P input.val (Classical.choose input.property) =
      value P input := by
  classical
  rfl

/-- Eulerian inputs for `Pl-GH^ev`: every vertex has an even number of
incident ends, with loops contributing two. -/
abbrev GraphCode.EvenDegree (g : GraphCode) (h : g.Valid) : Prop :=
  ∀ v : Fin g.vertices, Even ((g.toGraph h).degree v)

/-- The plane promise changes the domain of instances, not the weighted
assignment sum. -/
noncomputable def degreeWeightedValue {q : ℕ}
    (P : Presentation q) (weight : Fin q → ℕ → P.field.K)
    (input : PlaneGraphInput) : P.field.K :=
  degreeWeightedGraphValue P input.val
    (Classical.choose input.property) weight

/-- With all degree weights one, the degree-weighted value is the ordinary value. -/
theorem degreeWeightedValue_one_eq_value {q : ℕ}
    (P : Presentation q) (input : PlaneGraphInput) :
    degreeWeightedValue P (fun _ _ => 1) input = value P input := by
  classical
  simp [degreeWeightedValue, degreeWeightedGraphValue, value]

/-- The selector sign on the two-element fibre. -/
def selectorSign {K : Type} [Neg K] [One K] : Bool → K
  | false => 1
  | true => -1

/-- The doubled-colour selector matrix is evaluated before choosing a
`Fin (2*q)` enumeration of its product colour set. -/
noncomputable def selectorGraphValue {q : ℕ}
    (P : Presentation q) (g : GraphCode) (h : g.Valid) :
    P.field.K := by
  classical
  let G := g.toGraph h
  exact ∑ τ : Fin g.vertices → Fin q × Bool,
    ∏ e : Fin g.edges.length,
      P.interaction.table (τ (G.src e)).1 (τ (G.dst e)).1 *
        selectorSign (τ (G.src e)).2 *
        selectorSign (τ (G.dst e)).2

private def assignmentProdEquiv {V C B : Type} :
    (V → C × B) ≃ (V → C) × (V → B) where
  toFun τ := (fun v => (τ v).1, fun v => (τ v).2)
  invFun p v := (p.1 v, p.2 v)
  left_inv τ := by funext v; exact Prod.mk.eta
  right_inv p := by cases p; rfl

/-- Summing the sign of every incidence over Boolean vertex labels
factors by the degrees of the vertices. A loop contributes twice. -/
theorem selectorSign_sum_degree {V E K : Type}
    [Fintype V] [DecidableEq V] [Fintype E] [CommRing K]
    (G : MultiGraph V E) :
    (∑ β : V → Bool,
      ∏ e, (selectorSign (β (G.src e)) : K) *
        selectorSign (β (G.dst e))) =
      ∏ v, (1 + (-1 : K) ^ G.degree v) := by
  classical
  calc
    (∑ β : V → Bool,
      ∏ e, (selectorSign (β (G.src e)) : K) *
        selectorSign (β (G.dst e))) =
        ∑ β : V → Bool,
          ∏ v, (selectorSign (β v) : K) ^ G.degree v := by
      apply Finset.sum_congr rfl
      intro β _
      exact (G.prod_pow_degree (fun v => selectorSign (β v))).symm
    _ = ∏ v, ∑ b : Bool, (selectorSign b : K) ^ G.degree v := by
      exact (Fintype.prod_sum
        (fun (v : V) (b : Bool) => (selectorSign b : K) ^ G.degree v)).symm
    _ = ∏ v, (1 + (-1 : K) ^ G.degree v) := by
      apply Finset.prod_congr rfl
      intro v _
      simp [selectorSign, add_comm]

/-- Algebraic selector identity. It holds for every checked multigraph,
including loops and isolated vertices; planarity is not needed for the
value equation. -/
theorem selectorGraphValue_eq_degreeWeighted {q : ℕ}
    (P : Presentation q) (g : GraphCode) (h : g.Valid) :
    selectorGraphValue P g h =
      degreeWeightedGraphValue P g h
        (fun _ degree => 1 + (-1 : P.field.K) ^ degree) := by
  classical
  let G := g.toGraph h
  have hsplit :
      (∑ τ : Fin g.vertices → Fin q × Bool,
        ∏ e : Fin g.edges.length,
          P.interaction.table (τ (G.src e)).1 (τ (G.dst e)).1 *
            selectorSign (τ (G.src e)).2 *
            selectorSign (τ (G.dst e)).2) =
        ∑ σ : Fin g.vertices → Fin q,
          ∑ β : Fin g.vertices → Bool,
            ∏ e : Fin g.edges.length,
              P.interaction.table (σ (G.src e)) (σ (G.dst e)) *
                selectorSign (β (G.src e)) *
                selectorSign (β (G.dst e)) := by
    calc
      _ = ∑ pair : (Fin g.vertices → Fin q) ×
          (Fin g.vertices → Bool),
          ∏ e : Fin g.edges.length,
            P.interaction.table (pair.1 (G.src e)) (pair.1 (G.dst e)) *
              selectorSign (pair.2 (G.src e)) *
              selectorSign (pair.2 (G.dst e)) := by
        apply Fintype.sum_equiv assignmentProdEquiv
        intro τ
        rfl
      _ = _ := Fintype.sum_prod_type _
  unfold selectorGraphValue degreeWeightedGraphValue
  dsimp only
  rw [hsplit]
  apply Finset.sum_congr rfl
  intro σ _
  have hfactor (β : Fin g.vertices → Bool) :
      (∏ e : Fin g.edges.length,
        P.interaction.table (σ (G.src e)) (σ (G.dst e)) *
          selectorSign (β (G.src e)) *
          selectorSign (β (G.dst e))) =
        (∏ e : Fin g.edges.length,
          P.interaction.table (σ (G.src e)) (σ (G.dst e))) *
        (∏ e : Fin g.edges.length,
          selectorSign (β (G.src e)) *
            selectorSign (β (G.dst e))) := by
    simp_rw [mul_assoc]
    rw [Finset.prod_mul_distrib]
  simp_rw [hfactor]
  rw [← Finset.mul_sum]
  rw [selectorSign_sum_degree G]

private theorem selector_even_factor {K : Type} [CommRing K] (n : ℕ) :
    (1 + (-1 : K) ^ n) = if Even n then 2 else 0 := by
  split_ifs with h
  · rw [Even.neg_one_pow h]
    ring
  · rw [neg_one_pow_eq_ite, ite_eq_right h]
    ring

/-- The incidence-sign product vanishes at an odd-degree vertex and
equals two to the number of vertices otherwise. -/
theorem selector_even_product {V E K : Type}
    [Fintype V] [Fintype E] [CommRing K]
    (G : MultiGraph V E) :
    (∏ v : V, (1 + (-1 : K) ^ G.degree v)) =
      if (∀ v : V, Even (G.degree v)) then
        (2 : K) ^ Fintype.card V else 0 := by
  classical
  by_cases h : ∀ v : V, Even (G.degree v)
  · rw [ite_eq_left h]
    simp_rw [selector_even_factor, ite_eq_left (h _)]
    simp
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨v, hv⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ v)
    rw [selector_even_factor, ite_eq_right (Nat.not_even_iff_odd.mpr hv)]

/-- On an Eulerian graph the selector duplicates every colour choice at
every vertex; on a graph with an odd-degree vertex its value is zero. -/
theorem selectorGraphValue_eq_evenGraphValue {q : ℕ}
    (P : Presentation q) (g : GraphCode) (h : g.Valid) :
    selectorGraphValue P g h =
      if GraphCode.EvenDegree g h then
        (2 : P.field.K) ^ g.vertices * graphValue P g h else 0 := by
  classical
  rw [selectorGraphValue_eq_degreeWeighted]
  unfold degreeWeightedGraphValue graphValue GraphCode.EvenDegree
  dsimp only
  let G := g.toGraph h
  by_cases heven : ∀ v : Fin g.vertices, Even (G.degree v)
  · rw [ite_eq_left heven]
    have hf : (∏ v : Fin g.vertices,
        (1 + (-1 : P.field.K) ^ G.degree v)) =
        (2 : P.field.K) ^ g.vertices := by
      simpa using (selector_even_product G).trans (ite_eq_left heven)
    dsimp only [G] at hf
    rw [hf, ← Finset.sum_mul]
    exact mul_comm _ _
  · rw [ite_eq_right heven]
    have hf : (∏ v : Fin g.vertices,
        (1 + (-1 : P.field.K) ^ G.degree v)) = 0 := by
      simpa using (selector_even_product G).trans (ite_eq_right heven)
    dsimp only [G] at hf
    simp only [hf, mul_zero, Finset.sum_const_zero]

/-- The selector's value on the public plane-graph input. -/
noncomputable def selectorValue {q : ℕ}
    (P : Presentation q) (input : PlaneGraphInput) : P.field.K :=
  selectorGraphValue P input.val (Classical.choose input.property)

/-- The selector value of an input is `2` raised to the number of vertices times its value when
    every degree is even, and zero otherwise. -/
theorem selectorValue_eq_evenValue {q : ℕ}
    (P : Presentation q) (input : PlaneGraphInput) :
    selectorValue P input =
      if GraphCode.EvenDegree input.val
          (Classical.choose input.property) then
        (2 : P.field.K) ^ input.val.vertices * value P input else 0 := by
  classical
  unfold selectorValue
  rw [selectorGraphValue_eq_evenGraphValue]
  rw [graphValue_eq_publicValue]

end SymPlGH.GHStatement
