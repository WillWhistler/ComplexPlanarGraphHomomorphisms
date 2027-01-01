module

public import SymPlGH.FiniteType.SheetAlgebra

/-!
# Summing the physical twins

By Lemma 6.1, at an
ordinary sheet `M(x, y) = a β_x β_y S(C x, C y)` the physical value of a closed graph is

  `a^{|E|} ∑_{σ : V → [q]} ∏_v W_{σ v}(deg v) ∏_{uv ∈ E} S(σ u, σ v)`,

with `W_i(n) = ∑_{x ∈ C_i} β_x^n` the class moments. A loop uses the same
class twice and adds two to the degree.

* `sum_twins`: the identity for any multigraph and any class map, over a
  commutative semiring.
* `complexEmbedding_value_eq_classSum`: the identity for the public value
  of an ordinary presentation with a lift.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Assembly
open scoped BigOperators

section General

variable {R : Type} [CommSemiring R] {V E X C : Type} [Fintype V] [DecidableEq V] [Fintype E]
  [Fintype X] [Fintype C] [DecidableEq C]

omit [Fintype C] in
/-- The product over vertices of class moments, expanded over physical
colourings. -/
theorem prod_moments_eq_sum (G : MultiGraph V E) (cls : X → C) (β : X → R) (σ : V → C) :
    (∏ v, ∑ x, if cls x = σ v then β x ^ G.degree v else 0) =
      ∑ τ : V → X, if cls ∘ τ = σ then ∏ v, β (τ v) ^ G.degree v else 0 := by
  classical
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.prod_ite_zero]
  congr 1
  simp only [Finset.mem_univ, true_implies, funext_iff, Function.comp_apply]

/-- **Twin summation** (for Lemma 17.22). -/
theorem sum_twins (G : MultiGraph V E) (cls : X → C) (a : R) (β : X → R) (S : C → C → R) :
    ∑ τ : V → X, ∏ e, a * β (τ (G.src e)) * β (τ (G.dst e)) *
        S (cls (τ (G.src e))) (cls (τ (G.dst e))) =
      a ^ Fintype.card E * ∑ σ : V → C,
        (∏ v, ∑ x, if cls x = σ v then β x ^ G.degree v else 0) *
          ∏ e, S (σ (G.src e)) (σ (G.dst e)) := by
  classical
  simp_rw [prod_moments_eq_sum G cls β, Finset.sum_mul, ite_mul, zero_mul, Finset.mul_sum,
    mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte, Function.comp_apply]
  have split : ∀ e, a * β (τ (G.src e)) * β (τ (G.dst e)) * S (cls (τ (G.src e))) (cls (τ (G.dst e))) =
      a * (β (τ (G.src e)) * β (τ (G.dst e))) * S (cls (τ (G.src e))) (cls (τ (G.dst e))) :=
    fun e => by ring
  simp only [split, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    MultiGraph.prod_pow_degree G (fun v => β (τ v))]
  ring

end General

section Value

variable {q : ℕ} (P : Presentation q)

/-- The plane multigraph of a public input, as used by `value`. -/
def inputGraph (input : PlaneGraphInput) :
    MultiGraph (Fin input.val.vertices) (Fin input.val.edges.length) :=
  input.val.toGraph (Classical.choose input.property)

/-- The value of a plane graph input is the sum over colourings of the product of the interactions. -/
theorem value_eq_inputGraph (input : PlaneGraphInput) :
    value P input = ∑ σ : Fin input.val.vertices → Fin q,
      ∏ e, P.interaction.table (σ ((inputGraph input).src e)) (σ ((inputGraph input).dst e)) := rfl

end Value

end SymPlGH.Evaluation.Ordinary
