module

public import SymPlGH.Paper.Example.TwinSum

/-!
# Twin sums once the labels are read

For Lemma 49.4: the index stage. Once the core and word labels of every vertex are known, the
edge factor of the original colours is a function of the labels times one phase per end. The
remaining sum over the indices in the proportional classes is then a product of independent
sums, one per vertex, of the phase raised to the degree; a vertex whose index is already read
contributes a single power (`sum_twins_factor`, with `S v` a singleton).
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.Paper.Example

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

/-- **Twin sums factor.** Let every vertex `v` carry colours `X v` with labels `ℓ v`, and let the
edge factor be `W(label, label)` times a phase `φ` at each end. Over the colourings with
prescribed labels `λ v` and colours in prescribed sets `S v`, the sum is the product of the label
factors times, at every vertex, the sum over the admissible colours of the phase raised to the
degree. -/
theorem sum_twins_factor {R : Type} [CommRing R] (G : MultiGraph V E) {X : V → Type}
    [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {Lab : Type} [DecidableEq Lab]
    (ℓ : ∀ v, X v → Lab) (lab : V → Lab) (S : ∀ v, Finset (X v)) (W : Lab → Lab → R)
    (φ : ∀ v, X v → R) :
    ∑ σ ∈ Fintype.piFinset (fun v => (S v).filter fun x => ℓ v x = lab v),
        ∏ e, W (ℓ _ (σ (G.src e))) (ℓ _ (σ (G.dst e))) * φ _ (σ (G.src e)) * φ _ (σ (G.dst e)) =
      (∏ e, W (lab (G.src e)) (lab (G.dst e))) *
        ∏ v, ∑ x ∈ (S v).filter (fun x => ℓ v x = lab v), φ v x ^ degree G v := by
  rw [Finset.prod_univ_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  have hl : ∀ v, ℓ v (σ v) = lab v := fun v =>
    (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hσ v)).2
  have hsplit : ∀ e, W (ℓ _ (σ (G.src e))) (ℓ _ (σ (G.dst e))) * φ _ (σ (G.src e)) *
      φ _ (σ (G.dst e)) = W (lab (G.src e)) (lab (G.dst e)) *
        (φ _ (σ (G.src e)) * φ _ (σ (G.dst e))) := by
    intro e
    rw [hl, hl]
    ring
  have h1 := prod_comp_endpoint G.src (fun v => φ v (σ v))
  have h2 := prod_comp_endpoint G.dst (fun v => φ v (σ v))
  rw [Finset.prod_congr rfl fun e _ => hsplit e, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    h1, h2, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [degree, pow_add]

end SymPlGH.Paper.RealHadamard
