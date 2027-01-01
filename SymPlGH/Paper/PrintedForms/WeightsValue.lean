module

public import SymPlGH.Structure.Grid.Ising

/-!
# The value with weights, with the law at the degree of each vertex

Lemma 4.3 of the paper. Every vertex `v` of a finite multigraph `G` has a finite
set of colours `C v`; a colour carries an index `a` in `Fin m`, a bit vector `s`
in `𝔽₂^e` and a phase `θ`. An edge between colours `x`, `y` has the weight
`λ θ_x θ_y H(a_x, a_y) ∏_j κ_j^{[s_j(x) ≠ s_j(y)]}`.

Suppose that for every vertex `v` there are a vector `b_v ∈ 𝔽₂^e` and numbers
`η_v(a)` such that, for all `s` and `a`, the sum of `θ_x^{deg v}` over the colours
`x` of `v` with bit vector `s` and index `a` is `(-1)^{b_v · s} η_v(a)`. Then the
sum of the weights of all colourings is

  `λ^{|E|} ∏_j I(G, S_j; κ_j) · ∑_{a : V → Fin m} ∏_v η_v(a_v) ∏_{uv ∈ E} H(a_u, a_v)`

with `S_j = {v : b_{v,j} = 1}` and `I` the Ising sum with sign insertions.
The hypothesis is needed only at the exponent `deg v` of each vertex; the
library identity `gridSum_factor` assumes the law at every exponent.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure.Grid
open scoped BigOperators

variable {K : Type} [Field K]

/-- **The value with weights** (Lemma 4.3), with the law of the phases at the
degree of each vertex only, in the order of the paper: the scalar to the number
of edges, one signed Ising sum per bit, and the sum over the indices with the
vertex numbers `η_v` and the core `H`. -/
theorem gridSum_factor_atDegree {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (G : MultiGraph V E) {C : V → Type} [∀ v, Fintype (C v)]
    {m e : ℕ} (label : ∀ v, C v → Fin m) (word : ∀ v, C v → Fin e → Fin 2)
    (phase : ∀ v, C v → K) (scale : K) (core : Fin m → Fin m → K) (κ : Fin e → K)
    (b : V → Fin e → Bool) (η : V → Fin m → K)
    (law : ∀ v a s,
      ∑ c ∈ Finset.univ.filter (fun c => label v c = a ∧ word v c = s),
          phase v c ^ G.degree v =
        signCharacter (b v) s * η v a) :
    ∑ σ : (∀ v, C v), ∏ ε, scale * phase _ (σ (G.src ε)) * phase _ (σ (G.dst ε)) *
        core (label _ (σ (G.src ε))) (label _ (σ (G.dst ε))) *
        gridFactor κ (word _ (σ (G.src ε))) (word _ (σ (G.dst ε))) =
      scale ^ Fintype.card E *
        (∏ j, siteInsertedIsingSum G (fun _ => κ j) (fun v => b v j)) *
        ∑ a : V → Fin m, (∏ v, η v (a v)) * ∏ ε, core (a (G.src ε)) (a (G.dst ε)) := by
  classical
  let cls : ∀ v, C v → Fin m × (Fin e → Fin 2) := fun v c => (label v c, word v c)
  let f : (V → Fin m × (Fin e → Fin 2)) → K := fun k =>
    ∏ ε, scale * core (k (G.src ε)).1 (k (G.dst ε)).1 *
      gridFactor κ (k (G.src ε)).2 (k (G.dst ε)).2
  have hsplit (σ : ∀ v, C v) :
      (∏ ε, scale * phase _ (σ (G.src ε)) * phase _ (σ (G.dst ε)) *
        core (label _ (σ (G.src ε))) (label _ (σ (G.dst ε))) *
        gridFactor κ (word _ (σ (G.src ε))) (word _ (σ (G.dst ε)))) =
        f (fun v => cls v (σ v)) * ∏ v, phase v (σ v) ^ G.degree v := by
    rw [MultiGraph.prod_pow_degree G (fun v => phase v (σ v)), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ε _ => ?_
    simp only [cls]
    ring
  simp_rw [hsplit]
  rw [sum_pi_fibres cls f (fun v c => phase v c ^ G.degree v)]
  have hfibre (v : V) (k : Fin m × (Fin e → Fin 2)) :
      ∑ c ∈ Finset.univ.filter (fun c => cls v c = k), phase v c ^ G.degree v =
        η v k.1 * signCharacter (b v) k.2 := by
    rw [mul_comm, ← law v k.1 k.2]
    congr 1
  simp_rw [hfibre]
  rw [Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow V (fun _ => Fin m)
      (fun _ => Fin e → Fin 2)) _
    (fun p => ((∏ ε, scale * core (p.1 (G.src ε)) (p.1 (G.dst ε))) *
        ∏ v, η v (p.1 v)) *
      ((∏ ε, gridFactor κ (p.2 (G.src ε)) (p.2 (G.dst ε))) *
        ∏ v, signCharacter (b v) (p.2 v)))]
  · rw [Fintype.sum_prod_type]
    dsimp only
    rw [← Finset.sum_mul_sum, sum_grid_layers]
    have hcore (a : V → Fin m) :
        (∏ ε, scale * core (a (G.src ε)) (a (G.dst ε))) * ∏ v, η v (a v) =
          scale ^ Fintype.card E *
            ((∏ v, η v (a v)) * ∏ ε, core (a (G.src ε)) (a (G.dst ε))) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      ring
    simp_rw [hcore]
    rw [← Finset.mul_sum]
    ring
  · intro k
    simp only [f, Equiv.arrowProdEquivProdArrow_apply, Finset.prod_mul_distrib]
    ring

end SymPlGH.Paper
