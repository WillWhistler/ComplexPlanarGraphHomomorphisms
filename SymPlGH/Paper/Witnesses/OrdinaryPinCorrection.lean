module

public import SymPlGH.Problem.Degree.DegreeWeighted

/-!
# Vertex weights on a sheet-form matrix

Pinned one-face evaluation of ordinary sheets with a nonzero odd moment, for the one-face theorem of
Section 48. The matrix is in sheet form
`A(x, y) = μ θ_x θ_y H(a x, a y)`. On a multigraph whose vertices carry weights on the colours,
the twins of one class are summed at every vertex, which leaves a class sum with the weight
`∑_{a x = c} ω_v(x) θ_x^{deg v}` at a vertex `v` of class `c` (`weightedValue_sheet`). The pin
weights (the indicator of the pinned colour) and the weights of the class indicators, the
loops and the private leaves of the correction are compared through these class weights
(`weightedValue_proportional`).

* `weightedValue`: the value of a multigraph with a weight on the colours of every vertex.
* `weightedValue_sheet`: the twin sum of a sheet-form matrix, through the classes.
* `weightedValue_proportional`: proportional class weights give proportional values.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement
open scoped BigOperators

section Weighted

variable {V E Q K : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype Q] [CommRing K]

/-- The value of a multigraph whose vertices carry weights on the colours:
`∑_σ ∏_v ω_v(σ_v) ∏_e A(σ_{src e}, σ_{dst e})`. -/
def weightedValue (G : MultiGraph V E) (A : Matrix Q Q K) (ω : V → Q → K) : K :=
  ∑ σ : V → Q, (∏ v, ω v (σ v)) * ∏ e, A (σ (G.src e)) (σ (G.dst e))

/-- Summing colourings with fixed labels gives products of fibre sums. -/
theorem sum_labels_mul_prod {C : Type} [Fintype C] [DecidableEq C] (a : Q → C)
    (F : (V → C) → K) (φ : V → Q → K) :
    ∑ σ : V → Q, F (a ∘ σ) * ∏ v, φ v (σ v) =
      ∑ c : V → C, F c * ∏ v, ∑ x, if a x = c v then φ v x else 0 := by
  simp_rw [Fintype.prod_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_eq_single (a ∘ σ)]
  · simp
  · intro c _ hc
    obtain ⟨v, hv⟩ := Function.ne_iff.mp hc
    rw [Finset.prod_eq_zero (Finset.mem_univ v)
      (by simp only [Function.comp_apply] at hv; simp [Ne.symm hv]), mul_zero]
  · simp

/-- **The twin sum of a sheet-form matrix.** If `A(x, y) = μ θ_x θ_y H(a x, a y)`, the weighted
value is `μ^{|E|}` times the class sum in which a vertex `v` of class `c` carries
`∑_{a x = c} ω_v(x) θ_x^{deg v}`. -/
theorem weightedValue_sheet {C : Type} [Fintype C] [DecidableEq C] (G : MultiGraph V E)
    (A : Matrix Q Q K) (H : Matrix C C K) (a : Q → C) (θ : Q → K) (μ : K)
    (hA : ∀ x y, A x y = μ * θ x * θ y * H (a x) (a y)) (ω : V → Q → K) :
    weightedValue G A ω =
      μ ^ Fintype.card E * ∑ c : V → C,
        (∏ e, H (c (G.src e)) (c (G.dst e))) *
          ∏ v, ∑ x, if a x = c v then ω v x * θ x ^ G.degree v else 0 := by
  have hterm : ∀ σ : V → Q, (∏ v, ω v (σ v)) * ∏ e, A (σ (G.src e)) (σ (G.dst e)) =
      μ ^ Fintype.card E * ((∏ e, H ((a ∘ σ) (G.src e)) ((a ∘ σ) (G.dst e))) *
        ∏ v, ω v (σ v) * θ (σ v) ^ G.degree v) := by
    intro σ
    simp only [hA, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Function.comp_apply]
    rw [MultiGraph.prod_pow_degree G (fun v => θ (σ v))]
    simp only [Finset.prod_mul_distrib]
    ring
  unfold weightedValue
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  congr 1
  exact sum_labels_mul_prod a (fun c => ∏ e, H (c (G.src e)) (c (G.dst e)))
    (fun v x => ω v x * θ x ^ G.degree v)

end Weighted

section Correction

variable {V E Q C K : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype Q] [Fintype C]
  [DecidableEq Q] [DecidableEq C] [CommRing K]

/-- The class moment `W_c(d) = ∑_{a x = c} θ_x^d`. -/
def classMoment (a : Q → C) (θ : Q → K) (c : C) (d : ℕ) : K :=
  ∑ x, if a x = c then θ x ^ d else 0

/-- The pin weights: the indicator of the pinned colour at a pinned vertex, one elsewhere. -/
def pinWeight (pin : V → Option Q) (v : V) (x : Q) : K :=
  (pin v).elim 1 fun y => if x = y then 1 else 0

theorem pow_eq_one_of_dvd {x : K} {N d : ℕ} (hx : x ^ N = 1) (h : N ∣ d) : x ^ d = 1 := by
  obtain ⟨k, rfl⟩ := h
  rw [pow_mul, hx, one_pow]

theorem pow_eq_pow_of_mod {x : K} {N d d' : ℕ} (hx : x ^ N = 1) (h : d % N = d' % N) :
    x ^ d = x ^ d' := by
  rw [← Nat.mod_add_div d N, ← Nat.mod_add_div d' N, pow_add, pow_add, pow_mul, pow_mul, hx,
    one_pow, one_pow, h]

/-- **Proportional class weights give proportional values.** If at every vertex the class sums
`∑_{a x = c} ω'_v(x) θ_x^{deg v}` are `κ_v` times those of `ω`, then the weighted value of `ω'`
is `∏_v κ_v` times that of `ω`. -/
theorem weightedValue_proportional (G : MultiGraph V E) (A : Matrix Q Q K) (H : Matrix C C K)
    (a : Q → C) (θ : Q → K) (μ : K) (hA : ∀ x y, A x y = μ * θ x * θ y * H (a x) (a y))
    (ω ω' : V → Q → K) (κ : V → K)
    (h : ∀ v c, (∑ x, if a x = c then ω' v x * θ x ^ G.degree v else 0) =
      κ v * ∑ x, if a x = c then ω v x * θ x ^ G.degree v else 0) :
    weightedValue G A ω' = (∏ v, κ v) * weightedValue G A ω := by
  rw [weightedValue_sheet G A H a θ μ hA, weightedValue_sheet G A H a θ μ hA]
  simp_rw [h, Finset.prod_mul_distrib]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

end Correction

end SymPlGH.Paper.Witnesses
