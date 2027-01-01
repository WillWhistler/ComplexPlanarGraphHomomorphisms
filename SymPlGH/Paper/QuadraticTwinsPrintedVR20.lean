module

public import SymPlGH.Paper.QuadraticPhaseTypeTwins

/-!
# Quadratic type with twins: weighted multigraphs (Lemma 11.3(iii), last sentence)

Let `Γ` be a finite abelian group, `a : C → Γ` a map from a finite set of colours, `θ` a
function on the colours whose values are roots of unity, `β` a function on `Γ × Γ` of absolute
value one that is a character in each variable, and `c` a number, and let
`M y z = c θ(y) θ(z) β(a y, a z)`. If for every `d ≥ 0` the moment
`γ ↦ ∑_{a y = γ} θ(y)^d` is of the form (Q) on `Γ`, then at each number of terminals the values
in `M` of the multigraphs with terminals, whose inner vertices carry weights `w ∘ a` with `w` of
the form (Q) on `Γ`, lie on finitely many lines.

* `weightedGadgetValue_twins`: the value of a weighted multigraph in `M` is `c^|E|` times
  `∏ θ(x_i)^{d_i}` times the value in `β`, at the classes, of the multigraph whose inner
  vertices carry the weighted moments of their degrees.
* `finite_lines_twins_weighted`: finitely many lines for any set of weights on the colours
  whose weighted moments are of the form (Q), the phases being `N`th roots of unity.
* `finite_lines_twins_printed`: the printed form: phases roots of unity (no common order
  assumed), weights `w ∘ a` with `w` of the form (Q) on `Γ`.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.QuadraticPhase

open PlanarCounting.Statement SymPlGH.Paper
open scoped Classical

section Twins

variable {Γ C : Type} [AddCommGroup Γ] [Fintype Γ] [Fintype C]

omit [AddCommGroup Γ] [Fintype Γ] in
/-- The weighted moment of degree `d`: at `γ`, the sum over the colours of class `γ` of the
weight times the `d`th power of the phase. -/
noncomputable def weightedTwinMoment (a : C → Γ) (φ : C → ℂ) (ω : C → ℂ) (d : ℕ) (γ : Γ) : ℂ :=
  ∑ y ∈ Finset.univ.filter (fun y => a y = γ), ω y * φ y ^ d

omit [AddCommGroup Γ] in
/-- **The value of a weighted multigraph with twins.** For `M y z = c φ(y) φ(z) β(a y, a z)`
and weights `ω v` on the colours, the value at colours `x` of the terminals is `c^|E|` times
`∏ φ(x_i)^{d_i}` times the value at the classes `a ∘ x` in `β` of the multigraph whose inner
vertices carry the weighted moments of their degrees. -/
theorem weightedGadgetValue_twins (a : C → Γ) (φ : C → ℂ) (β : Γ → Γ → ℂ) (c : ℂ) {m : ℕ}
    {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph (Fin m ⊕ V) E) (ω : V → C → ℂ)
    (x : Fin m → C) :
    weightedGadgetValue (fun y z => c * φ y * φ z * β (a y) (a z)) G ω x =
      c ^ Fintype.card E * (∏ i, φ (x i) ^ vertexDegree G (.inl i)) *
        weightedGadgetValue β G
          (fun v => weightedTwinMoment a φ (ω v) (vertexDegree G (.inr v))) (a ∘ x) := by
  have hB : ∀ σ : V → C,
      (∏ e, c * φ (Sum.elim x σ (G.src e)) * φ (Sum.elim x σ (G.dst e)) *
        β (a (Sum.elim x σ (G.src e))) (a (Sum.elim x σ (G.dst e)))) * ∏ v, ω v (σ v) =
      c ^ Fintype.card E * (∏ i, φ (x i) ^ vertexDegree G (.inl i)) *
        ((∏ e, β (Sum.elim (a ∘ x) (a ∘ σ) (G.src e)) (Sum.elim (a ∘ x) (a ∘ σ) (G.dst e))) *
          ∏ v, (ω v (σ v) * φ (σ v) ^ vertexDegree G (.inr v))) := by
    intro σ
    have hc : ∀ u, a (Sum.elim x σ u) = Sum.elim (a ∘ x) (a ∘ σ) u := fun u => by
      cases u <;> rfl
    simp only [hc, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    have := prod_edges_ends G (fun u => φ (Sum.elim x σ u))
    simp only [Finset.prod_mul_distrib, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
      at this
    linear_combination (c ^ Fintype.card E * (∏ e, β (Sum.elim (a ∘ x) (a ∘ σ) (G.src e))
      (Sum.elim (a ∘ x) (a ∘ σ) (G.dst e))) * ∏ v, ω v (σ v)) * this
  unfold weightedGadgetValue
  simp only [hB]
  rw [← Finset.mul_sum, sum_comp_mul_prod a
    (fun τ => ∏ e, β (Sum.elim (a ∘ x) τ (G.src e)) (Sum.elim (a ∘ x) τ (G.dst e)))
    (fun v y => ω v y * φ y ^ vertexDegree G (.inr v))]
  rfl

/-- **Finitely many lines, with twins and weights.** Let `M y z = c φ(y) φ(z) β(a y, a z)` with
`β` a unit bicharacter of `Γ` and phases `φ` that are `N`th roots of unity, and let `W` be a set
of weights on the colours such that for every `ω ∈ W` and every `d` the weighted moment
`γ ↦ ∑_{a y = γ} ω(y) φ(y)^d` is a quadratic mark on `Γ`. Then at every boundary, with any
repetition of terminals, the values in `M` of all multigraphs (plane or not, loops allowed)
whose inner vertices carry weights from `W` lie on finitely many lines. -/
theorem finite_lines_twins_weighted {a : C → Γ} {φ : C → ℂ} {N : ℕ} (hN : 0 < N)
    (hφ : ∀ y, φ y ^ N = 1) {β : Γ → Γ → ℂ} (hβ : IsUnitBichar β) {W : Set (C → ℂ)}
    (hμ : ∀ ω ∈ W, ∀ d, IsQuadraticMark (weightedTwinMoment a φ ω d)) (c : ℂ) (n m : ℕ)
    (occ : Fin n → Fin m) :
    ((fun T => Submodule.span ℂ {T}) '' (identifyTerminals occ ''
      weightedGadgetValuesAll (fun y z => c * φ y * φ z * β (a y) (a z)) W m)).Finite := by
  refine finite_lines_of_smul_mem occ
    (F := (fun dg : (Fin m → Fin N) × ((Fin m → Γ) → ℂ) =>
      fun x : Fin m → C => (∏ i, φ (x i) ^ (dg.1 i : ℕ)) * dg.2 (a ∘ x)) ''
        (Set.univ ×ˢ {g | ∀ h, g h = 0 ∨ g h ^ (2 * Fintype.card Γ) = 1}))
    ((Set.finite_univ.prod (finite_rootValued _ Fintype.card_pos)).image _) ?_
  rintro _ ⟨V, E, _, _, G, w, hw, rfl⟩
  have hW := isQuadraticMark_weightedGadgetValue hβ.isQuadraticMark G
    (fun v => weightedTwinMoment a φ (w v) (vertexDegree G (.inr v))) (fun v => hμ _ (hw v) _)
  obtain ⟨s, hs, hval⟩ := hW.exists_scale (Fintype.card Γ) card_nsmul_colouring
  refine ⟨c ^ Fintype.card E * s, _, ⟨(fun i => ⟨vertexDegree G (.inl i) % N, Nat.mod_lt _ hN⟩,
    fun h => weightedGadgetValue β G
      (fun v => weightedTwinMoment a φ (w v) (vertexDegree G (.inr v))) h / s),
    ⟨Set.mem_univ _, hval⟩, rfl⟩, ?_⟩
  funext x
  rw [weightedGadgetValue_twins]
  have hp : (∏ i, φ (x i) ^ vertexDegree G (.inl i)) =
      ∏ i, φ (x i) ^ (vertexDegree G (.inl i) % N) :=
    Finset.prod_congr rfl fun i _ => pow_eq_pow_mod _ (hφ (x i))
  simp only [Pi.smul_apply, smul_eq_mul, hp]
  field_simp

omit [AddCommGroup Γ] [Fintype Γ] in
/-- With the weight `w ∘ a`, the weighted moment is `w` times the moment. -/
theorem weightedTwinMoment_comp (a : C → Γ) (φ : C → ℂ) (w : Γ → ℂ) (d : ℕ) :
    weightedTwinMoment a φ (w ∘ a) d = fun γ => w γ * twinMoment a φ d γ := by
  funext γ
  unfold weightedTwinMoment twinMoment
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [Function.comp_apply, (Finset.mem_filter.mp hy).2]

/-- **Lemma 11.3(iii), with twins, as printed.** Let `Γ` be a finite abelian group,
`a` a map from a finite set of colours to `Γ`, `θ` a function on the colours with roots of
unity as values, `β` a function on `Γ × Γ` of absolute value one that is a character in each
variable, and `c` a number, such that for every `d ≥ 0` the moment
`γ ↦ ∑_{a y = γ} θ(y)^d` is of the form (Q) on `Γ`. Then at each number of terminals, with any
repetition of terminals, the values in the matrix `c θ(y) θ(z) β(a y, a z)` of the multigraphs
with terminals (plane or not, loops allowed) whose inner vertices carry weights `w ∘ a`, `w` of
the form (Q) on `Γ`, lie on finitely many lines. -/
theorem finite_lines_twins_printed {a : C → Γ} {θ : C → ℂ}
    (hθ : ∀ y, ∃ k : ℕ, 0 < k ∧ θ y ^ k = 1) {β : Γ → Γ → ℂ} (hβ : IsUnitBichar β)
    (hμ : ∀ d, IsQuadraticMark (twinMoment a θ d)) (c : ℂ) (n m : ℕ) (occ : Fin n → Fin m) :
    ((fun T => Submodule.span ℂ {T}) '' (identifyTerminals occ ''
      weightedGadgetValuesAll (fun y z => c * θ y * θ z * β (a y) (a z))
        {f | ∃ w : Γ → ℂ, IsQuadraticMark w ∧ f = w ∘ a} m)).Finite := by
  choose k hk0 hk using hθ
  have hN : 0 < ∏ y, k y := Finset.prod_pos fun y _ => hk0 y
  have hφ : ∀ y, θ y ^ (∏ y, k y) = 1 := by
    intro y
    obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem k (Finset.mem_univ y)
    rw [ht, pow_mul, hk, one_pow]
  refine finite_lines_twins_weighted hN hφ hβ ?_ c n m occ
  rintro _ ⟨w, hw, rfl⟩ d
  rw [weightedTwinMoment_comp]
  exact hw.mul (hμ d)

end Twins

end SymPlGH.Paper.QuadraticPhase
