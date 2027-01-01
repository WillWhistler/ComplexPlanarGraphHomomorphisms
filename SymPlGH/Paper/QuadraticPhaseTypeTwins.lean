module

public import SymPlGH.Paper.QuadraticPhaseTypeSymmetric

/-!
# Quadratic type gives finite type: twin classes

A symmetric matrix with twins over a finite abelian group `Γ`: colours `C`, a class map
`a : C → Γ`, root-of-unity phases `φ` on the colours, a bicharacter `β` of `Γ` of absolute
value one and a scalar `c`, with `M y z = c φ(y) φ(z) β(a y, a z)`. The moment of degree `d`
is the function `γ ↦ ∑_{a y = γ} φ(y)^d` on `Γ`.

If every moment is a quadratic mark, `M` has finite type. The value of a gadget at colours `x`
of its terminals is `c^|E|` times `∏ φ(x_i)^{d_i}`, `d_i` the degree of terminal `i`, times the
value at the classes `a ∘ x` of the gadget of `β` whose inner vertices carry the moments of
their degrees. The second factor depends on the degrees modulo the period of the phases only,
and the third is a quadratic mark on `Γ^m`, hence a scalar times one of finitely many
functions. So all gadget values at a boundary are scalar multiples of finitely many functions
(Theorem 11.1).
-/

@[expose] public section

namespace SymPlGH.Paper.QuadraticPhase

open PlanarCounting.Statement SymPlGH.Paper
open scoped Classical

section Lines

/-- If every element of `S` is a scalar multiple of an element of a finite set `F`, then the
elements of `S`, with any repetition of terminals, lie on finitely many lines. -/
theorem finite_lines_of_smul_mem {D : Type} [Fintype D] {n m : ℕ} (occ : Fin n → Fin m)
    {S F : Set ((Fin m → D) → ℂ)} (hF : F.Finite)
    (hS : ∀ T ∈ S, ∃ k : ℂ, ∃ f ∈ F, T = k • f) :
    ((fun T => Submodule.span ℂ {T}) '' (identifyTerminals occ '' S)).Finite := by
  refine (((hF.image (identifyTerminals occ)).image
    fun T => Submodule.span ℂ {T}).insert ⊥).subset ?_
  rintro _ ⟨_, ⟨T, hT, rfl⟩, rfl⟩
  obtain ⟨k, f, hf, rfl⟩ := hS T hT
  have hlin : identifyTerminals occ (k • f) = k • identifyTerminals occ f := by
    funext x
    simp only [identifyTerminals, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  rw [hlin, Set.mem_insert_iff]
  by_cases hk : k = 0
  · left
    simp [hk]
  · right
    exact ⟨_, ⟨f, hf, rfl⟩, (Submodule.span_singleton_smul_eq (IsUnit.mk0 k hk) _).symm⟩

end Lines

section Degrees

/-- The degree of a vertex of a multigraph: the number of edge ends at it, a loop counting
twice. -/
noncomputable def vertexDegree {U E : Type} [Fintype E] (G : MultiGraph U E) (u : U) : ℕ :=
  (Finset.univ.filter fun e => G.src e = u).card + (Finset.univ.filter fun e => G.dst e = u).card

/-- A product over the edges of a factor at each end is a product over the vertices of the
factor to the power of the degree. -/
theorem prod_edges_ends {U E : Type} [Fintype U] [Fintype E] (G : MultiGraph U E)
    (g : U → ℂ) : ∏ e, g (G.src e) * g (G.dst e) = ∏ u, g u ^ vertexDegree G u := by
  simp only [Finset.prod_mul_distrib, vertexDegree, pow_add]
  rw [← Finset.prod_fiberwise' Finset.univ G.src g, ← Finset.prod_fiberwise' Finset.univ G.dst g]
  simp only [Finset.prod_const]

end Degrees

section Twins

variable {Γ C : Type} [AddCommGroup Γ] [Fintype Γ] [Fintype C]

omit [AddCommGroup Γ] [Fintype Γ] in
/-- The moment of degree `d` of the twin classes: at `γ`, the sum of the `d`th powers of the
phases of the colours of class `γ`. -/
noncomputable def twinMoment (a : C → Γ) (φ : C → ℂ) (d : ℕ) (γ : Γ) : ℂ :=
  ∑ y ∈ Finset.univ.filter (fun y => a y = γ), φ y ^ d

omit [AddCommGroup Γ] in
/-- Summing over colourings by colours is summing over colourings by classes, each class
weighted by the sum over its colours. -/
theorem sum_comp_mul_prod {V : Type} [Fintype V] (a : C → Γ) (F : (V → Γ) → ℂ)
    (h : V → C → ℂ) :
    ∑ σ : V → C, F (a ∘ σ) * ∏ v, h v (σ v) =
      ∑ τ : V → Γ, F τ * ∏ v, ∑ y ∈ Finset.univ.filter (fun y => a y = τ v), h v y := by
  have e1 : ∀ τ : V → Γ, ∏ v, ∑ y ∈ Finset.univ.filter (fun y => a y = τ v), h v y =
      ∑ σ : V → C, if a ∘ σ = τ then ∏ v, h v (σ v) else 0 := by
    intro τ
    simp_rw [Finset.sum_filter]
    rw [Fintype.prod_sum]
    refine Fintype.sum_congr _ _ fun σ => ?_
    by_cases hσ : a ∘ σ = τ
    · rw [ite_eq_left hσ]
      exact Finset.prod_congr rfl fun v _ => ite_eq_left (congrFun hσ v)
    · rw [ite_eq_right hσ]
      obtain ⟨v, hv⟩ := Function.ne_iff.mp hσ
      exact Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right hv)
  simp_rw [e1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun σ => ?_
  simp_rw [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]

omit [AddCommGroup Γ] in
/-- **The value of a gadget with twins.** For `M y z = c φ(y) φ(z) β(a y, a z)`, the value of
a gadget at colours `x` of its terminals is `c^|E|` times `∏ φ(x_i)^{d_i}`, `d_i` the degree
of terminal `i`, times the value at the classes `a ∘ x` of the gadget of `β` whose inner
vertices carry the moments of their degrees. -/
theorem gadgetValue_twins (a : C → Γ) (φ : C → ℂ) (β : Γ → Γ → ℂ) (c : ℂ) {m : ℕ}
    {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph (Fin m ⊕ V) E) (x : Fin m → C) :
    SymPlGH.Paper.gadgetValue (fun y z => c * φ y * φ z * β (a y) (a z)) G x =
      c ^ Fintype.card E * (∏ i, φ (x i) ^ vertexDegree G (.inl i)) *
        weightedGadgetValue β G (fun v => twinMoment a φ (vertexDegree G (.inr v))) (a ∘ x) := by
  have hB : ∀ σ : V → C,
      (∏ e, c * φ (Sum.elim x σ (G.src e)) * φ (Sum.elim x σ (G.dst e)) *
        β (a (Sum.elim x σ (G.src e))) (a (Sum.elim x σ (G.dst e)))) =
      c ^ Fintype.card E * (∏ i, φ (x i) ^ vertexDegree G (.inl i)) *
        ((∏ e, β (Sum.elim (a ∘ x) (a ∘ σ) (G.src e)) (Sum.elim (a ∘ x) (a ∘ σ) (G.dst e))) *
          ∏ v, φ (σ v) ^ vertexDegree G (.inr v)) := by
    intro σ
    have hc : ∀ u, a (Sum.elim x σ u) = Sum.elim (a ∘ x) (a ∘ σ) u := fun u => by
      cases u <;> rfl
    simp only [hc, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    have := prod_edges_ends G (fun u => φ (Sum.elim x σ u))
    simp only [Finset.prod_mul_distrib, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
      at this
    linear_combination (c ^ Fintype.card E * ∏ e, β (Sum.elim (a ∘ x) (a ∘ σ) (G.src e))
      (Sum.elim (a ∘ x) (a ∘ σ) (G.dst e))) * this
  unfold SymPlGH.Paper.gadgetValue weightedGadgetValue
  simp only [hB]
  rw [← Finset.mul_sum, sum_comp_mul_prod a
    (fun τ => ∏ e, β (Sum.elim (a ∘ x) τ (G.src e)) (Sum.elim (a ∘ x) τ (G.dst e)))
    (fun v y => φ y ^ vertexDegree G (.inr v))]
  rfl

/-- **Finitely many lines, with twins.** Let `M y z = c φ(y) φ(z) β(a y, a z)` with `β` a unit
bicharacter of `Γ`, phases `φ` that are `N`th roots of unity, and every moment
`γ ↦ ∑_{a y = γ} φ(y)^d` a quadratic mark on `Γ`. Then at every boundary, with any repetition
of terminals, the values of the gadgets of `M` on all multigraphs (plane or not, loops
allowed) lie on finitely many lines. -/
theorem finite_lines_twins {a : C → Γ} {φ : C → ℂ} {N : ℕ} (hN : 0 < N)
    (hφ : ∀ y, φ y ^ N = 1) {β : Γ → Γ → ℂ} (hβ : IsUnitBichar β)
    (hμ : ∀ d, IsQuadraticMark (twinMoment a φ d)) (c : ℂ) (n m : ℕ) (occ : Fin n → Fin m) :
    ((fun T => Submodule.span ℂ {T}) '' (identifyTerminals occ ''
      weightedGadgetValuesAll (fun y z => c * φ y * φ z * β (a y) (a z)) {fun _ => 1}
        m)).Finite := by
  refine finite_lines_of_smul_mem occ
    (F := (fun dg : (Fin m → Fin N) × ((Fin m → Γ) → ℂ) =>
      fun x : Fin m → C => (∏ i, φ (x i) ^ (dg.1 i : ℕ)) * dg.2 (a ∘ x)) ''
        (Set.univ ×ˢ {g | ∀ h, g h = 0 ∨ g h ^ (2 * Fintype.card Γ) = 1}))
    ((Set.finite_univ.prod (finite_rootValued _ Fintype.card_pos)).image _) ?_
  rintro _ ⟨V, E, _, _, G, w, hw, rfl⟩
  have hw1 : w = fun _ _ => 1 := funext fun v => Set.mem_singleton_iff.mp (hw v)
  subst hw1
  rw [weightedGadgetValue_one]
  have hW := isQuadraticMark_weightedGadgetValue hβ.isQuadraticMark G
    (fun v => twinMoment a φ (vertexDegree G (.inr v))) (fun v => hμ _)
  obtain ⟨s, hs, hval⟩ := hW.exists_scale (Fintype.card Γ) card_nsmul_colouring
  refine ⟨c ^ Fintype.card E * s, _, ⟨(fun i => ⟨vertexDegree G (.inl i) % N, Nat.mod_lt _ hN⟩,
    fun h => weightedGadgetValue β G (fun v => twinMoment a φ (vertexDegree G (.inr v))) h / s),
    ⟨Set.mem_univ _, hval⟩, rfl⟩, ?_⟩
  funext x
  rw [gadgetValue_twins]
  have hp : (∏ i, φ (x i) ^ vertexDegree G (.inl i)) =
      ∏ i, φ (x i) ^ (vertexDegree G (.inl i) % N) :=
    Finset.prod_congr rfl fun i _ => pow_eq_pow_mod _ (hφ (x i))
  simp only [Pi.smul_apply, smul_eq_mul, hp]
  field_simp

/-- **Quadratic type gives finite type, with twins.** Let `Γ` be a finite abelian group, `β` a
bicharacter of `Γ` of absolute value one, `a : C → Γ` a map of the colours to `Γ` (the twin
classes), `φ` phases on the colours that are roots of unity of a common order, `c` a scalar,
and `M y z = c φ(y) φ(z) β(a y, a z)`. If for every degree `d` the moment
`γ ↦ ∑_{a y = γ} φ(y)^d` is a quadratic mark on `Γ`, then `M` has finite type. -/
theorem finiteType_twins {a : C → Γ} {φ : C → ℂ} {N : ℕ} (hN : 0 < N)
    (hφ : ∀ y, φ y ^ N = 1) {β : Γ → Γ → ℂ} (hβ : IsUnitBichar β)
    (hμ : ∀ d, IsQuadraticMark (twinMoment a φ d)) (c : ℂ) :
    FiniteType (Matrix.of fun y z => c * φ y * φ z * β (a y) (a z)) := by
  intro n m occ _
  exact (finite_lines_twins hN hφ hβ hμ c n m occ).subset
    (Set.image_mono (Set.image_mono (gadgetValues_subset_weightedGadgetValuesAll _ m)))

end Twins

end SymPlGH.Paper.QuadraticPhase
