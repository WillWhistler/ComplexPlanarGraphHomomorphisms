module

public import SymPlGH.Paper.NormalForm.TypesForm

/-!
# The values of two Hadamard parts of one normal form

On a finite multigraph `G` (loops, parallel edges and isolated vertices
allowed), the value of a twinned expansion `D x y = c θ_x θ_y H(a_x, a_y)` is
`c^{|E|}` times the sum over the index maps `β : V → I` of the product over the
vertices of the power sums `∑_{a_x = β v} θ_x^{deg v}` and over the edges of
the entries of `H` (`homSum_eq_of_twinnedExpansion`). So two twinned
expansions of one matrix whose power sums differ by a factor `g(d)` at every
degree `d` have values that differ by `(c'/c)^{|E|} ∏_v g(deg v)`
(`homSum_eq_of_powerSum`).

For two Hadamard parts `D`, `D'` of one normal form this gives
`Z_{D'}(G) = γ^{|E|} Z_D(G) ∏_v g(deg v)` with `γ ≠ 0` and `g(d) ≠ 0` at every
degree at which some class does not vanish, which are the degrees at which a
power sum of `D` or of `D'` is nonzero (`NormalForm.homSum_eq_of_isHadamardPartOf`).
For the cells of the form, `γ = 1` (`NormalForm.homSum_hadamardCell`).
-/

@[expose] public section

namespace SymPlGH.Paper

open SymPlGH.Paper SymPlGH.Paper.Choices SymPlGH.Structure.Grid
open scoped BigOperators

section Value

variable {K C I V E : Type} [Field K] [Fintype C] [Fintype I] [DecidableEq I] [Fintype V]
  [DecidableEq V] [Fintype E]

omit [Fintype E] in
/-- Summing over colourings with fixed indices gives products of sums over the
fibres of the index map. -/
theorem sum_index_mul_prod (a : C → I) (Φ : (V → I) → K) (φ : V → C → K) :
    ∑ f : V → C, Φ (a ∘ f) * ∏ v, φ v (f v) =
      ∑ β : V → I, Φ β * ∏ v, ∑ p, if a p = β v then φ v p else 0 := by
  simp_rw [Fintype.prod_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_eq_single (a ∘ f)]
  · simp
  · intro β _ hβ
    obtain ⟨v, hv⟩ := Function.ne_iff.mp hβ
    rw [Finset.prod_eq_zero (Finset.mem_univ v) (by
        simp only [Function.comp_apply] at hv; simp [Ne.symm hv]),
      mul_zero]
  · simp

/-- **The value of a twinned expansion.** `Z_D(G)` is `c^{|E|}` times the sum
over the index maps `β` of the power sums at the vertices, at their degrees,
times the entries of `H` at the edges. -/
theorem homSum_eq_of_twinnedExpansion {H : Matrix I I K} {D : Matrix C C K}
    (T : TwinnedExpansion H D) (G : PlanarCounting.Statement.MultiGraph V E) :
    homSum G D = T.scale ^ Fintype.card E *
      ∑ β : V → I, (∏ e, H (β (G.src e)) (β (G.dst e))) *
        ∏ v, T.powerSum (β v) (G.degree v) := by
  have step : ∀ σ : V → C, ∏ e, D (σ (G.src e)) (σ (G.dst e)) =
      T.scale ^ Fintype.card E * ((∏ e, H (T.index (σ (G.src e))) (T.index (σ (G.dst e)))) *
        ∏ v, T.phase (σ v) ^ G.degree v) := by
    intro σ
    rw [PlanarCounting.Statement.MultiGraph.prod_pow_degree G (fun v => T.phase (σ v))]
    simp only [T.entry, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    ring
  unfold homSum
  simp_rw [step]
  rw [← Finset.mul_sum]
  congr 1
  calc ∑ σ : V → C, (∏ e, H (T.index (σ (G.src e))) (T.index (σ (G.dst e)))) *
          ∏ v, T.phase (σ v) ^ G.degree v
      = ∑ β : V → I, (∏ e, H (β (G.src e)) (β (G.dst e))) *
          ∏ v, ∑ p, if T.index p = β v then T.phase p ^ G.degree v else 0 :=
        sum_index_mul_prod T.index (fun β => ∏ e, H (β (G.src e)) (β (G.dst e)))
          (fun v p => T.phase p ^ G.degree v)
    _ = _ := by
        refine Finset.sum_congr rfl fun β _ => ?_
        congr 1
        refine Finset.prod_congr rfl fun v _ => ?_
        rw [TwinnedExpansion.powerSum, Finset.sum_filter]

/-- **Proportional power sums give proportional values.** If the power sums of
two twinned expansions of one matrix satisfy `μ'_b(d) = g(d) μ_b(d)` for all
indices and degrees, then `Z_{D'}(G) = (c'/c)^{|E|} ∏_v g(deg v) · Z_D(G)` on
every finite multigraph. -/
theorem homSum_eq_of_powerSum {C' : Type} [Fintype C'] {H : Matrix I I K} {D : Matrix C C K}
    {D' : Matrix C' C' K} (T : TwinnedExpansion H D) (T' : TwinnedExpansion H D') (g : ℕ → K)
    (hg : ∀ b d, T'.powerSum b d = g d * T.powerSum b d)
    (G : PlanarCounting.Statement.MultiGraph V E) :
    homSum G D' = (T'.scale / T.scale) ^ Fintype.card E * (∏ v, g (G.degree v)) * homSum G D := by
  rw [homSum_eq_of_twinnedExpansion T' G, homSum_eq_of_twinnedExpansion T G]
  have hsum : ∑ β : V → I, (∏ e, H (β (G.src e)) (β (G.dst e))) *
      ∏ v, T'.powerSum (β v) (G.degree v) =
      (∏ v, g (G.degree v)) * ∑ β : V → I, (∏ e, H (β (G.src e)) (β (G.dst e))) *
        ∏ v, T.powerSum (β v) (G.degree v) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [hg, Finset.prod_mul_distrib]
    ring
  rw [hsum, div_pow]
  have hc : T.scale ^ Fintype.card E ≠ 0 := pow_ne_zero _ T.scale_ne_zero
  field_simp

end Value

section Moments

variable {K I : Type} [Field K]

/-- Power sums of the form `c(d) ε_b(d)`, with the constants nonzero off `Z`
and the sums zero on `Z`, differ by a factor `g(d)` that is nonzero off `Z`. -/
theorem exists_factor_of_moments {ε : I → ℕ → K} {Z : Set ℕ} {μ μ' : I → ℕ → K}
    {c c' : ℕ → K} (hc : ∀ d, d ∉ Z → c d ≠ 0) (hc' : ∀ d, d ∉ Z → c' d ≠ 0)
    (hZ' : ∀ d ∈ Z, ∀ b, μ' b d = 0)
    (hμ : ∀ b d, μ b d = c d * ε b d) (hμ' : ∀ b d, μ' b d = c' d * ε b d) :
    ∃ g : ℕ → K, (∀ d, d ∉ Z → g d ≠ 0) ∧ ∀ b d, μ' b d = g d * μ b d := by
  classical
  refine ⟨fun d => if d ∈ Z then 0 else c' d / c d, fun d hd => ?_, fun b d => ?_⟩
  · simp only [hd, ite_false]
    exact div_ne_zero (hc' d hd) (hc d hd)
  · by_cases hd : d ∈ Z
    · simp only [hd, ite_true, zero_mul]
      exact hZ' d hd b
    · simp only [hd, ite_false]
      rw [hμ b d, hμ' b d, ← mul_assoc, div_mul_cancel₀ _ (hc d hd)]

end Moments

namespace NormalForm

variable {K : Type} [Field K] {X : Type} {A : X → X → K} (F : NormalForm A)
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

/-- **The values of two Hadamard parts of one normal form.** For two Hadamard
parts `D`, `D'` of a normal form there are a nonzero constant `γ` and a factor
`g(d)`, nonzero at every degree at which some class does not vanish, such that
`Z_{D'}(G) = γ^{|E|} ∏_v g(deg v) · Z_D(G)` on every finite multigraph. -/
theorem homSum_eq_of_isHadamardPartOf {C C' : Type} [Fintype C] [Fintype C']
    {D : Matrix C C K} {D' : Matrix C' C' K} (hD : F.IsHadamardPartOf D)
    (hD' : F.IsHadamardPartOf D') :
    ∃ γ : K, γ ≠ 0 ∧ ∃ g : ℕ → K, (∀ d, d ∉ vanishingDegrees F.phase F.magnitude → g d ≠ 0) ∧
      ∀ G : PlanarCounting.Statement.MultiGraph V E,
        homSum G D' = γ ^ Fintype.card E * (∏ v, g (G.degree v)) * homSum G D := by
  obtain ⟨T, c, hc, -, hμ⟩ := hD
  obtain ⟨T', c', hc', hZ', hμ'⟩ := hD'
  obtain ⟨g, hg0, hg⟩ := exists_factor_of_moments hc hc' hZ' hμ hμ'
  exact ⟨T'.scale / T.scale, div_ne_zero T'.scale_ne_zero T.scale_ne_zero, g, hg0,
    fun G => homSum_eq_of_powerSum T T' g hg G⟩

/-- **The values of two cells of one normal form**, in particular of the
Hadamard parts with two admissible choices of multiplicities: there is a factor
`g(d)`, nonzero at every degree at which some class does not vanish, with
`Z_{D'}(G) = ∏_v g(deg v) · Z_D(G)` on every finite multigraph. -/
theorem homSum_hadamardCell (s s' : Fin F.bits → Fin 2) {n n' : Fin F.twins → ℕ}
    (hn : F.Admissible n) (hn' : F.Admissible n') :
    ∃ g : ℕ → K, (∀ d, d ∉ vanishingDegrees F.phase F.magnitude → g d ≠ 0) ∧
      ∀ G : PlanarCounting.Statement.MultiGraph V E,
        homSum G (F.hadamardCell s' n') = (∏ v, g (G.degree v)) * homSum G
          (F.hadamardCell s n) := by
  obtain ⟨c, hc, -, hμ⟩ := cell_moments F.phase F.magnitude F.profileLaw F.signLaw n hn.2.1 hn.2.2 s
  obtain ⟨c', hc', hZ', hμ'⟩ := cell_moments F.phase F.magnitude F.profileLaw F.signLaw n' hn'.2.1
    hn'.2.2 s'
  obtain ⟨g, hg0, hg⟩ := exists_factor_of_moments hc hc' hZ' hμ hμ'
  refine ⟨g, hg0, fun G => ?_⟩
  have h := homSum_eq_of_powerSum (F.cellExpansion s n hn.1) (F.cellExpansion s' n' hn'.1) g
    (fun b d => by rw [F.cellExpansion_powerSum, F.cellExpansion_powerSum]; exact hg b d) G
  rw [h]
  simp [cellExpansion]

end NormalForm

end SymPlGH.Paper
