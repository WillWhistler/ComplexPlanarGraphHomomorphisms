module

public import SymPlGH.Paper.NormalForm.TypesValue
public import SymPlGH.Paper.NormalForm.ValueBipartite

/-!
# The values of two Hadamard parts of one bipartite normal form

On a bipartite multigraph whose edge `ε` joins `left ε ∈ V_L` to
`right ε ∈ V_R`, the value of a twinned block expansion
`B x y = c α_x β_y H(a_x, b_y)` is `c^{|E|}` times the sum over the index maps
of the two sides of the products of the power sums of the rows at the vertices
of `V_L` and of the columns at the vertices of `V_R`, at their degrees, times
the entries of `H` at the edges (`bipartiteSum_eq_of_twinnedBlockExpansion`).
So two twinned block expansions of one matrix whose power sums differ by
factors `g(d)` on the rows and `g'(d)` on the columns have values that differ
by `(c'/c)^{|E|} ∏_{v ∈ V_L} g(deg v) ∏_{v ∈ V_R} g'(deg v)`
(`bipartiteSum_eq_of_powerSum`). For two Hadamard parts of one bipartite normal
form the factors are nonzero at every degree at which some class of that side
does not vanish (`BipartiteNormalForm.bipartiteSum_eq_of_isHadamardPartOf`,
`BipartiteNormalForm.bipartiteSum_hadamardCell`).
-/

@[expose] public section

namespace SymPlGH.Paper

open SymPlGH.Paper SymPlGH.Paper.Choices SymPlGH.Structure.Grid
open scoped BigOperators

section Value

variable {K L R I J VL VR E : Type} [Field K] [Fintype L] [Fintype R] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J] [Fintype VL] [Fintype VR] [DecidableEq VL] [DecidableEq VR]
  [Fintype E]

/-- **The value of a twinned block expansion** on a bipartite multigraph. -/
theorem bipartiteSum_eq_of_twinnedBlockExpansion {H : Matrix I J K} {B : Matrix L R K}
    (T : TwinnedBlockExpansion H B) (left : E → VL) (right : E → VR) :
    bipartiteSum left right B = T.scale ^ Fintype.card E *
      ∑ β : VL → I, (∑ γ : VR → J, (∏ ε, H (β (left ε)) (γ (right ε))) *
          ∏ w, T.colPowerSum (γ w) ((bipartiteGraph left right).degree (.inr w))) *
        ∏ u, T.rowPowerSum (β u) ((bipartiteGraph left right).degree (.inl u)) := by
  set G := bipartiteGraph left right
  have step : ∀ (σ : VL → L) (τ : VR → R), ∏ ε, B (σ (left ε)) (τ (right ε)) =
      T.scale ^ Fintype.card E *
        (((∏ ε, H (T.rowIndex (σ (left ε))) (T.colIndex (τ (right ε)))) *
          ∏ w, T.colPhase (τ w) ^ G.degree (.inr w)) *
        ∏ u, T.rowPhase (σ u) ^ G.degree (.inl u)) := by
    intro σ τ
    have hp := PlanarCounting.Statement.MultiGraph.prod_pow_degree G
      (Sum.elim (fun u => T.rowPhase (σ u)) (fun w => T.colPhase (τ w)))
    rw [Fintype.prod_sum_type] at hp
    have hp' : (∏ u, T.rowPhase (σ u) ^ G.degree (.inl u)) *
        ∏ w, T.colPhase (τ w) ^ G.degree (.inr w) =
        (∏ ε, T.rowPhase (σ (left ε))) * ∏ ε, T.colPhase (τ (right ε)) := by
      rw [← Finset.prod_mul_distrib]
      exact hp
    simp only [T.entry, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    linear_combination (-(T.scale ^ Fintype.card E *
      ∏ ε, H (T.rowIndex (σ (left ε))) (T.colIndex (τ (right ε))))) * hp'
  have hcol : ∀ σ : VL → L,
      ∑ τ : VR → R, (∏ ε, H (T.rowIndex (σ (left ε))) (T.colIndex (τ (right ε)))) *
          ∏ w, T.colPhase (τ w) ^ G.degree (.inr w) =
        ∑ γ : VR → J, (∏ ε, H (T.rowIndex (σ (left ε))) (γ (right ε))) *
          ∏ w, T.colPowerSum (γ w) (G.degree (.inr w)) := by
    intro σ
    refine (sum_index_mul_prod T.colIndex (fun γ => ∏ ε, H (T.rowIndex (σ (left ε))) (γ (right ε)))
      (fun w p => T.colPhase p ^ G.degree (.inr w))).trans ?_
    refine Finset.sum_congr rfl fun γ _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [TwinnedBlockExpansion.colPowerSum, Finset.sum_filter]
  unfold bipartiteSum
  calc ∑ σ : VL → L, ∑ τ : VR → R, ∏ ε, B (σ (left ε)) (τ (right ε))
      = ∑ σ : VL → L, ∑ τ : VR → R, T.scale ^ Fintype.card E *
          (((∏ ε, H (T.rowIndex (σ (left ε))) (T.colIndex (τ (right ε)))) *
            ∏ w, T.colPhase (τ w) ^ G.degree (.inr w)) *
          ∏ u, T.rowPhase (σ u) ^ G.degree (.inl u)) :=
        Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => step σ τ
    _ = T.scale ^ Fintype.card E * ∑ σ : VL → L,
          (∑ τ : VR → R, (∏ ε, H (T.rowIndex (σ (left ε))) (T.colIndex (τ (right ε)))) *
            ∏ w, T.colPhase (τ w) ^ G.degree (.inr w)) *
          ∏ u, T.rowPhase (σ u) ^ G.degree (.inl u) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
    _ = T.scale ^ Fintype.card E * ∑ σ : VL → L,
          (∑ γ : VR → J, (∏ ε, H (T.rowIndex (σ (left ε))) (γ (right ε))) *
            ∏ w, T.colPowerSum (γ w) (G.degree (.inr w))) *
          ∏ u, T.rowPhase (σ u) ^ G.degree (.inl u) := by
        congr 1
        exact Finset.sum_congr rfl fun σ _ => by rw [hcol σ]
    _ = _ := by
        congr 1
        refine (sum_index_mul_prod T.rowIndex (fun β => ∑ γ : VR → J,
          (∏ ε, H (β (left ε)) (γ (right ε))) * ∏ w, T.colPowerSum (γ w) (G.degree (.inr w)))
          (fun u p => T.rowPhase p ^ G.degree (.inl u))).trans ?_
        refine Finset.sum_congr rfl fun β _ => ?_
        congr 1
        refine Finset.prod_congr rfl fun u _ => ?_
        rw [TwinnedBlockExpansion.rowPowerSum, Finset.sum_filter]

/-- **Proportional power sums give proportional values, bipartite blocks.** -/
theorem bipartiteSum_eq_of_powerSum {L' R' : Type} [Fintype L'] [Fintype R'] {H : Matrix I J K}
    {B : Matrix L R K} {B' : Matrix L' R' K} (T : TwinnedBlockExpansion H B)
    (T' : TwinnedBlockExpansion H B') (g g' : ℕ → K)
    (hg : ∀ i d, T'.rowPowerSum i d = g d * T.rowPowerSum i d)
    (hg' : ∀ j d, T'.colPowerSum j d = g' d * T.colPowerSum j d) (left : E → VL) (right : E → VR) :
    bipartiteSum left right B' = (T'.scale / T.scale) ^ Fintype.card E *
      (∏ u, g ((bipartiteGraph left right).degree (.inl u))) *
      (∏ w, g' ((bipartiteGraph left right).degree (.inr w))) * bipartiteSum left right B := by
  rw [bipartiteSum_eq_of_twinnedBlockExpansion T' left right,
    bipartiteSum_eq_of_twinnedBlockExpansion T left right]
  have hsum : ∑ β : VL → I, (∑ γ : VR → J, (∏ ε, H (β (left ε)) (γ (right ε))) *
        ∏ w, T'.colPowerSum (γ w) ((bipartiteGraph left right).degree (.inr w))) *
      ∏ u, T'.rowPowerSum (β u) ((bipartiteGraph left right).degree (.inl u)) =
      (∏ u, g ((bipartiteGraph left right).degree (.inl u))) *
      (∏ w, g' ((bipartiteGraph left right).degree (.inr w))) *
      ∑ β : VL → I, (∑ γ : VR → J, (∏ ε, H (β (left ε)) (γ (right ε))) *
        ∏ w, T.colPowerSum (γ w) ((bipartiteGraph left right).degree (.inr w))) *
      ∏ u, T.rowPowerSum (β u) ((bipartiteGraph left right).degree (.inl u)) := by
    simp only [hg, hg', Finset.prod_mul_distrib, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ => ?_
    ring
  rw [hsum, div_pow]
  have hc : T.scale ^ Fintype.card E ≠ 0 := pow_ne_zero _ T.scale_ne_zero
  field_simp

end Value

namespace BipartiteNormalForm

variable {K : Type} [Field K] {L R : Type} {B : L → R → K} (F : BipartiteNormalForm B)
variable {VL VR E : Type} [Fintype VL] [Fintype VR] [DecidableEq VL] [DecidableEq VR] [Fintype E]

/-- **The values of two Hadamard parts of one bipartite normal form.** There
are a nonzero constant `γ` and factors `g`, `g'`, nonzero at every degree at
which some class of the rows, respectively of the columns, does not vanish,
such that `Z_{D'}(G) = γ^{|E|} ∏_{v ∈ V_L} g(deg v) ∏_{v ∈ V_R} g'(deg v) · Z_D(G)`
on every bipartite multigraph. -/
theorem bipartiteSum_eq_of_isHadamardPartOf {L₁ R₁ L₂ R₂ : Type} [Fintype L₁] [Fintype R₁]
    [Fintype L₂] [Fintype R₂] {D : Matrix L₁ R₁ K} {D' : Matrix L₂ R₂ K}
    (hD : F.IsHadamardPartOf D) (hD' : F.IsHadamardPartOf D') :
    ∃ γ : K, γ ≠ 0 ∧ ∃ g g' : ℕ → K,
      (∀ d, d ∉ vanishingDegrees F.rowPhase F.rowMagnitude → g d ≠ 0) ∧
      (∀ d, d ∉ vanishingDegrees F.colPhase F.colMagnitude → g' d ≠ 0) ∧
      ∀ (left : E → VL) (right : E → VR),
        bipartiteSum left right D' = γ ^ Fintype.card E *
          (∏ u, g ((bipartiteGraph left right).degree (.inl u))) *
          (∏ w, g' ((bipartiteGraph left right).degree (.inr w))) * bipartiteSum left right D := by
  obtain ⟨T, c, e, ⟨hc, -, hμ⟩, ⟨he, -, hν⟩⟩ := hD
  obtain ⟨T', c', e', ⟨hc', hZ', hμ'⟩, ⟨he', hW', hν'⟩⟩ := hD'
  obtain ⟨g, hg0, hg⟩ := exists_factor_of_moments hc hc' hZ' hμ hμ'
  obtain ⟨g', hg0', hg'⟩ := exists_factor_of_moments he he' hW' hν hν'
  exact ⟨T'.scale / T.scale, div_ne_zero T'.scale_ne_zero T.scale_ne_zero, g, g', hg0, hg0',
    fun left right => bipartiteSum_eq_of_powerSum T T' g g' hg hg' left right⟩

/-- **The values of two cells of one bipartite normal form**, in particular of
the Hadamard parts with two admissible choices of multiplicities. -/
theorem bipartiteSum_hadamardCell (s₁ s₁' s₂ s₂' : Fin F.bits → Fin 2)
    {n₁ n₂ : Fin F.rowTwins → ℕ} {n₁' n₂' : Fin F.colTwins → ℕ}
    (h₁ : F.RowAdmissible n₁) (h₁' : F.ColAdmissible n₁') (h₂ : F.RowAdmissible n₂)
    (h₂' : F.ColAdmissible n₂') :
    ∃ g g' : ℕ → K,
      (∀ d, d ∉ vanishingDegrees F.rowPhase F.rowMagnitude → g d ≠ 0) ∧
      (∀ d, d ∉ vanishingDegrees F.colPhase F.colMagnitude → g' d ≠ 0) ∧
      ∀ (left : E → VL) (right : E → VR),
        bipartiteSum left right (F.hadamardCell s₂ s₂' n₂ n₂') =
          (∏ u, g ((bipartiteGraph left right).degree (.inl u))) *
          (∏ w, g' ((bipartiteGraph left right).degree (.inr w))) *
            bipartiteSum left right (F.hadamardCell s₁ s₁' n₁ n₁') := by
  obtain ⟨c, hc, -, hμ⟩ := cell_moments F.rowPhase F.rowMagnitude F.rowProfileLaw F.rowSignLaw n₁
    h₁.2.1 h₁.2.2 s₁
  obtain ⟨c', hc', hZ', hμ'⟩ := cell_moments F.rowPhase F.rowMagnitude F.rowProfileLaw
    F.rowSignLaw n₂ h₂.2.1 h₂.2.2 s₂
  obtain ⟨e, he, -, hν⟩ := cell_moments F.colPhase F.colMagnitude F.colProfileLaw F.colSignLaw n₁'
    h₁'.2.1 h₁'.2.2 s₁'
  obtain ⟨e', he', hW', hν'⟩ := cell_moments F.colPhase F.colMagnitude F.colProfileLaw
    F.colSignLaw n₂' h₂'.2.1 h₂'.2.2 s₂'
  obtain ⟨g, hg0, hg⟩ := exists_factor_of_moments hc hc' hZ' hμ hμ'
  obtain ⟨g', hg0', hg'⟩ := exists_factor_of_moments he he' hW' hν hν'
  refine ⟨g, g', hg0, hg0', fun left right => ?_⟩
  have h := bipartiteSum_eq_of_powerSum (F.cellExpansion s₁ s₁' n₁ n₁' h₁.1 h₁'.1)
    (F.cellExpansion s₂ s₂' n₂ n₂' h₂.1 h₂'.1) g g'
    (fun i d => by rw [F.cellExpansion_rowPowerSum, F.cellExpansion_rowPowerSum]; exact hg i d)
    (fun j d => by rw [F.cellExpansion_colPowerSum, F.cellExpansion_colPowerSum]; exact hg' j d)
    left right
  rw [h]
  simp [cellExpansion]

end BipartiteNormalForm

end SymPlGH.Paper
