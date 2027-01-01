module

public import SymPlGH.Hardness.Sorted.ThreadFrameInputs
public import SymPlGH.Paper.FourLegMatchgate

/-!
# The threaded value as a product of transformed matchgates (Lemma 29.5), and
# finitely many lines (Corollary 29.8)

At the dephased data of a lift of a nonhard sorted sheet, with the ratio cube of
the averaged pump `I ⊗ W(ρ) ⊗ J`, let `G` be the class-level reading of a
two-terminal value and `G_l` its reading at a summand (`blockComp`).

* Lemma 29.5 (`lemma_29_5`): if `G_l ≠ 0`, the threaded value `T` of Theorem 29.2
  (a nonzero function of four bit vectors with the interleaved or nested
  identity) is a product `∏ᵢ Tᵢ` over the bits of functions of four bits, each a
  transformed matchgate: its Walsh transform satisfies the matchgate identities.
* Corollary 29.8 (`corollary_29_8`): `G_l` has one of the two forms
  `c χ_β(s₁) χ_β'(s₂)` or `c χ_β(s₁) [s₂ = s₁ + σ]`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.ThreadedPrinted

open SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Channel SymPlGH.Hardness.Sorted.Cycles
open SymPlGH.Hardness.Sorted.PumpOne
open PlanarHom.Boolean (Cube)
open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.TwoSorted SymPlGH.Bridge SymPlGH.Paper.FourLegMatchgate
open scoped ComplexConjugate

variable {e : ℕ}

/-- The conclusion of Lemma 29.5 at a summand reading `Gl`: a nonzero threaded
value `T` with the interleaved or the nested identity, which is a product over
the bits of transformed matchgates. -/
def TransformedMatchgateProduct (Gl : (Fin e → Bool) → (Fin e → Bool) → ℂ) : Prop :=
  ∃ (w : Fin e → ℝ) (c : ℂ) (T : Cycles.Tensor e),
    (∀ i, w i ≠ 0) ∧ c ≠ 0 ∧ (∃ x : Fin 4 → Cube e, T (List.ofFn x) ≠ 0) ∧
    (Thread.CrossIdentity w (fun x t y b => T [x, t, y, b]) c Gl ∨
      Thread.ParIdentity w (fun x t t' y => T [x, t, t', y]) c Gl) ∧
    ∃ tt : Fin e → Bool → Bool → Bool → Bool → ℂ,
      (∀ x t y b : Cube e, T [x, t, y, b] = ∏ i, tt i (x i) (t i) (y i) (b i)) ∧
      ∀ i, CaiFuMatchgateIdentities (subsetsOfFour (walsh4 (tt i)))

/-- The two forms of Corollary 29.8. -/
def TwoForms (Gl : (Fin e → Bool) → (Fin e → Bool) → ℂ) : Prop :=
  (∃ (c : ℂ) (β β' : Fin e → Bool), ∀ x y,
      Gl x y = c * ∏ i, (chi (β i) (x i) * chi (β' i) (y i))) ∨
    (∃ (c : ℂ) (β s : Fin e → Bool), ∀ x y,
      Gl x y = c * ∏ i, (chi (β i) (x i) * (if y i = xor (x i) (s i) then 1 else 0)))

theorem transformedMatchgateProduct_of_threadedInClass (he : 0 < e)
    {Gl : (Fin e → Bool) → (Fin e → Bool) → ℂ} (h : ThreadedInClass Gl) :
    TransformedMatchgateProduct Gl := by
  obtain ⟨w, c, T, m, grp, C, hw, hc, hT, hnz, hC, hI⟩ := h
  obtain ⟨tt, hprod, hmg⟩ := fourProduct_of_class C he hC hT hnz
  exact ⟨w, c, T, hw, hc, hnz, hI, tt, hprod,
    fun i => caiFuMatchgateIdentities_of_isFourMatchgate (hmg i)⟩

theorem twoForms_of_threadedInClass (he : 0 < e) {Gl : (Fin e → Bool) → (Fin e → Bool) → ℂ}
    (h : ThreadedInClass Gl) : TwoForms Gl := by
  obtain ⟨w, c, T, m, grp, C, hw, hc, hT, hnz, hC, hI⟩ := h
  obtain ⟨tt, hprod, hmg⟩ := fourProduct_of_class C he hC hT hnz
  by_cases hG : ∃ x y, Gl x y ≠ 0
  · rcases hI with hI | hI
    · obtain ⟨hS, hlegs⟩ := Thread.threadedSlices_cross hI tt (fun x t y b => hprod x t y b) hc hG
      have hw' : ∀ i, (w i : ℝ) ≠ 0 := hw
      obtain ⟨c', β, β', hc'⟩ :=
        hS.cross_lines hw' two_ne_zero fun i => by rw [hlegs i]; exact hmg i
      exact Or.inl ⟨c', β, β', fun x y => hc' x y⟩
    · obtain ⟨hS, hlegs⟩ := Thread.threadedSlices_par hI tt (fun x t t' y => hprod x t t' y) hc hG
      obtain ⟨c', β, s, hc'⟩ := hS.parallel_lines hw two_ne_zero fun i => by
        rw [hlegs i]; exact hmg i
      exact Or.inr ⟨c', β, s, fun x y => hc' x y⟩
  · push Not at hG
    exact Or.inl ⟨0, fun _ => false, fun _ => false, fun x y => by simp [hG]⟩

/-- **Lemma 29.5** (the threaded value is a product of transformed matchgates).
Suppose that the problem is not `#P`-hard, at the dephased data of a lift with
the ratio cube of the averaged pump `I ⊗ W(ρ) ⊗ J`. Then for every two-terminal
value, read on the classes as `G`, and every summand with nonzero reading
`G_l`, the threaded value `T` (nonzero, with the interleaved or the nested
identity of Theorem 29.2) is `∏ᵢ Tᵢ(x₁ᵢ, x₂ᵢ, x₃ᵢ, x₄ᵢ)` with functions `Tᵢ`
of four bits, each a transformed matchgate. -/
theorem lemma_29_5 :

  ∀ {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    (P : PeriodicLift fun x y => F.complexEmbedding (B x y))
    (D : TwinPhaseCompletionData F l r P.order P.order) (κ : F.K), κ ≠ 0 →
    D.period = P.period → D.couponExponent = P.period →
    D.leftClass = P.rowClass → D.rightClass = P.colClass →
    (∀ x y, B x y = κ * (D.leftPhase x * D.core (D.leftClass x) (D.rightClass y) *
      D.rightPhase y)) →
    (∃ ρ σ : Fin P.order → ℂ, (∀ a, ρ a ^ P.period = 1) ∧ (∀ b, σ b ^ P.period = 1) ∧
      ∀ a b, F.complexEmbedding (D.core a b) = ρ a * P.core a b * σ b) →
    ¬ IsTuringHard (EdgeProblem.sorted F B).member.2 →
    ∀ (k e a : ℕ) (lab : Fin P.order ≃ Lab k e × Fin a) (ρ : Fin e → ℝ) (blk : Fin k), 0 < e →
      (∀ i, 0 < ρ i ∧ ρ i < 1) → (∀ i, IsAlgebraic ℚ (ρ i : ℂ)) →
      RatioCube lab ρ (Matrix.of fun i j => F.complexEmbedding (D.core i j)) →
      RatioDiagonal (cubeR lab ρ) (Matrix.of fun i j => F.complexEmbedding (D.core i j)) →
      ∀ (S : D.PaidQuotientPump 0) (i₀ : Fin P.order), 0 < S.real_table i₀ i₀ →
      S.real_table.map ((↑) : ℝ → ℂ) = (S.real_table i₀ i₀ : ℂ) • cubeR lab ρ →
      ∀ t ∈ sortedExactTables (Matrix.of B) P.period, ∀ G : Fin P.order × Fin P.order → ℂ,
        (∀ x y, F.complexEmbedding (t x y) = G (P.rowClass x, P.rowClass y)) →
                blockComp lab blk G ≠ 0 →
        TransformedMatchgateProduct fun x y => blockComp lab blk G (x, y) := by
  intro l r F B P D κ hκ h1 h2 h3 h4 h5 h6 nh k e a lab ρ blk he hρ halg hRC hRD S i₀ hpos hcube t ht G hG hnz
  exact transformedMatchgateProduct_of_threadedInClass he
    (ThreadClauseProof.threadClause F B P D κ hκ h1 h2 h3 h4 h5 h6 nh k e a lab ρ blk he hρ halg hRC hRD S i₀ hpos hcube t ht G hG hnz)

/-- **Corollary 29.8** (finitely many lines). Under the same hypotheses, for
every two-terminal value and every summand, the reading `G_l` is
`c χ_β(s₁) χ_β'(s₂)` for all `s₁, s₂`, or `c χ_β(s₁) [s₂ = s₁ + σ]` for all
`s₁, s₂`, for a number `c` and bit vectors `β, β', σ`. -/
theorem corollary_29_8 :

  ∀ {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    (P : PeriodicLift fun x y => F.complexEmbedding (B x y))
    (D : TwinPhaseCompletionData F l r P.order P.order) (κ : F.K), κ ≠ 0 →
    D.period = P.period → D.couponExponent = P.period →
    D.leftClass = P.rowClass → D.rightClass = P.colClass →
    (∀ x y, B x y = κ * (D.leftPhase x * D.core (D.leftClass x) (D.rightClass y) *
      D.rightPhase y)) →
    (∃ ρ σ : Fin P.order → ℂ, (∀ a, ρ a ^ P.period = 1) ∧ (∀ b, σ b ^ P.period = 1) ∧
      ∀ a b, F.complexEmbedding (D.core a b) = ρ a * P.core a b * σ b) →
    ¬ IsTuringHard (EdgeProblem.sorted F B).member.2 →
    ∀ (k e a : ℕ) (lab : Fin P.order ≃ Lab k e × Fin a) (ρ : Fin e → ℝ) (blk : Fin k), 0 < e →
      (∀ i, 0 < ρ i ∧ ρ i < 1) → (∀ i, IsAlgebraic ℚ (ρ i : ℂ)) →
      RatioCube lab ρ (Matrix.of fun i j => F.complexEmbedding (D.core i j)) →
      RatioDiagonal (cubeR lab ρ) (Matrix.of fun i j => F.complexEmbedding (D.core i j)) →
      ∀ (S : D.PaidQuotientPump 0) (i₀ : Fin P.order), 0 < S.real_table i₀ i₀ →
      S.real_table.map ((↑) : ℝ → ℂ) = (S.real_table i₀ i₀ : ℂ) • cubeR lab ρ →
      ∀ t ∈ sortedExactTables (Matrix.of B) P.period, ∀ G : Fin P.order × Fin P.order → ℂ,
        (∀ x y, F.complexEmbedding (t x y) = G (P.rowClass x, P.rowClass y)) →
                TwoForms fun x y => blockComp lab blk G (x, y) := by
  intro l r F B P D κ hκ h1 h2 h3 h4 h5 h6 nh k e a lab ρ blk he hρ halg hRC hRD S i₀ hpos hcube t ht G hG
  by_cases hnz : blockComp lab blk G = 0
  · refine Or.inl ⟨0, fun _ => false, fun _ => false, fun x y => ?_⟩
    rw [hnz]; simp
  · exact twoForms_of_threadedInClass he
      (ThreadClauseProof.threadClause F B P D κ hκ h1 h2 h3 h4 h5 h6 nh k e a lab ρ blk he hρ halg hRC hRD S i₀ hpos hcube t ht G hG hnz)

end SymPlGH.Paper.ThreadedPrinted
