module

public import SymPlGH.Paper.Averaging.AveragedPump
public import SymPlGH.Paper.Section28AveragedMatrix

/-!
# The averaged pump without an exponent (Section 28.3, Theorem 28.6)

The averaged pump of the paper is `(m/k) Φ^∞(N/ς)`, with no entrywise power: for the class-level
reading `Y` of the pump `N/ς` (a normalized pump), `Φ^∞(Y)` is already a pump with constant
diagonal `tr Y / m` and constant row sums, by Lemma 28.5(iv). So the least power at which the
averaging survives is `1`, and `averagedPump_isingProduct` holds with the averaged pump
`(m / tr Y) • Φ^∞(Y)`.

* `averagingSurvives_one`: Lemma 28.5 read for a normalized pump: the averaging survives at the
  first power.
* `averagedPump_isingProduct_firstPower`: Theorem 28.6 for the averaged pump `(m/k) Φ^∞(N/ς)`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Averaging

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.TwoSorted SymPlGH.TwoSorted.TwinPhaseCompletionData
open SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Channel SymPlGH.Hardness.Sorted.PumpOne
open PlanarHom PlanarHom.PrescribedDomains PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases PlanarHom.HomogeneousSourceOrientation
open scoped BigOperators Classical Matrix

theorem hpow_one {ι : Type} [Fintype ι] (Y : Matrix ι ι ℝ) : hpow Y 1 = Y := by
  ext i j; simp [hpow]

/-- **Lemma 28.5 for a normalized pump**: `Φ^∞(Y)` is a pump with every diagonal entry
`tr Y / m` and every row sum `m⁻¹ ∑ Y`, so the averaging survives at the first power. -/
theorem averagingSurvives_one {ι : Type} [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℂ}
    (hK : K.IsHadamard) [Nonempty ι] {Y : Matrix ι ι ℝ} (hY : NormalizedPump Y) :
    AveragingSurvives hK Y 1 := by
  obtain ⟨X, hX, ⟨-, -, diag, rows⟩, -, -, iv⟩ :=
    SymPlGH.Paper.AveragedMatrix.averaged_matrix hK Y hY.psd hY.nonneg
  obtain ⟨a, a', h0, h1⟩ := hY.mid
  refine ⟨le_rfl, X, by rw [hpow_one]; exact hX, (iv hY.diag a a' h0 h1).2, diag, fun i => ?_⟩
  rw [rows i]
  simp [NormalizedPump.total]

variable {l r : ℕ}

/-- **Theorem 28.6 (the averaged pump is an Ising product)**, for the averaged pump
`(m/k) Φ^∞(N/ς)` with no exponent: the statement of `averagedPump_isingProduct` with the
averaged pump `(m / tr Y) • Φ^∞(Y)`, `Y` the class-level reading of the pump. -/
theorem averagedPump_isingProduct_firstPower (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    (P : PeriodicLift fun x y => F.complexEmbedding (B x y))
    {t : Matrix (Fin l) (Fin l) F.K} (ht : t ∈ sortedExactTables (Matrix.of B) P.period)
    {N : Matrix (Fin l) (Fin l) ℝ} {c : ℂ} (hc : c ≠ 0) (hN : IsPump N)
    (hread : t.map F.complexEmbedding = c • N.map Complex.ofReal)
    (equalDiagonal : ∀ x x', 0 < N x x → 0 < N x' x' → N x x = N x' x')
    (equalRows : ∀ x x', 0 < N x x → 0 < N x' x' → ∑ y, N x y = ∑ y, N x' y) :
    ∃ (D : TwinPhaseCompletionData F l r P.order P.order) (κ : F.K), κ ≠ 0 ∧
      D.period = P.period ∧ D.couponExponent = P.period ∧
      D.leftClass = P.rowClass ∧ D.rightClass = P.colClass ∧
      (∀ x y, B x y = κ * (D.leftPhase x * D.core (D.leftClass x) (D.rightClass y) *
        D.rightPhase y)) ∧
      (∃ ρ σ : Fin P.order → ℂ, (∀ a, ρ a ^ P.period = 1) ∧ (∀ b, σ b ^ P.period = 1) ∧
        ∀ a b, F.complexEmbedding (D.core a b) = ρ a * P.core a b * σ b) ∧
      ∃ (Y : Matrix (Fin P.order) (Fin P.order) ℝ) (c₀ : ℂ), c₀ ≠ 0 ∧
        (∀ x y, F.complexEmbedding (t x y) = c₀ * (Y (P.rowClass x) (P.rowClass y) : ℂ)) ∧
        NormalizedPump Y ∧
        ∃ hH : (Matrix.of fun i j => F.complexEmbedding (D.core i j)).IsHadamard,
          (∃ S : D.PaidQuotientPump 0, S.real_table.map ((↑) : ℝ → ℂ) =
            (haveI : Nonempty (Fin P.order) := ⟨⟨0, P.order_pos⟩⟩
             ((Fintype.card (Fin P.order) : ℂ) / (Y.trace : ℂ)) •
              piMat hH (Y.map ((↑) : ℝ → ℂ)))) ∧
          (¬ IsTuringHard (EdgeProblem.sorted F B).member.2 →
            ∃ (k e a : ℕ) (lab : Fin P.order ≃ Lab k e × Fin a) (ρ : Fin e → ℝ),
              1 ≤ e ∧ (∀ i, 0 < ρ i ∧ ρ i < 1) ∧ (∀ i, IsAlgebraic ℚ (ρ i : ℂ)) ∧
              (haveI : Nonempty (Fin P.order) := ⟨⟨0, P.order_pos⟩⟩
               ((Fintype.card (Fin P.order) : ℂ) / (Y.trace : ℂ)) •
                piMat hH (Y.map ((↑) : ℝ → ℂ))) = cubeR lab ρ) := by
  obtain ⟨D, κ, hκ, h1, h2, h3, h4, h5, h6, Y, c₀, hc₀, h7, hY, hH, n, least, paid, form⟩ :=
    averagedPump_isingProduct F B P ht hc hN hread equalDiagonal equalRows
  have : Nonempty (Fin P.order) := ⟨⟨0, P.order_pos⟩⟩
  have n1 : n = 1 := le_antisymm (least.2 (averagingSurvives_one hH hY)) least.1.1
  subst n1
  rw [hpow_one] at paid form
  exact ⟨D, κ, hκ, h1, h2, h3, h4, h5, h6, Y, c₀, hc₀, h7, hY, hH, paid, form⟩

end SymPlGH.Paper.Averaging
