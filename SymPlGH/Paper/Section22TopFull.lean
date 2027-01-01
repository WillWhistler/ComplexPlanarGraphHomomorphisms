module

public import SymPlGH.Paper.Separation.TopEigenvalue
public import SymPlGH.Paper.Separation.TopProjection

/-!
# Lemmas 22.1 and 22.2 as printed

* `SymPlGH.TwoSorted.publicZeroFreeBlock_topGramAnchor_full`: Lemma 22.1 (the top part has no
  zero): equally many Gram classes on the two sides, the largest eigenvalue of `B B^*` simple on
  each Gram class and the same on all, and the projection on its eigenspace times `B` without zero
  entry.
* `SymPlGH.TwoSorted.TwinPhaseCompletionData.exists_dressedGramPhysicalChart_full`: Lemma 22.2
  (Gram phases at a sample), on either side.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.RowSumChart

open SymPlGH.Core
open scoped Classical Matrix

variable {X I : Type} [Fintype X] {H : Matrix X X ℂ}

/-- For a Hermitian matrix with a row-sum chart, the weighted top projection of the chart is the
orthogonal projection on the eigenspace of the largest eigenvalue. -/
theorem isTopEigenprojection_weightedTopProjection [Nonempty X]
    (C : GramComponentRowSumChart H I) :
    IsTopEigenprojection H C.weightedTopProjection := by
  refine ⟨C.weightedTopProjection_idempotent, C.weightedTopProjection_adjoint, C.cap,
    (is_largest_eigenvalue C).1, (is_largest_eigenvalue C).2, fun v =>
      ⟨fun eig => C.weightedTopProjection_eq_self_of_atCap v eig, fun fix => ?_⟩⟩
  have h := C.weightedTopProjection_range_atCap v
  rwa [fix] at h

end SymPlGH.Paper.RowSumChart

namespace SymPlGH.TwoSorted

open SymPlGH.GHStatement SymPlGH.Core SymPlGH.Paper
open scoped Classical Matrix

variable {l r : ℕ}

/-- **Lemma 22.1 (the top part has no zero)**, as printed. Let `B` be a block without zero entry
whose bipartite problem is not `#P`-hard. The Gram classes of the two sides are equal in number
(`m` classes on each side; the support of `B B^*`, of `B^* B`, is the relation of lying in one
class); the largest eigenvalue `α` of `B B^*` is simple on each Gram class and the same on all
(and the same for `B^* B`); and `𝒫 B` has no zero entry, where `𝒫` is the projection on the
eigenspace of `α`. -/
theorem publicZeroFreeBlock_topGramAnchor_full
    [Nonempty (Fin l)] [Nonempty (Fin r)] (P : Presentation l r)
    (zeroFree : ∀ i j, P.block i j ≠ 0)
    (notHard : ¬ IsTuringHard P.symmetricBlockPresentation) :
    let A := P.complexMatrix
    ∃ (m : ℕ) (left : GramComponentRowSumChart (A * Aᴴ) (Fin m))
      (right : GramComponentRowSumChart (Aᴴ * A) (Fin m)),
      (∀ x x', (A * Aᴴ) x x' ≠ 0 ↔ left.component x = left.component x') ∧
      (∀ y y', (Aᴴ * A) y y' ≠ 0 ↔ right.component y = right.component y') ∧
      left.cap = right.cap ∧
      IsSimpleTopOnClasses (A * Aᴴ) left.component left.cap ∧
      IsSimpleTopOnClasses (Aᴴ * A) right.component left.cap ∧
      IsTopEigenprojection (A * Aᴴ) left.weightedTopProjection ∧
      ∀ x y, (left.weightedTopProjection * A) x y ≠ 0 := by
  intro A
  obtain ⟨m, left, right, cap, -, nonzero⟩ := publicZeroFreeBlock_topGramAnchor_core P zeroFree notHard
  refine ⟨m, left, right, left.matrix_support, right.matrix_support, cap,
    RowSumChart.isSimpleTopOnClasses left (Matrix.isHermitian_mul_conjTranspose_self A), ?_,
    RowSumChart.isTopEigenprojection_weightedTopProjection left, nonzero⟩
  rw [cap]
  exact RowSumChart.isSimpleTopOnClasses right (Matrix.isHermitian_conjTranspose_mul_self A)

/-- **Lemma 22.1 (the top part has no zero).** The printed statement: `publicZeroFreeBlock_topGramAnchor_full`. -/
alias publicZeroFreeBlock_topGramAnchor := publicZeroFreeBlock_topGramAnchor_full

namespace TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation Qbar)
open SymPlGH.Bridge (qbarComplexEmbedding)
open SymPlGH.Statement (qbarComplexPhase qbarComplexPhase_embed)

variable {F : ExactFieldPresentation} {c d : ℕ} (D : TwinPhaseCompletionData F l r c d)
local notation "Dom" => crossDomains l r

/-- **Lemma 22.2 (Gram phases at a sample)**, as printed, on either side (`side`). Let the block
`B` without magnitudes (reduced, without zero entry) have a bipartite problem that is not
`#P`-hard, and let `N` be an algebraic point of its torus (for instance the point of a sample).
For the Gram matrix `H = B(z) B(z)^*` of the deformed block (or `B(z)^* B(z)` on the right):
the twin classes have one width and `H` is a positive constant `diagonal` times the normalised
Gram matrix; the diagonal of `H` is constant; its entries have the phases `ψ_x ψ̄_{x'}` and vanish
exactly between different Gram classes; on a Gram class the phases `ψ_x ψ̄_{x'}` are roots of
unity; and the projection on its top eigenspace has the entries `ψ_x ψ̄_{x'} / |O|` on each Gram
class `O`, zero between classes. -/
theorem exists_dressedGramPhysicalChart_full [Nonempty (Dom 0)] [Nonempty (Dom 1)]
    (N : Dom 0 × Dom 1 → Qbarˣ) (relations : D.RespectsActualCrossRelations N)
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation) (side : Bool) :
    let A := D.dressedRows N side
    let H := (D.dressedGramOn N side).map qbarComplexEmbedding
    ∃ (C : NormalizedGramComponentChart A) (width : ℕ) (diagonal : ℝ)
        (P : GramComponentPhaseChart H (Fin C.count)),
      0 < width ∧ (∀ u : ProportionalRowClass A, Fintype.card {x // proportionalRowClassOf A x = u} = width) ∧
      0 < diagonal ∧ P.component = C.component ∧ P.phase = C.phase ∧
      (∀ x y, H x y = (diagonal : ℂ) * unitNormalizedRowGram A x y) ∧
      (∀ x, H x x = (diagonal : ℂ)) ∧
      (∀ x y, H x y = P.phase x * (‖H x y‖ : ℂ) * star (P.phase y)) ∧
      (∀ x y, H x y ≠ 0 ↔ P.component x = P.component y) ∧
      (∀ x y, P.component x = P.component y → IsOfFinOrder (P.phase x * star (P.phase y))) ∧
      IsTopEigenprojection H (chartTopMatrix P) := by
  intro A H
  obtain ⟨C, width, diagonal, P, widthPos, uniform, diagonalPos, comp, phase, read⟩ :=
    D.exists_dressedGramPhysicalChart_core N relations reduced zeroFree notHard side
  have opposite : Nonempty (Dom (crossCapRoot (!side))) := by cases side <;> assumption
  have nonempty : Nonempty (Dom (crossCapRoot side)) := by cases side <;> assumption
  have diag (x) : H x x = (diagonal : ℂ) := by
    change (D.dressedGramOn N side).map qbarComplexEmbedding x x = _
    rw [read x x, unitNormalizedRowGram_diagonal _ x
      ⟨Classical.choice opposite, D.dressedRows_live N zeroFree side _ _⟩, mul_one]
  refine ⟨C, width, diagonal, P, widthPos, uniform, diagonalPos, comp, phase, read, diag,
    P.phased, P.support, fun x y same => ?_, isTopEigenprojection_chartTopMatrix P⟩
  obtain ⟨phase', phaseRead, torsion⟩ := D.exists_dressedComponentPhaseGauge_finiteOrder reduced
    zeroFree notHard N relations side P
  have live : H x y ≠ 0 := (P.support x y).mpr same
  have finite : IsOfFinOrder (qbarComplexEmbedding (qbarComplexPhase (D.dressedGramOn N side x y))) := by
    rw [phaseRead, ite_eq_left same]
    exact qbarComplexEmbedding.toMonoidHom.isOfFinOrder (Units.isOfFinOrder_val.mpr (torsion x y same))
  rw [qbarComplexPhase_embed] at finite
  change IsOfFinOrder (H x y / (‖H x y‖ : ℂ)) at finite
  have normLive : (‖H x y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr live)
  have eq : H x y / (‖H x y‖ : ℂ) = P.phase x * star (P.phase y) := by
    have ph : H x y = P.phase x * (‖H x y‖ : ℂ) * star (P.phase y) := P.phased x y
    rw [div_eq_iff normLive, mul_right_comm (P.phase x)]
    exact ph
  rwa [eq] at finite

end TwinPhaseCompletionData

end SymPlGH.TwoSorted
