module

public import SymPlGH.Paper.Witnesses.OrdinaryEulerSortedValue

/-!
# The pinned ordinary value from the pinned sorted value

Ordinary sheets with all odd moments zero, for Theorem 48.2. For an even pinned plane input
`J` with consistent pins, the pinned value of the ordinary sheet `M` and the pinned value of the
sorted sheet `B(x, α) = β_x² Λ(i x, α)` on the leafed sorted query (`sortedInput`) satisfy

  `(n / payment)^{l₁} · ∏_v κ_v · Z_M(J) = c^{|E|} · √n^{-l₂} · payment^{l₃} · Z_B(sortedInput)`,

with the counters `l₁, l₂, l₃` of the face emitter and the vertex factors `κ_v`
(`pinnedValue_formula`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.ProjectingSpider SymPlGH.TwoSorted
open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn PlanarHom.PlanarityLRRealization
open SymPlGH.Bridge.RotationWheel.MeasuredPlaneDrawing SymPlGH.Assembly SymPlGH.Evaluation.Parity
open SymPlGH.Hardness.Ordinary
open scoped Classical BigOperators Matrix

namespace PinnedFaceInput

variable {q : ℕ} (P : Presentation q) {L : OrdLift P} (hdiag : ∀ a, L.core a a = 1)
    (h2 : 2 ≤ L.order)
  (frt : (EdgeProblem.ordinary P).FRT)
  (G Λ : Matrix (Fin L.order) (Fin L.order) ℂ) (hΛ : Λ = (Real.sqrt L.order : ℂ) • G)
  (hGu : Gᴴ * G = 1) (hcol : ∀ r, ∑ c, G c r = 1) (tri : TriangleLaw L.core G)
  (period : ℕ) (hp : 2 ≤ period) (payment : ℂ) (live : payment ≠ 0)
  (bundle : ∀ i j, star (Λ i j) = payment * Λ i j ^ (period - 1))
  (F : ExactFieldPresentation) (B : Fin q → Fin L.order → F.K)
  (hB : ∀ x α, F.complexEmbedding (B x α) = L.rowPhase x ^ 2 * Λ (L.rowClass x) α)
  (J : PinnedFaceInput q) (even : ∀ v, Even
      ((codeGraph J.graph J.valid).selectedDegree Finset.univ v))
  (hc : J.Consistent) (hpin : J.pins ≠ [])

include hdiag h2 frt hΛ hGu hcol tri live bundle hB hc in
/-- **The pinned value formula** (for Theorem 48.2). -/
theorem pinnedValue_formula :
    letI := J.roots even
    let ledger := (paidOut J.rotation (centralBlack J.rotation J.face)
        (J.centralBlack_faceRotation even)
      (centralDisplacedBlackOrbit J.rotation (checkerboard_succeeds_of_even J even) J.face)
      (centralVisitEdgeEquiv J.rotation (checkerboard_succeeds_of_even J even) J.face) noSigns).2.2
    ((L.order : ℂ) / payment) ^ ledger.1 * (∏ v, J.sortedFactor P L even period (L.period / 2) v) *
        P.field.complexEmbedding (pinnedValue P J) =
      L.scale ^ J.graph.edges.length * (((Real.sqrt L.order : ℂ))⁻¹ ^ ledger.2.1 * payment ^
          ledger.2.2) *
        F.complexEmbedding (pinnedValue (EdgeProblem.sorted F B).member.2
          (J.sortedInput even period (L.period / 2) hp hpin L.order)) := by
  intro ledger
  have hrow : ∀ a, ∑ α, Λ a α = (Real.sqrt L.order : ℂ) := by
    intro a
    simp only [hΛ, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, rowSum_of_unitary G hGu hcol a,
        mul_one]
  have hT : 2 * (L.period / 2) = L.period := by
    have := lift_period_even L
    obtain ⟨k, hk⟩ := this
    omega
  have hT0 : 0 < L.period / 2 := by
    have := (L.toPeriodicLift).period_pos
    have := lift_period_even L
    obtain ⟨k, hk⟩ := this
    omega
  have key := pinnedValue_eq_paidQuery P hdiag h2 frt G Λ hΛ hGu tri period payment live bundle J
      even hc
    (J.drawJ even period)
  have sv := sortedValue_eq (P := P) (J := J) (even := even) (period := period)
      (T₂ := L.period / 2) F B Λ hB hrow
    hc hT hT0 hp hpin
  rw [sv]
  have : ((L.order : ℂ) / payment) ^ ledger.1 *
      (∏ v, J.sortedFactor P L even period (L.period / 2) v) *
      P.field.complexEmbedding (pinnedValue P J) =
      (∏ v, J.sortedFactor P L even period (L.period / 2) v) *
        (((L.order : ℂ) / payment) ^ ledger.1 * P.field.complexEmbedding
            (pinnedValue P J)) := by ring
  rw [this, key]
  simp only [PinnedFaceInput.queryJ]
  ring

end PinnedFaceInput

end SymPlGH.Paper.Witnesses
