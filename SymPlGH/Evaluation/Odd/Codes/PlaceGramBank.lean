module

public import SymPlGH.Evaluation.Odd.Codes.PlaceGramCounit
public import SymPlGH.Problem.CurrentCodeMapBankChargedTrace
public import SymPlGH.Evaluation.Odd.Fine.PlacedFrameBank

/-!
# The Gram of an action with an actual coaction is actual (Section 15)

Lemma 13.1 (the powers rule), Lemma 15.17.

When the adjoint slices `(h, y) ↦ ρ_hᴴ(y, ·)` of an action form a member of the bank of supported maps from the strand
to the code word beside the strand, the Hilbert–Schmidt Gram `M_(h h') = tr(ρ_hᴴ ρ_h')` of the slices is a member on
the code word: it is the coaction followed by its adjoint, closed on the strand (`placeGram_mem_bank`). Its powers are
members (`placeGram_pow_mem_bank`), so at isometric charts with finitely many boundary rays they lie on finitely many
rays (`placeGram_finitePowerRays`), the input of the powers rule in `trace_eq_counit_of_powers`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.ResiduePalette SymPlGH.TwoSorted.MarkedRectangularOperator
  SymPlGH.Evaluation.Frames
open scoped Kronecker

variable {l r a n : ℕ} {P : Presentation l r} (R : ResiduePalette P) {H Y : Type} [Fintype H] [DecidableEq H]
  [Fintype Y] [DecidableEq Y] {uH : Fin a → Bool} {uY : Fin n → Bool} {pH : Fin a → R.PortCurrent}
  {pY : Fin n → R.PortCurrent} {AH : Matrix (Fin a → Fin l ⊕ Fin r) H ℂ} {CY : Matrix (Fin n → Fin l ⊕ Fin r) Y ℂ}

/-- **The Gram of the slices is a member on the code word** when the adjoint slices are a member from the strand to
the code word beside it: the coaction followed by its adjoint, closed on the strand. -/
theorem placeGram_mem_bank (mirror : MarkedMirrorPlacement R)
    (edge : ∀ i j, P.field.complexEmbedding (P.block i j ^ (mirror.period - 1)) =
      star (P.field.complexEmbedding (P.block i j)))
    (left : ∀ m i, P.field.complexEmbedding (P.leftFields.get (mirror.leftLabel m) i) =
      star (P.field.complexEmbedding (P.leftFields.get m i)))
    (right : ∀ m j, P.field.complexEmbedding (P.rightFields.get (mirror.rightLabel m) j) =
      star (P.field.complexEmbedding (P.rightFields.get m j)))
    (conj : P.field.K →+* P.field.K) (compatible : ∀ z, P.field.complexEmbedding (conj z) =
      star (P.field.complexEmbedding z))
    (isoY : CYᴴ * CY = 1) (ρ : Matrix Y (H × Y) ℂ)
    (hN : (fun (cy : H × Y) y => (placeSlice ρ cy.1)ᴴ cy.2 y : Matrix (H × Y) Y ℂ) ∈
      R.currentCodeMapBank uY (Fin.append uH uY) pY (Fin.append pH pY) CY (orderedProductChart AH CY)) :
    placeGram ρ ∈ R.currentCodeMapBank uH uH pH pH AH AH := by
  have hNa := R.currentCodeMapBank_adjoint mirror edge left right conj compatible hN
  have hNN := R.currentCodeMapBank_series (by convert isoY) hNa hN
  have hT := R.currentCodeMapBank_traceLastCharged isoY hNN
  convert hT using 1
  ext h h'
  simp only [placeGram, placeSlice, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.submatrix_apply, Matrix.of_apply, id]
  refine Finset.sum_congr rfl fun k _ => ?_
  erw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  erw [Matrix.conjTranspose_apply, star_star]

/-- **The powers of a member endomorphism at an isometric chart are members.** -/
theorem pow_mem_bank (hAH : AHᴴ * AH = 1) {G : Matrix H H ℂ} (hG : G ∈ R.currentCodeMapBank uH uH pH pH AH AH)
    (j : ℕ) : G ^ (j + 1) ∈ R.currentCodeMapBank uH uH pH pH AH AH := by
  induction j with
  | zero => simpa using hG
  | succ j ih =>
    rw [pow_succ]
    exact R.currentCodeMapBank_series (by convert hAH) hG ih

/-- **A member endomorphism at an isometric chart has finitely many power rays** when the boundary gadgets of its
contour lie on finitely many rays: the input of the powers rule. -/
theorem finitePowerRays_of_mem_bank (hAH : AHᴴ * AH = 1)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour uH uH)).Finite) {G : Matrix H H ℂ}
    (hG : G ∈ R.currentCodeMapBank uH uH pH pH AH AH) : FinitePowerRays G := by
  apply (SymPlGH.Evaluation.Odd.Fine.bank_rays_finite (p := pH) (p' := pH) hAH hAH finite).subset
  rintro _ ⟨j, rfl⟩
  exact ⟨_, pow_mem_bank R hAH hG j, rfl⟩

end SymPlGH.Evaluation.Odd.Codes
